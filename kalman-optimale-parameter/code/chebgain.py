"""Chebyshev (minimax) choice of a constant Kalman predictor gain.

Model       x_{k+1} = A x_k + w_k,   y_k = C x_k + v_k   (scalar output)
Predictor   xh_{k+1} = A xh_k + K (y_k - C xh_k),  e_k = y_k - C xh_k
Parameter   theta = K in R^n (xh_0 fixed at 0), or theta = (K, xh_0) in R^{2n}:
            a parameter vector of length n means K alone, length 2n means (K, xh_0).

All functions are plain NumPy/SciPy; the linear subproblems are solved
with scipy.optimize.linprog (HiGHS).
"""
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import solve_discrete_are


def residual_jacobian(theta, A, C, y):
    """Innovations e(theta) in R^N, predictions yh, and Jacobian of e (N x len(theta)).

    Sensitivities: S_{k+1} = (A-KC) S_k + e_k I,  S_0 = 0   (w.r.t. K)
                   T_{k+1} = (A-KC) T_k,          T_0 = I   (w.r.t. xh_0)
    and  d e_k / d K = -C S_k,  d e_k / d xh_0 = -C T_k.
    """
    n = A.shape[0]
    with_x0 = len(theta) == 2 * n
    K = np.array(theta[:n], float)
    x = np.array(theta[n:], float) if with_x0 else np.zeros(n)
    N = len(y)
    c = C.reshape(n)
    Acl = A - np.outer(K, c)
    S = np.zeros((n, n))
    T = np.eye(n)
    e = np.empty(N)
    yh = np.empty(N)
    J = np.empty((N, 2 * n if with_x0 else n))
    for k in range(N):
        yh[k] = c @ x
        e[k] = y[k] - yh[k]
        J[k, :n] = -c @ S
        if with_x0:
            J[k, n:] = -c @ T
        x = A @ x + K * e[k]
        S = Acl @ S + e[k] * np.eye(n)
        T = Acl @ T
    return e, yh, J


def second_difference(N):
    D = np.zeros((N - 2, N))
    for i in range(N - 2):
        D[i, i:i + 3] = (1.0, -2.0, 1.0)
    return D


def stacked(theta, A, C, y, lam):
    """G(theta) = (e, D2 yh) and its Jacobian; objective is |e|_inf + lam |D2 yh|_inf."""
    e, yh, J = residual_jacobian(theta, A, C, y)
    if lam == 0.0:
        return e, None, J, None
    D = second_difference(len(y))
    return e, D @ yh, J, -D @ J          # d yh = -d e


def objective(theta, A, C, y, lam=0.0):
    e, s, _, _ = stacked(theta, A, C, y, lam)
    val = np.max(np.abs(e))
    if lam:
        val += lam * np.max(np.abs(s))
    return val


def linear_subproblem(e, J, s=None, Js=None, lam=0.0, radius=None):
    """min_d |e + J d|_inf + lam |s + Js d|_inf  as a linear programme.

    With radius given, the step is restricted to |d|_inf <= radius.
    """
    N, p = J.shape
    if not lam:
        c = np.r_[np.zeros(p), 1.0]
        one = np.ones((N, 1))
        Aub = np.block([[J, -one], [-J, -one]])
        bub = np.r_[-e, e]
        bounds = [(None, None)] * p + [(0, None)]
    else:
        M = Js.shape[0]
        c = np.r_[np.zeros(p), 1.0, lam]
        oN, zN = np.ones((N, 1)), np.zeros((N, 1))
        oM, zM = np.ones((M, 1)), np.zeros((M, 1))
        Aub = np.block([[J, -oN, zN], [-J, -oN, zN],
                        [Js, zM, -oM], [-Js, zM, -oM]])
        bub = np.r_[-e, e, -s, s]
        bounds = [(None, None)] * p + [(0, None), (0, None)]
    if radius is not None:
        bounds[:p] = [(-radius, radius)] * p
    res = linprog(c, A_ub=Aub, b_ub=bub, bounds=bounds, method="highs-ds")
    if res.status != 0:
        raise RuntimeError(res.message)
    return res.x[:p], res.fun


def gauss_newton_minimax(theta0, A, C, y, lam=0.0, tol=1e-12, maxit=200,
                         radius=0.5):
    """Generalised Gauss-Newton iteration with an l-infinity trust region.

    Each step solves the linearised problem over |d|_inf <= radius. The radius
    is halved after a rejected step and doubled after a very successful one;
    once it is inactive the iteration is the pure Gauss-Newton method.
    Returns theta and a history of
    (objective, model value, step length, radius, radius active?, theta).
    """
    theta = np.asarray(theta0, float).copy()
    hist = []
    for _ in range(maxit):
        e, s, J, Js = stacked(theta, A, C, y, lam)
        phi = np.max(np.abs(e)) + (lam * np.max(np.abs(s)) if lam else 0.0)
        d, model = linear_subproblem(e, J, s, Js, lam, radius)
        step = float(np.max(np.abs(d)))
        active = step >= radius * (1 - 1e-9)
        hist.append((phi, model, step, radius, active, theta.copy()))
        pred = phi - model
        if pred <= tol * max(1.0, phi) or step <= tol:
            break
        new = objective(theta + d, A, C, y, lam)
        rho = (phi - new) / pred
        if rho >= 0.1:
            theta = theta + d
            if rho >= 0.75 and active:
                radius *= 2.0
        else:
            radius = 0.5 * min(radius, step)
            if radius < 1e-14:
                break
    return theta, hist


def strong_uniqueness_constant(theta, A, C, y, rel=1e-7):
    """gamma = min_{|d|_inf = 1} max_{i in E} sigma_i (J d)_i  (lam = 0),

    with E the extremal set of the innovations (relative tolerance rel).
    gamma > 0 certifies linearised strong uniqueness. Returns gamma, E.
    """
    e, _, J = residual_jacobian(theta, A, C, y)
    phi = np.max(np.abs(e))
    E = np.where(np.abs(e) >= phi * (1 - rel))[0]
    G = np.sign(e[E])[:, None] * J[E]            # rows sigma_i * grad e_i
    p = J.shape[1]
    best = np.inf
    for j in range(p):
        for sgn in (1.0, -1.0):
            # min t  s.t.  G d <= t,  d_j = sgn,  -1 <= d <= 1
            c = np.r_[np.zeros(p), 1.0]
            Aub = np.hstack([G, -np.ones((len(E), 1))])
            bounds = [(-1, 1)] * p + [(None, None)]
            bounds[j] = (sgn, sgn)
            r = linprog(c, A_ub=Aub, b_ub=np.zeros(len(E)), bounds=bounds,
                        method="highs-ds")
            best = min(best, r.fun)
    return best, E


def gauss_newton_ls(theta0, A, C, y, maxit=200, tol=1e-12):
    """Least-squares counterpart (sum of squared innovations), Levenberg damping."""
    theta = np.asarray(theta0, float).copy()
    mu = 1e-3
    e, _, J = residual_jacobian(theta, A, C, y)
    f = e @ e
    for _ in range(maxit):
        H = J.T @ J
        g = J.T @ e
        d = np.linalg.solve(H + mu * np.diag(np.diag(H)), -g)
        e2, _, J2 = residual_jacobian(theta + d, A, C, y)
        f2 = e2 @ e2
        if f2 < f:
            done = f - f2 <= tol * f
            theta, e, J, f = theta + d, e2, J2, f2
            mu = max(mu / 5, 1e-12)
            if done:
                break
        else:
            mu *= 5
            if mu > 1e12:
                break
    return theta


def riccati_gain(A, C, Q, R):
    """Stationary predictor gain K = A P C^T (C P C^T + R)^{-1}."""
    P = solve_discrete_are(A.T, C.T, Q, R)
    return (A @ P @ C.T / float((C @ P @ C.T + R).reshape(-1)[0])).reshape(-1), P


def simulate(A, C, Q, R, N, rng, noise="gauss", x0=None):
    """Simulate the model. noise='gauss' or 'uniform' (same covariances)."""
    n = A.shape[0]
    Lq = np.linalg.cholesky(Q + 1e-18 * np.eye(n))
    r = float(np.sqrt(np.asarray(R).reshape(-1)[0]))
    x = np.zeros(n) if x0 is None else np.asarray(x0, float).copy()
    y = np.empty(N)
    for k in range(N):
        if noise == "gauss":
            w, v = Lq @ rng.standard_normal(n), r * rng.standard_normal()
        else:
            a = np.sqrt(3.0)
            w, v = Lq @ rng.uniform(-a, a, n), r * rng.uniform(-a, a)
        y[k] = C.reshape(n) @ x + v
        x = A @ x + w
    return y


def innovation_variance(K, A, C, Q, R):
    """Exact stationary variance of the innovations of the predictor with gain K.

    Error recursion: xt_{k+1} = (A-KC) xt_k + w_k - K v_k. Returns inf if A-KC
    is not Schur stable.
    """
    from scipy.linalg import solve_discrete_lyapunov
    n = A.shape[0]
    c = C.reshape(n)
    Acl = A - np.outer(K, c)
    if np.max(np.abs(np.linalg.eigvals(Acl))) >= 1.0:
        return np.inf
    r = float(np.asarray(R).reshape(-1)[0])
    P = solve_discrete_lyapunov(Acl, Q + r * np.outer(K, K))
    return float(c @ P @ c + r)


def epigraph_slsqp(K0, A, C, y):
    """Reference solver: min t s.t. -t <= e_i(K) <= t, by SLSQP with exact Jacobians."""
    from scipy.optimize import minimize
    n = len(K0)

    def cons(z):
        e = residual_jacobian(z[:n], A, C, y)[0]
        return np.r_[z[n] - e, z[n] + e]

    def cjac(z):
        J = residual_jacobian(z[:n], A, C, y)[2]
        one = np.ones((len(y), 1))
        return np.block([[-J, one], [J, one]])

    z0 = np.r_[K0, objective(K0, A, C, y)]
    res = minimize(lambda z: z[n], z0, jac=lambda z: np.r_[np.zeros(n), 1.0],
                   constraints=[{"type": "ineq", "fun": cons, "jac": cjac}],
                   method="SLSQP", options={"maxiter": 500, "ftol": 1e-14})
    return res.x[:n], objective(res.x[:n], A, C, y)


# ---------------------------------------------------------------------------
# Solutions with fewer than p+1 extremal points: second-order stage
# ---------------------------------------------------------------------------

def residual_second(K, A, C, y):
    """Innovations, Jacobian (N x n) and Hessians (N x n x n) with respect to K.

    With s_i = d xh_k / d K_i and h_ij = d^2 xh_k / d K_i d K_j:
        h_ij' = (A-KC) h_ij - u_j (C s_i) - u_i (C s_j),   h_ij(0) = 0,
        d^2 e_k / d K_i d K_j = -C h_ij.
    """
    n = A.shape[0]
    K = np.asarray(K, float)
    N = len(y)
    c = C.reshape(n)
    Acl = A - np.outer(K, c)
    x = np.zeros(n)
    S = np.zeros((n, n))
    Hx = np.zeros((n, n, n))                 # Hx[i, j, :] = h_ij
    I = np.eye(n)
    e = np.empty(N)
    J = np.empty((N, n))
    H = np.empty((N, n, n))
    for k in range(N):
        e[k] = y[k] - c @ x
        cs = c @ S
        J[k] = -cs
        H[k] = -(Hx @ c)
        Hx = Hx @ Acl.T - cs[:, None, None] * I[None, :, :] - cs[None, :, None] * I[:, None, :]
        x = A @ x + K * e[k]
        S = Acl @ S + e[k] * I
    return e, J, H


def multiplier_estimate(G):
    """Least-squares solution of G^T lam = 0, sum(lam) = 1."""
    m = G.shape[0]
    M = np.vstack([G.T, np.ones((1, m))])
    rhs = np.r_[np.zeros(G.shape[1]), 1.0]
    return np.linalg.lstsq(M, rhs, rcond=None)[0]


def kkt_newton(K, A, C, y, idx, sig, lam=None, maxit=25, tol=1e-11):
    """Newton's method for the system in (K, phi, lam)

        sum_i lam_i sig_i grad e_i(K) = 0,   sig_i e_i(K) = phi (i in idx),   sum_i lam_i = 1.

    Returns a dict; 'converged' refers to the scaled residual of this system only.
    """
    K = np.asarray(K, float).copy()
    idx = np.asarray(idx)
    sig = np.asarray(sig, float)
    p, m = len(K), len(idx)
    e, J, H = residual_second(K, A, C, y)
    G = sig[:, None] * J[idx]
    if lam is None:
        lam = multiplier_estimate(G)
    phi = float(np.mean(sig * e[idx]))
    steps, ok, res = 0, False, np.inf
    for _ in range(maxit + 1):
        r = np.r_[G.T @ lam, sig * e[idx] - phi, np.sum(lam) - 1.0]
        scale = max(1.0, np.max(np.abs(G)))
        res = max(np.max(np.abs(r[:p])) / scale, np.max(np.abs(r[p:p + m])) / max(abs(phi), 1e-300),
                  abs(r[-1]))
        if not np.isfinite(res):
            break
        if res <= tol:
            ok = True
            break
        if steps == maxit:
            break
        W = np.einsum("i,ijk->jk", lam * sig, H[idx])
        M = np.zeros((p + m + 1, p + m + 1))
        M[:p, :p] = W
        M[:p, p + 1:] = G.T
        M[p:p + m, :p] = G
        M[p:p + m, p] = -1.0
        M[-1, p + 1:] = 1.0
        try:
            d = np.linalg.solve(M, -r)
        except np.linalg.LinAlgError:
            break
        K, phi, lam = K + d[:p], phi + d[p], lam + d[p + 1:]
        steps += 1
        if not np.all(np.isfinite(K)) or np.max(np.abs(K)) > 1e6:
            break
        e, J, H = residual_second(K, A, C, y)
        if not np.all(np.isfinite(e)):
            break
        G = sig[:, None] * J[idx]
    return {"K": K, "phi": phi, "lam": lam, "steps": steps, "converged": ok, "residual": res, "e": e}


def reduced_curvature(G, W):
    """Smallest eigenvalue of Z^T W Z, Z spanning the null space of G (rank m-1)."""
    m = G.shape[0]
    Vt = np.linalg.svd(G)[2]
    Z = Vt[m - 1:].T
    return float(np.min(np.linalg.eigvalsh(Z.T @ W @ Z))) if Z.shape[1] else np.inf


def hybrid_minimax(K0, A, C, y, tol=1e-12, maxit=200, radius=0.5,
                   pretest=0.2, feas=1e-9, newton_maxit=10, near=0.1):
    """Two-stage method (lam = 0, parameters K only).

    Stage 1 is the trust-region Gauss-Newton iteration of gauss_newton_minimax.
    At every iterate after the first at which the Gauss-Newton step d satisfies
    |d|_inf <= near, the m largest residuals (m = p, ..., 2) are examined. Pretest: the
    least-squares multipliers are positive, |G^T lam|_2 <= pretest * max_i |g_i|_2,
    and the reduced curvature is positive. If it passes, stage 2 (kkt_newton) is
    run from the current iterate. Its result is accepted only if it converged,
    the multipliers are positive, the reduced curvature is positive, the rows
    (g_i, -1) are linearly independent (smallest singular value > 1e-8), no other
    residual exceeds phi, and the objective did not increase; otherwise stage 1
    continues. Returns K and an info dict.
    """
    K = np.asarray(K0, float).copy()
    p = len(K)
    info = {"lp_solves": 0, "newton_steps": 0, "newton_steps_rejected": 0, "trials": 0,
            "stage": "gn", "path": []}
    for it in range(maxit):
        e, _, J = residual_jacobian(K, A, C, y)
        phi = np.max(np.abs(e))
        d, model = linear_subproblem(e, J, radius=radius)
        info["lp_solves"] += 1
        step = float(np.max(np.abs(d)))
        active = step >= radius * (1 - 1e-9)
        info["path"].append(("gn", float(phi), K.copy()))
        pred = phi - model
        if pred <= tol * max(1.0, phi) or step <= tol:
            break
        if it >= 1 and step <= near:
            order = np.argsort(-np.abs(e))
            H = None
            for m in range(p, 1, -1):
                idx = np.sort(order[:m])
                sig = np.sign(e[idx])
                G = sig[:, None] * J[idx]
                lam = multiplier_estimate(G)
                if np.min(lam) <= 0 or (np.linalg.norm(G.T @ lam)
                                        > pretest * np.max(np.linalg.norm(G, axis=1))):
                    continue
                if H is None:
                    H = residual_second(K, A, C, y)[2]
                if reduced_curvature(G, np.einsum("i,ijk->jk", lam * sig, H[idx])) <= 0:
                    continue
                info["trials"] += 1
                r = kkt_newton(K, A, C, y, idx, sig, lam, maxit=newton_maxit)
                good = r["converged"]
                if good:
                    en = r["e"]
                    phin = np.max(np.abs(en))
                    others = np.delete(np.abs(en), idx)
                    Jn, Hn = residual_second(r["K"], A, C, y)[1:]
                    Gn = sig[:, None] * Jn[idx]
                    mu = reduced_curvature(Gn, np.einsum("i,ijk->jk", r["lam"] * sig, Hn[idx]))
                    affine = np.min(np.linalg.svd(np.hstack([Gn, -np.ones((m, 1))]), compute_uv=False))
                    good = (np.all(r["lam"] > 0) and np.all(sig * en[idx] > 0) and mu > 0
                            and affine > 1e-8
                            and (others.size == 0 or np.max(others) <= r["phi"] * (1 + feas))
                            and phin <= phi * (1 + feas))
                if good:
                    info["newton_steps"] += r["steps"]
                    info.update(stage="newton", active=idx, signs=sig, lam=r["lam"],
                                phi=float(phin), mu=mu)
                    info["path"].append(("newton", float(phin), r["K"].copy()))
                    return r["K"], info
                info["newton_steps_rejected"] += r["steps"]
        new = objective(K + d, A, C, y)
        rho = (phi - new) / pred
        if rho >= 0.1:
            K = K + d
            if rho >= 0.75 and active:
                radius *= 2.0
        else:
            radius = 0.5 * min(radius, step)
            if radius < 1e-14:
                break
    info["phi"] = float(objective(K, A, C, y))
    return K, info


def second_order_certificate(K, A, C, y, rel=1e-7):
    """Second-order sufficient condition at a point with m <= p extremal residuals.

    Returns a dict with: E (extremal set), lam (multipliers), stationarity
    (|G^T lam|_inf), affine (smallest singular value of [G, -1]), mu (smallest
    eigenvalue of Z^T W Z, Z an orthonormal basis of the null space of G with
    rank G taken as m-1), gap (phi minus the largest non-extremal |e_i|).
    The condition holds if lam > 0, stationarity ~ 0, affine > 0, mu > 0, gap > 0.
    """
    e, J, H = residual_second(K, A, C, y)
    phi = np.max(np.abs(e))
    E = np.where(np.abs(e) >= phi * (1 - rel))[0]
    p, m = len(K), len(E)
    out = {"E": E, "m": m, "phi": float(phi)}
    if m > p:
        return out
    sig = np.sign(e[E])
    G = sig[:, None] * J[E]
    lam = multiplier_estimate(G)
    W = np.einsum("i,ijk->jk", lam * sig, H[E])
    _, sv, Vt = np.linalg.svd(G)
    Z = Vt[m - 1:].T                              # null space if rank G = m-1
    mu = float(np.min(np.linalg.eigvalsh(Z.T @ W @ Z))) if Z.shape[1] else np.inf
    B = np.hstack([G, -np.ones((m, 1))])
    others = np.delete(np.abs(e), E)
    out.update(lam=lam, stationarity=float(np.max(np.abs(G.T @ lam))),
               affine=float(np.min(np.linalg.svd(B, compute_uv=False))),
               mu=mu, gap=float(phi - np.max(others)), signs=sig,
               singular_values=sv.tolist())
    return out
