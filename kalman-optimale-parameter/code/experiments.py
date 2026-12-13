"""Numerical experiments for the paper. Writes results.json, tables/*.tex, fig_*.pdf.

Run:  python experiments.py     (seeded; see results.json for versions)
"""
import json, sys, platform, time
import numpy as np, scipy, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from chebgain import *

A = np.array([[1.0, 1.0], [0.0, 1.0]])
C = np.array([[1.0, 0.0]])
Q0 = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]])
R = np.array([[1.0]])
K_START = np.array([0.5, 0.1])
out = {"versions": {"python": platform.python_version(), "numpy": np.__version__,
                    "scipy": scipy.__version__, "matplotlib": matplotlib.__version__}}
t_start = time.time()


def fmt(x, d=4):
    return f"{x:.{d}f}"


def sci(x):
    if x == 0:
        return "0"
    m, e = f"{x:.1e}".split("e")
    return f"${m}\\cdot 10^{{{int(e)}}}$"


def solve(y, K0=K_START):
    K, hist = gauss_newton_minimax(K0, A, C, y)
    gamma, E = strong_uniqueness_constant(K, A, C, y)
    return K, hist, gamma, E


# ---------------------------------------------------------------- experiment 1
SEED1, N1, q1 = 2, 200, 1.0
Q = q1 * Q0
rng = np.random.default_rng(SEED1)
y = simulate(A, C, Q, R, N1, rng, "gauss")
K, hist, gamma, E = solve(y)
Kls = gauss_newton_ls(K_START, A, C, y)
Kric, _ = riccati_gain(A, C, Q, R)
Kref, phiref = epigraph_slsqp(K, A, C, y)
e = residual_jacobian(K, A, C, y)[0]
v_opt = innovation_variance(Kric, A, C, Q, R)
rows = []
for name, G in (("Riccati (true $\\bm Q$, $R$)", Kric), ("least squares", Kls), ("minimax", K)):
    eg = residual_jacobian(G, A, C, y)[0]
    rows.append((name, G, np.max(np.abs(eg)), np.sqrt(np.mean(eg ** 2)),
                 np.sqrt(innovation_variance(G, A, C, Q, R) / v_opt),
                 np.max(np.abs(np.linalg.eigvals(A - np.outer(G, C))))))
with open("tables/gains.tex", "w") as f:
    for name, G, mx, rms, rel, rho in rows:
        f.write(f"{name} & {fmt(G[0])} & {fmt(G[1])} & {fmt(mx)} & {fmt(rms)} & {fmt(rel)} & {fmt(rho,3)} \\\\\n")
with open("tables/iteration.tex", "w") as f:
    for j, h in enumerate(hist):
        err = np.max(np.abs(h[5] - K))
        f.write(f"{j} & {h[0]:.10f} & {sci(err)} & {sci(h[2])} & {'yes' if h[4] else 'no'} \\\\\n")
out["exp1"] = {"seed": SEED1, "N": N1, "q": q1, "K_minimax": K.tolist(), "K_ls": Kls.tolist(),
               "K_riccati": Kric.tolist(), "phi": hist[-1][0], "iterations": len(hist) - 1,
               "extremal_indices": E.tolist(), "extremal_signs": np.sign(e[E]).tolist(),
               "gamma": gamma, "slsqp_K": Kref.tolist(), "slsqp_phi": phiref,
               "errors": [float(np.max(np.abs(h[5] - K))) for h in hist],
               "rows": [(r[0], r[1].tolist()) + tuple(float(v) for v in r[2:]) for r in rows]}

# figure: objective over the gain plane, iterates, and error decay
g1 = np.linspace(0.3, 2.0, 141); g2 = np.linspace(0.0, 1.0, 121)
Z = np.array([[objective(np.array([a, b]), A, C, y) for a in g1] for b in g2])
fig, ax = plt.subplots(1, 2, figsize=(7.2, 3.1))
cs = ax[0].contour(g1, g2, Z, levels=np.linspace(Z.min(), Z.min() * 1.6, 12), colors="0.45", linewidths=0.6)
it = np.array([h[5] for h in hist])
ax[0].plot(it[:, 0], it[:, 1], "k.-", lw=0.8, ms=4, label="iterates")
ax[0].plot(*K, "k*", ms=11, label="minimax")
ax[0].plot(*Kls, "ks", ms=6, mfc="w", label="least squares")
ax[0].plot(*Kric, "k^", ms=7, mfc="0.6", label="Riccati")
ax[0].set_xlabel("$K_1$"); ax[0].set_ylabel("$K_2$"); ax[0].legend(fontsize=7, loc="upper left")
errs = np.array(out["exp1"]["errors"]); errs[errs == 0] = np.nan
ax[1].semilogy(range(len(errs)), errs, "ko-", ms=4, lw=0.8)
ax[1].set_xlabel("iteration $j$"); ax[1].set_ylabel(r"$\|\boldsymbol{K}_j-\boldsymbol{K}^*\|_\infty$")
ax[1].grid(True, which="major", lw=0.3)
fig.tight_layout(); fig.savefig("fig_gainplane.pdf"); plt.close(fig)

# ---------------------------------------------------------------- experiment 2
REPS = 200
mc = {}
lines = []
for q in (1.0, 0.1):
    for N in (200, 1000):
        for noise in ("gauss", "uniform"):
            Q = q * Q0
            Kric, _ = riccati_gain(A, C, Q, R)
            v_opt = innovation_variance(Kric, A, C, Q, R)
            cert, its, gam, rel_mm, rel_ls, nE, unstable, agree, slow = 0, [], [], [], [], [], 0, [], 0
            for rep in range(REPS):
                rng = np.random.default_rng([rep, N, int(100 * q), noise == "uniform"])
                y = simulate(A, C, Q, R, N, rng, noise)
                K, hist, gamma, E = solve(y)
                ok = (len(E) >= 3) and gamma > 1e-6 and len(hist) < 200
                Kref, phiref = epigraph_slsqp(K, A, C, y)
                phi = objective(K, A, C, y)
                if ok:
                    cert += 1; its.append(len(hist) - 1); gam.append(gamma)
                    agree.append(abs(phi - phiref) / phi)
                else:
                    slow += len(hist) >= 200
                    if phiref < phi:
                        K, phi = Kref, phiref
                nE.append(len(E))
                v = innovation_variance(K, A, C, Q, R)
                unstable += not np.isfinite(v)
                if np.isfinite(v):
                    rel_mm.append(np.sqrt(v / v_opt))
                rel_ls.append(np.sqrt(innovation_variance(gauss_newton_ls(K_START, A, C, y), A, C, Q, R) / v_opt))
            qs = lambda a: [float(x) for x in np.percentile(a, [25, 50, 75])]
            key = f"q={q},N={N},{noise}"
            mc[key] = {"certified": cert, "reps": REPS, "median_iterations": float(np.median(its)),
                       "max_iterations": int(np.max(its)), "gamma_quartiles": qs(gam), "gamma_min": float(np.min(gam)),
                       "rel_std_minimax": qs(rel_mm), "rel_std_ls": qs(rel_ls), "unstable": int(unstable),
                       "not_converged_200": int(slow), "max_rel_gap_to_slsqp": float(np.max(agree)),
                       "two_point": int(np.sum(np.array(nE) == 2)), "other": int(np.sum(np.array(nE) < 2) + np.sum(np.array(nE) > 3))}
            m = mc[key]
            lines.append(f"{q:g} & {N} & {'Gaussian' if noise=='gauss' else 'uniform'} & {cert} & {m['two_point']} & "
                         f"{m['median_iterations']:.0f} & {m['gamma_quartiles'][1]:.2f} & "
                         f"{m['rel_std_ls'][1]:.3f} & {m['rel_std_minimax'][1]:.3f} & {m['rel_std_minimax'][2]:.3f} \\\\")
            print(key, m, flush=True)
open("tables/montecarlo.tex", "w").write("\n".join(lines) + "\n")
out["exp2"] = mc

# ---------------------------------------------------------------- experiment 3
Q = q1 * Q0
rng = np.random.default_rng(SEED1)
y = simulate(A, C, Q, R, N1, rng, "gauss")
Kric, _ = riccati_gain(A, C, Q, R)
v_opt = innovation_variance(Kric, A, C, Q, R)
D = second_difference(N1)
lam_rows = []
Kc = out["exp1"]["K_minimax"]
for lam in (0.0, 0.25, 0.5, 1.0, 2.0, 4.0):
    Kl, hl = gauss_newton_minimax(np.array(Kc), A, C, y, lam)
    el, yh, _ = residual_jacobian(Kl, A, C, y)
    f0 = objective(Kl, A, C, y, lam)
    prng = np.random.default_rng(7)
    worst = min(objective(Kl + 10.0 ** (-prng.uniform(1, 7)) * prng.standard_normal(2), A, C, y, lam) - f0
                for _ in range(4000))
    lam_rows.append({"lam": lam, "K": Kl.tolist(), "max_e": float(np.max(np.abs(el))),
                     "max_d2": float(np.max(np.abs(D @ yh))), "objective": float(f0),
                     "rel_std": float(np.sqrt(innovation_variance(Kl, A, C, Q, R) / v_opt)),
                     "iterations": len(hl) - 1, "last_step": hl[-1][2], "min_increase_perturb": float(worst)})
    Kc = Kl
with open("tables/lambda.tex", "w") as f:
    for r in lam_rows:
        f.write(f"{r['lam']:g} & {fmt(r['K'][0])} & {fmt(r['K'][1])} & {fmt(r['max_e'])} & {fmt(r['max_d2'])} & "
                f"{fmt(r['rel_std'],3)} & {r['iterations']} \\\\\n")
out["exp3"] = lam_rows

# ---------------------------------------------------------------- experiment 4
# initial state as additional parameters: strong uniqueness constant
g4, c4 = [], 0
Q = 1.0 * Q0
for rep in range(100):
    rng = np.random.default_rng([rep, 4])
    y = simulate(A, C, Q, R, 200, rng, "gauss")
    th, h4 = gauss_newton_minimax(np.r_[K_START, 0.0, 0.0], A, C, y)
    gm, E4 = strong_uniqueness_constant(th, A, C, y)
    if len(E4) >= 5 and len(h4) < 200:
        c4 += 1; g4.append(gm)
out["exp4"] = {"reps": 100, "five_point_solutions": c4,
               "gamma_quartiles": [float(x) for x in np.percentile(g4, [25, 50, 75])], "gamma_max": float(np.max(g4))}
out["runtime_seconds"] = time.time() - t_start
json.dump(out, open("results.json", "w"), indent=1)
print(json.dumps({k: out[k] for k in ("exp1", "exp3", "exp4")}, indent=1))
