"""Checks: Jacobian against finite differences, LP optimality, monotone descent."""
import numpy as np
from chebgain import *

rng = np.random.default_rng(1)
A = np.array([[1.0, 1.0], [0.0, 1.0]]); C = np.array([[1.0, 0.0]])
Q = np.array([[1/3, 1/2], [1/2, 1.0]]); R = np.array([[1.0]])
y = simulate(A, C, Q, R, 200, np.random.default_rng(2))
th = np.array([0.5, 0.1, y[0], 0.0])
e, yh, J = residual_jacobian(th, A, C, y)
Jfd = np.empty_like(J)
for j in range(4):
    h = 1e-6; tp = th.copy(); tm = th.copy(); tp[j] += h; tm[j] -= h
    Jfd[:, j] = (residual_jacobian(tp, A, C, y)[0] - residual_jacobian(tm, A, C, y)[0]) / (2*h)
err = np.max(np.abs(J - Jfd)) / np.max(np.abs(J))
print("jacobian rel. error vs central differences:", err); assert err < 1e-7
# stacked Jacobian
lam = 0.7
_, s, _, Js = stacked(th, A, C, y, lam)
Jsfd = np.empty_like(Js)
for j in range(4):
    h = 1e-6; tp = th.copy(); tm = th.copy(); tp[j] += h; tm[j] -= h
    Jsfd[:, j] = (stacked(tp, A, C, y, lam)[1] - stacked(tm, A, C, y, lam)[1]) / (2*h)
err = np.max(np.abs(Js - Jsfd)) / np.max(np.abs(Js)); print("stacked jacobian error:", err); assert err < 1e-6
# LP: value equals norm at solution and beats random steps
d, val = linear_subproblem(e, J)
assert abs(np.max(np.abs(e + J @ d)) - val) < 1e-6
for _ in range(2000):
    dd = d + 0.05 * rng.standard_normal(4)
    assert np.max(np.abs(e + J @ dd)) >= val - 1e-6
d, val = linear_subproblem(e, J, s, Js, lam)
assert abs(np.max(np.abs(e + J @ d)) + lam*np.max(np.abs(s + Js @ d)) - val) < 1e-6
# descent and local optimality (gain only; data set of experiment 1)
K0 = np.array([0.5, 0.1])
for lam in (0.0, 0.5):
    t, hist = gauss_newton_minimax(K0, A, C, y, lam)
    ph = [h[0] for h in hist]
    assert all(ph[i+1] <= ph[i] + 1e-9 for i in range(len(ph)-1))
    f0 = objective(t, A, C, y, lam)
    worst = min(objective(t + 10.0**(-rng.uniform(1, 6)) * rng.standard_normal(2), A, C, y, lam) - f0 for _ in range(5000))
    print("lam", lam, "iterations", len(hist) - 1, "objective", f0, "min increase over 5000 perturbations", worst)
    assert worst > -1e-7
g, E = strong_uniqueness_constant(gauss_newton_minimax(K0, A, C, y)[0], A, C, y)
print("gamma_E", g, "extremal indices", E); assert g > 0 and len(E) == 3
Kr, P = riccati_gain(A, C, Q, R)
v = innovation_variance(Kr, A, C, Q, R)
assert abs(v - float((C @ P @ C.T + R)[0, 0])) < 1e-9          # Lyapunov = Riccati at the optimal gain
for _ in range(200):                                          # optimal gain minimises the variance
    assert innovation_variance(Kr + 0.1 * rng.standard_normal(2), A, C, Q, R) >= v - 1e-12
print("riccati gain", Kr, "innovation variance", v)
# ---- second-order stage -------------------------------------------------
Kt = np.array([0.9, 0.3])
e2, J2, H2 = residual_second(Kt, A, C, y)
assert np.max(np.abs(J2 - residual_jacobian(Kt, A, C, y)[2])) < 1e-12
Hfd = np.empty_like(H2)
for j in range(2):
    h = 1e-5; tp = Kt.copy(); tm = Kt.copy(); tp[j] += h; tm[j] -= h
    Hfd[:, :, j] = (residual_jacobian(tp, A, C, y)[2] - residual_jacobian(tm, A, C, y)[2]) / (2*h)
err = np.max(np.abs(H2 - Hfd)) / np.max(np.abs(H2)); print("hessian rel. error vs central differences:", err)
assert err < 1e-7 and np.max(np.abs(H2 - H2.transpose(0, 2, 1))) < 1e-9
# a data set with a two-point solution (Monte Carlo configuration q=1, N=200, Gaussian, repetition 10)
y2 = simulate(A, C, Q, R, 200, np.random.default_rng([10, 200, 100, False]))
Kg, hg = gauss_newton_minimax(K0, A, C, y2)
Kh, info = hybrid_minimax(K0, A, C, y2)
cert = second_order_certificate(Kh, A, C, y2)
print("two-point case: GN LP solves", len(hg), "| hybrid LP solves", info["lp_solves"], "Newton steps", info["newton_steps"],
      "| phi", hg[-1][0], info["phi"], "| lam", cert["lam"], "mu", cert["mu"], "gap", cert["gap"])
assert info["stage"] == "newton" and info["lp_solves"] < len(hg) / 3
assert info["phi"] <= hg[-1][0] + 1e-9 and abs(info["phi"] - hg[-1][0]) < 1e-8
assert cert["m"] == 2 and np.all(cert["lam"] > 0) and cert["mu"] > 0 and cert["gap"] > 0 and cert["stationarity"] < 1e-8
# quadratic growth: phi(K + d) - phi >= c |d|^2 for small d, and ~ mu/2 t^2 along the null direction
eh, Jh, _ = residual_second(Kh, A, C, y2)
z = np.linalg.svd(cert["signs"][:, None] * Jh[cert["E"]])[2][-1]
for t in (1e-2, 1e-3, -1e-3):
    q = (objective(Kh + t * z, A, C, y2) - info["phi"]) / t**2
    print("  growth along null direction, t =", t, ":", q, " (mu/2 =", cert["mu"] / 2, ")")
    assert q > 0.4 * cert["mu"]
worst = min((objective(Kh + d, A, C, y2) - info["phi"]) / (d @ d)
            for d in (10.0**(-rng.uniform(2, 4)) * rng.standard_normal(2) for _ in range(5000)))
print("  min of (phi(K+d)-phi)/|d|^2 over 5000 perturbations:", worst); assert worst > 0.4 * cert["mu"]
# on the three-point data set of experiment 1 the hybrid method returns the Gauss-Newton solution
Kh1, info1 = hybrid_minimax(K0, A, C, y)
assert info1["stage"] == "gn" and np.max(np.abs(Kh1 - gauss_newton_minimax(K0, A, C, y)[0])) < 1e-9
print("all checks passed")
