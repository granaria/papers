"""Supplementary runs: behaviour at two-point solutions; active sets for the composite criterion.

Writes supplement.json. Same data sets as experiments.py (same seeds).
"""
import json
import numpy as np
from chebgain import *

A = np.array([[1.0, 1.0], [0.0, 1.0]]); C = np.array([[1.0, 0.0]])
Q = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]]); R = np.array([[1.0]])
K0 = np.array([0.5, 0.1])
out = {}

it3, it2, gap2, gap3 = [], [], [], []
for rep in range(200):
    rng = np.random.default_rng([rep, 200, 100, False])
    y = simulate(A, C, Q, R, 200, rng, "gauss")
    K, hist = gauss_newton_minimax(K0, A, C, y)
    gamma, E = strong_uniqueness_constant(K, A, C, y)
    Kref, phiref = epigraph_slsqp(K, A, C, y)
    phi = objective(K, A, C, y)
    if len(E) >= 3 and gamma > 1e-6:
        it3.append(len(hist) - 1); gap3.append((phi - phiref) / phi)
    else:
        it2.append(len(hist) - 1); gap2.append((phi - phiref) / phi)
q = lambda a: [float(x) for x in np.percentile(a, [25, 50, 75])]
out["two_point"] = {"cases": len(it2), "iterations_quartiles": q(it2), "iterations_max": int(max(it2)),
                    "rel_gap_to_slsqp_quartiles": q(gap2), "rel_gap_max": float(max(gap2)), "rel_gap_min": float(min(gap2))}
out["three_point"] = {"cases": len(it3), "iterations_quartiles": q(it3), "iterations_max": int(max(it3)),
                      "rel_gap_max": float(max(gap3)), "rel_gap_min": float(min(gap3))}

rng = np.random.default_rng(2)
y = simulate(A, C, Q, R, 200, rng, "gauss")
D = second_difference(200)
Kc = gauss_newton_minimax(K0, A, C, y)[0]
rows = []
for lam in (0.25, 0.5, 1.0, 2.0, 4.0):
    Kc, h = gauss_newton_minimax(Kc, A, C, y, lam)
    e, yh, _ = residual_jacobian(Kc, A, C, y)
    s = D @ yh
    ne = int(np.sum(np.abs(e) >= np.max(np.abs(e)) * (1 - 1e-6)))
    ns = int(np.sum(np.abs(s) >= np.max(np.abs(s)) * (1 - 1e-6)))
    rows.append({"lam": lam, "active_e": ne, "active_d2": ns, "iterations": len(h) - 1,
                 "steps_tail": [float(a[2]) for a in h[-4:]]})
out["composite"] = rows
json.dump(out, open("supplement.json", "w"), indent=1)
print(json.dumps(out, indent=1))
