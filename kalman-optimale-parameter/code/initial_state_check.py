"""Initial state as a parameter: numbers of Section 6.5 and of the remark on x0.

Run in this folder:  python initial_state_check.py > initial_state_check_output.txt
Seeds [rep, 4], rep = 0..99; q = 1, N = 200, Gaussian.
Python 3.12.16, NumPy 2.5.5, SciPy 1.18.1.
"""
from collections import Counter

import numpy as np
from scipy.optimize import linprog

from chebgain import (gauss_newton_minimax, residual_jacobian, simulate,
                      strong_uniqueness_constant)

A = np.array([[1.0, 1.0], [0.0, 1.0]])
C = np.array([[1.0, 0.0]])
Q = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]])
R = np.array([[1.0]])
K_START = np.array([0.5, 0.1])
EARLY = 5          # times k <= EARLY count as early


def face_values(theta, y, rel=1e-7):
    """Value of the inner problem of the certificate on each of the 2p faces."""
    e, _, J = residual_jacobian(theta, A, C, y)
    phi = np.max(np.abs(e))
    E = np.where(np.abs(e) >= phi * (1 - rel))[0]
    G = np.sign(e[E])[:, None] * J[E]
    p = J.shape[1]
    vals = np.empty((p, 2))
    for j in range(p):
        for s, sgn in enumerate((1.0, -1.0)):
            bounds = [(-1, 1)] * p + [(None, None)]
            bounds[j] = (sgn, sgn)
            r = linprog(np.r_[np.zeros(p), 1.0], A_ub=np.hstack([G, -np.ones((len(E), 1))]),
                        b_ub=np.zeros(len(E)), bounds=bounds, method="highs-ds")
            vals[j, s] = r.fun
    return vals, E, J


other = Counter()
gam, n_early, late_dx0, zero_on_x0_only, zero_faces = [], [], [], 0, Counter()
min_fK = np.inf
for rep in range(100):
    rng = np.random.default_rng([rep, 4])
    y = simulate(A, C, Q, R, 200, rng, "gauss")
    th, h = gauss_newton_minimax(np.r_[K_START, 0.0, 0.0], A, C, y)
    g, E = strong_uniqueness_constant(th, A, C, y)
    if not (len(E) >= 5 and len(h) < 200):
        other["limit of 200" if len(h) >= 200 else f"{len(E)} extremal points"] += 1
        continue
    gam.append(g)
    vals, E2, J = face_values(th, y)
    n_early.append(int(np.sum(E2 <= EARLY)))
    late = E2[E2 > EARLY]
    late_dx0.append(float(np.max(np.abs(J[late, 2:]))))
    if g == 0.0:
        fx0, fK = vals[2:].min(), vals[:2].min()
        zero_on_x0_only += int(fx0 <= 1e-12 and fK > 1e-6)
        min_fK = min(min_fK, float(fK))
        zero_faces[int(np.sum(vals[2:] <= 1e-12))] += 1

gam = np.array(gam); late_dx0 = np.array(late_dx0)
print("five-point solutions:", len(gam))
print("other records:", dict(other))
print("gamma_E exactly zero:", int((gam == 0).sum()), " > 1e-6:", int((gam > 1e-6).sum()))
print("gamma_E median:", np.median(gam), " maximum:", gam.max())
print("number of extremal points with k <= 5:", dict(Counter(n_early)))
print("zero cases with the minimum on a face of an x0 component only:", zero_on_x0_only)
print("zero cases by number of x0 faces with value zero:", dict(zero_faces))
print("zero cases: smallest value on a face of a K component:", min_fK)
print("largest |d e_k / d x0| over extremal k > 5: median", np.median(late_dx0),
      " below 1e-3 in", int((late_dx0 < 1e-3).sum()), "solutions, maximum", late_dx0.max())
