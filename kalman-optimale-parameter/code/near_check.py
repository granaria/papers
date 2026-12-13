"""Section 6.3: the two-stage method without the restriction |d|_inf <= 0.1.

Runs hybrid_minimax with near = inf (the second stage is considered at every
iteration after the first) against the Gauss-Newton method alone, on the data
sets and with the starting value of twopoint.py, and counts the records on
which the two end at different points.
"""
import sys, warnings, platform
import scipy
from pathlib import Path
from multiprocessing import Pool
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from chebgain import gauss_newton_minimax, hybrid_minimax, simulate, objective

A = np.array([[1.0, 1.0], [0.0, 1.0]]); C = np.array([[1.0, 0.0]])
Q0 = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]]); R = np.array([[1.0]])
K0 = np.array([0.5, 0.1])
CONFIGS = [(q, N, noise) for q in (1.0, 0.1) for N in (200, 1000) for noise in ("gauss", "uniform")]


def run(cfg):
    warnings.simplefilter("ignore")
    q, N, noise = cfg; out = []
    for rep in range(200):
        y = simulate(A, C, q * Q0, R, N, np.random.default_rng([rep, N, int(100 * q), noise == "uniform"]), noise)
        Kg, _ = gauss_newton_minimax(K0, A, C, y)
        Kh, info = hybrid_minimax(K0, A, C, y, near=np.inf)
        pg, ph = objective(Kg, A, C, y), objective(Kh, A, C, y)
        out.append((cfg, rep, float(np.max(np.abs(Kh - Kg))), float((ph - pg) / pg), info["stage"]))
    return out


if __name__ == "__main__":
    with Pool(8) as pool:
        res = [r for part in pool.map(run, CONFIGS) for r in part]
    lines = [f"Python {platform.python_version()}, NumPy {np.__version__}, SciPy {scipy.__version__}"]
    for tol in (1e-6, 1e-4):
        diff = [r for r in res if r[2] > tol]
        lines.append(f"|K_two-stage - K_GN|_inf > {tol:g}: {len(diff)} records; of these with a larger objective value "
                     f"(relative difference > 1e-9): {sum(r[3] > 1e-9 for r in diff)}; largest relative increase "
                     f"(relative to Gauss-Newton): {max((r[3] for r in diff), default=0):.4f}")
    lines.append("ten largest differences (configuration, record, |K difference|_inf, relative objective difference, last stage):")
    for r in sorted(res, key=lambda r: -r[2])[:10]:
        lines.append(f"  {r}")
    txt = "\n".join(lines)
    print(txt)
    (HERE / "near_check_output.txt").write_text(txt + "\n")
