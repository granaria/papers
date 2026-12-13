"""Table 3: which gains enter the prediction columns, and why the runs stopped.

Repeats experiment 2 of experiments.py with the same seeds and reports, for
each configuration, (a) the reason why the Gauss-Newton iteration stopped,
(b) in how many records the gain of the reference solver replaces the
Gauss-Newton gain in the last two columns of the table, and (c) the median
and upper quartile of the relative stationary standard deviation with and
without that replacement. Writes replacement_check_output.txt.
"""
import platform, warnings
from multiprocessing import Pool
import numpy as np, scipy
from chebgain import (gauss_newton_minimax, strong_uniqueness_constant, epigraph_slsqp,
                      objective, innovation_variance, riccati_gain, simulate)

A = np.array([[1.0, 1.0], [0.0, 1.0]]); C = np.array([[1.0, 0.0]])
Q0 = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]]); R = np.array([[1.0]])
K_START = np.array([0.5, 0.1])
CONFIGS = [(q, N, noise) for q in (1.0, 0.1) for N in (200, 1000) for noise in ("gauss", "uniform")]
TOL = 1e-12


def reason(hist):
    phi, model, step, radius = hist[-1][:4]
    a, b = phi - model <= TOL * max(1.0, phi), step <= TOL
    if a and b:
        return "both tests"
    if a:
        return "predicted decrease only"
    if b:
        return "step length only"
    if len(hist) >= 200:
        return "limit"
    return "radius"


def run(cfg):
    warnings.simplefilter("ignore")
    q, N, noise = cfg
    Q = q * Q0
    v_opt = innovation_variance(riccati_gain(A, C, Q, R)[0], A, C, Q, R)
    out = {"reasons": {}, "reasons_certified": {}, "not_certified": 0, "replaced": 0, "replaced_gap": 0,
           "with": [], "without": [], "maxdiff": 0.0, "maxdiff_limit": 0.0, "replaced_limit": 0,
           "gap_and_limit": 0, "step_only_interior": 0}
    for rep in range(200):
        rng = np.random.default_rng([rep, N, int(100 * q), noise == "uniform"])
        y = simulate(A, C, Q, R, N, rng, noise)
        K, hist = gauss_newton_minimax(K_START, A, C, y)
        gamma, E = strong_uniqueness_constant(K, A, C, y)
        ok = (len(E) >= 3) and gamma > 1e-6 and len(hist) < 200
        r = reason(hist)
        out["reasons"][r] = out["reasons"].get(r, 0) + 1
        if r == "step length only":
            out["step_only_interior"] += not hist[-1][4]
        if ok:
            out["reasons_certified"][r] = out["reasons_certified"].get(r, 0) + 1
        Kref, phiref = epigraph_slsqp(K, A, C, y)      # started at the Gauss-Newton output
        phi = objective(K, A, C, y)
        s0 = float(np.sqrt(innovation_variance(K, A, C, Q, R) / v_opt))
        s1 = s0
        out["not_certified"] += not ok
        if not ok and phiref < phi:                    # strict comparison, no tolerance
            s1 = float(np.sqrt(innovation_variance(Kref, A, C, Q, R) / v_opt))
            out["replaced"] += 1
            out["replaced_gap"] += (phi - phiref) / phi > 1e-9
            gap = (phi - phiref) / phi > 1e-9
            if len(hist) >= 200:
                out["replaced_limit"] += 1; out["gap_and_limit"] += gap
                out["maxdiff_limit"] = max(out["maxdiff_limit"], abs(s1 - s0))
            else:
                assert not gap
                out["maxdiff"] = max(out["maxdiff"], abs(s1 - s0))
        out["without"].append(s0); out["with"].append(s1)
    for k in ("with", "without"):
        out[k] = [float(x) for x in np.percentile(out[k], [50, 75])]
    return f"q={q:g}, N={N}, {noise}", out


if __name__ == "__main__":
    with Pool(8) as pool:
        res = pool.map(run, CONFIGS)
    lines = [f"Python {platform.python_version()}, NumPy {np.__version__}, SciPy {scipy.__version__}"]
    tot = {}
    for k, v in res:
        lines.append(f"{k}: stop reasons {v['reasons']}; among certified {v['reasons_certified']}; "
                     f"not certified {v['not_certified']}, replaced {v['replaced']} "
                     f"(relative objective difference > 1e-9 in {v['replaced_gap']}), "
                     f"of the replaced {v['replaced_limit']} at the limit (all with such a difference: "
                     f"{v['gap_and_limit'] == v['replaced_limit']}), largest change of the relative standard "
                     f"deviation {v['maxdiff']:.3g} away from the limit and {v['maxdiff_limit']:.3g} at the limit; "
                     f"step-length-only stops with the step inside the bound {v['step_only_interior']}; "
                     f"median/upper quartile with replacement {v['with'][0]:.6f}/{v['with'][1]:.6f}, "
                     f"without {v['without'][0]:.6f}/{v['without'][1]:.6f}")
        for r, n in v["reasons"].items():
            tot[r] = tot.get(r, 0) + n
    lines.append(f"all records: stop reasons {tot}; replaced {sum(v['replaced'] for _, v in res)} "
                 f"of {sum(v['not_certified'] for _, v in res)} not certified")
    open("replacement_check_output.txt", "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
