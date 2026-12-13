"""Stopping reasons of all runs of Sections 6.1 to 6.5.

Checks whether the third stopping test (Delta < 1e-14) is met in any run and
whether the LP solver respects the step bound |d|_inf <= Delta (largest ratio
of step length to Delta over all linear programmes). The function
linear_subproblem is wrapped at run time by a logging function with the same
return value; the computations are those of chebgain.py.
"""
import sys, os, json, platform, warnings
from multiprocessing import Pool
from collections import Counter
import numpy as np, scipy

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import chebgain as cg

A = np.array([[1.0, 1.0], [0.0, 1.0]]); C = np.array([[1.0, 0.0]])
Q0 = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]]); R = np.array([[1.0]])
K_START = np.array([0.5, 0.1])
TOL = 1e-12
CONFIGS = [(q, N, noise) for q in (1.0, 0.1) for N in (200, 1000) for noise in ("gauss", "uniform")]

LOG = []          # (phi, model, step, radius) of the last LP
STATS = {"maxratio": 0.0, "min_radius": np.inf, "lps": 0, "viol": [], "tag": ""}
_orig = cg.linear_subproblem


def wrapped(e, J, s=None, Js=None, lam=0.0, radius=None):
    d, model = _orig(e, J, s, Js, lam, radius)
    step = float(np.max(np.abs(d)))
    phi = float(np.max(np.abs(e)) + (lam * np.max(np.abs(s)) if lam else 0.0))
    if radius is not None:
        STATS["maxratio"] = max(STATS["maxratio"], step / radius)
        STATS["min_radius"] = min(STATS["min_radius"], radius)
        if step > radius * (1 + 1e-12):
            STATS["viol"].append((STATS["tag"], radius, step, step - radius))
    STATS["lps"] += 1
    LOG.append((phi, model, step, radius))
    return d, model


cg.linear_subproblem = wrapped


def reset():
    """Counters are per task, also when one process handles several tasks."""
    STATS.update(maxratio=0.0, min_radius=np.inf, lps=0, viol=[], tag="")


def reason_last(nlp, maxit=200):
    phi, model, step, radius = LOG[-1]
    a, b = phi - model <= TOL * max(1.0, phi), step <= TOL
    if a or b:
        return "first or second test"
    if nlp >= maxit:
        return "limit"
    return "third test"


def gn(theta0, y, lam=0.0):
    LOG.clear()
    th, hist = cg.gauss_newton_minimax(theta0, A, C, y, lam)
    return reason_last(len(hist)), th


def hy(y):
    LOG.clear()
    K, info = cg.hybrid_minimax(K_START, A, C, y)
    if info["stage"] == "newton":
        return "newton"
    return reason_last(info["lp_solves"])


def run(cfg):
    warnings.simplefilter("ignore")
    reset()
    q, N, noise = cfg
    c_gn, c_hy = Counter(), Counter()
    for rep in range(200):
        rng = np.random.default_rng([rep, N, int(100 * q), noise == "uniform"])
        y = cg.simulate(A, C, q * Q0, R, N, rng, noise)
        STATS["tag"] = f"6.2/6.3 {cfg} rep {rep}"
        c_gn[gn(K_START, y)[0]] += 1
        c_hy[hy(y)] += 1
    return cfg, dict(c_gn), dict(c_hy), STATS["maxratio"], STATS["min_radius"], STATS["lps"], STATS["viol"]


def run_rest(_):
    warnings.simplefilter("ignore")
    reset()
    out = {}
    # 6.1 and 6.4
    rng = np.random.default_rng(2)
    y = cg.simulate(A, C, Q0, R, 200, rng, "gauss")
    STATS["tag"] = "6.1/6.4"
    out["6.1"], Kc = gn(K_START, y)
    lam_r = {}
    for lam in (0.0, 0.25, 0.5, 1.0, 2.0, 4.0):
        LOG.clear()
        Kl, hl = cg.gauss_newton_minimax(np.array(Kc), A, C, y, lam)
        lam_r[str(lam)] = reason_last(len(hl))
        Kc = Kl
    out["6.4"] = lam_r
    # 6.5
    c = Counter()
    for rep in range(100):
        rng = np.random.default_rng([rep, 4])
        y = cg.simulate(A, C, Q0, R, 200, rng, "gauss")
        STATS["tag"] = f"6.5 rep {rep}"
        c[gn(np.r_[K_START, 0.0, 0.0], y)[0]] += 1
    out["6.5"] = dict(c)
    return out, STATS["maxratio"], STATS["min_radius"], STATS["lps"], STATS["viol"]


if __name__ == "__main__":
    with Pool(9) as pool:
        rest = pool.apply_async(run_rest, (None,))
        res = pool.map(run, CONFIGS)
        rest = rest.get()
    lines = [f"Python {platform.python_version()}, NumPy {np.__version__}, SciPy {scipy.__version__}"]
    tot_gn, tot_hy = Counter(), Counter()
    maxratio = rest[1]; minrad = rest[2]; lps = rest[3]; viol = list(rest[4])
    for cfg, cgn, chy, mr, mrad, n, vl in res:
        viol += vl
        lines.append(f"{cfg}: Gauss-Newton (6.2) {cgn}; two-stage (6.3) {chy}")
        tot_gn.update(cgn); tot_hy.update(chy)
        maxratio = max(maxratio, mr); minrad = min(minrad, mrad); lps += n
    lines.append(f"total 6.2 Gauss-Newton: {dict(tot_gn)}")
    lines.append(f"total 6.3 two-stage: {dict(tot_hy)}")
    lines.append(f"6.1: {rest[0]['6.1']}; 6.4 (lambda): {rest[0]['6.4']}; 6.5 (p=4, 100 runs): {rest[0]['6.5']}")
    lines.append(f"linear programmes in total: {lps}; largest ratio |d|_inf/Delta: {maxratio:.17g}; "
                 f"smallest Delta that occurred: {minrad:.3e}")
    lines.append(f"LPs with |d|_inf > Delta*(1+1e-12): {len(viol)}; largest absolute excess: "
                 f"{max((v[3] for v in viol), default=0):.3e}")
    for v in sorted(viol, key=lambda v: -v[2] / v[1])[:15]:
        lines.append(f"  {v[0]}: Delta={v[1]:.3e}, |d|_inf={v[2]:.3e}, excess={v[3]:.3e}")
    txt = "\n".join(lines)
    print(txt)
    open(os.path.join(HERE, "stop_check_output.txt"), "w").write(txt + "\n")
