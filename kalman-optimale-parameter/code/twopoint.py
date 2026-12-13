"""Two-stage method on the Monte Carlo data sets of experiments.py (same seeds).

Writes twopoint.json, tables/twopoint.tex, tables/twopoint_iter.tex.
Run:  python twopoint.py
"""
import json, platform, time, warnings
from multiprocessing import Pool
import numpy as np, scipy
from chebgain import *

A = np.array([[1.0, 1.0], [0.0, 1.0]]); C = np.array([[1.0, 0.0]])
Q0 = np.array([[1 / 3, 1 / 2], [1 / 2, 1.0]]); R = np.array([[1.0]])
K_START = np.array([0.5, 0.1])
REPS = 200
CONFIGS = [(q, N, noise) for q in (1.0, 0.1) for N in (200, 1000) for noise in ("gauss", "uniform")]


def data(q, N, noise, rep):
    rng = np.random.default_rng([rep, N, int(100 * q), noise == "uniform"])
    return simulate(A, C, q * Q0, R, N, rng, noise)


def run(cfg):
    warnings.simplefilter("ignore")
    q, N, noise = cfg
    recs = []
    for rep in range(REPS):
        y = data(q, N, noise, rep)
        Kg, hist = gauss_newton_minimax(K_START, A, C, y)
        Kh, info = hybrid_minimax(K_START, A, C, y)
        _, phiref = epigraph_slsqp(Kh, A, C, y)
        c = second_order_certificate(Kh, A, C, y)
        r = {"rep": rep, "lp_gn": len(hist), "phi_gn": float(objective(Kg, A, C, y)), "lp_hy": info["lp_solves"],
             "newton": info["newton_steps"], "newton_rejected": info["newton_steps_rejected"],
             "trials": info["trials"], "stage": info["stage"], "phi_hy": info["phi"],
             "phi_ref": float(phiref), "m": int(c["m"]), "dK": float(np.max(np.abs(Kh - Kg)))}
        if c["m"] >= 3:
            r["gamma"] = float(strong_uniqueness_constant(Kh, A, C, y)[0])
        else:
            r.update(lam_min=float(np.min(c["lam"])), mu=c["mu"], gap=c["gap"],
                     stationarity=c["stationarity"], affine=c["affine"])
        recs.append(r)
    return cfg, recs


if __name__ == "__main__":
    t0 = time.time()
    out = {"versions": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__},
           "configs": {}}
    with Pool(8) as pool:
        results = pool.map(run, CONFIGS)
    lines = []
    med = lambda a: float(np.median(a)) if len(a) else float("nan")
    for (q, N, noise), recs in results:
        three = [r for r in recs if r["m"] >= 3]
        two = [r for r in recs if r["m"] == 2]
        cert3 = [r for r in three if r["gamma"] > 1e-6]
        cert2 = [r for r in two if r["lam_min"] > 0 and r["mu"] > 0 and r["gap"] > 0 and r["stationarity"] < 1e-7
                 and r["affine"] > 1e-8]
        s = {"three_point": len(three), "three_point_certified": len(cert3),
             "two_point": len(two), "two_point_certified": len(cert2),
             "other": REPS - len(three) - len(two),
             "two_point_by_newton": sum(r["stage"] == "newton" for r in two),
             "two_point_lp_gn_median": med([r["lp_gn"] for r in two]), "two_point_lp_gn_max": max([r["lp_gn"] for r in two], default=0),
             "two_point_lp_hy_median": med([r["lp_hy"] for r in two]), "two_point_lp_hy_max": max([r["lp_hy"] for r in two], default=0),
             "two_point_newton_median": med([r["newton"] for r in two]), "two_point_newton_max": max([r["newton"] for r in two], default=0),
             "three_point_lp_gn_median": med([r["lp_gn"] for r in three]), "three_point_lp_hy_median": med([r["lp_hy"] for r in three]),
             "three_point_lp_changed": sum(r["lp_gn"] != r["lp_hy"] for r in three),
             "three_point_by_newton": sum(r["stage"] == "newton" for r in three),
             "rejected_newton_median_all": med([r["newton_rejected"] for r in recs]),
             "rejected_newton_max_all": max(r["newton_rejected"] for r in recs),
             "mu_quartiles": [float(x) for x in np.percentile([r["mu"] for r in two], [25, 50, 75])],
             "mu_min": min(r["mu"] for r in two), "lam_min_min": min(r["lam_min"] for r in two),
             "max_rel_excess_over_slsqp": max((r["phi_hy"] - r["phi_ref"]) / r["phi_hy"] for r in recs),
             "max_rel_excess_over_gn": max((r["phi_hy"] - r["phi_gn"]) / r["phi_hy"] for r in recs),
             "max_rel_gain_over_gn": max((r["phi_gn"] - r["phi_hy"]) / r["phi_hy"] for r in recs),
             "gn_hit_200": sum(r["lp_gn"] >= 200 for r in recs), "hy_hit_200": sum(r["lp_hy"] >= 200 for r in recs)}
        out["configs"][f"q={q},N={N},{noise}"] = {"summary": s, "records": recs}
        lines.append(f"{q:g} & {N} & {'Gaussian' if noise == 'gauss' else 'uniform'} & {s['two_point']} & {s['two_point_certified']} & "
                     f"{s['two_point_lp_gn_median']:g} & {s['two_point_lp_hy_median']:g} & {s['two_point_newton_median']:g} & "
                     f"{s['mu_quartiles'][1]:.1f} & {s['rejected_newton_median_all']:g} \\\\")
        print(q, N, noise, json.dumps(s), flush=True)
    open("tables/twopoint.tex", "w").write("\n".join(lines) + "\n")

    # iteration history for one two-point data set
    q, N, noise, rep = 1.0, 200, "gauss", 10
    y = data(q, N, noise, rep)
    Kg, hist = gauss_newton_minimax(K_START, A, C, y)
    Kh, info = hybrid_minimax(K_START, A, C, y)
    r = kkt_newton(info["path"][-2][2], A, C, y, info["active"], info["signs"], maxit=0)
    # replay the accepted Newton stage step by step
    newton_path = []
    Kc = info["path"][-2][2]
    for steps in range(info["newton_steps"] + 1):
        rr = kkt_newton(Kc, A, C, y, info["active"], info["signs"], maxit=steps)
        newton_path.append(rr["K"])
    def sci(x):
        if x == 0:
            return "0"
        m, e = f"{x:.1e}".split("e")
        return f"${m}\\cdot 10^{{{int(e)}}}$"
    gn_err = [float(np.max(np.abs(h[5] - Kh))) for h in hist]
    hy = [("G", float(np.max(np.abs(p[2] - Kh)))) for p in info["path"][:-1]] + \
         [("N", float(np.max(np.abs(Kn - Kh)))) for Kn in newton_path[1:]]
    with open("tables/twopoint_iter.tex", "w") as f:
        for j in range(len(hy)):
            f.write(f"{j} & {sci(gn_err[j])} & {hy[j][0]} & {sci(hy[j][1])} \\\\\n")
        for j in (20, 30, 40, len(gn_err) - 1):
            f.write(f"{j} & {sci(gn_err[j])} & & \\\\\n")
    c = second_order_certificate(Kh, A, C, y)
    out["example"] = {"config": [q, N, noise, rep], "K": Kh.tolist(), "phi": info["phi"], "gn_errors": gn_err,
                      "hybrid_errors": hy, "active": info["active"].tolist(), "signs": info["signs"].tolist(),
                      "lam": c["lam"].tolist(), "mu": c["mu"], "gap": c["gap"], "lp_gn": len(hist),
                      "lp_hy": info["lp_solves"], "newton": info["newton_steps"],
                      "newton_rejected": info["newton_steps_rejected"]}
    out["runtime_seconds"] = time.time() - t0
    json.dump(out, open("twopoint.json", "w"), indent=1)
    print(json.dumps(out["example"], indent=1))
