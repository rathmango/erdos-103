"""Cycle 9 Experiment Part B: Fixed Regular 30-gon Shell Feasibility & Polytype Test at n = 91.

Solves the exact nonlinear program:
  maximize t (minimum squared distance among all inner-inner and inner-outer pairs)
  subject to ||p_i - p_j||^2 >= t,  ||p_i - o_k||^2 >= t,  ||p_i||^2 <= R_30^2
with the 30 outer vertices fixed on the regular 30-gon of circumradius R_30 = 1 / (2 sin(pi/30)).
If t >= 1, the regular 30-gon admits 91-point packings of diameter D_30 = csc(pi/30);
if t > 1 strictly, then 61 points pack strictly inside the 30-gon (so the inner core has positive
clearance / rattlers or the 30-gon isn't even tight!).
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from pocket_inradius import analyze_pockets
from probe_n9_20 import (
    analyze_tensegrity,
    cluster_e2_classes,
    e2_distance_signature,
    normalize_unit_sep,
    pair_indices,
    regular_ring,
)

N_OUT = 30
N_IN = 61
N = N_OUT + N_IN
R30 = 1.0 / (2.0 * math.sin(math.pi / N_OUT))
D30 = 2.0 * R30
D30_SQ = D30 * D30


def outer_30gon() -> np.ndarray:
    return regular_ring(N_OUT, R30, phase=0.0)


def solve_fixed_30gon(P_in0: np.ndarray, outer: np.ndarray) -> tuple[np.ndarray, float, float]:
    """Smooth L-BFGS-B warm-start followed by exact SLSQP max-min-dist inside fixed 30-gon."""
    iu_in, ju_in = pair_indices(N_IN)

    x = P_in0.ravel().copy()
    for beta in (15.0, 60.0, 250.0, 900.0):
        def obj(flat: np.ndarray) -> tuple[float, np.ndarray]:
            Pin = flat.reshape(N_IN, 2)
            diff_ii = Pin[iu_in] - Pin[ju_in]
            d2_ii = np.sum(diff_ii * diff_ii, axis=1)
            diff_io = Pin[:, None, :] - outer[None, :, :]
            d2_io = np.sum(diff_io * diff_io, axis=2).ravel()
            d2_all = np.concatenate([d2_ii, d2_io])
            m = float(np.min(d2_all))
            w = np.exp(-beta * (d2_all - m))
            s = float(np.sum(w))
            soft_min = m - math.log(s) / beta
            w /= s

            r2 = np.sum(Pin * Pin, axis=1)
            excess = np.maximum(0.0, r2 - (R30 - 1e-6) ** 2)
            pen = 50.0 * float(np.sum(excess * excess))

            grad = np.zeros_like(Pin)
            w_ii = w[: len(iu_in)]
            g_ii = -2.0 * w_ii[:, None] * diff_ii
            np.add.at(grad, iu_in, g_ii)
            np.add.at(grad, ju_in, -g_ii)

            w_io = w[len(iu_in) :].reshape(N_IN, N_OUT)
            grad += np.sum(-2.0 * w_io[:, :, None] * diff_io, axis=1)
            grad += (200.0 * excess)[:, None] * Pin
            return -soft_min + pen, grad.ravel()

        res = minimize(obj, x, jac=True, method="L-BFGS-B", options={"maxiter": 300, "ftol": 1e-14})
        x = res.x

    Pin = x.reshape(N_IN, 2)
    # Active-set exact SLSQP polish on near-active pairs (d2 < 1.35)
    diff_ii = Pin[iu_in] - Pin[ju_in]
    d2_ii = np.sum(diff_ii * diff_ii, axis=1)
    act_ii = np.where(d2_ii < 1.35)[0]
    ai, aj = iu_in[act_ii], ju_in[act_ii]

    diff_io = Pin[:, None, :] - outer[None, :, :]
    d2_io = np.sum(diff_io * diff_io, axis=2)
    io_i, io_k = np.where(d2_io < 1.35)

    t0_val = min(float(np.min(d2_ii)), float(np.min(d2_io)))
    z0 = np.concatenate([Pin.ravel(), [t0_val]])
    n_var = len(z0)

    def slsqp_obj(z: np.ndarray) -> tuple[float, np.ndarray]:
        g = np.zeros(n_var)
        g[-1] = -1.0
        return -z[-1], g

    def c_ii(z: np.ndarray) -> np.ndarray:
        P = z[:-1].reshape(N_IN, 2)
        d = P[ai] - P[aj]
        return np.sum(d * d, axis=1) - z[-1]

    def j_ii(z: np.ndarray) -> np.ndarray:
        P = z[:-1].reshape(N_IN, 2)
        m = len(ai)
        J = np.zeros((m, n_var))
        d = 2.0 * (P[ai] - P[aj])
        rows = np.arange(m)
        J[rows, 2 * ai] = d[:, 0]
        J[rows, 2 * ai + 1] = d[:, 1]
        J[rows, 2 * aj] = -d[:, 0]
        J[rows, 2 * aj + 1] = -d[:, 1]
        J[:, -1] = -1.0
        return J

    def c_io(z: np.ndarray) -> np.ndarray:
        P = z[:-1].reshape(N_IN, 2)
        d = P[io_i] - outer[io_k]
        return np.sum(d * d, axis=1) - z[-1]

    def j_io(z: np.ndarray) -> np.ndarray:
        P = z[:-1].reshape(N_IN, 2)
        m = len(io_i)
        J = np.zeros((m, n_var))
        d = 2.0 * (P[io_i] - outer[io_k])
        rows = np.arange(m)
        J[rows, 2 * io_i] = d[:, 0]
        J[rows, 2 * io_i + 1] = d[:, 1]
        J[:, -1] = -1.0
        return J

    def c_rad(z: np.ndarray) -> np.ndarray:
        P = z[:-1].reshape(N_IN, 2)
        return R30 * R30 - np.sum(P * P, axis=1)

    def j_rad(z: np.ndarray) -> np.ndarray:
        P = z[:-1].reshape(N_IN, 2)
        J = np.zeros((N_IN, n_var))
        rows = np.arange(N_IN)
        J[rows, 2 * rows] = -2.0 * P[:, 0]
        J[rows, 2 * rows + 1] = -2.0 * P[:, 1]
        return J

    res = minimize(
        slsqp_obj,
        z0,
        jac=True,
        method="SLSQP",
        constraints=[
            {"type": "ineq", "fun": c_ii, "jac": j_ii},
            {"type": "ineq", "fun": c_io, "jac": j_io},
            {"type": "ineq", "fun": c_rad, "jac": j_rad},
        ],
        options={"maxiter": 300, "ftol": 1e-13},
    )
    Pin_opt = res.x[:-1].reshape(N_IN, 2)
    Pfull = np.vstack([outer, Pin_opt])
    iu, ju = pair_indices(N)
    d2 = np.sum((Pfull[iu] - Pfull[ju]) ** 2, axis=1)
    # Also compute inner-only min dist (inner-inner and inner-outer, excluding fixed outer-outer = 1)
    d2_ii_f = np.sum((Pin_opt[iu_in] - Pin_opt[ju_in]) ** 2, axis=1)
    d2_io_f = np.sum((Pin_opt[:, None, :] - outer[None, :, :]) ** 2, axis=2).ravel()
    dmin_inner = math.sqrt(min(float(np.min(d2_ii_f)), float(np.min(d2_io_f))))
    return Pfull, math.sqrt(float(np.min(d2))), dmin_inner, math.sqrt(float(np.max(d2)))


def build_inner_seeds(rng: np.random.Generator) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    p61_path = Path(__file__).parent / "results" / "cycle08_n61_polytypes.json"
    if p61_path.exists():
        polys = json.loads(p61_path.read_text())
        for p in polys:
            P61 = np.array(p["coords"], dtype=np.float64)
            P61 = P61 - P61.mean(axis=0)
            for deg in (0.0, 2.0, 4.0, 6.0, 8.0, 10.0):
                th = math.radians(deg)
                R = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
                seeds.append((f"p61_{p['id']}_r{deg:.0f}", 0.97 * (P61 @ R.T)))
    for j in range(10):
        parts = [np.zeros((1, 2))]
        for k, rad in [(6, 1.0), (12, 1.93), (18, 2.86), (24, 3.80)]:
            parts.append(regular_ring(k, rad, phase=rng.uniform(0.0, 2.0 * math.pi / k)))
        seeds.append((f"rings_{j}", np.vstack(parts) + rng.normal(0.0, 0.04, size=(N_IN, 2))))
    for j in range(12):
        u = rng.uniform(0.0, 1.0, size=N_IN)
        th = rng.uniform(0.0, 2.0 * math.pi, size=N_IN)
        r = (R30 - 0.95) * np.sqrt(u)
        seeds.append((f"rand_in_{j}", np.column_stack([r * np.cos(th), r * np.sin(th)])))
    return seeds


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(20260930)
    outer = outer_30gon()
    seeds = build_inner_seeds(rng)
    print(f"=== EXACT FIXED-30-GON TEST AT n = 91 (R_30 = {R30:.6f}, D_30 = {D30:.6f}, D_30^2 = {D30_SQ:.6f}) ===")
    feasible: list[tuple[np.ndarray, float]] = []
    rows = []
    max_dmin = 0.0
    max_dmin_inner = 0.0
    for name, Pin0 in seeds:
        Pfull, dmin, dmin_in, dmax = solve_fixed_30gon(Pin0, outer)
        max_dmin = max(max_dmin, dmin)
        max_dmin_inner = max(max_dmin_inner, dmin_in)
        ok = (dmin >= 1.0 - 1e-6) and (dmax <= D30 + 1e-6)
        eff_D = dmax / dmin
        print(
            f"  {name:>14}: dmin={dmin:.9f}, dmin_in={dmin_in:.9f}, dmax={dmax:.7f} | "
            f"{'STRICT SLACK!!' if dmin_in > 1.0 + 1e-5 else ('TIGHT FEASIBLE' if ok else 'infeasible')}",
            flush=True,
        )
        rows.append({"name": name, "dmin": dmin, "dmin_inner": dmin_in, "dmax": dmax, "eff_D2": eff_D * eff_D, "feasible": ok})
        if ok:
            Pnorm, Dnorm = normalize_unit_sep(Pfull)
            feasible.append((Pnorm, Dnorm))

    classes = cluster_e2_classes(feasible, D30, diam_tol=1e-4, sig_tol=1e-3) if feasible else []
    print(f"\n=== FIXED 30-GON SUMMARY ===", flush=True)
    print(f"  Feasible seeds : {len(feasible)}/{len(seeds)}", flush=True)
    print(f"  Max dmin_inner : {max_dmin_inner:.10f} (>1.0 => ENTIRE 61-PT CORE FLOATS FREE!)", flush=True)
    print(f"  Distinct E(2)  : {len(classes)} classes", flush=True)
    class_info = []
    for cid, cls in enumerate(classes):
        P = cls["P"]
        D = cls["D"]
        diag = analyze_tensegrity(P, D, active_tol=1e-5)
        pock = analyze_pockets(N, P)
        print(
            f"    class #{cid}: count={cls['count']}, D^2={D*D:.9f}, rat={pock['n_rat']}, "
            f"s={diag['n_struts']}, c={diag['n_cables']}, rank={diag['rank']}/{diag['target_rank']}",
            flush=True,
        )
        class_info.append(
            {
                "id": cid,
                "count": cls["count"],
                "D2": D * D,
                "n_rat": pock["n_rat"],
                "n_struts": diag["n_struts"],
                "n_cables": diag["n_cables"],
                "rank": diag["rank"],
                "target_rank": diag["target_rank"],
                "coords": P.tolist(),
            }
        )

    out = {
        "n": N,
        "R30": R30,
        "D30": D30,
        "D30_sq": D30_SQ,
        "n_seeds": len(seeds),
        "n_feasible": len(feasible),
        "max_dmin": max_dmin,
        "n_distinct_e2_classes": len(classes),
        "classes": class_info,
        "rows": rows,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).parent / "results" / "cycle09_n91_30gon_polytypes.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved {out_path} in {out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
