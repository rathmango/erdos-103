"""Cycle 6 True Chebyshev Pocket Inradius & Complete n = 2..50 Phase Diagram Audit.

Resolves the Cycle 5 wall-proximity artifact (e.g. 4.65e-9 at n=26, 3.13e-7 at n=34,
1.11e-10 at n=39) by computing the true Chebyshev inradius rho_max of every rattler
and zero-stress passenger pocket across all configurations n = 8..50:
    rho_max(i) = max_{z in R^2} min( min_{q in core} ||z - q|| - 1,
                                      D - max_{q in core} ||z - q|| )
(with multi-rattler simultaneous feasibility verified both one-at-a-time via rho_simultaneous
and jointly via true independent ball radii:
    rho_joint_independent(i) = min( rho_core_at_recentered(i),
                                    min_{j != i in rat} min(||z_i* - z_j*|| - 1, D - ||z_i* - z_j*||) / 2 )
so that moving ALL rattlers simultaneously anywhere inside B(z_i*, rho_joint_independent(i))
preserves pairwise distance >= 1 and diameter <= D unconditionally!).
"""
from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from probe_n9_20 import analyze_tensegrity, pair_indices
from probe_n21_40 import load_known_optima


def load_full_n9_50() -> dict[int, np.ndarray]:
    known = load_known_optima()
    res_dir = Path(__file__).parent / "results"
    for fname in ("cycle05_probe_n21_40.json", "cycle06_probe_n43_50.json"):
        p = res_dir / fname
        if p.exists():
            data = json.loads(p.read_text())
            for k, v in data.get("results", {}).items():
                if "best_coords" in v:
                    known[int(k)] = np.array(v["best_coords"], dtype=np.float64)
    c4_32 = res_dir / "cycle04_n32_certified.json"
    if c4_32.exists():
        d32 = json.loads(c4_32.read_text())
        known[32] = np.array(d32["best_coords"], dtype=np.float64)
    return known


def exact_n8_coords() -> np.ndarray:
    """Bezdek-Fodor (1999) optimal n = 8 configuration: regular heptagon + centered free point."""
    R = 1.0 / (2.0 * math.sin(math.pi / 7.0))
    pts = [[R * math.cos(2.0 * math.pi * k / 7.0), R * math.sin(2.0 * math.pi * k / 7.0)] for k in range(7)]
    pts.append([0.0, 0.0])
    return np.array(pts, dtype=np.float64)


def clearance_at(z: np.ndarray, others: np.ndarray, D: float) -> float:
    dists = np.linalg.norm(others - z[None, :], axis=1)
    return float(min(np.min(dists) - 1.0, D - np.max(dists)))


def maximize_pocket_inradius(z0: np.ndarray, others: np.ndarray, D: float) -> tuple[np.ndarray, float]:
    """Find Chebyshev center z* in the local connected pocket containing z0 maximizing clearance."""
    best_z = z0.copy()
    best_val = clearance_at(z0, others, D)

    # Smooth-maximin SLSQP formulation: maximize r subject to ||z - q||^2 >= (1 + r)^2 and ||z - q||^2 <= (D - r)^2
    def run_slsqp(start_z: np.ndarray) -> tuple[np.ndarray, float]:
        r0 = max(clearance_at(start_z, others, D), 0.0)
        x0 = np.array([start_z[0], start_z[1], r0], dtype=np.float64)

        def obj(x: np.ndarray) -> float:
            return -float(x[2])

        def jac(x: np.ndarray) -> np.ndarray:
            return np.array([0.0, 0.0, -1.0])

        def cons_strut(x: np.ndarray) -> np.ndarray:
            diff = others - x[:2][None, :]
            return np.sum(diff * diff, axis=1) - (1.0 + x[2]) ** 2

        def jac_strut(x: np.ndarray) -> np.ndarray:
            diff = x[:2][None, :] - others
            J = np.empty((len(others), 3), dtype=np.float64)
            J[:, :2] = 2.0 * diff
            J[:, 2] = -2.0 * (1.0 + x[2])
            return J

        def cons_cable(x: np.ndarray) -> np.ndarray:
            diff = others - x[:2][None, :]
            return (D - x[2]) ** 2 - np.sum(diff * diff, axis=1)

        def jac_cable(x: np.ndarray) -> np.ndarray:
            diff = x[:2][None, :] - others
            J = np.empty((len(others), 3), dtype=np.float64)
            J[:, :2] = -2.0 * diff
            J[:, 2] = -2.0 * (D - x[2])
            return J

        res = minimize(
            obj,
            x0,
            jac=jac,
            method="SLSQP",
            constraints=[
                {"type": "ineq", "fun": cons_strut, "jac": jac_strut},
                {"type": "ineq", "fun": cons_cable, "jac": jac_cable},
            ],
            options={"ftol": 1e-15, "maxiter": 500},
        )
        z_cand = res.x[:2]
        val = clearance_at(z_cand, others, D)
        return z_cand, val

    # Try starting directly at z0 plus tiny local nudges away from active walls
    starts = [z0]
    rng = np.random.default_rng(42)
    dists0 = np.linalg.norm(others - z0[None, :], axis=1)
    # Push away from closest strut neighbors and inward from farthest cable neighbors
    grad_push = np.zeros(2)
    for idx in np.argsort(dists0)[:4]:
        v = z0 - others[idx]
        nv = np.linalg.norm(v)
        if nv > 1e-12:
            grad_push += v / nv
    if np.linalg.norm(grad_push) > 1e-12:
        grad_push /= np.linalg.norm(grad_push)
        for step in (1e-4, 1e-3, 5e-3, 2e-2):
            starts.append(z0 + step * grad_push)
    for step in (1e-4, 2e-3, 1e-2, 4e-2):
        for _ in range(4):
            starts.append(z0 + rng.normal(0.0, step, size=2))

    for st in starts:
        zc, vc = run_slsqp(st)
        # Keep only solutions in the same local pocket (within distance 0.6 of z0)
        if vc > best_val and np.linalg.norm(zc - z0) < 0.6:
            best_z, best_val = zc, vc

    return best_z, best_val


def analyze_pockets(n: int, P: np.ndarray) -> dict[str, Any]:
    iu, ju = pair_indices(n)
    d = np.linalg.norm(P[iu] - P[ju], axis=1)
    min_d = float(np.min(d))
    P = P / min_d
    d = d / min_d
    D = float(np.max(d))
    diag = analyze_tensegrity(P, D, active_tol=1e-6)
    rat_idx = sorted(diag["unstressed_vertices"])
    core_idx = [i for i in range(n) if i not in rat_idx]
    core_pts = P[core_idx]

    # Jointly recenter rattlers: first optimize each against core + other current rattlers,
    # iterate 5 rounds of coordinate ascent so multi-rattler pockets are simultaneously valid!
    Q = P.copy()
    raw_clearances = {}
    for idx in rat_idx:
        others = np.delete(P, idx, axis=0)
        raw_clearances[idx] = clearance_at(P[idx], others, D)

    if rat_idx:
        for _ in range(6):
            for idx in rat_idx:
                others = np.delete(Q, idx, axis=0)
                zc, vc = maximize_pocket_inradius(Q[idx], others, D)
                if vc > clearance_at(Q[idx], others, D):
                    Q[idx] = zc

    # Compute individual Chebyshev inradius against core ONLY, AND simultaneous clearance against ALL other recentered points
    pockets: list[dict[str, Any]] = []
    for idx in rat_idx:
        # True single-rattler pocket inradius against core alone
        zc_core, rho_core = maximize_pocket_inradius(Q[idx], core_pts, D)
        # Simultaneous clearance at Q[idx] against all other points in Q
        others_Q = np.delete(Q, idx, axis=0)
        rho_simul = clearance_at(Q[idx], others_Q, D)
        # Also check clearance of Q[idx] against core alone
        rho_core_at_Q = clearance_at(Q[idx], core_pts, D)
        # True joint-independent ball radius (half pairwise slack for both >= 1 and <= D
        # against all other recentered rattlers)
        other_rats = [j for j in rat_idx if j != idx]
        if other_rats:
            min_rat_half_slack = float(
                0.5 * min(
                    min(np.linalg.norm(Q[idx] - Q[j]) - 1.0, D - np.linalg.norm(Q[idx] - Q[j]))
                    for j in other_rats
                )
            )
            rho_joint = min(rho_core_at_Q, min_rat_half_slack)
        else:
            rho_joint = rho_core_at_Q
        rho_joint_safe = max(0.0, rho_joint - 1e-9)
        pockets.append({
            "vertex": idx,
            "raw_slsqp_clearance": raw_clearances[idx],
            "rho_core_max": rho_core,
            "rho_simultaneous": rho_simul,
            "rho_joint_independent": rho_joint,
            "rho_joint_independent_safe": rho_joint_safe,
            "rho_core_at_recentered": rho_core_at_Q,
            "shift_from_raw": float(np.linalg.norm(Q[idx] - P[idx])),
            "recentered_xy": Q[idx].tolist(),
        })

    # Verify global validity of recentered configuration Q
    dQ = np.linalg.norm(Q[iu] - Q[ju], axis=1)
    min_dQ = float(np.min(dQ))
    max_dQ = float(np.max(dQ))

    return {
        "n": n,
        "D2": D * D,
        "D": D,
        "c_n": math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * n) - D,
        "n_core": len(core_idx),
        "n_rat": len(rat_idx),
        "n_struts": diag["n_struts"],
        "n_cables": diag["n_cables"],
        "rank": diag["rank"],
        "target_rank": diag["target_rank"],
        "n_tri": diag["n_unit_triangles"],
        "pockets": pockets,
        "recentered_min_dist": min_dQ,
        "recentered_max_dist": max_dQ,
        "recentered_valid": bool(min_dQ >= 1.0 - 1e-12 and max_dQ <= D + 1e-12),
    }


def main() -> None:
    known = load_full_n9_50()
    known[8] = exact_n8_coords()

    out_all: dict[str, Any] = {}
    print(
        f"{'n':>2} | {'D^2':>11} | {'c_n':>6} | {'rat':>3} | {'tri':>3} | "
        f"{'min_raw_clr':>11} | {'min_rho_core':>12} | {'min_rho_sim':>11} | {'max_rho_sim':>11} | {'valid':>5}"
    )
    print("-" * 105)
    for n in sorted(known.keys()):
        rec = analyze_pockets(n, known[n])
        out_all[str(n)] = rec
        if rec["n_rat"] > 0:
            min_raw = min(p["raw_slsqp_clearance"] for p in rec["pockets"])
            min_rc = min(p["rho_core_max"] for p in rec["pockets"])
            min_rs = min(p["rho_simultaneous"] for p in rec["pockets"])
            max_rs = max(p["rho_simultaneous"] for p in rec["pockets"])
            print(
                f"{n:>2} | {rec['D2']:>11.6f} | {rec['c_n']:>6.4f} | {rec['n_rat']:>3} | {rec['n_tri']:>3} | "
                f"{min_raw:>11.3e} | {min_rc:>12.5e} | {min_rs:>11.5e} | {max_rs:>11.5e} | {str(rec['recentered_valid']):>5}"
            )

    # Also summarize rattler incidence by decade across n = 2..50
    rat_flags = {2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0}
    for n, rec in out_all.items():
        rat_flags[int(n)] = rec["n_rat"]
    print("\n=== RATTLER INCIDENCE ACROSS FULL n = 2..50 ===")
    for lo, hi in [(2, 20), (21, 33), (34, 42), (43, 50), (34, 50), (2, 50)]:
        ns = list(range(lo, hi + 1))
        has_rat = [n for n in ns if rat_flags[n] > 0]
        rigid = [n for n in ns if rat_flags[n] == 0]
        tot_rat = sum(rat_flags[n] for n in ns)
        tot_pts = sum(ns)
        print(
            f"n={lo:>2}..{hi:<2}: {len(has_rat):>2}/{len(ns):<2} ({100*len(has_rat)/len(ns):5.1f}%) with rattlers | "
            f"rigid={rigid} | bulk rat fraction={100*tot_rat/tot_pts:.2f}%"
        )

    out_path = Path(__file__).parent / "results" / "cycle06_pocket_inradius_n8_50.json"
    out_path.write_text(json.dumps(out_all, indent=2))
    print(f"\nSaved pocket inradius audit to {out_path}")


if __name__ == "__main__":
    main()
