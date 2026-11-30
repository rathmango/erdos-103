"""Cycle 9 Crucial Experiment: k = 5 Magic Shell n = 91 Crossover & Polytype Test.

Tests two falsifiable predictions from the Cycle 9 Abduction Debate:
1. Crossover Test: Does n = 91 beat the regular 30-gon shell diameter
   D_30 = csc(pi/30) = 9.5667722335... (D_30^2 = 91.5231309675..., c_91 = 0.45017)
   via curved 28/29-gon outer shells, A2 lattice cuts, or disordered packings?
   (If YES, then n = 61 (k = 4) is the LAST optimal regular-6k-gon magic shell!)
2. Fixed-30-gon Polytype Test: Within D = csc(pi/30), how many distinct E(2) classes
   exist on a regular 30-gon shell (does polytype multiplicity jump above 3)?
"""
from __future__ import annotations

import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np

from pocket_inradius import analyze_pockets
from probe_n9_20 import (
    a2_lattice_points,
    analyze_tensegrity,
    basin_hop_refine,
    cluster_e2_classes,
    e2_distance_signature,
    normalize_unit_sep,
    pair_indices,
    regular_ring,
    stage1_smooth,
    stage2_polish_slsqp,
)
from probe_n51_62 import certify_core_mpmath, sq_sum_invariant, unit_triangle_component_sizes

N = 91
D30 = 1.0 / math.sin(math.pi / 30.0)
D30_SQ = D30 * D30


def build_seeds_n91(rng: np.random.Generator) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(11.0)

    # 1. Pure A2 lattice cuts (centered at vertex, triangle center, edge midpoint, shifted)
    shifts = [
        ("v", np.array([0.0, 0.0])),
        ("t", np.array([0.5, math.sqrt(3.0) / 6.0])),
        ("e", np.array([0.5, 0.0])),
        ("s1", np.array([0.25, math.sqrt(3.0) / 12.0])),
        ("s2", np.array([0.33, 0.19])),
        ("s3", np.array([0.12, 0.37])),
    ]
    for tag, sh in shifts:
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:N]].copy()
        seeds.append((f"a2_{tag}", P))
        seeds.append((f"a2_{tag}_p1", P + rng.normal(0.0, 0.04, size=P.shape)))
        seeds.append((f"a2_{tag}_p2", P + rng.normal(0.0, 0.12, size=P.shape)))
        ang = np.arctan2(P[:, 1], P[:, 0])
        r = np.linalg.norm(P, axis=1)
        for m_sym in (3, 5, 6):
            warp = 1.0 + 0.035 * np.cos(m_sym * ang)
            Pw = np.column_stack([r * warp * np.cos(ang), r * warp * np.sin(ang)])
            seeds.append((f"a2_{tag}_w{m_sym}", Pw + rng.normal(0.0, 0.02, size=P.shape)))

    # 2. Concentric multi-shell presets: 30-gon, 29-gon, 28-gon, 27-gon, 26-gon outer shells!
    presets = [
        ("hex30", (1, 6, 12, 18, 24, 30)),
        ("shell29a", (1, 6, 12, 18, 25, 29)),
        ("shell29b", (1, 6, 13, 18, 24, 29)),
        ("shell28a", (1, 6, 12, 19, 25, 28)),
        ("shell28b", (1, 6, 13, 19, 24, 28)),
        ("shell28c", (3, 9, 15, 19, 17, 28)),
        ("shell27a", (1, 7, 13, 19, 24, 27)),
        ("shell27b", (3, 9, 15, 21, 16, 27)),
        ("shell26a", (1, 7, 13, 19, 25, 26)),
        ("shell_c5", (1, 5, 10, 15, 20, 25, 15)),
        ("shell_c3", (3, 9, 15, 21, 27, 16)),
        ("shell_c4", (4, 10, 16, 22, 27, 12)),
    ]
    for pname, rings in presets:
        assert sum(rings) == N, f"bad preset {pname}"
        for ph_mode in (0, 1):
            parts = []
            cur_r = 0.0
            for r_i, k in enumerate(rings):
                if k == 1 and r_i == 0:
                    parts.append(np.zeros((1, 2)))
                    cur_r = 0.0
                else:
                    min_r = 1.0 / (2.0 * math.sin(math.pi / k)) if k >= 2 else 0.0
                    cur_r = max(min_r, cur_r + (1.0 if r_i == 1 and rings[0] == 1 else 0.87))
                    ph = (math.pi / k) * (r_i % 2) if ph_mode == 1 else 0.0
                    parts.append(regular_ring(k, cur_r, phase=ph))
            P = np.vstack(parts)
            seeds.append((f"{pname}_ph{ph_mode}", P + rng.normal(0.0, 0.02, size=P.shape)))

    # 3. Exact n = 61 polytypes (#0, #1, #2) surrounded by a 30-gon outer shell (and 29-gon + 1)!
    p61_path = Path(__file__).parent / "results" / "cycle08_n61_polytypes.json"
    if p61_path.exists():
        polys = json.loads(p61_path.read_text())
        R30 = 1.0 / (2.0 * math.sin(math.pi / 30.0))
        for p in polys:
            P61 = np.array(p["coords"], dtype=np.float64)
            P61 = P61 - P61.mean(axis=0)
            for phase_deg in (0.0, 3.0, 6.0, 9.0):
                ring30 = regular_ring(30, R30, phase=math.radians(phase_deg))
                P91 = np.vstack([P61, ring30])
                seeds.append((f"p61_{p['id']}_ring30_{phase_deg:.0f}", P91 + rng.normal(0.0, 0.015, size=P91.shape)))

    # 4. Zonotope core-shell rotations
    shifted = lat - np.array([0.0, 0.0])
    P0 = shifted[np.argsort(np.sum(shifted * shifted, axis=1))[:N]].copy()
    r0 = np.linalg.norm(P0, axis=1)
    r_med = float(np.median(r0))
    for deg in (12.0, 15.0, 20.0, 30.0):
        th = math.radians(deg)
        R = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
        P = P0.copy()
        P[r0 > 0.9 * r_med] = P[r0 > 0.9 * r_med] @ R.T
        seeds.append((f"zono_{deg:.0f}", P + rng.normal(0.0, 0.02, size=P.shape)))

    # 5. Vogel sunflower spirals
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.49, 0.52, 0.55):
        idx = np.arange(N) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sunflower_{scale:.2f}", P))
        seeds.append((f"sunflower_p_{scale:.2f}", P + rng.normal(0.0, 0.07, size=P.shape)))

    # 6. Random disk starts
    R_init = 0.52 * math.sqrt(N)
    for j in range(16):
        u = rng.uniform(0.0, 1.0, size=N)
        th = rng.uniform(0.0, 2.0 * math.pi, size=N)
        r = R_init * np.sqrt(u)
        seeds.append((f"rand_{j}", np.column_stack([r * np.cos(th), r * np.sin(th)])))

    return seeds


def run_worker(args: tuple[str, np.ndarray, int]) -> dict[str, Any]:
    name, P_seed, do_polish = args
    iu, ju = pair_indices(N)
    if not do_polish:
        P1 = stage1_smooth(P_seed, iu, ju)
        P1, D1 = normalize_unit_sep(P1)
        return {"name": name, "D1": D1, "D1_sq": D1 * D1, "P1": P1}
    P2, D2, _ = stage2_polish_slsqp(P_seed, iu, ju, maxiter=550)
    return {"name": name, "D": D2, "D2": D2 * D2, "P": P2}


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(20260991)
    seeds = build_seeds_n91(rng)
    print(f"=== n = 91 CRUCIAL CROSSOVER TEST (D_30^2 = csc^2(pi/30) = {D30_SQ:.10f}, c_91(30-gon) = {math.sqrt(2*math.sqrt(3)/math.pi*N)-D30:.5f}) ===")
    print(f"Stage 1 screening {len(seeds)} diverse seeds across 8 workers...", flush=True)

    stage1_res = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(run_worker, (name, P, 0)) for name, P in seeds]
        for fut in as_completed(futs):
            stage1_res.append(fut.result())

    stage1_res.sort(key=lambda r: r["D1_sq"])
    print("Top 12 Stage-1 seeds:", flush=True)
    for r in stage1_res[:12]:
        c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - r["D1"]
        print(f"  {r['name']:>20}: D1^2 = {r['D1_sq']:10.5f} (vs D30^2: {r['D1_sq']-D30_SQ:+.4f}) | c_91 = {c_val:.4f}", flush=True)

    # Pick top 16 distinct seeds + top 4 p61_ring30 seeds for full SLSQP polishing
    to_pol: list[tuple[str, np.ndarray]] = []
    seen_sigs: list[np.ndarray] = []
    for r in stage1_res:
        sig = e2_distance_signature(r["P1"])
        if len(to_pol) < 16 and all(float(np.max(np.abs(sig - s))) > 2e-3 for s in seen_sigs):
            to_pol.append((r["name"], r["P1"]))
            seen_sigs.append(sig)
    # Also ensure best 30-gon seeds are polished
    for r in stage1_res:
        if ("hex30" in r["name"] or "ring30" in r["name"]) and all(r["name"] != nm for nm, _ in to_pol):
            to_pol.append((r["name"], r["P1"]))
            if len(to_pol) >= 20:
                break

    print(f"\nStage 2 SLSQP polishing {len(to_pol)} diverse basins across 8 workers...", flush=True)
    polished: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(run_worker, (name, P, 1)) for name, P in to_pol]
        for fut in as_completed(futs):
            r = fut.result()
            polished.append(r)
            c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - r["D"]
            beats = "BEATS 30-GON!!" if r["D2"] < D30_SQ - 1e-6 else "above/eq"
            print(
                f"  {r['name']:>20}: D^2 = {r['D2']:11.6f} (Δ vs D30^2 = {r['D2']-D30_SQ:+.5f}) | "
                f"c_91 = {c_val:.4f} | {beats}",
                flush=True,
            )

    polished.sort(key=lambda r: r["D2"])
    best = polished[0]
    iu, ju = pair_indices(N)
    # Final deep polish + 8 basin hops on best basin
    best_P, best_D, hopped = basin_hop_refine(best["P"], best["D"], iu, ju, rng, n_hops=8)
    best_P, best_D, _ = stage2_polish_slsqp(best_P, iu, ju, maxiter=800)

    c91_best = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - best_D
    diag = analyze_tensegrity(best_P, best_D, active_tol=1e-6)
    pock = analyze_pockets(N, best_P)
    cert = certify_core_mpmath(best_P, active_tol=1e-5, dps=90)

    # Also inspect any polished basins near D30^2
    near30 = [r for r in polished if abs(r["D2"] - D30_SQ) < 0.05]
    n_beating = sum(1 for r in polished if r["D2"] < D30_SQ - 1e-5)

    print("\n=== n = 91 CRUCIAL EXPERIMENT SUMMARY ===")
    print(f"  D_30^2 = csc^2(pi/30) = {D30_SQ:.12f} (c_91 = {math.sqrt(2*math.sqrt(3)/math.pi*N)-D30:.5f})")
    print(f"  BEST FOUND D^2        = {best_D*best_D:.12f} (Δ = {best_D*best_D - D30_SQ:+.6f}, c_91 = {c91_best:.5f})")
    print(f"  Basins beating D_30^2 : {n_beating}/{len(polished)}")
    print(f"  Best seed             : {best['name']}")
    print(f"  Best structure        : n_core={cert.get('n_core')}, rat={pock['n_rat']}, s={diag['n_struts']}, c={diag['n_cables']}, rank={diag['rank']}/{diag['target_rank']}, hull={diag['hull_size']}")
    print(f"  90-digit Krawczyk     : cert={cert.get('certified')}, res={cert.get('basis_res_inf')}, D2_hp={cert.get('D2_hp_40','')[:25]}, t*={cert.get('t_star_core')}")
    if pock["n_rat"] > 0:
        min_rj = min(p["rho_joint_independent"] for p in pock["pockets"])
        print(f"  Pockets               : {pock['n_rat']} free pts, min rho_joint = {min_rj:.4e}, valid={pock['recentered_valid']}")

    out = {
        "n": N,
        "D30_sq_exact": D30_SQ,
        "D30_exact": D30,
        "c91_30gon": math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - D30,
        "best_seed": best["name"],
        "best_D2": best_D * best_D,
        "best_D": best_D,
        "delta_vs_D30_sq": best_D * best_D - D30_SQ,
        "beats_30gon": bool(best_D * best_D < D30_SQ - 1e-6),
        "c91_best": c91_best,
        "n_polished_beating_30gon": n_beating,
        "n_polished_total": len(polished),
        "diagnostics": diag,
        "pocket_audit": pock,
        "krawczyk_90dp": cert,
        "top_10_basins": [
            {"name": r["name"], "D2": r["D2"], "delta_D30_sq": r["D2"] - D30_SQ}
            for r in polished[:10]
        ],
        "best_coords": best_P.tolist(),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).parent / "results" / "cycle09_n91_crossover.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved {out_path} in {out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
