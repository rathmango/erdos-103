"""Cycle 9 Crucial Experiment Part A2: Adversarial Non-30-gon Challenger Sweep at n = 91.

In probe_n91_crossover.py, the 12 p61_ring30 seeds dominated Stage 1 and crowded out non-30-gon seeds
from Stage 2 SLSQP polishing. This script tests EXCLUSIVELY non-30-gon architectures (no 30-gon seeds!)
and forces ALL 32 diverse non-30-gon basins through full Stage 2 SLSQP polishing (maxiter=650),
specifically targeting:
  - A2 lattice cuts (vertex, triangle, edge, and random off-grid centers, plus A2(85) + 6 points)
  - 29-gon, 28-gon, 27-gon, 26-gon, 25-gon outer-shell concentric packings
  - C_5, C_7, C_4, C_3, C_2 symmetric shells
  - Vogel sunflowers and pure random disk starts
Goal: Rigorously falsify or confirm Carbon High's k=5 crossover prediction (D(91)^2 < csc^2(pi/30) = 91.523131).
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
    e2_distance_signature,
    normalize_unit_sep,
    pair_indices,
    regular_ring,
    stage1_smooth,
    stage2_polish_slsqp,
)
from probe_n51_62 import certify_core_mpmath

N = 91
D30 = 1.0 / math.sin(math.pi / 30.0)
D30_SQ = D30 * D30


def build_non30_seeds(rng: np.random.Generator) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(11.0)

    # 1. A2 lattice cuts with diverse centers (including 85-point A2 disk + 6 added points!)
    centers = [
        ("v", np.array([0.0, 0.0])),
        ("t", np.array([0.5, math.sqrt(3.0) / 6.0])),
        ("e", np.array([0.5, 0.0])),
        ("c1", np.array([0.25, math.sqrt(3.0) / 12.0])),
        ("c2", np.array([0.33, 0.19])),
        ("c3", np.array([0.12, 0.37])),
        ("c4", np.array([0.41, 0.28])),
        ("c5", np.array([0.18, 0.07])),
    ]
    for tag, sh in centers:
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:N]].copy()
        seeds.append((f"a2_{tag}", P))
        seeds.append((f"a2_{tag}_p1", P + rng.normal(0.0, 0.06, size=P.shape)))
        seeds.append((f"a2_{tag}_p2", P + rng.normal(0.0, 0.16, size=P.shape)))
        # Radial squash of outer 6 points of A2(91) inward toward radius 4.70
        r = np.linalg.norm(P, axis=1)
        P_sq = P.copy()
        outer6 = np.argsort(-r)[:6]
        P_sq[outer6] *= 4.68 / r[outer6, None]
        seeds.append((f"a2_{tag}_sq6", P_sq + rng.normal(0.0, 0.04, size=P.shape)))

    # 2. Explicit A2(85) disk (D = 2*sqrt(21) = 9.165) + 6 points placed in outer gaps
    P85 = lat[np.argsort(np.sum(lat * lat, axis=1))[:85]].copy()
    for deg_off in (0.0, 15.0, 30.0):
        ang6 = np.linspace(0, 2 * math.pi, 6, endpoint=False) + math.radians(deg_off)
        add6 = 4.65 * np.column_stack([np.cos(ang6), np.sin(ang6)])
        P91 = np.vstack([P85, add6])
        seeds.append((f"a2_85p6_{deg_off:.0f}", P91 + rng.normal(0.0, 0.03, size=P91.shape)))

    # 3. Non-30-gon concentric shells (29, 28, 27, 26, 25 outer shells + C5/C7/C4/C3)
    presets = [
        ("s29a", (1, 6, 12, 18, 25, 29)),
        ("s29b", (1, 6, 13, 18, 24, 29)),
        ("s29c", (2, 8, 14, 17, 21, 29)),
        ("s29d", (3, 9, 15, 19, 16, 29)),
        ("s28a", (1, 6, 12, 19, 25, 28)),
        ("s28b", (1, 6, 13, 19, 24, 28)),
        ("s28c", (1, 7, 13, 19, 23, 28)),
        ("s28d", (4, 10, 15, 18, 16, 28)),
        ("s27a", (1, 7, 13, 19, 24, 27)),
        ("s27b", (1, 6, 13, 20, 24, 27)),
        ("s27c", (3, 9, 15, 19, 18, 27)),
        ("s26a", (1, 7, 13, 19, 25, 26)),
        ("s26b", (3, 9, 15, 20, 18, 26)),
        ("s25a", (1, 5, 10, 15, 20, 25, 15)),
        ("c5_alt", (1, 5, 11, 16, 21, 26, 11)),
        ("c7_alt", (1, 7, 14, 21, 21, 27)),
    ]
    for pname, rings in presets:
        assert sum(rings) == N, f"bad preset {pname}: {sum(rings)}"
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
            seeds.append((f"{pname}_ph{ph_mode}", P + rng.normal(0.0, 0.03, size=P.shape)))

    # 4. Exact n=61 core + 29-gon + 1 interior / 28-gon + 2
    p61_path = Path(__file__).parent / "results" / "cycle08_n61_polytypes.json"
    if p61_path.exists():
        polys = json.loads(p61_path.read_text())
        P61 = np.array(polys[0]["coords"], dtype=np.float64)
        P61 -= P61.mean(axis=0)
        for k_out in (29, 28, 27):
            R_out = max(4.65, 1.0 / (2.0 * math.sin(math.pi / k_out)))
            extra = 30 - k_out
            ring = regular_ring(k_out, R_out, phase=0.1)
            # Place extra points near radius 4.25
            ang_ex = np.linspace(0, 2 * math.pi, extra, endpoint=False) + 0.3
            pts_ex = 4.25 * np.column_stack([np.cos(ang_ex), np.sin(ang_ex)]) if extra > 0 else np.zeros((0, 2))
            P91 = np.vstack([0.96 * P61, ring, pts_ex])
            seeds.append((f"p61_out{k_out}", P91 + rng.normal(0.0, 0.04, size=P91.shape)))

    # 5. Vogel sunflowers & random disk starts
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.48, 0.50, 0.52, 0.54):
        idx = np.arange(N) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sun_{scale:.2f}", P))
        seeds.append((f"sun_p_{scale:.2f}", P + rng.normal(0.0, 0.08, size=P.shape)))

    R_init = 4.65
    for j in range(24):
        u = rng.uniform(0.0, 1.0, size=N)
        th = rng.uniform(0.0, 2.0 * math.pi, size=N)
        r = R_init * np.sqrt(u)
        seeds.append((f"rand_{j}", np.column_stack([r * np.cos(th), r * np.sin(th)])))

    return seeds


def worker_s1(args: tuple[str, np.ndarray]) -> dict[str, Any]:
    name, P = args
    iu, ju = pair_indices(N)
    P1 = stage1_smooth(P, iu, ju)
    P1, D1 = normalize_unit_sep(P1)
    return {"name": name, "D1": D1, "D1_sq": D1 * D1, "P1": P1}


def worker_s2(args: tuple[str, np.ndarray]) -> dict[str, Any]:
    name, P1 = args
    iu, ju = pair_indices(N)
    P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=650)
    return {"name": name, "D": D2, "D2": D2 * D2, "P": P2}


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(202609912)
    seeds = build_non30_seeds(rng)
    print(f"=== n = 91 ADVERSARIAL NON-30-GON SWEEP ({len(seeds)} seeds, target D_30^2 = {D30_SQ:.8f}) ===", flush=True)

    with ProcessPoolExecutor(max_workers=8) as ex:
        s1 = [f.result() for f in as_completed([ex.submit(worker_s1, s) for s in seeds])]
    s1.sort(key=lambda r: r["D1_sq"])
    print("Top 15 non-30-gon Stage-1 seeds:", flush=True)
    for r in s1[:15]:
        c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - r["D1"]
        print(f"  {r['name']:>16}: D1^2 = {r['D1_sq']:10.5f} (Δ vs D30^2 = {r['D1_sq']-D30_SQ:+.4f}) | c_91 = {c_val:.4f}", flush=True)

    # Polish top 32 distinct non-30-gon basins!
    to_pol: list[tuple[str, np.ndarray]] = []
    seen: list[np.ndarray] = []
    for r in s1:
        sig = e2_distance_signature(r["P1"])
        if len(to_pol) < 32 and all(float(np.max(np.abs(sig - s))) > 2e-3 for s in seen):
            to_pol.append((r["name"], r["P1"]))
            seen.append(sig)

    print(f"\nStage 2 SLSQP polishing {len(to_pol)} diverse non-30-gon basins across 8 workers...", flush=True)
    s2: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        for fut in as_completed([ex.submit(worker_s2, item) for item in to_pol]):
            r = fut.result()
            s2.append(r)
            c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - r["D"]
            tag = ">>> BEATS 30-GON!! <<<" if r["D2"] < D30_SQ - 1e-5 else ("== 30-gon" if abs(r["D2"] - D30_SQ) < 1e-4 else "above")
            print(
                f"  {r['name']:>16}: D^2 = {r['D2']:11.6f} (Δ = {r['D2']-D30_SQ:+.5f}) | c_91 = {c_val:.4f} | {tag}",
                flush=True,
            )

    s2.sort(key=lambda r: r["D2"])
    best = s2[0]
    iu, ju = pair_indices(N)
    best_P, best_D, _ = basin_hop_refine(best["P"], best["D"], iu, ju, rng, n_hops=8)
    best_P, best_D, _ = stage2_polish_slsqp(best_P, iu, ju, maxiter=800)

    c91 = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - best_D
    diag = analyze_tensegrity(best_P, best_D, active_tol=1e-6)
    pock = analyze_pockets(N, best_P)
    cert = certify_core_mpmath(best_P, active_tol=1e-5, dps=90)

    n_beat = sum(1 for r in s2 if r["D2"] < D30_SQ - 1e-5)
    print("\n=== n = 91 ADVERSARIAL SUMMARY ===", flush=True)
    print(f"  D_30^2 (30-gon)  = {D30_SQ:.12f} (c_91 = {math.sqrt(2*math.sqrt(3)/math.pi*N)-D30:.5f})", flush=True)
    print(f"  BEST FOUND D^2   = {best_D*best_D:.12f} (Δ = {best_D*best_D - D30_SQ:+.6f}, c_91 = {c91:.5f})", flush=True)
    print(f"  Beating 30-gon   = {n_beat}/{len(s2)} basins", flush=True)
    print(f"  Best seed        = {best['name']}", flush=True)
    print(f"  Structure        = n_core={cert.get('n_core')}, rat={pock['n_rat']}, s={diag['n_struts']}, c={diag['n_cables']}, rank={diag['rank']}/{diag['target_rank']}, hull={diag['hull_size']}", flush=True)
    print(f"  90-digit Krawczyk= cert={cert.get('certified')}, res={cert.get('basis_res_inf')}, D2_hp={cert.get('D2_hp_40','')[:25]}, t*={cert.get('t_star_core')}", flush=True)
    if pock["n_rat"] > 0:
        min_rj = min(p["rho_joint_independent"] for p in pock["pockets"])
        print(f"  Pockets          = {pock['n_rat']} free pts, min rho_joint = {min_rj:.4e}, valid={pock['recentered_valid']}", flush=True)

    out = {
        "n": N,
        "D30_sq_exact": D30_SQ,
        "best_seed": best["name"],
        "best_D2": best_D * best_D,
        "best_D": best_D,
        "delta_vs_D30_sq": best_D * best_D - D30_SQ,
        "beats_30gon": bool(best_D * best_D < D30_SQ - 1e-5),
        "c91_best": c91,
        "n_beating_30gon": n_beat,
        "n_polished": len(s2),
        "top_15_basins": [
            {"name": r["name"], "D2": r["D2"], "delta_D30_sq": r["D2"] - D30_SQ}
            for r in s2[:15]
        ],
        "diagnostics": diag,
        "pocket_audit": pock,
        "krawczyk_90dp": cert,
        "best_coords": best_P.tolist(),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).parent / "results" / "cycle09_n91_adversarial.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved {out_path} in {out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
