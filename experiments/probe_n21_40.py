"""Cycle 5 Unbiased Mid-Shell Census (n in {21..23, 25..29, 33..35, 39, 40}) + Deep n=36 H10 Audit.

Parallelized across 14 CPU workers using ProcessPoolExecutor.
Anchored directly against Erich Friedman's live November 2026 table:
https://erich-friedman.github.io/packing/maxmin/

Tests:
1. Complete the remaining 13 unselected integers in [21, 40] to build a contiguous,
   selection-bias-free n = 2..42 phase diagram of (c_n, tri/n, rat, Species A vs B),
   separating H8 (glassy KKT-minimal survival), H11 (curved-shell rigid windows), and H1.
2. Targeted contact-flip & multi-basin refinement on n = 36 around the 1.70e-5 near-active
   core pair (H10: does Gomes's 32.83385+ hide a deeper rigid basin or new record?).
"""
from __future__ import annotations

import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np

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

# Exact live November 2026 Erich Friedman benchmarks (https://erich-friedman.github.io/packing/maxmin/)
FRIEDMAN_D2: dict[int, float] = {
    21: 17.774,
    22: 19.053,
    23: 20.039,
    25: 22.121,
    26: 22.810,
    27: 23.083,
    28: 24.981,
    29: 25.924,
    33: 29.80601,
    34: 30.90470,
    35: 32.07769,
    36: 32.83385,
    39: 36.28378,
    40: 37.08127,
}

TARGET_NS: list[int] = [21, 22, 23, 25, 26, 27, 28, 29, 33, 34, 35, 36, 39, 40]

SHELL_PRESETS: dict[int, list[tuple[int, ...]]] = {
    21: [(1, 6, 14), (1, 7, 13), (2, 7, 12), (3, 7, 11), (2, 6, 13), (1, 5, 15)],
    22: [(1, 7, 14), (2, 7, 13), (3, 7, 12), (1, 6, 15), (2, 8, 12), (3, 8, 11)],
    23: [(2, 7, 14), (3, 7, 13), (1, 7, 15), (3, 8, 12), (2, 8, 13), (4, 8, 11)],
    25: [(3, 9, 13), (3, 8, 14), (4, 8, 13), (1, 6, 18), (1, 8, 16), (2, 9, 14), (1, 6, 8, 10)],
    26: [(3, 9, 14), (4, 8, 14), (4, 9, 13), (1, 7, 18), (2, 9, 15), (1, 6, 9, 10), (3, 8, 15)],
    27: [(3, 9, 15), (1, 6, 10, 10), (1, 6, 9, 11), (4, 9, 14), (3, 10, 14), (1, 8, 18), (5, 9, 13)],
    28: [(3, 9, 16), (4, 9, 15), (4, 10, 14), (1, 6, 10, 11), (3, 10, 15), (5, 10, 13)],
    29: [(4, 10, 15), (3, 10, 16), (5, 10, 14), (1, 6, 10, 12), (1, 6, 11, 11), (4, 9, 16)],
    33: [(1, 6, 11, 15), (1, 6, 12, 14), (4, 11, 18), (5, 11, 17), (1, 5, 11, 16), (6, 11, 16)],
    34: [(1, 6, 11, 16), (1, 6, 12, 15), (5, 11, 18), (4, 12, 18), (1, 7, 11, 15), (6, 12, 16)],
    35: [(1, 6, 12, 16), (1, 6, 11, 17), (5, 12, 18), (6, 12, 17), (1, 7, 12, 15), (1, 5, 12, 17)],
    36: [(1, 6, 12, 17), (1, 6, 11, 18), (1, 5, 12, 18), (6, 12, 18), (1, 7, 11, 17), (5, 12, 19), (2, 6, 12, 16)],
    39: [(1, 6, 12, 20), (1, 7, 13, 18), (2, 7, 13, 17), (3, 9, 12, 15), (1, 6, 13, 19), (3, 8, 13, 15)],
    40: [(1, 6, 12, 21), (1, 7, 13, 19), (2, 7, 13, 18), (3, 9, 13, 15), (1, 6, 14, 19), (4, 9, 13, 14)],
}


def load_known_optima() -> dict[int, np.ndarray]:
    """Load all previously verified optima from Cycle 2, 3, and 4 for ±1 neighbor cross-seeding."""
    res_dir = Path(__file__).parent / "results"
    known: dict[int, np.ndarray] = {}
    c2 = res_dir / "cycle02_refined_n9_20.json"
    if c2.exists():
        data = json.loads(c2.read_text())
        for k, v in data.get("results", {}).items():
            if "best_coords" in v:
                known[int(k)] = np.array(v["best_coords"], dtype=np.float64)
    c3 = res_dir / "cycle03_probe_n24_42.json"
    if c3.exists():
        data = json.loads(c3.read_text())
        for k, v in data.get("results", {}).items():
            if "best_coords" in v:
                known[int(k)] = np.array(v["best_coords"], dtype=np.float64)
    # Override n=32 with the 80-digit Krawczyk-certified Friedman-matching optimum
    n32_cert = Path("/Users/mingyu/.gemini/antigravity-cli/brain/4fbeb02f-81b0-491b-8c6d-7c55423b3487/scratch/c3_n32_opus_best.json")
    if n32_cert.exists():
        d32 = json.loads(n32_cert.read_text())
        if "coords" in d32:
            known[32] = np.array(d32["coords"], dtype=np.float64)
        elif "best_coords" in d32:
            known[32] = np.array(d32["best_coords"], dtype=np.float64)
    return known


def inactive_gaps(P: np.ndarray, D: float, active_tol: float = 1e-6) -> tuple[float, float]:
    n = len(P)
    iu, ju = pair_indices(n)
    d = np.linalg.norm(P[iu] - P[ju], axis=1)
    inact_s = d[d > 1.0 + active_tol] - 1.0
    inact_c = D - d[d < D - active_tol]
    min_s = float(np.min(inact_s)) if len(inact_s) else float("inf")
    min_c = float(np.min(inact_c)) if len(inact_c) else float("inf")
    return min_s, min_c


def build_seeds_cycle5(
    n: int,
    rng: np.random.Generator,
    known: dict[int, np.ndarray],
    n_random: int,
) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(max(5.5, 1.18 * math.sqrt(n)))

    # 1. A2 lattice cuts (centered + shifted + deformed)
    shifts = [
        np.array([0.0, 0.0]),
        np.array([0.5, 0.0]),
        np.array([0.5, math.sqrt(3.0) / 6.0]),
        np.array([0.25, math.sqrt(3.0) / 12.0]),
        np.array([0.33, 0.19]),
        np.array([0.15, 0.42]),
    ]
    for idx, sh in enumerate(shifts):
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:n]].copy()
        seeds.append((f"a2_cut_{idx}", P))
        seeds.append((f"a2_pert_sm_{idx}", P + rng.normal(0.0, 0.05, size=P.shape)))
        seeds.append((f"a2_pert_md_{idx}", P + rng.normal(0.0, 0.14, size=P.shape)))
        # Slight elliptical/triangular Reuleaux warp of A2
        ang = np.arctan2(P[:, 1], P[:, 0])
        r = np.linalg.norm(P, axis=1)
        warp = 1.0 + 0.04 * np.cos(3.0 * ang)
        Pw = np.column_stack([r * warp * np.cos(ang), r * warp * np.sin(ang)])
        seeds.append((f"a2_reuleaux_{idx}", Pw + rng.normal(0.0, 0.03, size=P.shape)))

    # 2. Concentric curved multi-shell seeds
    for s_idx, rings in enumerate(SHELL_PRESETS.get(n, [])):
        if sum(rings) != n:
            continue
        for ph_mode in (0, 1):
            parts = []
            cur_r = 0.0
            for r_i, k in enumerate(rings):
                if k == 1 and r_i == 0:
                    parts.append(np.zeros((1, 2)))
                    cur_r = 0.0
                else:
                    min_r = 1.0 / (2.0 * math.sin(math.pi / k)) if k >= 2 else 0.0
                    cur_r = max(min_r, cur_r + (1.0 if r_i == 1 and rings[0] == 1 else 0.90))
                    ph = (math.pi / k) * (r_i % 2) if ph_mode == 1 else 0.0
                    parts.append(regular_ring(k, cur_r, phase=ph))
            P = np.vstack(parts)
            seeds.append((f"shells_{s_idx}_{ph_mode}", P + rng.normal(0.0, 0.03, size=P.shape)))

    # 3. Vogel sunflower spirals
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.48, 0.52, 0.55, 0.58):
        idx = np.arange(n) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sunflower_{scale:.2f}", P))
        seeds.append((f"sunflower_pert_{scale:.2f}", P + rng.normal(0.0, 0.09, size=P.shape)))

    # 4. Neighbor cross-seeding from known (n-1) and (n+1) optima
    if (n - 1) in known:
        Pprev = known[n - 1]
        rad = float(np.max(np.linalg.norm(Pprev, axis=1)))
        for j in range(18):
            ang = 2.0 * math.pi * j / 18.0 + rng.uniform(-0.08, 0.08)
            r = rng.choice([0.1, 0.45 * rad, 0.75 * rad, 0.98 * rad, 1.05 * rad])
            extra = np.array([[r * math.cos(ang), r * math.sin(ang)]])
            seeds.append((f"from_{n-1}_add_{j}", np.vstack([Pprev + rng.normal(0.0, 0.03, size=Pprev.shape), extra])))
    if (n + 1) in known:
        Pnext = known[n + 1]
        step = max(1, (n + 1) // 18)
        for idx in range(0, n + 1, step):
            Q = np.delete(Pnext, idx, axis=0)
            seeds.append((f"from_{n+1}_del_{idx}", Q + rng.normal(0.0, 0.025, size=Q.shape)))

    # 5. Special H10 contact-flip & rattler-relocation seeds for n = 36
    if n == 36 and 36 in known:
        P36 = known[36].copy()
        seeds.append(("c3_n36_exact", P36))
        iu, ju = pair_indices(36)
        d36 = np.linalg.norm(P36[iu] - P36[ju], axis=1)
        D36 = float(np.max(d36))
        # Find near-active pairs (including the 1.70e-5 core gap!)
        near_struts = np.where((d36 > 1.0 + 1e-8) & (d36 < 1.0 + 0.08))[0]
        near_cables = np.where((d36 < D36 - 1e-8) & (d36 > D36 - 0.08))[0]
        for k_idx, e_idx in enumerate(near_struts[:12]):
            i, j = int(iu[e_idx]), int(ju[e_idx])
            v = P36[j] - P36[i]
            v = v / (np.linalg.norm(v) + 1e-15)
            for sgn, mag in ((-1.0, 0.02), (1.0, 0.05), (-1.0, 0.08), (1.0, 0.12)):
                Q = P36.copy()
                Q[i] -= sgn * mag * v
                Q[j] += sgn * mag * v
                Q += rng.normal(0.0, 0.015, size=Q.shape)
                seeds.append((f"n36_sflip_{k_idx}_{sgn:+.0f}_{mag}", Q))
        for k_idx, e_idx in enumerate(near_cables[:8]):
            i, j = int(iu[e_idx]), int(ju[e_idx])
            v = P36[j] - P36[i]
            v = v / (np.linalg.norm(v) + 1e-15)
            for sgn, mag in ((-1.0, 0.04), (1.0, 0.04)):
                Q = P36.copy()
                Q[i] += sgn * mag * v
                Q[j] -= sgn * mag * v
                Q += rng.normal(0.0, 0.015, size=Q.shape)
                seeds.append((f"n36_cflip_{k_idx}_{sgn:+.0f}_{mag}", Q))
        for j in range(30):
            scale = rng.choice([0.005, 0.02, 0.05, 0.10, 0.18])
            seeds.append((f"n36_kick_{j}", P36 + rng.normal(0.0, scale, size=P36.shape)))

    # 6. Unbiased random disk starts
    R_init = 0.53 * math.sqrt(n)
    for j in range(n_random):
        u = rng.uniform(0.0, 1.0, size=n)
        th = rng.uniform(0.0, 2.0 * math.pi, size=n)
        r = R_init * np.sqrt(u)
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"rand_{j}", P))

    return seeds


def solve_one_n(args: tuple[int, int, dict[int, np.ndarray], int, int, int]) -> tuple[int, dict[str, Any]]:
    n, seed_int, known, n_random, n_pol, n_hops = args
    t0 = time.time()
    rng = np.random.default_rng(seed_int)
    iu, ju = pair_indices(n)

    seeds = build_seeds_cycle5(n, rng, known, n_random=n_random)
    pool: list[tuple[float, str, np.ndarray]] = []
    for name, P_seed in seeds:
        P1 = stage1_smooth(P_seed, iu, ju)
        _, D1 = normalize_unit_sep(P1)
        pool.append((D1, name, P1))

    # Also evaluate exact existing n=36 directly in SLSQP without Stage 1 distortion
    direct_seeds: list[tuple[str, np.ndarray]] = []
    if n == 36 and 36 in known:
        direct_seeds.append(("c3_n36_direct", known[36].copy()))

    pool.sort(key=lambda t: t[0])
    to_pol: list[tuple[str, np.ndarray]] = list(direct_seeds)
    seen_sigs: list[np.ndarray] = [e2_distance_signature(p) for _, p in direct_seeds]
    for D1, name, P1 in pool:
        sig = e2_distance_signature(P1)
        if len(to_pol) < n_pol and all(float(np.max(np.abs(sig - s))) > 1.5e-3 for s in seen_sigs):
            to_pol.append((name, P1))
            seen_sigs.append(sig)
        if len(to_pol) >= n_pol:
            break

    polished: list[tuple[np.ndarray, float]] = []
    best_P: np.ndarray | None = None
    best_D = float("inf")
    best_seed = ""

    for name, P1 in to_pol:
        P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=550)
        polished.append((P2, D2))
        if D2 < best_D:
            best_D, best_P, best_seed = D2, P2, name

    assert best_P is not None
    # Basin-hop from top 3 distinct polished basins (not just #1!)
    polished_sorted = sorted(polished, key=lambda t: t[1])
    top_basins: list[tuple[np.ndarray, float]] = []
    top_sigs: list[np.ndarray] = []
    for Pcand, Dcand in polished_sorted:
        sig = e2_distance_signature(Pcand)
        if all(float(np.max(np.abs(sig - s))) > 2e-3 for s in top_sigs):
            top_basins.append((Pcand, Dcand))
            top_sigs.append(sig)
        if len(top_basins) >= 3:
            break

    for b_idx, (Pb, Db) in enumerate(top_basins):
        hops_here = n_hops if b_idx == 0 else max(10, n_hops // 2)
        Ph, Dh, hopped = basin_hop_refine(Pb, Db, iu, ju, rng, n_hops=hops_here)
        polished.extend(hopped)
        if Dh < best_D:
            best_D, best_P, best_seed = Dh, Ph, f"{best_seed}+hop{b_idx}"

    # Final tight SLSQP polish on best_P
    best_P, best_D, _ = stage2_polish_slsqp(best_P, iu, ju, maxiter=800)

    diag = analyze_tensegrity(best_P, best_D, active_tol=1e-6)
    min_s_gap, min_c_gap = inactive_gaps(best_P, best_D, active_tol=1e-6)
    clusters = cluster_e2_classes(polished, best_D, diam_tol=1e-6, sig_tol=2e-4)
    f_d2 = FRIEDMAN_D2[n]
    diff_d2 = best_D * best_D - f_d2
    c_n = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * n) - best_D
    elapsed = time.time() - t0

    return n, {
        "best_seed": best_seed,
        "D_best": best_D,
        "D2_best": best_D * best_D,
        "friedman_D2": f_d2,
        "diff_vs_friedman_D2": diff_d2,
        "c_n": c_n,
        "inactive_strut_gap": min_s_gap,
        "inactive_cable_gap": min_c_gap,
        "diagnostics": diag,
        "n_e2_clusters_near_opt": len(clusters),
        "best_coords": best_P.tolist(),
        "elapsed_sec": round(elapsed, 2),
    }


def main() -> None:
    t0_all = time.time()
    res_dir = Path(__file__).parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    known = load_known_optima()
    print(f"Loaded {len(known)} known neighbor optima: {sorted(known.keys())}")

    # Pass 1: Parallel unbiased search across all 14 targets
    tasks = []
    for idx, n in enumerate(TARGET_NS):
        n_rand = 240 if n == 36 else 180
        n_pol = 36 if n == 36 else 26
        n_hops = 50 if n == 36 else 30
        tasks.append((n, 2026113050 + idx * 1009, known, n_rand, n_pol, n_hops))

    results: dict[int, dict[str, Any]] = {}
    print("\n=== PASS 1 (14-core parallel) ===")
    with ProcessPoolExecutor(max_workers=14) as ex:
        futs = {ex.submit(solve_one_n, t): t[0] for t in tasks}
        for fut in as_completed(futs):
            n, rec = fut.result()
            results[n] = rec
            d = rec["diagnostics"]
            print(
                f"[P1] n={n:>2} | D^2={rec['D2_best']:>12.7f} (F={rec['friedman_D2']:>9.5f}, diff={rec['diff_vs_friedman_D2']:>+9.2e}) | "
                f"c_n={rec['c_n']:.4f} | s={d['n_struts']:>2} c={d['n_cables']:>2} rk={d['rank']:>2}/{d['target_rank']:<2} "
                f"rat={d['n_rattlers_or_passengers']} tri={d['n_unit_triangles']:>2} gap={rec['inactive_strut_gap']:.1e} | {rec['elapsed_sec']}s",
                flush=True,
            )

    # Update known pool with all Pass 1 winners for Pass 2 neighbor cross-seeding
    for n, rec in results.items():
        known[n] = np.array(rec["best_coords"], dtype=np.float64)

    # Pass 2: Any n still > 5e-4 above Friedman OR n=36 gets a heavy cross-seeded second pass
    retry_ns = [n for n in TARGET_NS if results[n]["diff_vs_friedman_D2"] > 5e-4 or n == 36]
    if retry_ns:
        print(f"\n=== PASS 2 (cross-seeded deep retry for {retry_ns}) ===", flush=True)
        tasks2 = [
            (n, 2026119999 + idx * 2027, known, 260, 40, 60)
            for idx, n in enumerate(retry_ns)
        ]
        with ProcessPoolExecutor(max_workers=min(14, len(tasks2))) as ex:
            futs = {ex.submit(solve_one_n, t): t[0] for t in tasks2}
            for fut in as_completed(futs):
                n, rec2 = fut.result()
                if rec2["D2_best"] < results[n]["D2_best"] - 1e-11:
                    print(
                        f"[P2 IMPROVED] n={n:>2}: {results[n]['D2_best']:.8f} -> {rec2['D2_best']:.8f} "
                        f"(diff vs F={rec2['diff_vs_friedman_D2']:+.3e}, rat={rec2['diagnostics']['n_rattlers_or_passengers']})",
                        flush=True,
                    )
                    results[n] = rec2
                else:
                    print(
                        f"[P2 SAME]     n={n:>2}: best remains {results[n]['D2_best']:.8f} "
                        f"(diff vs F={results[n]['diff_vs_friedman_D2']:+.3e})",
                        flush=True,
                    )

    print("\n=== CYCLE 5 SUMMARY TABLE (n in {21..23, 25..29, 33..36, 39, 40}) ===")
    print(
        f"{'n':>2} | {'D^2_best':>13} | {'Friedman_D^2':>11} | {'diff_D2':>10} | {'c_n':>6} | "
        f"{'str':>3} | {'cab':>3} | {'rk/2n-3':>7} | {'rat':>3} | {'tri':>3} | {'tri/n':>5} | {'s_gap':>8} | {'c_gap':>8}"
    )
    print("-" * 126)
    for n in sorted(results.keys()):
        rec = results[n]
        d = rec["diagnostics"]
        print(
            f"{n:>2} | {rec['D2_best']:>13.8f} | {rec['friedman_D2']:>11.5f} | {rec['diff_vs_friedman_D2']:>+10.3e} | "
            f"{rec['c_n']:>6.4f} | {d['n_struts']:>3} | {d['n_cables']:>3} | {d['rank']:>2}/{d['target_rank']:<4} | "
            f"{d['n_rattlers_or_passengers']:>3} | {d['n_unit_triangles']:>3} | {d['n_unit_triangles']/n:>5.2f} | "
            f"{rec['inactive_strut_gap']:>8.1e} | {rec['inactive_cable_gap']:>8.1e}"
        )

    out = {
        "run_timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
        "friedman_ref_D2": FRIEDMAN_D2,
        "total_elapsed_sec": round(time.time() - t0_all, 2),
        "results": {str(n): results[n] for n in sorted(results.keys())},
    }
    out_path = res_dir / "cycle05_probe_n21_40.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved Cycle 5 results to {out_path} in {out['total_elapsed_sec']}s.")


if __name__ == "__main__":
    main()
