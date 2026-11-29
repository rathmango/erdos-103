"""Cycle 6 Out-of-Sample Empirical Discriminator: Complete Friedman's n = 43..50 Range.

Parallelized across 8 CPU workers using ProcessPoolExecutor.
Anchored directly against Erich Friedman's live November 2026 table:
https://erich-friedman.github.io/packing/maxmin/

Out-of-sample test between H1/H12 (2D Maxwell-isostatic jamming -> rat = 0 extinction:
predicts 0/8 or 1/8 rigid) and H8 (glassy KKT-minimal Species A survival: predicts 3/8-5/8 rigid).
Note: [43, 50] contains ZERO 1 + 3k(k+1) concentric 6k-shell integers (37 < 43..50 < 61).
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
from probe_n21_40 import inactive_gaps, load_known_optima

# Exact live November 2026 Erich Friedman benchmarks (https://erich-friedman.github.io/packing/maxmin/)
FRIEDMAN_D2: dict[int, float] = {
    43: 40.63406,
    44: 41.63370,
    45: 42.36644,
    46: 43.71614,
    47: 44.59452,
    48: 44.98168,
    49: 46.94482,
    50: 47.93329,
}

TARGET_NS: list[int] = [43, 44, 45, 46, 47, 48, 49, 50]

SHELL_PRESETS: dict[int, list[tuple[int, ...]]] = {
    43: [(1, 6, 12, 24), (1, 6, 13, 23), (1, 6, 12, 18, 6), (3, 9, 14, 17), (1, 7, 13, 22), (4, 10, 14, 15)],
    44: [(1, 6, 12, 25), (1, 6, 13, 24), (1, 6, 12, 18, 7), (2, 8, 14, 20), (3, 9, 15, 17), (4, 10, 15, 15)],
    45: [(1, 6, 12, 18, 8), (3, 9, 15, 18), (1, 6, 13, 25), (1, 7, 14, 23), (3, 9, 14, 19), (6, 12, 13, 14)],
    46: [(1, 6, 12, 18, 9), (1, 6, 14, 25), (3, 9, 15, 19), (2, 8, 14, 22), (4, 10, 15, 17), (1, 7, 14, 24)],
    47: [(1, 6, 12, 18, 10), (2, 8, 15, 22), (3, 9, 15, 20), (1, 7, 15, 24), (4, 10, 15, 18), (5, 11, 15, 16)],
    48: [(1, 6, 12, 18, 11), (3, 9, 15, 21), (6, 12, 15, 15), (3, 9, 16, 20), (4, 10, 16, 18), (1, 6, 13, 18, 10)],
    49: [(1, 6, 12, 18, 12), (1, 7, 13, 18, 10), (3, 9, 16, 21), (4, 10, 16, 19), (2, 8, 15, 24), (1, 6, 12, 19, 11)],
    50: [(1, 6, 12, 18, 13), (2, 7, 13, 18, 10), (3, 9, 16, 22), (4, 10, 16, 20), (5, 11, 16, 18), (1, 6, 13, 18, 12)],
}


def load_all_known_optima() -> dict[int, np.ndarray]:
    known = load_known_optima()
    res_dir = Path(__file__).parent / "results"
    c5 = res_dir / "cycle05_probe_n21_40.json"
    if c5.exists():
        data = json.loads(c5.read_text())
        for k, v in data.get("results", {}).items():
            if "best_coords" in v:
                known[int(k)] = np.array(v["best_coords"], dtype=np.float64)
    return known


def build_seeds_cycle6(
    n: int,
    rng: np.random.Generator,
    known: dict[int, np.ndarray],
    n_random: int,
) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(max(6.5, 1.20 * math.sqrt(n)))

    # 1. A2 lattice cuts (centered, shifted, Reuleaux-warped, and slightly thinned)
    shifts = [
        np.array([0.0, 0.0]),
        np.array([0.5, 0.0]),
        np.array([0.5, math.sqrt(3.0) / 6.0]),
        np.array([0.25, math.sqrt(3.0) / 12.0]),
        np.array([0.33, 0.19]),
        np.array([0.15, 0.42]),
        np.array([0.5, math.sqrt(3.0) / 2.0]),
    ]
    for idx, sh in enumerate(shifts):
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:n]].copy()
        seeds.append((f"a2_cut_{idx}", P))
        seeds.append((f"a2_pert_sm_{idx}", P + rng.normal(0.0, 0.05, size=P.shape)))
        seeds.append((f"a2_pert_md_{idx}", P + rng.normal(0.0, 0.14, size=P.shape)))
        ang = np.arctan2(P[:, 1], P[:, 0])
        r = np.linalg.norm(P, axis=1)
        for m_sym in (3, 5, 6):
            warp = 1.0 + 0.04 * np.cos(m_sym * ang)
            Pw = np.column_stack([r * warp * np.cos(ang), r * warp * np.sin(ang)])
            seeds.append((f"a2_warp{m_sym}_{idx}", Pw + rng.normal(0.0, 0.03, size=P.shape)))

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
                    cur_r = max(min_r, cur_r + (1.0 if r_i == 1 and rings[0] == 1 else 0.88))
                    ph = (math.pi / k) * (r_i % 2) if ph_mode == 1 else 0.0
                    parts.append(regular_ring(k, cur_r, phase=ph))
            P = np.vstack(parts)
            seeds.append((f"shells_{s_idx}_{ph_mode}", P + rng.normal(0.0, 0.03, size=P.shape)))

    # 3. Vogel sunflower spirals
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.48, 0.51, 0.54, 0.57):
        idx = np.arange(n) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sunflower_{scale:.2f}", P))
        seeds.append((f"sunflower_pert_{scale:.2f}", P + rng.normal(0.0, 0.09, size=P.shape)))

    # 4. Neighbor cross-seeding from known (n-1), (n+1), (n-2), (n+2)
    if (n - 1) in known:
        Pprev = known[n - 1]
        rad = float(np.max(np.linalg.norm(Pprev, axis=1)))
        for j in range(24):
            ang = 2.0 * math.pi * j / 24.0 + rng.uniform(-0.08, 0.08)
            r = rng.choice([0.1, 0.45 * rad, 0.78 * rad, 0.98 * rad, 1.06 * rad])
            extra = np.array([[r * math.cos(ang), r * math.sin(ang)]])
            seeds.append((f"from_{n-1}_add_{j}", np.vstack([Pprev + rng.normal(0.0, 0.03, size=Pprev.shape), extra])))
    if (n + 1) in known:
        Pnext = known[n + 1]
        step = max(1, (n + 1) // 24)
        for idx in range(0, n + 1, step):
            Q = np.delete(Pnext, idx, axis=0)
            seeds.append((f"from_{n+1}_del_{idx}", Q + rng.normal(0.0, 0.025, size=Q.shape)))
    if (n - 2) in known:
        Pprev2 = known[n - 2]
        rad = float(np.max(np.linalg.norm(Pprev2, axis=1)))
        for j in range(10):
            angs = rng.uniform(0.0, 2.0 * math.pi, size=2)
            rs = rng.uniform(0.3 * rad, 1.05 * rad, size=2)
            extra = np.column_stack([rs * np.cos(angs), rs * np.sin(angs)])
            seeds.append((f"from_{n-2}_add2_{j}", np.vstack([Pprev2 + rng.normal(0.0, 0.03, size=Pprev2.shape), extra])))

    # 5. Unbiased random disk starts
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

    seeds = build_seeds_cycle6(n, rng, known, n_random=n_random)
    pool: list[tuple[float, str, np.ndarray]] = []
    for name, P_seed in seeds:
        P1 = stage1_smooth(P_seed, iu, ju)
        _, D1 = normalize_unit_sep(P1)
        pool.append((D1, name, P1))

    pool.sort(key=lambda t: t[0])
    to_pol: list[tuple[str, np.ndarray]] = []
    seen_sigs: list[np.ndarray] = []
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
        P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=600)
        polished.append((P2, D2))
        if D2 < best_D:
            best_D, best_P, best_seed = D2, P2, name

    assert best_P is not None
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
        hops_here = n_hops if b_idx == 0 else max(12, n_hops // 2)
        Ph, Dh, hopped = basin_hop_refine(Pb, Db, iu, ju, rng, n_hops=hops_here)
        polished.extend(hopped)
        if Dh < best_D:
            best_D, best_P, best_seed = Dh, Ph, f"{best_seed}+hop{b_idx}"

    best_P, best_D, _ = stage2_polish_slsqp(best_P, iu, ju, maxiter=850)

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
    known = load_all_known_optima()
    print(f"Loaded {len(known)} known optima (max n={max(known.keys())})", flush=True)

    # Pass 1: Parallel unbiased search across n = 43..50 (8 workers)
    tasks = [
        (n, 2026113060 + idx * 1009, known, 220, 30, 40)
        for idx, n in enumerate(TARGET_NS)
    ]

    results: dict[int, dict[str, Any]] = {}
    print("\n=== PASS 1 (8-core parallel, n = 43..50) ===", flush=True)
    with ProcessPoolExecutor(max_workers=8) as ex:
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

    for n, rec in results.items():
        known[n] = np.array(rec["best_coords"], dtype=np.float64)

    # Pass 2: Cross-seeded deep retry for any n > 5e-4 above Friedman (and one extra pass for all > 1e-4)
    retry_ns = [n for n in TARGET_NS if results[n]["diff_vs_friedman_D2"] > 1e-4]
    if retry_ns:
        print(f"\n=== PASS 2 (cross-seeded deep retry for {retry_ns}) ===", flush=True)
        tasks2 = [
            (n, 2026129999 + idx * 2027, known, 320, 44, 65)
            for idx, n in enumerate(retry_ns)
        ]
        with ProcessPoolExecutor(max_workers=min(8, len(tasks2))) as ex:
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
                    known[n] = np.array(rec2["best_coords"], dtype=np.float64)
                else:
                    print(
                        f"[P2 SAME]     n={n:>2}: best remains {results[n]['D2_best']:.8f} "
                        f"(diff vs F={results[n]['diff_vs_friedman_D2']:+.3e})",
                        flush=True,
                    )

    # Pass 3: If any still > 5e-4 above Friedman after Pass 2, run one final neighbor-seeded sweep
    retry3 = [n for n in TARGET_NS if results[n]["diff_vs_friedman_D2"] > 5e-4]
    if retry3:
        print(f"\n=== PASS 3 (final heavy sweep for {retry3}) ===", flush=True)
        tasks3 = [
            (n, 2026137777 + idx * 3037, known, 400, 56, 80)
            for idx, n in enumerate(retry3)
        ]
        with ProcessPoolExecutor(max_workers=min(8, len(tasks3))) as ex:
            futs = {ex.submit(solve_one_n, t): t[0] for t in tasks3}
            for fut in as_completed(futs):
                n, rec3 = fut.result()
                if rec3["D2_best"] < results[n]["D2_best"] - 1e-11:
                    print(
                        f"[P3 IMPROVED] n={n:>2}: {results[n]['D2_best']:.8f} -> {rec3['D2_best']:.8f} "
                        f"(diff vs F={rec3['diff_vs_friedman_D2']:+.3e}, rat={rec3['diagnostics']['n_rattlers_or_passengers']})",
                        flush=True,
                    )
                    results[n] = rec3
                else:
                    print(
                        f"[P3 SAME]     n={n:>2}: best remains {results[n]['D2_best']:.8f} "
                        f"(diff vs F={results[n]['diff_vs_friedman_D2']:+.3e})",
                        flush=True,
                    )

    print("\n=== CYCLE 6 SUMMARY TABLE (n = 43..50) ===")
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
    out_path = res_dir / "cycle06_probe_n43_50.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved Cycle 6 results to {out_path} in {out['total_elapsed_sec']}s.", flush=True)


if __name__ == "__main__":
    main()
