"""Cycle 3 Diagnostic Probe & Record-Challenge Suite on Priority Slice n in {24, 30, 31, 32, 36, 37, 38, 41, 42}.

Anchored directly against Erich Friedman's live November 2026 table:
https://erich-friedman.github.io/packing/maxmin/

Tests:
1. Aggressive curved-shell / Reinhardt / multistart challenge against flat A2 records at n=31 (D^2=28) and n=42 (D^2=39).
2. Reconstruction and full tensegrity / stress / rattler anatomy of Jason Yang's n=37 (D^2 = csc^2(pi/18) = 33.1634374775...)
   plus its neighbors n=36, 38 (checking whether the bimodal {1, inf} law H8 holds at bulk scale!).
3. Tensegrity rank, Farkas maximum-support positive equilibrium stress, rattler clearance, unit-triangle density (tri/n),
   hull diametral coverage, and full E(2) congruence clustering across the entire priority slice.
"""
from __future__ import annotations

import json
import math
import time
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

FRIEDMAN_BEST_D2: dict[int, float] = {
    24: 14.0 + 4.0 * math.sqrt(3.0),        # 20.9282032303 (Audet et al. 2010)
    30: 26.879,                             # Audet et al. 2010
    31: 28.0,                               # Gianluca Costantino Aug 2026 (A2 disk)
    32: 29.22375,                           # Yanis Gomes Nov 2026
    36: 32.83385,                           # Yanis Gomes Nov 2026
    37: 1.0 / (math.sin(math.pi / 18.0) ** 2),  # 33.163437477526356 (Jason Yang Oct 2026)
    38: 35.26616,                           # Yanis Gomes Nov 2026
    41: 38.70712,                           # Matt Van Horn Nov 2026
    42: 39.0,                               # Matt Van Horn Nov 2026
}


def yang_n37_seed() -> np.ndarray:
    """Construct geometric seed matching Jason Yang's Oct 2026 n=37 (D6 symmetric: 1 + 6 + 12 + 18)."""
    R18 = 1.0 / (2.0 * math.sin(math.pi / 18.0))  # 2.8793852415718166
    p0 = np.zeros((1, 2))
    # Outer 18-gon: vertices at angles 10 deg + 20*k deg (so horizontal diameter at 0, 180 or shifted)
    # In mm37.png: horizontal diameter at 0 deg and 180 deg -> angles 20*k deg!
    outer = regular_ring(18, R18, phase=0.0)
    # Inner 6-gon: vertices at angles 60*k deg, radius 1.0!
    inner6 = regular_ring(6, 1.0, phase=0.0)
    # Middle 12-gon: D6-symmetric pairs near 60*k +- 15 deg (or +- 16..20 deg) at radius ~1.93
    ang12 = np.array([math.radians(60.0 * k + s) for k in range(6) for s in (-16.0, 16.0)])
    mid12 = np.column_stack([1.93 * np.cos(ang12), 1.93 * np.sin(ang12)])
    return np.vstack([p0, inner6, mid12, outer])


def build_seeds_large(n: int, rng: np.random.Generator, n_random: int, ref_37: np.ndarray | None = None) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(max(5.5, 1.15 * math.sqrt(n)))

    # 1. A2 lattice cuts + perturbed cuts (including Reuleaux-like triangular-rounded cuts!)
    shifts = [
        np.array([0.0, 0.0]),
        np.array([0.5, 0.0]),
        np.array([0.5, math.sqrt(3.0) / 6.0]),
        np.array([0.25, math.sqrt(3.0) / 12.0]),
        np.array([0.31, 0.17]),
    ]
    for idx, sh in enumerate(shifts):
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:n]].copy()
        seeds.append((f"a2_cut_{idx}", P))
        seeds.append((f"a2_pert_sm_{idx}", P + rng.normal(0.0, 0.06, size=P.shape)))
        seeds.append((f"a2_pert_lg_{idx}", P + rng.normal(0.0, 0.16, size=P.shape)))

    # 2. Concentric curved multi-shell seeds (critical for beating flat A2 at n=31, 42!)
    shell_presets: dict[int, list[tuple[int, ...]]] = {
        24: [(3, 9, 12), (1, 8, 15), (4, 8, 12), (2, 8, 14), (3, 7, 14)],
        30: [(4, 10, 16), (3, 11, 16), (5, 10, 15), (1, 6, 10, 13), (3, 10, 17)],
        31: [(1, 6, 10, 14), (1, 5, 10, 15), (1, 6, 11, 13), (4, 11, 16), (3, 11, 17), (5, 10, 16), (1, 5, 11, 14)],
        32: [(5, 10, 17), (4, 11, 17), (1, 6, 10, 15), (1, 5, 11, 15), (3, 12, 17)],
        36: [(1, 6, 12, 17), (1, 6, 11, 18), (1, 5, 12, 18), (6, 12, 18), (1, 7, 11, 17)],
        37: [(1, 6, 12, 18), (1, 7, 12, 17), (1, 6, 13, 17), (7, 12, 18), (1, 6, 11, 19)],
        38: [(1, 6, 12, 19), (1, 7, 12, 18), (2, 6, 12, 18), (1, 6, 13, 18), (7, 13, 18)],
        41: [(1, 6, 12, 22), (3, 9, 13, 16), (1, 7, 14, 19), (4, 10, 13, 14), (2, 8, 13, 18), (1, 6, 14, 20)],
        42: [(1, 6, 13, 22), (1, 7, 14, 20), (3, 9, 12, 18), (4, 10, 14, 14), (2, 8, 13, 19), (1, 6, 15, 20), (3, 9, 14, 16)],
    }
    for s_idx, rings in enumerate(shell_presets.get(n, [])):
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

    # 3. Special Yang n=37 seeds + neighbors n=36, 38
    if n == 37:
        y37 = yang_n37_seed()
        seeds.append(("yang_37_exact_seed", y37))
        for j in range(10):
            seeds.append((f"yang_37_pert_{j}", y37 + rng.normal(0.0, 0.05 + 0.02 * j, size=y37.shape)))
    if n == 36 and ref_37 is not None:
        # Delete representative vertices from ref_37
        for idx in range(0, 37, 2):
            Q = np.delete(ref_37, idx, axis=0)
            seeds.append((f"from37_del_{idx}", Q + rng.normal(0.0, 0.03, size=Q.shape)))
    if n == 38 and ref_37 is not None:
        rad = float(np.max(np.linalg.norm(ref_37, axis=1)))
        for j in range(14):
            ang = 2.0 * math.pi * j / 14.0
            r = rng.choice([0.2, 1.4, 2.3, rad * 1.02])
            extra = np.array([[r * math.cos(ang), r * math.sin(ang)]])
            seeds.append((f"from37_add_{j}", np.vstack([ref_37 + rng.normal(0.0, 0.04, size=ref_37.shape), extra])))

    # 4. Random disk starts + Vogel sunflower spirals (excellent curved boundary packing seeds!)
    R_init = 0.53 * math.sqrt(n)
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.50, 0.54, 0.58):
        idx = np.arange(n) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sunflower_{scale:.2f}", P))
        seeds.append((f"sunflower_pert_{scale:.2f}", P + rng.normal(0.0, 0.08, size=P.shape)))

    for j in range(n_random):
        u = rng.uniform(0.0, 1.0, size=n)
        th = rng.uniform(0.0, 2.0 * math.pi, size=n)
        r = R_init * np.sqrt(u)
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"rand_{j}", P))

    return seeds


def run_slice() -> None:
    t0_all = time.time()
    rng = np.random.default_rng(202611303)
    res_dir = Path(__file__).parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)

    # Order: do 37 BEFORE 36 and 38 so Yang's exact 37 can seed 36 & 38!
    order_n = [24, 31, 30, 32, 37, 36, 38, 42, 41]
    extra_effort = {31, 37, 42}
    ref_37: np.ndarray | None = None

    out: dict[str, Any] = {
        "run_timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
        "friedman_ref_D2": FRIEDMAN_BEST_D2,
        "results": {},
    }

    print(
        f"{'n':>2} | {'D^2_best':>13} | {'Friedman_D^2':>13} | {'diff_D2':>11} | "
        f"{'str':>3} | {'cab':>3} | {'rk/2n-3':>7} | {'supp/n':>6} | {'rat':>3} | {'cert':>4} | {'tri':>3} | {'sec':>5}"
    )
    print("-" * 124)

    for n in order_n:
        t0 = time.time()
        iu, ju = pair_indices(n)
        n_rand = 120 if n in extra_effort else 75
        n_pol = 22 if n in extra_effort else 14
        n_hops = 25 if n in extra_effort else 12

        seeds = build_seeds_large(n, rng, n_random=n_rand, ref_37=ref_37)
        pool: list[tuple[float, str, np.ndarray]] = []
        for name, P_seed in seeds:
            P1 = stage1_smooth(P_seed, iu, ju)
            _, D1 = normalize_unit_sep(P1)
            pool.append((D1, name, P1))

        pool.sort(key=lambda t: t[0])
        to_pol: list[tuple[str, np.ndarray]] = []
        seen_sigs: list[np.ndarray] = []
        for D1, name, P1 in pool:
            if name in ("yang_37_exact_seed", "a2_cut_0") or len(to_pol) < n_pol:
                sig = e2_distance_signature(P1)
                if name in ("yang_37_exact_seed", "a2_cut_0") or all(float(np.max(np.abs(sig - s))) > 2e-3 for s in seen_sigs):
                    to_pol.append((name, P1))
                    seen_sigs.append(sig)
            if len(to_pol) >= n_pol + 6:
                break

        polished: list[tuple[np.ndarray, float]] = []
        best_P: np.ndarray | None = None
        best_D = float("inf")
        best_seed = ""

        for name, P1 in to_pol:
            P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=400)
            polished.append((P2, D2))
            if D2 < best_D:
                best_D, best_P, best_seed = D2, P2, name

        assert best_P is not None
        best_P, best_D, hopped = basin_hop_refine(best_P, best_D, iu, ju, rng, n_hops=n_hops)
        polished.extend(hopped)

        if n == 37:
            ref_37 = best_P.copy()

        diag = analyze_tensegrity(best_P, best_D, active_tol=1e-6)
        clusters = cluster_e2_classes(polished, best_D, diam_tol=1e-6, sig_tol=2e-4)
        f_d2 = FRIEDMAN_BEST_D2[n]
        diff_d2 = best_D * best_D - f_d2
        elapsed = time.time() - t0

        print(
            f"{n:>2} | {best_D**2:>13.8f} | {f_d2:>13.8f} | {diff_d2:>+11.4e} | "
            f"{diag['n_struts']:>3} | {diag['n_cables']:>3} | {diag['rank']:>2}/{diag['target_rank']:<4} | "
            f"{diag['n_stressed_vertices']:>2}/{n:<3} | {diag['n_rattlers_or_passengers']:>3} | "
            f"{'Y' if diag['continuum_cert']['certified'] else 'N':>4} | {diag['n_unit_triangles']:>3} | {elapsed:>5.1f}"
        )

        out["results"][str(n)] = {
            "best_seed": best_seed,
            "friedman_D2": f_d2,
            "diff_vs_friedman_D2": diff_d2,
            "diagnostics": diag,
            "n_e2_clusters_near_opt": len(clusters),
            "best_coords": best_P.tolist(),
            "elapsed_sec": round(elapsed, 2),
        }

    out["total_elapsed_sec"] = round(time.time() - t0_all, 2)
    out_path = res_dir / "cycle03_probe_n24_42.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved Cycle 3 slice data to {out_path} in {out['total_elapsed_sec']}s.")


if __name__ == "__main__":
    run_slice()
