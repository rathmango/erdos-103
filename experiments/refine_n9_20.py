"""Cycle 2 Deep Refinement & Reverse-Cascade Stress Test for n = 9..20.

Loads results/cycle02_probe_n9_20.json, adds:
- Reverse-cascade seeds (deleting each single point from n+1 best configuration)
- Forward-cascade seeds (inserting a point into n-1 best configuration at grid/random locations)
- 350 random disk starts + 60 basin hops per n (extra 500 starts + 100 hops on n=11,16,18,19,20)
- Records best D, second-best distinct E(2) basin gap (D_2nd - D_best), full tensegrity/stress
  diagnostics, and exact coordinates for independent Opus 5.5 verification.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np

from probe_n9_20 import (
    analyze_tensegrity,
    basin_hop_refine,
    cluster_e2_classes,
    e2_distance_signature,
    fodor_n19_seed,
    generate_seeds,
    normalize_unit_sep,
    pair_indices,
    stage1_smooth,
    stage2_polish_slsqp,
)


def reverse_cascade_seeds(P_next: np.ndarray, rng: np.random.Generator) -> list[tuple[str, np.ndarray]]:
    """Delete each vertex i from an (n+1)-point configuration."""
    seeds: list[tuple[str, np.ndarray]] = []
    m = len(P_next)
    for i in range(m):
        Q = np.delete(P_next, i, axis=0)
        seeds.append((f"rev_del_{i}", Q))
        seeds.append((f"rev_del_pert_{i}", Q + rng.normal(0.0, 0.04, size=Q.shape)))
    return seeds


def run_refinement() -> None:
    t0_all = time.time()
    rng = np.random.default_rng(202611302)
    res_dir = Path(__file__).parent / "results"
    prev_data = json.loads((res_dir / "cycle02_probe_n9_20.json").read_text())

    best_by_n: dict[int, tuple[np.ndarray, float]] = {}
    for n_str, entry in prev_data["results"].items():
        n = int(n_str)
        P = np.array(entry["best_coords"], dtype=np.float64)
        Pn, Dn = normalize_unit_sep(P)
        best_by_n[n] = (Pn, Dn)

    # Also build a quick n=21 seed for reverse-cascade into n=20
    iu21, ju21 = pair_indices(21)
    best21_P, best21_D = None, float("inf")
    for name, Pseed in generate_seeds(21, rng, n_random=80, prev_best=best_by_n[20][0]):
        P1 = stage1_smooth(Pseed, iu21, ju21)
        _, D1 = normalize_unit_sep(P1)
        if D1 < best21_D:
            best21_D, best21_P = D1, P1
    assert best21_P is not None
    best21_P, best21_D, _ = stage2_polish_slsqp(best21_P, iu21, ju21, maxiter=450)
    best_by_n[21] = (best21_P, best21_D)
    print(f"Aux n=21 seed for reverse-cascade: D(21) <= {best21_D:.10f}\n")

    heavy_n = {11, 16, 18, 19, 20}
    out: dict[str, Any] = {
        "run_timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
        "aux_n21_D": best21_D,
        "results": {},
    }

    print(
        f"{'n':>2} | {'D_prev':>13} | {'D_new':>13} | {'deltaD':>11} | {'D^2':>13} | "
        f"{'str':>3} | {'cab':>3} | {'rk/2n-3':>7} | {'supp/n':>6} | {'cert':>4} | {'cls':>3} | {'gap2nd':>10} | {'sec':>5}"
    )
    print("-" * 130)

    # Sweep downward from 20 to 9 so improved (n+1) cascades cleanly into n!
    for n in range(20, 8, -1):
        t0 = time.time()
        iu, ju = pair_indices(n)
        P_prev, D_prev = best_by_n[n]
        n_rand = 400 if n in heavy_n else 220
        n_pol = 60 if n in heavy_n else 40
        n_hops = 70 if n in heavy_n else 35

        seeds: list[tuple[str, np.ndarray]] = [("prev_best", P_prev)]
        seeds.extend(reverse_cascade_seeds(best_by_n[n + 1][0], rng))
        seeds.extend(generate_seeds(n, rng, n_random=n_rand, prev_best=best_by_n[n - 1][0]))

        stage1_pool: list[tuple[float, str, np.ndarray]] = []
        for name, P_seed in seeds:
            if name == "prev_best":
                stage1_pool.append((D_prev, name, P_prev))
                continue
            P1 = stage1_smooth(P_seed, iu, ju)
            _, D1 = normalize_unit_sep(P1)
            stage1_pool.append((D1, name, P1))

        stage1_pool.sort(key=lambda t: t[0])

        to_polish: list[tuple[str, np.ndarray]] = []
        seen_sigs: list[np.ndarray] = []
        for D1, name, P1 in stage1_pool:
            if name in ("prev_best", "fodor_19_exact") or len(to_polish) < n_pol:
                sig = e2_distance_signature(P1)
                if name in ("prev_best", "fodor_19_exact") or all(float(np.max(np.abs(sig - s))) > 1e-3 for s in seen_sigs):
                    to_polish.append((name, P1))
                    seen_sigs.append(sig)
            if len(to_polish) >= n_pol + 12:
                break

        polished: list[tuple[np.ndarray, float]] = [(P_prev, D_prev)]
        best_P, best_D, best_seed = P_prev, D_prev, "prev_best"

        for name, P1 in to_polish:
            P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=500)
            polished.append((P2, D2))
            if D2 < best_D - 1e-13:
                best_D, best_P, best_seed = D2, P2, name

        best_P, best_D, hopped = basin_hop_refine(best_P, best_D, iu, ju, rng, n_hops=n_hops)
        polished.extend(hopped)
        best_by_n[n] = (best_P, best_D)

        # Cluster near-optimal solutions (within 1e-7) and also find the next distinct basin (>1e-7 worse)
        clusters = cluster_e2_classes(polished, best_D, diam_tol=1e-7, sig_tol=1e-4)
        best_sig = e2_distance_signature(best_P)
        second_basin_gap = float("inf")
        for P_c, D_c in sorted(polished, key=lambda t: t[1]):
            if D_c > best_D + 1e-7:
                sig_c = e2_distance_signature(P_c)
                if float(np.max(np.abs(sig_c - best_sig))) > 1e-3:
                    second_basin_gap = D_c - best_D
                    break

        diag = analyze_tensegrity(best_P, best_D)
        elapsed = time.time() - t0
        delta_D = best_D - D_prev

        gap_str = f"{second_basin_gap:.2e}" if math.isfinite(second_basin_gap) else "none"
        print(
            f"{n:>2} | {D_prev:>13.10f} | {best_D:>13.10f} | {delta_D:>11.3e} | {best_D**2:>13.9f} | "
            f"{diag['n_struts']:>3} | {diag['n_cables']:>3} | {diag['rank']:>2}/{diag['target_rank']:<4} | "
            f"{diag['n_stressed_vertices']:>2}/{n:<3} | {'Y' if diag['continuum_cert']['certified'] else 'N':>4} | "
            f"{len(clusters):>3} | {gap_str:>10} | {elapsed:>5.1f}"
        )

        top_clusters = []
        for idx_c, cl in enumerate(clusters[:5]):
            d_cl = analyze_tensegrity(cl["P"], cl["D"])
            top_clusters.append({
                "cluster_id": idx_c,
                "hits": cl["count"],
                "D": cl["D"],
                "D_sq": cl["D"] ** 2,
                "sqSum_unordered": d_cl["sqSum_unordered"],
                "n_struts": d_cl["n_struts"],
                "n_cables": d_cl["n_cables"],
                "rank": d_cl["rank"],
                "n_stressed_vertices": d_cl["n_stressed_vertices"],
                "continuum_certified": d_cl["continuum_cert"]["certified"],
                "coords": cl["P"].tolist(),
            })

        out["results"][str(n)] = {
            "best_seed": best_seed,
            "D_prev": D_prev,
            "delta_D": delta_D,
            "second_basin_gap": second_basin_gap if math.isfinite(second_basin_gap) else None,
            "diagnostics": diag,
            "n_e2_clusters_near_opt": len(clusters),
            "top_clusters": top_clusters,
            "best_coords": best_P.tolist(),
            "elapsed_sec": round(elapsed, 2),
        }

    out["total_elapsed_sec"] = round(time.time() - t0_all, 2)
    out_path = res_dir / "cycle02_refined_n9_20.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved refined Cycle 2 data to {out_path} in {out['total_elapsed_sec']}s.")


if __name__ == "__main__":
    run_refinement()
