"""Cycle 9 Step 4B: n +- 1 Cross-Seeded Hardening & Lock-In Sweep on n = 51..62.

Loads the post-Cycle-8 Opus-audited best configurations for n = 51..62 (plus n = 50 if present),
generates deletion (n+1 -> n), insertion (n-1 -> n), and adversarial perturbation seeds,
screens in parallel across 8 workers, polishes the best distinct basins via SLSQP,
and Krawczyk-certifies at 90 digits any improved record.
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
    analyze_tensegrity,
    basin_hop_refine,
    e2_distance_signature,
    normalize_unit_sep,
    pair_indices,
    stage1_smooth,
    stage2_polish_slsqp,
)
from probe_n51_62 import certify_core_mpmath


def deletion_seeds(P_plus: np.ndarray, k_max: int = 24) -> list[tuple[str, np.ndarray]]:
    """Delete individual vertices from an (n+1)-point packing (ordered by radius descending & interior)."""
    m = len(P_plus)
    c = P_plus.mean(axis=0)
    r = np.linalg.norm(P_plus - c, axis=1)
    # Pick outer-shell vertices + evenly spaced interior indices
    order = np.argsort(-r)
    chosen = list(order[: min(16, m)])
    step = max(1, m // 8)
    for idx in range(0, m, step):
        if idx not in chosen and len(chosen) < k_max:
            chosen.append(idx)
    out = []
    for idx in chosen[:k_max]:
        Q = np.delete(P_plus, idx, axis=0)
        out.append((f"del_{idx}", Q))
    return out


def insertion_seeds(P_minus: np.ndarray, rng: np.random.Generator, k_max: int = 24) -> list[tuple[str, np.ndarray]]:
    """Insert one vertex into an (n-1)-point packing at high-clearance grid/boundary candidates."""
    c = P_minus.mean(axis=0)
    P0 = P_minus - c
    R = float(np.max(np.linalg.norm(P0, axis=1)))
    # Sample dense candidate disk and pick largest-nearest-neighbor points
    u = rng.uniform(0.0, 1.0, size=2500)
    th = rng.uniform(0.0, 2.0 * math.pi, size=2500)
    pts = np.column_stack([(R * 1.04) * np.sqrt(u) * np.cos(th), (R * 1.04) * np.sqrt(u) * np.sin(th)])
    d2 = np.sum((pts[:, None, :] - P0[None, :, :]) ** 2, axis=2)
    min_d = np.sqrt(np.min(d2, axis=1))
    order = np.argsort(-min_d)
    picked: list[np.ndarray] = []
    for idx in order:
        cand = pts[idx]
        if all(np.linalg.norm(cand - q) > 0.45 for q in picked):
            picked.append(cand)
            if len(picked) >= k_max:
                break
    return [(f"ins_{i}", np.vstack([P0, q])) for i, q in enumerate(picked)]


def worker_stage1(args: tuple[int, str, np.ndarray]) -> dict[str, Any]:
    n, name, P = args
    iu, ju = pair_indices(n)
    P1 = stage1_smooth(P, iu, ju)
    P1, D1 = normalize_unit_sep(P1)
    return {"name": name, "D1_sq": D1 * D1, "P1": P1}


def worker_stage2(args: tuple[int, str, np.ndarray]) -> dict[str, Any]:
    n, name, P1 = args
    iu, ju = pair_indices(n)
    P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=550)
    return {"name": name, "D": D2, "D2": D2 * D2, "P": P2}


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(2026095162)
    res_dir = Path(__file__).parent / "results"
    c8_path = res_dir / "cycle08_probe_n51_62.json"
    c8 = json.loads(c8_path.read_text())

    best_map: dict[int, np.ndarray] = {}
    best_d2: dict[int, float] = {}
    orig_d2: dict[int, float] = {}
    for k_str, row in c8["results"].items():
        n = int(k_str)
        best_map[n] = np.array(row["best_coords"], dtype=np.float64)
        best_d2[n] = float(row["D2_best"])
        orig_d2[n] = float(row["D2_best"])

    # Also load n = 50 from cycle07 if available
    c7_path = res_dir / "cycle07_probe_n41_50.json"
    if c7_path.exists():
        c7 = json.loads(c7_path.read_text())
        r7 = c7.get("results", {})
        if isinstance(r7, dict) and "50" in r7 and "best_coords" in r7["50"]:
            best_map[50] = np.array(r7["50"]["best_coords"], dtype=np.float64)

    summary_rows: list[dict[str, Any]] = []
    improved_any = False
    print("=== CYCLE 9 n +- 1 CROSS-SEEDED LOCK-IN SWEEP (n = 51..62) ===", flush=True)

    with ProcessPoolExecutor(max_workers=8) as ex:
        for n in range(51, 63):
            seeds: list[tuple[str, np.ndarray]] = []
            if (n + 1) in best_map:
                seeds.extend(deletion_seeds(best_map[n + 1], k_max=22))
            if (n - 1) in best_map:
                seeds.extend(insertion_seeds(best_map[n - 1], rng, k_max=22))
            # Perturbed kicks of current best
            Pcur = best_map[n]
            for j, sig in enumerate([0.04, 0.08, 0.12, 0.18, 0.25, 0.35, 0.08, 0.15]):
                seeds.append((f"kick_{j}", Pcur + rng.normal(0.0, sig, size=Pcur.shape)))

            futs1 = [ex.submit(worker_stage1, (n, nm, P)) for nm, P in seeds]
            s1 = [f.result() for f in as_completed(futs1)]
            s1.sort(key=lambda r: r["D1_sq"])

            to_pol: list[tuple[str, np.ndarray]] = []
            seen: list[np.ndarray] = []
            for r in s1:
                sig = e2_distance_signature(r["P1"])
                if len(to_pol) < 16 and all(float(np.max(np.abs(sig - s))) > 2e-3 for s in seen):
                    to_pol.append((r["name"], r["P1"]))
                    seen.append(sig)

            futs2 = [ex.submit(worker_stage2, (n, nm, P1)) for nm, P1 in to_pol]
            s2 = [f.result() for f in as_completed(futs2)]
            s2.sort(key=lambda r: r["D2"])
            top = s2[0]
            delta = top["D2"] - best_d2[n]
            status = "LOCKED"
            cert_info: dict[str, Any] = {}
            new_coords = None
            if delta < -1e-7:
                iu, ju = pair_indices(n)
                P_ref, D_ref, _ = basin_hop_refine(top["P"], top["D"], iu, ju, rng, n_hops=6)
                P_ref, D_ref, _ = stage2_polish_slsqp(P_ref, iu, ju, maxiter=700)
                if D_ref * D_ref < best_d2[n] - 1e-7:
                    improved_any = True
                    status = "IMPROVED!!"
                    delta = D_ref * D_ref - best_d2[n]
                    best_map[n] = P_ref
                    best_d2[n] = D_ref * D_ref
                    new_coords = P_ref.tolist()
                    diag = analyze_tensegrity(P_ref, D_ref, active_tol=1e-6)
                    pock = analyze_pockets(n, P_ref)
                    cert = certify_core_mpmath(P_ref, active_tol=1e-5, dps=90)
                    cert_info = {"diagnostics": diag, "pocket_audit": pock, "krawczyk_90dp": cert}

            print(
                f"  n={n:2d}: old D^2={orig_d2[n]:11.7f} | "
                f"sweep D^2={best_d2[n] if status == 'IMPROVED!!' else top['D2']:11.7f} "
                f"(Δ={delta:+.3e}, seed={top['name']:>8}) | {status}",
                flush=True,
            )
            summary_rows.append(
                {
                    "n": n,
                    "old_D2": float(orig_d2[n]),
                    "best_sweep_D2": float(best_d2[n] if status == "IMPROVED!!" else top["D2"]),
                    "delta_D2": float(delta),
                    "best_sweep_seed": top["name"],
                    "improved": status == "IMPROVED!!",
                    "n_seeds_stage1": len(seeds),
                    "n_polished_stage2": len(to_pol),
                    "new_coords": new_coords,
                    "cert_info": cert_info,
                }
            )

    out = {
        "improved_any": improved_any,
        "elapsed_sec": round(time.time() - t0, 2),
        "results": summary_rows,
    }
    out_path = res_dir / "cycle09_lockin_n51_62.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved {out_path} in {out['elapsed_sec']}s (improved_any={improved_any})", flush=True)


if __name__ == "__main__":
    main()
