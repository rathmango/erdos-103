"""Sealed Pure-A2 Loeschian Cliff Baseline Script for Cycle 16 H5 Audit.

Independently evaluates exact integer-norm A2 diameters across:
  1. 196 shifted circular disks (14 x 14 fundamental-domain grid + exact symmetry centers),
  2. Greedy diameter-endpoint peeling from oversized A2 disks (K = 12, 30),
  3. Rotated & shifted constant-width Reuleaux-3/5/7 gauge cuts (eps in {0.01, 0.025, 0.045}).

Produces experiments/results/cycle16_a2_baselines.json for the five pre-registered Cycle 16
uniform-depth cliffs n in {331, 506, 697, 902, 1057} (audited by Opus Phase 1).
"""
from __future__ import annotations

import json
import math
from decimal import Decimal, getcontext
from pathlib import Path
from typing import Any

import numpy as np

getcontext().prec = 50

THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
TARGETS = [331, 506, 697, 902, 1057]
OUT_PATH = Path("experiments/results/cycle16_a2_baselines.json")


def a2_int_grid(R: float) -> tuple[np.ndarray, np.ndarray]:
    """Integer (a, b) coordinates and Cartesian (x, y) of A2 lattice within radius R."""
    lim = int(math.ceil(R / (math.sqrt(3.0) / 2.0))) + 4
    ab_list = []
    xy_list = []
    r2_lim = (R + 2.0) ** 2
    s3_2 = math.sqrt(3.0) / 2.0
    for b in range(-lim, lim + 1):
        y = b * s3_2
        for a in range(-lim, lim + 1):
            x = a + 0.5 * b
            if x * x + y * y <= r2_lim:
                ab_list.append((a, b))
                xy_list.append((x, y))
    return np.array(ab_list, dtype=np.int64), np.array(xy_list, dtype=np.float64)


def exact_a2_diam_sq(ab: np.ndarray) -> int:
    """Exact Eisenstein integer norm max_{i,j} (da^2 + da*db + db^2)."""
    da = ab[:, 0:1] - ab[:, 0:1].T
    db = ab[:, 1:2] - ab[:, 1:2].T
    n2 = da * da + da * db + db * db
    return int(np.max(n2))


def greedy_peel(ab_init: np.ndarray, target_n: int) -> int:
    """Iteratively remove the vertex participating in the most maximal-distance pairs."""
    ab = ab_init.copy()
    while len(ab) > target_n:
        da = ab[:, 0:1] - ab[:, 0:1].T
        db = ab[:, 1:2] - ab[:, 1:2].T
        n2 = da * da + da * db + db * db
        mx = int(np.max(n2))
        deg = np.sum(n2 == mx, axis=1)
        # Tie-break by largest sum of top distances
        score = deg * 1e9 + np.sum(n2, axis=1)
        drop = int(np.argmax(score))
        ab = np.delete(ab, drop, axis=0)
    return exact_a2_diam_sq(ab)


def search_best_a2_for_n(n: int) -> dict[str, Any]:
    """Run all three heuristic pure-A2 searches and return the best exact integer-norm D^2."""
    R_est = 0.5 * THUE_COEFF * math.sqrt(n) + 3.5
    ab_grid, xy_grid = a2_int_grid(R_est)
    s3_2 = math.sqrt(3.0) / 2.0

    best_d2 = 10**18
    best_method = ""

    # 1. 196 shifted circular disks (14x14 grid + exact symmetry centers)
    centers: list[tuple[float, float]] = [
        (0.0, 0.0),
        (0.5, 0.0),
        (0.5, math.sqrt(3.0) / 6.0),
    ]
    for i in range(14):
        for j in range(14):
            u = i / 14.0
            v = j / 14.0
            centers.append((u + 0.5 * v, v * s3_2))

    top_disk_candidates: list[tuple[int, np.ndarray]] = []
    for cx, cy in centers:
        r2 = (xy_grid[:, 0] - cx) ** 2 + (xy_grid[:, 1] - cy) ** 2
        idx = np.argpartition(r2, n + 30)[: n + 30]
        idx = idx[np.argsort(r2[idx])]
        d2 = exact_a2_diam_sq(ab_grid[idx[:n]])
        if d2 < best_d2:
            best_d2 = d2
            best_method = f"disk({cx:.4f},{cy:.4f})"
        top_disk_candidates.append((d2, idx))

    # 2. Greedy diameter-endpoint peeling from top 8 disk starts (K = 12, 30)
    top_disk_candidates.sort(key=lambda t: t[0])
    seen_sets: set[tuple[int, int]] = set()
    for _, idx in top_disk_candidates[:8]:
        for K in (12, 30):
            key = (int(idx[0]), K)
            if key in seen_sets:
                continue
            seen_sets.add(key)
            d2 = greedy_peel(ab_grid[idx[: n + K]], n)
            if d2 < best_d2:
                best_d2 = d2
                best_method = f"peel(K={K})"

    # 3. Shifted & rotated Reuleaux-3/5/7 constant-width gauge cuts
    sym_centers = [(0.0, 0.0), (0.5, 0.0), (0.5, math.sqrt(3.0) / 6.0), (0.25, 0.25)]
    rots = [k * (math.pi / 18.0) for k in range(6)]
    for cx, cy in sym_centers:
        dx = xy_grid[:, 0] - cx
        dy = xy_grid[:, 1] - cy
        r = np.hypot(dx, dy)
        th = np.arctan2(dy, dx)
        for mh in (3, 5, 7):
            for eps in (0.01, 0.025, 0.045):
                for rot in rots:
                    score = r / (1.0 + eps * np.cos(mh * (th - rot)))
                    idx = np.argpartition(score, n)[:n]
                    d2 = exact_a2_diam_sq(ab_grid[idx])
                    if d2 < best_d2:
                        best_d2 = d2
                        best_method = f"reul(m={mh},eps={eps},rot={rot:.3f})"

    D_dec = Decimal(best_d2).sqrt()
    D_val = float(D_dec)
    c_n = THUE_COEFF * math.sqrt(n) - D_val
    return {
        "n": n,
        "D_A2_sq_exact": best_d2,
        "D_A2": D_val,
        "c_n_A2": c_n,
        "model_092_n_m1_6": 0.92 * (n ** (-1.0 / 6.0)),
        "best_method": best_method,
    }


def main() -> None:
    rows = []
    for n in TARGETS:
        row = search_best_a2_for_n(n)
        rows.append(row)
        print(
            f"n={n:4d} | D_A2^2={row['D_A2_sq_exact']:4d} | D_A2={row['D_A2']:.8f} | "
            f"c_n(A2)={row['c_n_A2']:+.5f} | 0.92*n^-1/6={row['model_092_n_m1_6']:.5f} | {row['best_method']}",
            flush=True,
        )
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_PATH, "w") as f:
        json.dump({"spec_id": "cycle16-h5-scaling-v2", "baselines": rows}, f, indent=2)
    print(f"Saved {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
