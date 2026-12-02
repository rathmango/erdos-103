#!/usr/bin/env python3
"""
Cycle 22 Track 2 — Vacancy-Relocation Surgery (Arm A), Exact D6 Closed-Shell
Symmetry Breaking (Arm B1), and Calibrated All-Shift A2 Cliff Scaling (Arm B2).

Spec ID: cycle22-vacancy-d6-cliff-v2 (docs/specs/cycle22_vacancy_d6_cliff_spec.md)

Strict Compliance Guards:
  - Single-threaded BLAS/OMP/HiGHS pinned before numpy/scipy import (T2-N6).
  - Strict resolved-basename allowlist in `open_tracked(path)` (T2-N11, R1).
  - Runtime N_CONFIRM ban on every target integer and key (`confirm_peeks = 1`).
  - Zero int64 squared distances: exact 3-limb base-2^20 all-pairs oracle at Q = 2^40
    with runtime |delta| < 2^52 assertion + 200-pair exact Fraction cross-check (T2-B1).
  - Exact Cycle 19 `run_stage1_v4` strict open half-plane LP peeling + multi-tolerance
    (1e-8, 1e-7, 1e-6) robustness + persisted exact active-set baseline regression (T2-B3).
  - `--smoke-test` runs strictly on exposed C15 n=127 a2_disk_0, synthetic n=151, and
    n in [120, 151] grid228 timing probe, writing ZERO files (T2-N1, R-N4).
"""

from __future__ import annotations

import os

# Pin deterministic single-thread BLAS/OMP BEFORE importing numpy/scipy (Spec §0.3, T2-N6)
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import argparse
from concurrent.futures import ProcessPoolExecutor
import datetime
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple
import warnings

import mpmath as mp
import numpy as np
from scipy import linalg, optimize, sparse, spatial

warnings.filterwarnings(
    "ignore",
    message=r"Unrecognized options detected:.*HiGHS verbatim.*",
)

# ---------------------------------------------------------------------------
# Constants, Provenance, Holdout Guards (Spec §0, §2, §3, §4, R1)
# ---------------------------------------------------------------------------

SPEC_ID = "cycle22-vacancy-d6-cliff-v2"
REPO_ROOT = Path(__file__).resolve().parent.parent
SPEC_PATH = REPO_ROOT / "docs" / "specs" / "cycle22_vacancy_d6_cliff_spec.md"
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
OUT_JSON = RESULTS_DIR / "cycle22_vacancy_d6_cliff.json"
OUT_COORDS_GZ = RESULTS_DIR / "cycle22_vacancy_d6_cliff_coords.json.gz"

N_CONFIRM = frozenset({247, 264, 364, 384, 499, 517, 690, 704, 913, 928})
CONFIRM_PEEKS_GUARD = 1

ALLOWLIST_SEALED = frozenset({"cycle20_u8_highprec_coords.json.gz"})
ALLOWLIST_SMOKE = frozenset({"cycle15_sltp_pilot.json"})
ALLOWED_C20_KEYS = frozenset({"C15_n217_a2_reul3_1", "C16_n697_a2_disk_02"})

# Audited hard-coded baselines & calibration references (Spec §0.2, §3.1, §4.3, R1)
C_BASE_217 = 0.36919551451036866
C_BASE_697 = 0.28967495341391931
C_REF_506 = 0.24847077629849      # Cycle 18 kick_2 exact brute force
C_REF_697 = 0.28967495341391931   # Cycle 20 c2 exact

Q_DYADIC = 1 << 40
LIMB_BITS = 20
LIMB_MASK = (1 << LIMB_BITS) - 1
DELTA_LIMIT = 1 << 52

SIMPLEX_ITER_LIMIT = 50000
IPM_ITER_LIMIT = 500
STAGE1_ESCAPE_THRESH = 1e-9
TOL_PRIMARY = 1e-7
MULTI_TOLS = (1e-8, 1e-7, 1e-6)
STAGE2_SVD_GAP_MIN = 1e6
STAGE2_BOX = 1.0
STAGE2_TAU_SIGMA = 1e-6
SYMMETRY_TOL = 1e-5

ARM_A_IMP = 1e-5
ARM_A_GUARD = 1e-7
ARM_B1_GAP = 1e-4

SQRT3 = math.sqrt(3.0)
SQRT3_HALF = SQRT3 / 2.0

_OPENED_INPUTS: List[Dict[str, Any]] = []


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def git_head_sha() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True
        ).strip()
        return out
    except Exception:
        return "unknown"


def assert_not_n_confirm(n: int, context: str = "") -> None:
    assert int(n) not in N_CONFIRM, f"HOLDOUT VIOLATION: n={n} in N_CONFIRM ({context})"


def open_tracked(path: Path, mode_smoke: bool, keys_accessed: Sequence[str]) -> Any:
    """Strict allowlisted file opener logging provenance to meta.opened_inputs (T2-N11, R1)."""
    resolved = path.resolve()
    base = resolved.name
    assert "cycle19" not in base.lower(), f"FORBIDDEN cycle19 access: {resolved}"
    allow = ALLOWLIST_SMOKE if mode_smoke else ALLOWLIST_SEALED
    assert base in allow, f"File {base!r} not in allowlist {sorted(allow)}"
    if not mode_smoke and base == "cycle20_u8_highprec_coords.json.gz":
        for k in keys_accessed:
            assert k in ALLOWED_C20_KEYS, f"Disallowed C20 key {k!r}"
    for k in keys_accessed:
        for nc in N_CONFIRM:
            assert f"n{nc}_" not in str(k) and str(k) != str(nc), (
                f"HOLDOUT KEY VIOLATION: {k!r} touches N_CONFIRM {nc}"
            )
    raw_bytes = resolved.read_bytes()
    _OPENED_INPUTS.append({
        "path": str(resolved.relative_to(REPO_ROOT)) if resolved.is_relative_to(REPO_ROOT) else str(base),
        "basename": base,
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "keys_accessed": list(keys_accessed),
    })
    if base.endswith(".gz"):
        return json.loads(gzip.decompress(raw_bytes).decode("utf-8"))
    return json.loads(raw_bytes.decode("utf-8"))


# ---------------------------------------------------------------------------
# Exact 3-Limb Base-2^20 All-Pairs Dyadic-Integer Oracle (Spec §2.1, T2-B1)
# ---------------------------------------------------------------------------

def exact_dyadic_oracle(
    P: np.ndarray,
    Q: int = Q_DYADIC,
    n_frac_checks: int = 200,
    block_size: int = 128,
) -> Dict[str, Any]:
    """
    Overflow-free exact all-pairs oracle at Q = 2^40.
    Uses 3-limb base-2^20 exact uint64 split (NO int64 squared distances!) with
    explicit runtime assertion max(|dx|, |dy|) < 2^52, exact Python big-int final
    min/max evaluation, and mandatory 200-pair exact Fraction cross-check.
    """
    P_arr = np.asarray(P, dtype=np.float64)
    n = int(P_arr.shape[0])
    assert n >= 2 and P_arr.shape == (n, 2)
    assert np.all(np.isfinite(P_arr)), "Non-finite coordinates in oracle"

    # Quantize to exact Python big integers
    xs = [int(round(float(P_arr[i, 0]) * Q)) for i in range(n)]
    ys = [int(round(float(P_arr[i, 1]) * Q)) for i in range(n)]

    max_abs_coord = max(max(abs(x) for x in xs), max(abs(y) for y in ys))
    assert max_abs_coord < (DELTA_LIMIT // 2), (
        f"Coordinate magnitude {max_abs_coord} risks |delta| >= 2^52"
    )

    # Safe int64 storage of *coordinates only* (strictly < 2^51 << 2^63); squared distances NEVER use int64!
    xa = np.array(xs, dtype=np.int64)
    ya = np.array(ys, dtype=np.int64)

    best_min_key: Optional[Tuple[int, int, int]] = None
    best_min_pair: Tuple[int, int] = (0, 1)
    best_max_key: Optional[Tuple[int, int, int]] = None
    best_max_pair: Tuple[int, int] = (0, 1)

    mask_u64 = np.uint64(LIMB_MASK)
    shift20 = np.uint64(20)
    shift40 = np.uint64(40)

    for i0 in range(0, n, block_size):
        i1 = min(n, i0 + block_size)
        if i0 >= n - 1:
            break
        # Columns j > i0
        dx_raw = np.abs(xa[i0:i1, None] - xa[None, i0 + 1:])
        dy_raw = np.abs(ya[i0:i1, None] - ya[None, i0 + 1:])
        max_d_blk = max(int(dx_raw.max()), int(dy_raw.max()))
        assert max_d_blk < DELTA_LIMIT, f"Delta overflow bound violated: {max_d_blk} >= 2^52"

        ux = dx_raw.astype(np.uint64)
        uy = dy_raw.astype(np.uint64)

        x0 = ux & mask_u64
        x1 = (ux >> shift20) & mask_u64
        x2 = ux >> shift40
        y0 = uy & mask_u64
        y1 = (uy >> shift20) & mask_u64
        y2 = uy >> shift40

        # Each term strictly < 2^43 << 2^64 (zero uint64 wraparound!)
        s0 = x0 * x0 + y0 * y0
        s1 = np.uint64(2) * (x0 * x1 + y0 * y1)
        s2 = x1 * x1 + np.uint64(2) * (x0 * x2) + y1 * y1 + np.uint64(2) * (y0 * y2)
        s3 = np.uint64(2) * (x1 * x2 + y1 * y2)
        s4 = x2 * x2 + y2 * y2

        L0 = s0 & mask_u64
        t1 = s1 + (s0 >> shift20)
        L1 = t1 & mask_u64
        t2 = s2 + (t1 >> shift20)
        L2 = t2 & mask_u64
        t3 = s3 + (t2 >> shift20)
        L3 = t3 & mask_u64
        L4 = s4 + (t3 >> shift20)

        hi = L4
        mid = (L3 << shift20) | L2
        lo = (L1 << shift20) | L0

        # Upper-triangle mask: global_j = (i0 + 1 + col) > (i0 + row) <=> col >= row
        rows_idx = np.arange(i1 - i0)[:, None]
        cols_idx = np.arange(n - (i0 + 1))[None, :]
        valid = cols_idx >= rows_idx
        if not np.any(valid):
            continue

        # Exact lexicographic minimum on valid entries
        hi_v = hi[valid]
        mid_v = mid[valid]
        lo_v = lo[valid]
        v_rows, v_cols = np.nonzero(valid)

        hmin = int(hi_v.min())
        m_mask = hi_v == np.uint64(hmin)
        mmin = int(mid_v[m_mask].min())
        l_mask = m_mask & (mid_v == np.uint64(mmin))
        lmin = int(lo_v[l_mask].min())
        k_min = (hmin, mmin, lmin)
        if best_min_key is None or k_min < best_min_key:
            idx_min = int(np.flatnonzero(l_mask & (lo_v == np.uint64(lmin)))[0])
            best_min_key = k_min
            best_min_pair = (i0 + int(v_rows[idx_min]), i0 + 1 + int(v_cols[idx_min]))

        hmax = int(hi_v.max())
        M_mask = hi_v == np.uint64(hmax)
        mmax = int(mid_v[M_mask].max())
        L_mask = M_mask & (mid_v == np.uint64(mmax))
        lmax = int(lo_v[L_mask].max())
        k_max = (hmax, mmax, lmax)
        if best_max_key is None or k_max > best_max_key:
            idx_max = int(np.flatnonzero(L_mask & (lo_v == np.uint64(lmax)))[0])
            best_max_key = k_max
            best_max_pair = (i0 + int(v_rows[idx_max]), i0 + 1 + int(v_cols[idx_max]))

    assert best_min_key is not None and best_max_key is not None
    i_min, j_min = best_min_pair
    i_max, j_max = best_max_pair
    min_d2_int = (xs[i_min] - xs[j_min]) ** 2 + (ys[i_min] - ys[j_min]) ** 2
    max_d2_int = (xs[i_max] - xs[j_max]) ** 2 + (ys[i_max] - ys[j_max]) ** 2
    recon_min = (best_min_key[0] << 80) + (best_min_key[1] << 40) + best_min_key[2]
    recon_max = (best_max_key[0] << 80) + (best_max_key[1] << 40) + best_max_key[2]
    assert min_d2_int == recon_min, f"Limb mismatch min: {min_d2_int} != {recon_min}"
    assert max_d2_int == recon_max, f"Limb mismatch max: {max_d2_int} != {recon_max}"
    assert min_d2_int > 0, "Degenerate duplicate quantized points (min_d2_int == 0)"

    # Mandatory 200-pair deterministic Fraction cross-check (T2-B1)
    total_pairs = n * (n - 1) // 2
    check_pairs: List[Tuple[int, int]] = [best_min_pair, best_max_pair]
    seen = {best_min_pair, best_max_pair}
    step = max(1, total_pairs // max(1, n_frac_checks - 2))
    # Map linear upper-triangle index deterministically to (i, j)
    def unrank_pair(k_idx: int) -> Tuple[int, int]:
        # Solve i*(2n - 1 - i)/2 <= k_idx
        b = 2 * n - 1
        disc = b * b - 8 * k_idx
        i = (b - math.isqrt(disc)) // 2
        while i * (2 * n - 1 - i) // 2 > k_idx:
            i -= 1
        while (i + 1) * (2 * n - 2 - i) // 2 <= k_idx:
            i += 1
        j = i + 1 + (k_idx - i * (2 * n - 1 - i) // 2)
        return i, j

    k_cur = 0
    while len(check_pairs) < min(n_frac_checks, total_pairs) and k_cur < total_pairs:
        pr = unrank_pair(k_cur)
        if pr not in seen:
            seen.add(pr)
            check_pairs.append(pr)
        k_cur += step
    if len(check_pairs) < min(n_frac_checks, total_pairs):
        for k_fill in range(total_pairs):
            pr = unrank_pair(k_fill)
            if pr not in seen:
                seen.add(pr)
                check_pairs.append(pr)
                if len(check_pairs) >= min(n_frac_checks, total_pairs):
                    break

    Q2 = Q * Q
    for ci, cj in check_pairs:
        fx = Fraction(xs[ci] - xs[cj], Q)
        fy = Fraction(ys[ci] - ys[cj], Q)
        f_d2 = fx * fx + fy * fy
        i_d2 = (xs[ci] - xs[cj]) ** 2 + (ys[ci] - ys[cj]) ** 2
        assert f_d2 == Fraction(i_d2, Q2), f"Fraction discrepancy at ({ci},{cj})"
        assert min_d2_int <= i_d2 <= max_d2_int, (
            f"Bounds violated at ({ci},{cj}): {i_d2} not in [{min_d2_int}, {max_d2_int}]"
        )

    # 50-digit mpmath evaluation of D_ratio and c_exact
    with mp.workdps(50):
        d_ratio_mp = mp.sqrt(mp.mpf(max_d2_int) / mp.mpf(min_d2_int))
        area_term = mp.sqrt(mp.mpf(2) * mp.sqrt(mp.mpf(3)) / mp.pi * mp.mpf(n))
        c_exact_mp = area_term - d_ratio_mp
        min_d_mp = mp.sqrt(mp.mpf(min_d2_int))
        d_ratio_f = float(d_ratio_mp)
        c_exact_f = float(c_exact_mp)
        d_ratio_str = mp.nstr(d_ratio_mp, 30)
        c_exact_str = mp.nstr(c_exact_mp, 30)
        inv_min_d = float(mp.mpf(1) / min_d_mp)

    P_norm = np.empty((n, 2), dtype=np.float64)
    for i in range(n):
        P_norm[i, 0] = xs[i] * inv_min_d
        P_norm[i, 1] = ys[i] * inv_min_d

    return {
        "n": n,
        "Q": Q,
        "xs_int": xs,
        "ys_int": ys,
        "min_d2_int": min_d2_int,
        "max_d2_int": max_d2_int,
        "argmin_pair": [i_min, j_min],
        "argmax_pair": [i_max, j_max],
        "D_ratio": d_ratio_f,
        "D_ratio_str": d_ratio_str,
        "c_exact": c_exact_f,
        "c_exact_str": c_exact_str,
        "P_norm": P_norm,
        "frac_checks_passed": len(check_pairs),
    }


def exact_c_from_bigints(xs: List[int], ys: List[int]) -> Dict[str, Any]:
    """Exact high-precision D_ratio, c_exact, and normalized float64 coords for Q = 10^85 baselines."""
    n = len(xs)
    # Use float64 coordinates (scaled) ONLY to narrow extreme pair candidates, then verify
    # all-pairs brute force for n <= 700 (700*699/2 = 244k pairs takes ~0.12s in Python!).
    min_d2: Optional[int] = None
    max_d2 = -1
    for i in range(n):
        xi, yi = xs[i], ys[i]
        for j in range(i + 1, n):
            dx = xi - xs[j]
            dy = yi - ys[j]
            d2 = dx * dx + dy * dy
            if min_d2 is None or d2 < min_d2:
                min_d2 = d2
            if d2 > max_d2:
                max_d2 = d2
    assert min_d2 is not None and min_d2 > 0
    with mp.workdps(60):
        d_ratio_mp = mp.sqrt(mp.mpf(max_d2) / mp.mpf(min_d2))
        c_exact_mp = mp.sqrt(mp.mpf(2) * mp.sqrt(mp.mpf(3)) / mp.pi * mp.mpf(n)) - d_ratio_mp
        min_d_mp = mp.sqrt(mp.mpf(min_d2))
        P_norm = np.empty((n, 2), dtype=np.float64)
        for i in range(n):
            P_norm[i, 0] = float(mp.mpf(xs[i]) / min_d_mp)
            P_norm[i, 1] = float(mp.mpf(ys[i]) / min_d_mp)
        return {
            "n": n,
            "min_d2_int": min_d2,
            "max_d2_int": max_d2,
            "D_ratio": float(d_ratio_mp),
            "c_exact": float(c_exact_mp),
            "c_exact_str": mp.nstr(c_exact_mp, 30),
            "P_norm": P_norm,
        }


# ---------------------------------------------------------------------------
# Exact Python Big-Int 2D Convex Hull & Rattler Partition (Spec §2.2, T2-N12)
# ---------------------------------------------------------------------------

def exact_int_convex_hull_indices(xs: List[int], ys: List[int]) -> List[int]:
    """Strict extreme vertices of (xs[i], ys[i]) via exact Python big-int Andrew monotone chain."""
    n = len(xs)
    if n <= 1:
        return list(range(n))
    pts = sorted(range(n), key=lambda i: (xs[i], ys[i]))

    def cross(o: int, a: int, b: int) -> int:
        return (xs[a] - xs[o]) * (ys[b] - ys[o]) - (ys[a] - ys[o]) * (xs[b] - xs[o])

    lower: List[int] = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper: List[int] = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    return hull


def exact_int_hull_partition(
    xs: List[int], ys: List[int], query_indices: Sequence[int]
) -> Dict[str, Any]:
    """Partitions query_indices into exact (extreme_hull, frontier_non_extreme, strict_interior)."""
    hull = exact_int_convex_hull_indices(xs, ys)
    hull_set = set(hull)
    m = len(hull)
    ext_list: List[int] = []
    front_list: List[int] = []
    int_list: List[int] = []

    for idx in sorted(query_indices):
        if idx in hull_set:
            ext_list.append(int(idx))
            continue
        xi, yi = xs[idx], ys[idx]
        on_edge = False
        if m >= 2:
            for k in range(m):
                a = hull[k]
                b = hull[(k + 1) % m]
                xa, ya = xs[a], ys[a]
                xb, yb = xs[b], ys[b]
                if (xb - xa) * (yi - ya) - (yb - ya) * (xi - xa) == 0:
                    if min(xa, xb) <= xi <= max(xa, xb) and min(ya, yb) <= yi <= max(ya, yb):
                        on_edge = True
                        break
        if on_edge:
            front_list.append(int(idx))
        else:
            int_list.append(int(idx))

    return {
        "n_extreme_total": m,
        "extreme_hull": ext_list,
        "frontier_non_extreme": front_list,
        "strict_interior": int_list,
        "counts": {
            "extreme_hull": len(ext_list),
            "frontier_non_extreme": len(front_list),
            "strict_interior": len(int_list),
        },
    }


# ---------------------------------------------------------------------------
# Deterministic HiGHS LP Wrapper (Spec §0.3, T2-N6, R-N5)
# ---------------------------------------------------------------------------

def solve_lp_deterministic(
    c: np.ndarray,
    A_ub=None,
    b_ub=None,
    A_eq=None,
    b_eq=None,
    bounds=None,
    extra_opts: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """
    Deterministic 3-step HiGHS LP solver with pinned threads=1 and fixed iteration
    limits (NO wall-clock time_limit truncation on gate-feeding runs).
    """
    base = dict(extra_opts) if extra_opts else {}
    attempts = [
        ("highs-ds", {**base, "threads": 1, "simplex_iteration_limit": SIMPLEX_ITER_LIMIT}),
        ("highs-ipm", {**base, "threads": 1, "ipm_iteration_limit": IPM_ITER_LIMIT}),
        (
            "highs-ds-nopresolve",
            {**base, "threads": 1, "presolve": False, "simplex_iteration_limit": SIMPLEX_ITER_LIMIT},
        ),
    ]
    statuses: List[Optional[int]] = []
    last_res = None
    for idx, (label, opts) in enumerate(attempts):
        method = "highs-ipm" if label == "highs-ipm" else "highs-ds"
        try:
            res = optimize.linprog(
                c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                bounds=bounds, method=method, options=opts,
            )
            last_res = res
            statuses.append(int(res.status))
            if res.success and res.x is not None:
                return {
                    "res": res,
                    "outcome": "ok",
                    "method": label,
                    "fallback_used": idx > 0,
                    "statuses": statuses,
                }
        except Exception:
            last_res = None
            statuses.append(None)

    all_infeas = len(statuses) == 3 and all(st == 2 for st in statuses)
    return {
        "res": last_res,
        "outcome": "infeasible_all_solvers" if all_infeas else "solver_unknown",
        "method": "infeasible_all_solvers" if all_infeas else "solver_unknown",
        "fallback_used": True,
        "statuses": statuses,
    }


# ---------------------------------------------------------------------------
# Active Graph, Exact Cycle-19 Stage-1 Peeling, Stage-2 Diagnostics, O(2) Sym
# ---------------------------------------------------------------------------

def build_active_graph_from_pairs(
    pts: np.ndarray,
    strut_pairs: Sequence[Sequence[int]],
    cable_pairs: Sequence[Sequence[int]],
) -> Dict[str, Any]:
    n = int(pts.shape[0])
    struts: List[Tuple[int, int, float, float, float]] = []
    for pair in strut_pairs:
        i, j = int(pair[0]), int(pair[1])
        dx = float(pts[i, 0] - pts[j, 0])
        dy = float(pts[i, 1] - pts[j, 1])
        d = math.hypot(dx, dy)
        struts.append((i, j, dx / d, dy / d, d))
    cables: List[Tuple[int, int, float, float, float]] = []
    for pair in cable_pairs:
        i, j = int(pair[0]), int(pair[1])
        dx = float(pts[i, 0] - pts[j, 0])
        dy = float(pts[i, 1] - pts[j, 1])
        d = math.hypot(dx, dy)
        cables.append((i, j, dx / d, dy / d, d))
    return {"n": n, "struts": struts, "cables": cables}


def build_active_graph_tol(pts: np.ndarray, tol: float = TOL_PRIMARY) -> Dict[str, Any]:
    n = int(pts.shape[0])
    iu, ju = np.triu_indices(n, k=1)
    diff = pts[iu] - pts[ju]
    dists = np.hypot(diff[:, 0], diff[:, 1])
    min_d = float(np.min(dists))
    max_d = float(np.max(dists))
    s_idx = np.flatnonzero(dists <= min_d + tol)
    c_idx = np.flatnonzero(dists >= max_d - tol)

    struts: List[Tuple[int, int, float, float, float]] = []
    for idx in s_idx:
        i, j = int(iu[idx]), int(ju[idx])
        d = float(dists[idx])
        struts.append((i, j, float(diff[idx, 0] / d), float(diff[idx, 1] / d), d))
    cables: List[Tuple[int, int, float, float, float]] = []
    for idx in c_idx:
        i, j = int(iu[idx]), int(ju[idx])
        d = float(dists[idx])
        cables.append((i, j, float(diff[idx, 0] / d), float(diff[idx, 1] / d), d))

    # Compute exact minimum inactive gaps above tol
    s_inact = dists[dists > min_d + tol] - min_d
    c_inact = max_d - dists[dists < max_d - tol]
    min_s_gap = float(np.min(s_inact)) if len(s_inact) > 0 else None
    min_c_gap = float(np.min(c_inact)) if len(c_inact) > 0 else None

    return {
        "n": n,
        "min_d": min_d,
        "max_d": max_d,
        "tol": tol,
        "struts": struts,
        "cables": cables,
        "min_inactive_strut_gap": min_s_gap,
        "min_inactive_cable_gap": min_c_gap,
    }


def run_stage1_v4(graph: Dict[str, Any]) -> Dict[str, Any]:
    """Exact replica of Cycle 19 `run_stage1_v4` strict open half-plane LP peeling (T2-B3)."""
    n = int(graph["n"])
    struts = graph["struts"]
    cables = graph["cables"]

    active = set(range(n))
    rounds: List[int] = []
    solver_unknown = False
    fallback_used = False

    c_obj = np.array([0.0, 0.0, -1.0], dtype=np.float64)
    bounds = [(-1.0, 1.0), (-1.0, 1.0), (0.0, 1.0)]

    while True:
        inc: Dict[int, List[Tuple[float, float]]] = {i: [] for i in active}
        for i, j, ux, uy, _ in struts:
            if i in active and j in active:
                inc[i].append((-ux, -uy))
                inc[j].append((ux, uy))
        for i, j, ux, uy, _ in cables:
            if i in active and j in active:
                inc[i].append((ux, uy))
                inc[j].append((-ux, -uy))

        to_peel: List[int] = []
        for i in sorted(active):
            rows = inc[i]
            if not rows:
                to_peel.append(i)
                continue
            m = len(rows)
            A_ub = np.empty((m, 3), dtype=np.float64)
            for r_idx, (ax, ay) in enumerate(rows):
                A_ub[r_idx, 0] = ax
                A_ub[r_idx, 1] = ay
                A_ub[r_idx, 2] = 1.0
            b_ub = np.zeros(m, dtype=np.float64)
            lp = solve_lp_deterministic(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
            if lp["fallback_used"]:
                fallback_used = True
            if lp["outcome"] != "ok":
                solver_unknown = True
                break
            delta_star = float(lp["res"].x[2])
            if delta_star > STAGE1_ESCAPE_THRESH:
                to_peel.append(i)

        if solver_unknown or not to_peel:
            break
        rounds.append(len(to_peel))
        for i in to_peel:
            active.remove(i)

    s1_sorted = sorted(active)
    rattlers = sorted(set(range(n)) - active)
    return {
        "status": "solver_unknown" if solver_unknown else "ok",
        "S1": s1_sorted,
        "rattlers": rattlers,
        "n_S1": len(s1_sorted),
        "n_stage1_rattlers": len(rattlers),
        "stage1_rounds": rounds,
        "fallback_used": fallback_used,
    }


def run_stage1_multitol(P_norm: np.ndarray, tols: Sequence[float] = MULTI_TOLS) -> Dict[str, Any]:
    """Multi-tolerance Stage-1 peeling & strict PASS robustness check (T2-B3)."""
    by_tol: Dict[str, Any] = {}
    all_ok = True
    all_zero = True
    for tol in tols:
        g = build_active_graph_tol(P_norm, tol=tol)
        s1 = run_stage1_v4(g)
        key = f"{tol:.0e}"
        by_tol[key] = {
            "status": s1["status"],
            "n_S1": s1["n_S1"],
            "n_stage1_rattlers": s1["n_stage1_rattlers"],
            "rattlers": s1["rattlers"],
            "n_struts": len(g["struts"]),
            "n_cables": len(g["cables"]),
            "min_inactive_strut_gap": g["min_inactive_strut_gap"],
            "min_inactive_cable_gap": g["min_inactive_cable_gap"],
        }
        if s1["status"] != "ok":
            all_ok = False
        if s1["n_stage1_rattlers"] != 0:
            all_zero = False
    return {
        "by_tol": by_tol,
        "n_rat_1e8": by_tol["1e-08"]["n_stage1_rattlers"] if "1e-08" in by_tol else None,
        "n_rat_1e7": by_tol["1e-07"]["n_stage1_rattlers"] if "1e-07" in by_tol else None,
        "n_rat_1e6": by_tol["1e-06"]["n_stage1_rattlers"] if "1e-06" in by_tol else None,
        "zero_rattler_robust": bool(all_ok and all_zero and len(tols) == 3),
    }


def run_stage2_diag(
    P_norm: np.ndarray,
    tol: float = TOL_PRIMARY,
    s1_verts: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """
    Stage-2 float rigidity diagnostic ([E], Spec §2.3, T2-N4):
      - Bilateral core rigidity matrix M_core SVD rank via spectral gap >= 1e6.
      - Unilateral E+ check via HiGHS LP at box = 1.0 (highs-ds + highs-ipm cross-check).
    """
    g = build_active_graph_tol(P_norm, tol=tol)
    if s1_verts is None:
        s1_res = run_stage1_v4(g)
        if s1_res["status"] != "ok":
            return {"stage2_status": "solver_unknown", "reason": "stage1_failed"}
        s1_verts = s1_res["S1"]

    k = len(s1_verts)
    if k < 3:
        return {"stage2_status": "degenerate_core", "k": k}
    loc = {v: idx for idx, v in enumerate(s1_verts)}

    edges: List[Tuple[int, int, float, float, float]] = []
    for i, j, ux, uy, _ in g["struts"]:
        if i in loc and j in loc:
            edges.append((loc[i], loc[j], ux, uy, 1.0))
    for i, j, ux, uy, _ in g["cables"]:
        if i in loc and j in loc:
            edges.append((loc[i], loc[j], ux, uy, -1.0))
    m = len(edges)
    if m == 0:
        return {"stage2_status": "no_core_edges", "k": k}

    rows = np.empty(4 * m, dtype=np.int32)
    cols = np.empty(4 * m, dtype=np.int32)
    vals = np.empty(4 * m, dtype=np.float64)
    for e_idx, (li, lj, ux, uy, sgn) in enumerate(edges):
        # neg_G v <= 0 <=> sgn * <u_ij, v_i - v_j> >= 0
        s = -sgn
        base = 4 * e_idx
        rows[base : base + 4] = e_idx
        cols[base] = 2 * li
        vals[base] = s * ux
        cols[base + 1] = 2 * li + 1
        vals[base + 1] = s * uy
        cols[base + 2] = 2 * lj
        vals[base + 2] = -s * ux
        cols[base + 3] = 2 * lj + 1
        vals[base + 3] = -s * uy
    neg_G = sparse.csc_matrix((vals, (rows, cols)), shape=(m, 2 * k))

    # SVD spectral-gap rank check (Spec §2.3)
    # Full bilateral rank is 2k - 3; 0-indexed singular values:
    # index 2k - 4 is sigma_{2k-3}, index 2k - 3 is sigma_{2k-2}.
    M_dense = neg_G.toarray()
    sv = linalg.svdvals(M_dense)
    expected_rank = 2 * k - 3
    if len(sv) >= expected_rank + 1:
        s_crit = float(sv[expected_rank - 1])
        s_next = float(sv[expected_rank])
        svd_gap = s_crit / max(s_next, 1e-300)
        svd_full_rank = bool(s_crit > 1e-10 and svd_gap >= STAGE2_SVD_GAP_MIN)
    else:
        s_crit = float(sv[-1]) if len(sv) else 0.0
        s_next = 0.0
        svd_gap = 0.0
        svd_full_rank = False

    # Unilateral E+ check at box = 1.0 via BOTH highs-ds and highs-ipm cross-check
    # max sum(sigma_e) s.t. neg_G v + sigma <= 0, v in [-1, 1]^{2k}, sigma in [0, 1]^m
    c_obj = np.zeros(2 * k + m, dtype=np.float64)
    c_obj[2 * k :] = -1.0
    A_ub = sparse.hstack([neg_G, sparse.eye(m, format="csc")], format="csc")
    b_ub = np.zeros(m, dtype=np.float64)
    bounds = [(-STAGE2_BOX, STAGE2_BOX)] * (2 * k) + [(0.0, 1.0)] * m

    ds_ok = False
    ipm_ok = False
    n_eplus_ds: Optional[int] = None
    n_eplus_ipm: Optional[int] = None
    try:
        res_ds = optimize.linprog(
            c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds",
            options={"threads": 1, "simplex_iteration_limit": SIMPLEX_ITER_LIMIT},
        )
        if res_ds.success and res_ds.x is not None:
            ds_ok = True
            n_eplus_ds = int(np.sum(res_ds.x[2 * k :] > STAGE2_TAU_SIGMA))
    except Exception:
        pass
    try:
        res_ipm = optimize.linprog(
            c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ipm",
            options={"threads": 1, "ipm_iteration_limit": IPM_ITER_LIMIT},
        )
        if res_ipm.success and res_ipm.x is not None:
            ipm_ok = True
            n_eplus_ipm = int(np.sum(res_ipm.x[2 * k :] > STAGE2_TAU_SIGMA))
    except Exception:
        pass

    if not (ds_ok and ipm_ok):
        status = "solver_unknown"
        e_plus_empty = False
    else:
        status = "ok"
        e_plus_empty = (n_eplus_ds == 0) and (n_eplus_ipm == 0)

    return {
        "stage2_status": status,
        "tol": tol,
        "k": k,
        "m_core_edges": m,
        "expected_rank": expected_rank,
        "sigma_2k_minus_3": s_crit,
        "sigma_2k_minus_2": s_next,
        "svd_gap": svd_gap,
        "svd_full_rank": svd_full_rank,
        "n_eplus_ds": n_eplus_ds,
        "n_eplus_ipm": n_eplus_ipm,
        "e_plus_empty": e_plus_empty,
    }


def approx_o2_symmetry_order(P_norm: np.ndarray, tol: float = SYMMETRY_TOL) -> int:
    """
    Approximate O(2) symmetry order |G_tol(A)| ([E], Spec §2.3, T2-N3):
    centroid-radius signature + candidate rigid-map nearest-neighbor bijection check.
    """
    pts = np.asarray(P_norm, dtype=np.float64)
    n = int(pts.shape[0])
    if n <= 1:
        return 1
    mu = pts.mean(axis=0)
    Q = pts - mu
    radii = np.hypot(Q[:, 0], Q[:, 1])
    pos = np.flatnonzero(radii > 1e-4)
    if len(pos) == 0:
        return 1
    r_min = float(np.min(radii[pos]))
    shell = pos[np.abs(radii[pos] - r_min) <= max(1e-4, 10.0 * tol)]
    if len(shell) == 0:
        return 1

    tree = spatial.cKDTree(Q)
    p0 = Q[int(shell[0])]
    ang0 = math.atan2(float(p0[1]), float(p0[0]))

    mats: List[np.ndarray] = []

    def try_mat(M: np.ndarray) -> None:
        for prev in mats:
            if float(np.max(np.abs(M - prev))) < 1e-4:
                return
        mapped = Q @ M.T
        dists, idxs = tree.query(mapped, k=1)
        if float(np.max(dists)) <= tol and len(set(int(x) for x in idxs)) == n:
            mats.append(M)

    for idx in shell:
        q = Q[int(idx)]
        ang_q = math.atan2(float(q[1]), float(q[0]))
        # Rotation sending ang0 -> ang_q
        dth = ang_q - ang0
        c, s = math.cos(dth), math.sin(dth)
        try_mat(np.array([[c, -s], [s, c]], dtype=np.float64))
        # Reflection sending ang0 -> ang_q (reflection axis at (ang0 + ang_q)/2)
        phi = ang0 + ang_q
        cf, sf = math.cos(phi), math.sin(phi)
        try_mat(np.array([[cf, sf], [sf, -cf]], dtype=np.float64))

    return max(1, len(mats))


# ---------------------------------------------------------------------------
# Unconstrained & D6-Equivariant SLTP + L-BFGS-B Active-Set Polish
# ---------------------------------------------------------------------------

def pairwise_d2_ratio_fast(P: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> Tuple[np.ndarray, float, float, float]:
    diff = P[iu] - P[ju]
    d2 = diff[:, 0] * diff[:, 0] + diff[:, 1] * diff[:, 1]
    min_d2 = float(np.min(d2))
    max_d2 = float(np.max(d2))
    min_d = math.sqrt(max(min_d2, 0.0))
    max_d = math.sqrt(max(max_d2, 0.0))
    ratio = max_d / min_d if min_d > 0.0 else 1e9
    return d2, min_d, max_d, ratio


def normalize_unit_sep(P: np.ndarray) -> np.ndarray:
    P = np.asarray(P, dtype=np.float64) - np.mean(P, axis=0)
    n = len(P)
    iu, ju = np.triu_indices(n, k=1)
    _, min_d, _, _ = pairwise_d2_ratio_fast(P, iu, ju)
    if min_d > 0.0:
        P = P / min_d
    return P


def run_sltp_unconstrained(
    P0: np.ndarray,
    max_iter: int,
    band: float = 0.08,
    r0: float = 0.08,
    r_min: float = 1e-11,
) -> Dict[str, Any]:
    """Deterministic unconstrained SLTP trust-region LP optimizer (Spec §0.3, §3.2, §4.3)."""
    P = normalize_unit_sep(P0)
    n = len(P)
    iu, ju = np.triu_indices(n, k=1)
    d2, min_d, max_d, ratio = pairwise_d2_ratio_fast(P, iu, ju)
    ratio_init = ratio

    i0 = int(np.argmin(P[:, 0] ** 2 + P[:, 1] ** 2))
    i1 = int(np.argmax((P[:, 0] - P[i0, 0]) ** 2 + (P[:, 1] - P[i0, 1]) ** 2))

    r = r0
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    stop_reason = "max_iter"
    iters_run = 0

    n_vars = 2 * n + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    for it in range(max_iter):
        iters_run = it + 1
        if r < r_min:
            stop_reason = "r_below_r_min"
            break

        D = max_d
        D2 = D * D
        cur_band = max(band, 4.0 * r)
        s_idx = np.flatnonzero(d2 <= (1.0 + cur_band) ** 2)
        c_idx = np.flatnonzero(d2 >= max(0.0, D - cur_band) ** 2)
        ns = len(s_idx)
        nc = len(c_idx)
        n_rows = ns + nc
        nnz = 4 * ns + 5 * nc

        rows = np.empty(nnz, dtype=np.int32)
        cols = np.empty(nnz, dtype=np.int32)
        vals = np.empty(nnz, dtype=np.float64)
        b_ub = np.empty(n_rows, dtype=np.float64)

        pos = 0
        if ns > 0:
            si = iu[s_idx]
            sj = ju[s_idx]
            sd = P[si] - P[sj]
            r_ids = np.arange(ns, dtype=np.int32)
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si; vals[pos : pos + ns] = -2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si + 1; vals[pos : pos + ns] = -2.0 * sd[:, 1]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj; vals[pos : pos + ns] = 2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj + 1; vals[pos : pos + ns] = 2.0 * sd[:, 1]; pos += ns
            b_ub[:ns] = d2[s_idx] - 1.0

        if nc > 0:
            ci = iu[c_idx]
            cj = ju[c_idx]
            cd = P[ci] - P[cj]
            r_ids = np.arange(ns, ns + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci; vals[pos : pos + nc] = 2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci + 1; vals[pos : pos + nc] = 2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj; vals[pos : pos + nc] = -2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj + 1; vals[pos : pos + nc] = -2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * n; vals[pos : pos + nc] = -1.0; pos += nc
            b_ub[ns:] = D2 - d2[c_idx]

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(n_rows, n_vars))
        dv = P[i1] - P[i0]
        A_eq = sparse.csc_matrix(
            (np.array([1.0, 1.0, -dv[1], dv[0]], dtype=np.float64),
             (np.array([0, 1, 2, 2], dtype=np.int32),
              np.array([2 * i0, 2 * i0 + 1, 2 * i1, 2 * i1 + 1], dtype=np.int32))),
            shape=(3, n_vars),
        )
        b_eq = np.zeros(3, dtype=np.float64)
        bounds = [(-r, r)] * (2 * n) + [(None, 0.0)]

        lp = solve_lp_deterministic(
            c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds,
            extra_opts={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
        )
        if lp["outcome"] != "ok":
            n_lp_fail += 1
            r *= 0.5
            continue

        tau = float(lp["res"].x[2 * n])
        pred = -tau
        if pred <= 1e-14:
            if r <= 1e-9:
                stop_reason = "pred_zero_converged"
                break
            r *= 0.5
            n_rejected += 1
            continue

        delta = lp["res"].x[: 2 * n].reshape((n, 2))
        P_cand = P + delta
        _, min_d_c, _, ratio_c = pairwise_d2_ratio_fast(P_cand, iu, ju)
        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            P = P_cand / min_d_c
            P = P - P.mean(axis=0)
            d2, min_d, max_d, ratio = pairwise_d2_ratio_fast(P, iu, ju)
            n_accepted += 1
            if rho > 0.75:
                r = min(r0, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            n_rejected += 1
            r *= 0.5

    return {
        "P": P,
        "ratio_init": ratio_init,
        "ratio_final": ratio,
        "iters_run": iters_run,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "stop_reason": stop_reason,
    }


def lbfgs_active_polish(
    P0: np.ndarray,
    max_eval: int,
    lift_matrix: Optional[sparse.csc_matrix] = None,
    theta0: Optional[np.ndarray] = None,
) -> np.ndarray:
    """
    Active-set smooth L-BFGS-B polish (`maxfun = max_eval`), strictly monotonic:
    returns the better of pre-polish vs post-polish ratio diameter.
    Works in both unconstrained coordinates (`lift_matrix=None`) and exact D6 DOF
    space (`lift_matrix != None`).
    """
    P_start = normalize_unit_sep(P0) if lift_matrix is None else np.asarray(P0, dtype=np.float64)
    n = len(P_start)
    iu, ju = np.triu_indices(n, k=1)
    d2_0, _, max_d_0, best_ratio = pairwise_d2_ratio_fast(P_start, iu, ju)
    best_P = P_start.copy()

    # Near-active band fixed around current active set
    s_mask = d2_0 <= (1.0 + 0.03) ** 2
    c_mask = d2_0 >= max(0.0, max_d_0 - 0.03) ** 2
    si, sj = iu[s_mask], ju[s_mask]
    ci, cj = iu[c_mask], ju[c_mask]
    if len(si) == 0 or len(ci) == 0:
        return best_P

    beta = 200.0
    x0 = theta0.copy() if (lift_matrix is not None and theta0 is not None) else P_start.ravel().copy()

    def fun_and_grad(x: np.ndarray) -> Tuple[float, np.ndarray]:
        nonlocal best_ratio, best_P
        P = (lift_matrix @ x).reshape((n, 2)) if lift_matrix is not None else x.reshape((n, 2))
        sd = P[si] - P[sj]
        sd2 = sd[:, 0] * sd[:, 0] + sd[:, 1] * sd[:, 1]
        cd = P[ci] - P[cj]
        cd2 = cd[:, 0] * cd[:, 0] + cd[:, 1] * cd[:, 1]

        # Smooth max of cable d2 and smooth min of strut d2 via log-sum-exp
        c_max = float(np.max(cd2))
        ec = np.exp(beta * (cd2 - c_max))
        sc = float(np.sum(ec))
        smax_c = c_max + math.log(sc) / beta
        wc = ec / sc

        s_min = float(np.min(sd2))
        es = np.exp(-beta * (sd2 - s_min))
        ss = float(np.sum(es))
        smin_s = s_min - math.log(ss) / beta
        ws = es / ss

        # Ratio objective: smax_c / max(smin_s, 1e-6)
        denom = max(smin_s, 1e-6)
        val = smax_c / denom

        # Track exact global improvement
        _, min_d_cur, _, ratio_cur = pairwise_d2_ratio_fast(P, iu, ju)
        if ratio_cur < best_ratio:
            best_ratio = ratio_cur
            best_P = (P / min_d_cur).copy()

        gP = np.zeros((n, 2), dtype=np.float64)
        # d(smax_c)/dP = 2 * wc * cd
        coeff_c = (2.0 / denom) * wc
        np.add.at(gP, ci, coeff_c[:, None] * cd)
        np.add.at(gP, cj, -coeff_c[:, None] * cd)
        # d(-smax_c/denom^2 * smin_s)/dP
        coeff_s = (-2.0 * smax_c / (denom * denom)) * ws
        np.add.at(gP, si, coeff_s[:, None] * sd)
        np.add.at(gP, sj, -coeff_s[:, None] * sd)

        g_flat = gP.ravel()
        if lift_matrix is not None:
            return val, np.asarray(lift_matrix.T @ g_flat, dtype=np.float64)
        return val, g_flat

    try:
        optimize.minimize(
            fun_and_grad,
            x0,
            method="L-BFGS-B",
            jac=True,
            options={"maxfun": max_eval, "maxiter": max_eval, "ftol": 1e-15, "gtol": 1e-12},
        )
    except Exception:
        pass
    return best_P


# ---------------------------------------------------------------------------
# Exact D6 Group, Reachable Origin-Shell Enumeration, & D6-Equivariant SLTP
# ---------------------------------------------------------------------------

def d6_integer_orbit(a: int, b: int) -> List[Tuple[int, int]]:
    """Exact 12-element D6 orbit in A2 integer coordinates (R-N1)."""
    pts: Set[Tuple[int, int]] = set()
    cur = (a, b)
    for _ in range(6):
        pts.add(cur)
        # Reflection across 0-degree axis (e1): (a, b) -> (a + b, -b)
        pts.add((cur[0] + cur[1], -cur[1]))
        # 60-degree rotation: (a, b) -> (-b, a + b)
        cur = (-cur[1], cur[0] + cur[1])
    return sorted(pts)


def d6_float_matrices() -> List[np.ndarray]:
    mats: List[np.ndarray] = []
    for k in range(6):
        th = k * math.pi / 3.0
        c, s = math.cos(th), math.sin(th)
        R = np.array([[c, -s], [s, c]], dtype=np.float64)
        mats.append(R)
        mats.append(R @ np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.float64))
    return mats


def a2_int_to_xy(a: int, b: int) -> Tuple[float, float]:
    return (float(a) + 0.5 * float(b), SQRT3_HALF * float(b))


def enumerate_d6_shells(q_max_bound: int = 620) -> Dict[int, List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]]:
    """
    Groups all A2 integer sites with q = a^2 + a*b + b^2 <= q_max_bound into exact
    D6 orbits per shell q, sorted deterministically by (orbit_size_asc, canonical_rep) (R-N1).
    """
    r_lim = math.isqrt(4 * q_max_bound // 3) + 3
    by_q: Dict[int, Set[Tuple[int, int]]] = {}
    for a in range(-r_lim, r_lim + 1):
        for b in range(-r_lim, r_lim + 1):
            q = a * a + a * b + b * b
            if q <= q_max_bound:
                by_q.setdefault(q, set()).add((a, b))

    shells: Dict[int, List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]] = {}
    for q in sorted(by_q.keys()):
        remaining = set(by_q[q])
        orbits: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = []
        while remaining:
            seed = min(remaining)
            orb = d6_integer_orbit(seed[0], seed[1])
            for pt in orb:
                remaining.discard(pt)
            # Canonical representative in fundamental wedge: a >= 0, b >= 0, b <= a
            wedge_reps = [(u, v) for (u, v) in orb if u >= 0 and v >= 0 and v <= u]
            rep = min(wedge_reps) if wedge_reps else min(orb)
            orbits.append((len(orb), rep, orb))
        orbits.sort(key=lambda item: (item[0], item[1]))
        shells[q] = orbits
    return shells


def build_d6_origin_cut(
    n: int,
    shells: Dict[int, List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]],
) -> Optional[Dict[str, Any]]:
    """
    Checks whether `n` is exact D6-minimal-shell reachable (Spec §4.1, T2-B4).
    If reachable, deterministically constructs the exact D6-invariant lattice set
    and exact defect c_n^{D6_origin} = sqrt(2*sqrt(3)/pi * n) - 2*sqrt(q_max).
    """
    cum = 0
    selected_orbits: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = []
    for q in sorted(shells.keys()):
        orbs = shells[q]
        shell_sz = sum(o[0] for o in orbs)
        if cum + shell_sz < n:
            selected_orbits.extend(orbs)
            cum += shell_sz
            continue
        rem = n - cum
        if rem == 0:
            # Should not happen since previous shell would have matched
            break
        if rem % 6 != 0:
            return None
        size6 = [o for o in orbs if o[0] == 6]
        size12 = [o for o in orbs if o[0] == 12]
        chosen_outer: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = []
        if rem % 12 == 6:
            if not size6:
                return None
            chosen_outer.append(size6[0])
            rem -= 6
            extra_size6 = size6[1:]
        else:
            extra_size6 = size6
        # Fill remaining multiple of 12 using deterministic (orbit_size_asc, rep) order:
        # pairs of size-6 orbits first if any remain, then size-12 orbits by canonical rep.
        need12 = rem // 12
        avail_pairs6 = len(extra_size6) // 2
        use_pairs6 = min(need12, avail_pairs6)
        for p_idx in range(use_pairs6):
            chosen_outer.append(extra_size6[2 * p_idx])
            chosen_outer.append(extra_size6[2 * p_idx + 1])
        need12 -= use_pairs6
        if need12 > len(size12):
            return None
        chosen_outer.extend(size12[:need12])
        all_orbs = selected_orbits + chosen_outer
        pts_int = [pt for o in all_orbs for pt in o[2]]
        assert len(pts_int) == n
        with mp.workdps(50):
            c_d6 = float(
                mp.sqrt(mp.mpf(2) * mp.sqrt(mp.mpf(3)) / mp.pi * mp.mpf(n))
                - mp.mpf(2) * mp.sqrt(mp.mpf(q))
            )
        return {
            "n": n,
            "q_max": q,
            "c_d6_origin": c_d6,
            "orbits": all_orbs,
            "pts_int": pts_int,
        }
    return None


def build_d6_lift_parameterization(
    orbits: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]
) -> Dict[str, Any]:
    """
    Constructs exact D6 fundamental-wedge DOF parameterization:
      - origin (0, 0) [size 1]: 0 DOF (fixed at 0)
      - 0-deg axis (a > 0, b = 0) [size 6]: 1 DOF r along (1, 0), lifted by 6 rotations
      - 30-deg axis (a = b > 0) [size 6]: 1 DOF r along (sqrt(3)/2, 1/2), lifted by 6 rotations
      - generic wedge (0 < b < a) [size 12]: 2 DOF (x, y), lifted by all 12 D6 matrices
    Returns (L_sparse, theta0, P0, dof_types).
    """
    mats12 = d6_float_matrices()
    rots6 = [mats12[2 * k] for k in range(6)]
    u_axis0 = np.array([1.0, 0.0], dtype=np.float64)
    u_axis30 = np.array([SQRT3_HALF, 0.5], dtype=np.float64)

    n = sum(o[0] for o in orbits)
    theta_list: List[float] = []
    dof_types: List[str] = []
    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []

    p_idx = 0
    for sz, (a, b), _ in orbits:
        if sz == 1:
            assert a == 0 and b == 0
            p_idx += 1
        elif sz == 6:
            x0, y0 = a2_int_to_xy(a, b)
            r0 = math.hypot(x0, y0)
            col = len(theta_list)
            theta_list.append(r0)
            if b == 0:
                u = u_axis0
                dof_types.append("axis0")
            else:
                assert a == b, f"Unexpected size-6 canonical rep ({a}, {b})"
                u = u_axis30
                dof_types.append("axis30")
            for R in rots6:
                v = R @ u
                rows.extend([2 * p_idx, 2 * p_idx + 1])
                cols.extend([col, col])
                vals.extend([float(v[0]), float(v[1])])
                p_idx += 1
        elif sz == 12:
            x0, y0 = a2_int_to_xy(a, b)
            col_x = len(theta_list)
            col_y = col_x + 1
            theta_list.extend([x0, y0])
            dof_types.extend(["gen_x", "gen_y"])
            for M in mats12:
                # Mapped point: (M[0,0]*x + M[0,1]*y, M[1,0]*x + M[1,1]*y)
                rows.extend([2 * p_idx, 2 * p_idx, 2 * p_idx + 1, 2 * p_idx + 1])
                cols.extend([col_x, col_y, col_x, col_y])
                vals.extend([float(M[0, 0]), float(M[0, 1]), float(M[1, 0]), float(M[1, 1])])
                p_idx += 1
        else:
            raise ValueError(f"Invalid D6 orbit size {sz}")

    assert p_idx == n
    d_dof = len(theta_list)
    L = sparse.csc_matrix((vals, (rows, cols)), shape=(2 * n, d_dof), dtype=np.float64)
    theta0 = np.array(theta_list, dtype=np.float64)
    P0 = (L @ theta0).reshape((n, 2))
    return {"L": L, "theta0": theta0, "P0": P0, "d_dof": d_dof, "dof_types": dof_types}


def run_sltp_d6(
    L: sparse.csc_matrix,
    theta_init: np.ndarray,
    max_iter: int,
    band: float = 0.08,
    r0: float = 0.08,
    r_min: float = 1e-11,
) -> Dict[str, Any]:
    """Strict D6-equivariant SLTP trust-region LP directly in fundamental-wedge DOF space."""
    n = L.shape[0] // 2
    d_dof = int(L.shape[1])
    iu, ju = np.triu_indices(n, k=1)

    theta = np.array(theta_init, dtype=np.float64)
    P = (L @ theta).reshape((n, 2))
    d2, min_d, max_d, ratio = pairwise_d2_ratio_fast(P, iu, ju)
    if min_d > 0.0:
        theta = theta / min_d
        P = (L @ theta).reshape((n, 2))
        d2, min_d, max_d, ratio = pairwise_d2_ratio_fast(P, iu, ju)
    ratio_init = ratio

    r = r0
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    stop_reason = "max_iter"
    iters_run = 0

    c_obj = np.zeros(d_dof + 1, dtype=np.float64)
    c_obj[d_dof] = 1.0

    for it in range(max_iter):
        iters_run = it + 1
        if r < r_min:
            stop_reason = "r_below_r_min"
            break

        D = max_d
        D2 = D * D
        cur_band = max(band, 4.0 * r)
        s_idx = np.flatnonzero(d2 <= (1.0 + cur_band) ** 2)
        c_idx = np.flatnonzero(d2 >= max(0.0, D - cur_band) ** 2)
        ns = len(s_idx)
        nc = len(c_idx)
        n_rows = ns + nc
        nnz = 4 * (ns + nc)

        rows = np.empty(nnz, dtype=np.int32)
        cols = np.empty(nnz, dtype=np.int32)
        vals = np.empty(nnz, dtype=np.float64)
        b_ub = np.empty(n_rows, dtype=np.float64)

        pos = 0
        if ns > 0:
            si, sj = iu[s_idx], ju[s_idx]
            sd = P[si] - P[sj]
            r_ids = np.arange(ns, dtype=np.int32)
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si; vals[pos : pos + ns] = -2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si + 1; vals[pos : pos + ns] = -2.0 * sd[:, 1]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj; vals[pos : pos + ns] = 2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj + 1; vals[pos : pos + ns] = 2.0 * sd[:, 1]; pos += ns
            b_ub[:ns] = d2[s_idx] - 1.0
        if nc > 0:
            ci, cj = iu[c_idx], ju[c_idx]
            cd = P[ci] - P[cj]
            r_ids = np.arange(ns, ns + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci; vals[pos : pos + nc] = 2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci + 1; vals[pos : pos + nc] = 2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj; vals[pos : pos + nc] = -2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj + 1; vals[pos : pos + nc] = -2.0 * cd[:, 1]; pos += nc
            b_ub[ns:] = D2 - d2[c_idx]

        A_p = sparse.csc_matrix((vals, (rows, cols)), shape=(n_rows, 2 * n))
        A_theta = A_p @ L
        tau_col = sparse.csc_matrix(
            (-np.ones(nc, dtype=np.float64), (np.arange(ns, ns + nc, dtype=np.int32), np.zeros(nc, dtype=np.int32))),
            shape=(n_rows, 1),
        )
        A_ub = sparse.hstack([A_theta, tau_col], format="csc")
        bounds = [(-r, r)] * d_dof + [(None, 0.0)]

        lp = solve_lp_deterministic(
            c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds,
            extra_opts={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
        )
        if lp["outcome"] != "ok":
            n_lp_fail += 1
            r *= 0.5
            continue

        tau = float(lp["res"].x[d_dof])
        pred = -tau
        if pred <= 1e-14:
            if r <= 1e-9:
                stop_reason = "pred_zero_converged"
                break
            r *= 0.5
            n_rejected += 1
            continue

        dtheta = lp["res"].x[:d_dof]
        theta_cand = theta + dtheta
        P_cand = (L @ theta_cand).reshape((n, 2))
        _, min_d_c, _, ratio_c = pairwise_d2_ratio_fast(P_cand, iu, ju)
        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            theta = theta_cand / min_d_c
            P = (L @ theta).reshape((n, 2))
            d2, min_d, max_d, ratio = pairwise_d2_ratio_fast(P, iu, ju)
            n_accepted += 1
            if rho > 0.75:
                r = min(r0, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            n_rejected += 1
            r *= 0.5

    return {
        "P": P,
        "theta": theta,
        "ratio_init": ratio_init,
        "ratio_final": ratio,
        "iters_run": iters_run,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "stop_reason": stop_reason,
    }


# ---------------------------------------------------------------------------
# Exact Discretized All-Shift A2 Baseline (`grid228`) + Integer Hull Peel
# (Spec §4.2, T2-N2, T2-N9, R-N3, R-N4)
# ---------------------------------------------------------------------------

def grid228_centers_uv() -> List[Tuple[int, int]]:
    """
    228 exact rational centers (U/30, V/30) in A2 cell:
    15x15 grid {(2i, 2j) : 0 <= i, j < 15} union {(15, 0), (0, 15), (15, 15)}.
    """
    centers: List[Tuple[int, int]] = [(2 * i, 2 * j) for i in range(15) for j in range(15)]
    for extra in ((15, 0), (0, 15), (15, 15)):
        if extra not in centers:
            centers.append(extra)
    assert len(centers) == 228
    return centers


def _a2_int_hull_akltoussaint(pts_ab: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
    """
    Exact 2D convex hull of A2 integer points (a, b) using exact affine integer
    coordinates (X = 2*a + b, Y = b) — preserves orientation & strict convexity 100%
    because det([2, 1; 0, 1]) = 2 > 0!
    Uses exact Akl-Toussaint quadrilateral interior pruning for speed.
    """
    n = len(pts_ab)
    if n <= 3:
        return list(pts_ab)

    # Transform to (X, Y) = (2a + b, b)
    xys = [(2 * a + b, b, a, b) for (a, b) in pts_ab]
    # Exact 4-extreme quadrilateral pruning (only discards STRICT interior points)
    p_minx = min(xys, key=lambda t: (t[0], t[1]))
    p_maxx = max(xys, key=lambda t: (t[0], t[1]))
    p_miny = min(xys, key=lambda t: (t[1], t[0]))
    p_maxy = max(xys, key=lambda t: (t[1], t[0]))
    quad = [p_minx, p_miny, p_maxx, p_maxy]
    # Remove duplicate consecutive corners while keeping CCW order
    q_uniq: List[Tuple[int, int, int, int]] = []
    for qp in quad:
        if not q_uniq or (qp[0], qp[1]) != (q_uniq[-1][0], q_uniq[-1][1]):
            q_uniq.append(qp)
    if len(q_uniq) > 1 and (q_uniq[0][0], q_uniq[0][1]) == (q_uniq[-1][0], q_uniq[-1][1]):
        q_uniq.pop()

    if len(q_uniq) >= 3:
        # Check orientation of q_uniq
        q0, q1, q2 = q_uniq[0], q_uniq[1], q_uniq[2]
        orient = (q1[0] - q0[0]) * (q2[1] - q0[1]) - (q1[1] - q0[1]) * (q2[0] - q0[0])
        if orient < 0:
            q_uniq.reverse()
        if orient != 0:
            m_q = len(q_uniq)
            edges = [(q_uniq[k][0], q_uniq[k][1], q_uniq[(k + 1) % m_q][0] - q_uniq[k][0],
                      q_uniq[(k + 1) % m_q][1] - q_uniq[k][1]) for k in range(m_q)]
            cand: List[Tuple[int, int, int, int]] = []
            for p in xys:
                px, py = p[0], p[1]
                strictly_in = True
                for ex, ey, edx, edy in edges:
                    if edx * (py - ey) - edy * (px - ex) <= 0:
                        strictly_in = False
                        break
                if not strictly_in:
                    cand.append(p)
        else:
            cand = xys
    else:
        cand = xys

    cand.sort(key=lambda t: (t[0], t[1]))
    lower: List[Tuple[int, int, int, int]] = []
    for p in cand:
        while len(lower) >= 2:
            o, a = lower[-2], lower[-1]
            if (a[0] - o[0]) * (p[1] - o[1]) - (a[1] - o[1]) * (p[0] - o[0]) <= 0:
                lower.pop()
            else:
                break
        lower.append(p)
    upper: List[Tuple[int, int, int, int]] = []
    for p in reversed(cand):
        while len(upper) >= 2:
            o, a = upper[-2], upper[-1]
            if (a[0] - o[0]) * (p[1] - o[1]) - (a[1] - o[1]) * (p[0] - o[0]) <= 0:
                upper.pop()
            else:
                break
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    return [(t[2], t[3]) for t in hull]


def _a2_hull_diameter_and_deg(hull_ab: List[Tuple[int, int]]) -> Tuple[int, Dict[Tuple[int, int], int]]:
    """Exact integer max squared diameter q(da, db) over hull vertices + diameter-graph degrees."""
    m = len(hull_ab)
    max_q = -1
    pairs: List[Tuple[int, int]] = []
    for i in range(m):
        ai, bi = hull_ab[i]
        for j in range(i + 1, m):
            da = ai - hull_ab[j][0]
            db = bi - hull_ab[j][1]
            q = da * da + da * db + db * db
            if q > max_q:
                max_q = q
                pairs = [(i, j)]
            elif q == max_q:
                pairs.append((i, j))
    deg: Dict[Tuple[int, int], int] = {}
    for i, j in pairs:
        pi, pj = hull_ab[i], hull_ab[j]
        deg[pi] = deg.get(pi, 0) + 1
        deg[pj] = deg.get(pj, 0) + 1
    return max_q, deg


def exact_a2_diameter_peel(
    sorted_sites: List[Tuple[int, int, int]],
    n: int,
    max_steps: int = 10,
) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Cycle 16 exact diameter-peel refinement on exact integer A2 disk cut (Spec §4.2, R-N4):
      - Initial cut: sorted_sites[:n] where each entry is (K_int, a, b).
      - Computes exact integer convex hull H and exact max q_max = max_{p,q in H} q(p-q).
      - Up to max_steps times, tries replacing the highest-diameter-degree hull vertex
        (tie-break largest K_int, then lex (a, b)) with the next closest unused site.
        Accepts iff q_max strictly decreases!
    """
    cur_map: Dict[Tuple[int, int], int] = {(a, b): K for (K, a, b) in sorted_sites[:n]}
    cur_list: List[Tuple[int, int]] = [(a, b) for (_, a, b) in sorted_sites[:n]]
    hull = _a2_int_hull_akltoussaint(cur_list)
    best_q, deg = _a2_hull_diameter_and_deg(hull)
    next_idx = n

    for _ in range(max_steps):
        if next_idx >= len(sorted_sites):
            break
        # Candidate vertex to remove: highest diameter-graph degree, tie-break largest K_int, then lex
        drop_pt = max(deg.keys(), key=lambda pt: (deg[pt], cur_map[pt], pt))
        # Try next few unused sites (up to 4) for immediate strict diameter reduction
        improved = False
        for look in range(min(4, len(sorted_sites) - next_idx)):
            cand_K, cand_a, cand_b = sorted_sites[next_idx + look]
            cand_pt = (cand_a, cand_b)
            if cand_pt in cur_map:
                continue
            trial_list = [pt for pt in cur_list if pt != drop_pt]
            trial_list.append(cand_pt)
            trial_hull = _a2_int_hull_akltoussaint(trial_list)
            trial_q, trial_deg = _a2_hull_diameter_and_deg(trial_hull)
            if trial_q < best_q:
                del cur_map[drop_pt]
                cur_map[cand_pt] = cand_K
                cur_list = trial_list
                best_q = trial_q
                deg = trial_deg
                # Mark next_idx forward past consumed candidate if it was first
                if look == 0:
                    next_idx += 1
                improved = True
                break
        if not improved:
            break
    return best_q, cur_list


def _grid228_worker_chunk(
    args: Tuple[List[Tuple[int, int]], List[int], int]
) -> Dict[int, Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]:
    """Worker computing best exact integer q_max over a chunk of grid228 centers for all target n."""
    centers_chunk, n_list, q_bound = args
    r_lim = math.isqrt(4 * q_bound // 3) + 4
    base_ab: List[Tuple[int, int]] = []
    for a in range(-r_lim, r_lim + 1):
        for b in range(-r_lim, r_lim + 1):
            if a * a + a * b + b * b <= q_bound:
                base_ab.append((a, b))

    best_for_n: Dict[int, Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = {}
    max_n_needed = max(n_list) + 25
    for (U, V) in centers_chunk:
        # Exact integer key X_int^2 + 3*Y_int^2 = 3600 * dist^2 (R-N3)
        keyed = []
        two_u_v = 2 * U + V
        for a, b in base_ab:
            x_int = 60 * a + 30 * b - two_u_v
            y_int = 30 * b - V
            K = x_int * x_int + 3 * y_int * y_int
            keyed.append((K, a, b))
        keyed.sort()
        trimmed = keyed[:max_n_needed]
        for n in n_list:
            q_val, pts_ab = exact_a2_diameter_peel(trimmed, n, max_steps=10)
            prev = best_for_n.get(n)
            if prev is None or q_val < prev[0] or (q_val == prev[0] and (U, V) < prev[1]):
                best_for_n[n] = (q_val, (U, V), pts_ab)
    return best_for_n


def compute_grid228_baseline(
    n_list: List[int],
    n_workers: int = 8,
    return_pts_for: Optional[Set[int]] = None,
) -> Dict[int, Dict[str, Any]]:
    """Computes exact c_n^{A2_grid228} across all 228 rational centers for every n in n_list."""
    centers = grid228_centers_uv()
    max_n = max(n_list)
    # Safe lattice radius bound: area pi*R^2 / (sqrt(3)/2) >= max_n + 250
    q_bound = int(math.ceil((max_n + 250) * SQRT3 / (2.0 * math.pi))) + 120
    n_chunks = min(max(1, n_workers), len(centers))
    chunks = [centers[i::n_chunks] for i in range(n_chunks)]

    merged: Dict[int, Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = {}
    if n_chunks == 1:
        part_results = [_grid228_worker_chunk((chunks[0], n_list, q_bound))]
    else:
        with ProcessPoolExecutor(max_workers=n_chunks) as ex:
            part_results = list(ex.map(_grid228_worker_chunk, [(ch, n_list, q_bound) for ch in chunks]))

    for part in part_results:
        for n, item in part.items():
            prev = merged.get(n)
            if prev is None or item[0] < prev[0] or (item[0] == prev[0] and item[1] < prev[1]):
                merged[n] = item

    out: Dict[int, Dict[str, Any]] = {}
    with mp.workdps(50):
        for n in n_list:
            q_val, uv, pts_ab = merged[n]
            d_val = mp.sqrt(mp.mpf(q_val))
            c_val = float(mp.sqrt(mp.mpf(2) * mp.sqrt(mp.mpf(3)) / mp.pi * mp.mpf(n)) - d_val)
            entry: Dict[str, Any] = {
                "n": n,
                "q_max": q_val,
                "center_uv30": [uv[0], uv[1]],
                "c_grid228": c_val,
            }
            if return_pts_for is None or n in return_pts_for:
                entry["pts_ab"] = pts_ab
            out[n] = entry
    return out


# ---------------------------------------------------------------------------
# Arm A Surgical Seed Generators + Non-Surgical Controls (Spec §3.2)
# ---------------------------------------------------------------------------

def generate_candidate_insertion_sites(
    S1: np.ndarray, D_base: float
) -> Tuple[List[np.ndarray], List[np.ndarray]]:
    """
    Generates (interior_delaunay_sites, exterior_boundary_pocket_sites) for rigid core S1,
    filtered to max_{q in S1} dist(z, q) <= D_base * 1.02.
    """
    k = len(S1)
    d_cap2 = (D_base * 1.02) ** 2

    # 1. Exterior boundary pockets along convex hull edges of S1
    hull = spatial.ConvexHull(S1)
    hv = hull.vertices
    m = len(hv)
    centroid = S1.mean(axis=0)
    boundary_sites: List[np.ndarray] = []

    for idx in range(m):
        u = S1[int(hv[idx])]
        v = S1[int(hv[(idx + 1) % m])]
        edge = v - u
        elen = float(math.hypot(edge[0], edge[1]))
        mid = 0.5 * (u + v)
        # Outward unit normal
        n_out = np.array([edge[1] / elen, -edge[0] / elen], dtype=np.float64)
        if float(np.dot(n_out, mid - centroid)) < 0.0:
            n_out = -n_out
        if elen > 1.05:
            for h_off in (0.0, 0.15, 0.35, 0.55, 0.75, 0.866):
                z = mid + h_off * n_out
                if float(np.max(np.sum((S1 - z) ** 2, axis=1))) <= d_cap2:
                    boundary_sites.append(z)
        else:
            for h_off in (0.5, 0.866):
                z = mid + h_off * n_out
                if float(np.max(np.sum((S1 - z) ** 2, axis=1))) <= d_cap2:
                    boundary_sites.append(z)
        # Outward normal ray from hull vertex u
        v_dir = u - centroid
        vn = float(math.hypot(v_dir[0], v_dir[1]))
        if vn > 1e-9:
            v_dir = v_dir / vn
            for h_off in (0.8, 1.0):
                z = u + h_off * v_dir
                if float(np.max(np.sum((S1 - z) ** 2, axis=1))) <= d_cap2:
                    boundary_sites.append(z)

    # 2. Interior Delaunay circumcenters & triangle centroids
    tri = spatial.Delaunay(S1)
    interior_sites: List[np.ndarray] = []
    for simp in tri.simplices:
        p0, p1, p2 = S1[simp[0]], S1[simp[1]], S1[simp[2]]
        ax, ay = float(p0[0]), float(p0[1])
        bx, by = float(p1[0]), float(p1[1])
        cx, cy = float(p2[0]), float(p2[1])
        d_det = 2.0 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))
        cand_list = [(p0 + p1 + p2) / 3.0]
        if abs(d_det) > 1e-8:
            a2 = ax * ax + ay * ay
            b2 = bx * bx + by * by
            c2 = cx * cx + cy * cy
            ux = (a2 * (by - cy) + b2 * (cy - ay) + c2 * (ay - by)) / d_det
            uy = (a2 * (cx - bx) + b2 * (ax - cx) + c2 * (bx - ax)) / d_det
            cand_list.append(np.array([ux, uy], dtype=np.float64))
        for z in cand_list:
            d2s = np.sum((S1 - z) ** 2, axis=1)
            if float(np.max(d2s)) <= d_cap2 and float(np.min(d2s)) >= 0.25:
                interior_sites.append(z)

    return interior_sites, boundary_sites


def greedy_insert_points(
    base_pts: np.ndarray,
    cands: List[np.ndarray],
    count: int,
    ang_penalty: float = 0.0,
) -> np.ndarray:
    """Greedily inserts `count` highest-clearance points (with optional angular diversity)."""
    cur = base_pts.copy()
    centroid = base_pts.mean(axis=0)
    chosen_angles: List[float] = []
    pool = list(cands)

    for _ in range(count):
        if not pool:
            # Fallback: radial outward placement
            ang = 2.0 * math.pi * (len(chosen_angles) / max(1, count))
            r_max = float(np.max(np.hypot(cur[:, 0] - centroid[0], cur[:, 1] - centroid[1])))
            z_best = centroid + (r_max + 0.5) * np.array([math.cos(ang), math.sin(ang)])
        else:
            arr = np.array(pool, dtype=np.float64)
            # Clearance to current set
            diff = arr[:, None, :] - cur[None, :, :]
            d2 = np.sum(diff * diff, axis=2)
            clear = np.sqrt(np.maximum(np.min(d2, axis=1), 0.0))
            if ang_penalty > 0.0 and chosen_angles:
                angs = np.arctan2(arr[:, 1] - centroid[1], arr[:, 0] - centroid[0])
                pen = np.zeros(len(arr), dtype=np.float64)
                for ca in chosen_angles:
                    d_ang = np.abs(np.arctan2(np.sin(angs - ca), np.cos(angs - ca)))
                    pen += np.exp(-((d_ang / 0.35) ** 2))
                score = clear - ang_penalty * 0.25 * pen
            else:
                score = clear
            best_idx = int(np.argmax(score))
            z_best = pool.pop(best_idx)
            chosen_angles.append(float(math.atan2(z_best[1] - centroid[1], z_best[0] - centroid[0])))
        cur = np.vstack([cur, z_best[None, :]])
    return cur


def make_shifted_a2_control(n: int, variant: int, rng: np.random.Generator) -> np.ndarray:
    """Fresh non-surgical shifted-A2 armchair / belt-hole control (Spec §3.2, §4.3)."""
    R_n = math.sqrt(n * SQRT3 / (2.0 * math.pi))
    r_lim = int(R_n + 6)
    pts_list: List[Tuple[float, float]] = []
    shift = (0.5, 0.0) if variant == 0 else (1.0 / 3.0, 1.0 / 3.0)
    cx, cy = shift[0] + 0.5 * shift[1], SQRT3_HALF * shift[1]
    for a in range(-r_lim, r_lim + 1):
        for b in range(-r_lim, r_lim + 1):
            x = a + 0.5 * b - cx
            y = SQRT3_HALF * b - cy
            pts_list.append((x, y))
    arr = np.array(pts_list, dtype=np.float64)
    r2 = arr[:, 0] ** 2 + arr[:, 1] ** 2
    if variant == 0:
        # Armchair shifted disk
        order = np.lexsort((arr[:, 1], arr[:, 0], r2))
        P = arr[order[:n]].copy()
    elif variant == 1:
        # Belt-hole shifted A2 (drop 2 interior-annulus sites, add 2 closer boundary sites)
        order = np.lexsort((arr[:, 1], arr[:, 0], r2))
        big = arr[order[: n + 3]].copy()
        rad = np.hypot(big[:, 0], big[:, 1])
        ann = [i for i in range(len(big)) if 0.4 * R_n <= rad[i] <= 0.8 * R_n]
        drop = set(int(i) for i in rng.choice(ann, size=min(3, len(ann)), replace=False))
        P = np.array([big[i] for i in range(len(big)) if i not in drop][:n], dtype=np.float64)
    else:
        # Reuleaux-3 / shear-band cut: 3-fold Reuleaux-weighted norm + small shear
        th = np.arctan2(arr[:, 1], arr[:, 0])
        r_eff = np.sqrt(r2) * (1.0 + 0.03 * np.cos(3.0 * th))
        order = np.lexsort((arr[:, 1], arr[:, 0], r_eff))
        P = arr[order[:n]].copy()
        # Shear upper half slightly
        P[P[:, 1] > 0.0, 0] += 0.03
    P = P + rng.normal(0.0, 1e-3, size=P.shape)
    return normalize_unit_sep(P)


def run_arm_a_single_task(task: Dict[str, Any]) -> Dict[str, Any]:
    """Worker executing one Arm A surgical seed (0..15) or non-surgical control (ctrl_0, ctrl_1)."""
    t0 = time.perf_counter()
    target_n = int(task["n"])
    assert_not_n_confirm(target_n, "arm_a")
    seed_id = str(task["seed_id"])
    family = str(task["family"])
    is_control = bool(task["is_control"])
    c_base = float(task["c_base"])
    D_base = float(task["D_base"])
    P_base = np.asarray(task["P_base"], dtype=np.float64)
    s1_verts = list(task["s1_verts"])
    rattlers = list(task["rattlers"])
    sltp_iters = int(task["sltp_iters"])
    polish_evals = int(task["polish_evals"])
    rng_seed = int(task["rng_seed"])

    rng = np.random.default_rng(rng_seed)
    S1 = P_base[s1_verts].copy()
    r = len(rattlers)

    if is_control:
        variant = 0 if seed_id == "ctrl_0" else 1
        P_init = make_shifted_a2_control(target_n, variant, rng)
    else:
        idx_num = int(seed_id.split("_")[-1])
        int_sites, bnd_sites = generate_candidate_insertion_sites(S1, D_base)
        if 0 <= idx_num <= 3:
            lam = (0.0, 0.3, 0.6, 1.0)[idx_num]
            P_init = greedy_insert_points(S1, bnd_sites, r, ang_penalty=lam)
        elif 4 <= idx_num <= 7:
            sig = (0.0, 0.02, 0.05, 0.08)[idx_num - 4]
            n_int = r // 2
            n_bnd = r - n_int
            P_mid = greedy_insert_points(S1, int_sites, n_int, ang_penalty=0.2)
            P_init = greedy_insert_points(P_mid, bnd_sites, n_bnd, ang_penalty=0.3)
            if sig > 0.0:
                P_init[len(S1) :] += rng.normal(0.0, sig, size=(r, 2))
        elif 8 <= idx_num <= 11:
            comp = (0.995, 0.990, 0.985, 0.980)[idx_num - 8]
            sig = (0.02, 0.04, 0.06, 0.08)[idx_num - 8]
            mu = S1.mean(axis=0)
            S1_mod = mu + comp * (S1 - mu)
            # Tangential shear kick
            rel = S1_mod - mu
            rad = np.hypot(rel[:, 0], rel[:, 1])
            tang = np.stack([-rel[:, 1], rel[:, 0]], axis=1) / np.maximum(rad[:, None], 1e-6)
            S1_mod = S1_mod + rng.normal(0.0, sig, size=(len(S1), 1)) * tang
            all_sites = bnd_sites + int_sites
            P_init = greedy_insert_points(S1_mod, all_sites, r, ang_penalty=0.25)
        elif 12 <= idx_num <= 15:
            # Sequential delete-1 / insert-1 with 5 SLTP steps between insertions
            hull_set = set(task["baseline_extreme_rattlers"])
            int_set = set(task["baseline_interior_rattlers"])
            mode = idx_num - 12
            if mode == 0:
                order_r = sorted(hull_set) + sorted(set(rattlers) - hull_set)
            elif mode == 1:
                order_r = sorted(int_set) + sorted(set(rattlers) - int_set)
            elif mode == 2:
                # Furthest-from-centroid first
                mu = P_base.mean(axis=0)
                order_r = sorted(rattlers, key=lambda v: -float(np.sum((P_base[v] - mu) ** 2)))
            else:
                order_r = list(reversed(sorted(rattlers)))

            cur_P = P_base.copy()
            for v_orig in order_r:
                # Delete vertex v_orig from cur_P, generate fresh boundary pockets, insert 1, relax 5 SLTP steps
                keep = [j for j in range(len(cur_P)) if j != v_orig]
                sub_P = cur_P[keep]
                _, sub_bnd = generate_candidate_insertion_sites(sub_P, D_base)
                sub_plus = greedy_insert_points(sub_P, sub_bnd, 1, ang_penalty=0.0)
                # Put reinserted point back at index v_orig so indices remain stable
                rebuilt = np.empty_like(cur_P)
                rebuilt[keep] = sub_plus[:-1]
                rebuilt[v_orig] = sub_plus[-1]
                rel_res = run_sltp_unconstrained(rebuilt, max_iter=5, r0=0.05)
                cur_P = rel_res["P"]
            P_init = cur_P
        else:
            raise ValueError(f"Unexpected Arm A seed_id {seed_id}")

    sltp_res = run_sltp_unconstrained(P_init, max_iter=sltp_iters)
    P_pol = lbfgs_active_polish(sltp_res["P"], max_eval=polish_evals)
    ora = exact_dyadic_oracle(P_pol)

    # Primary Stage-1 at 1e-7; run multi-tolerance if improving or 0-rattler
    g_prim = build_active_graph_tol(ora["P_norm"], tol=TOL_PRIMARY)
    s1_prim = run_stage1_v4(g_prim)
    need_multi = (
        (ora["c_exact"] > c_base + ARM_A_GUARD)
        or (s1_prim["n_stage1_rattlers"] == 0)
        or (not is_control and seed_id.endswith("_0"))
    )
    if need_multi:
        mt = run_stage1_multitol(ora["P_norm"])
    else:
        mt = {
            "by_tol": {"1e-07": {
                "status": s1_prim["status"],
                "n_S1": s1_prim["n_S1"],
                "n_stage1_rattlers": s1_prim["n_stage1_rattlers"],
                "rattlers": s1_prim["rattlers"],
                "n_struts": len(g_prim["struts"]),
                "n_cables": len(g_prim["cables"]),
                "min_inactive_strut_gap": g_prim["min_inactive_strut_gap"],
                "min_inactive_cable_gap": g_prim["min_inactive_cable_gap"],
            }},
            "n_rat_1e8": None,
            "n_rat_1e7": s1_prim["n_stage1_rattlers"],
            "n_rat_1e6": None,
            "zero_rattler_robust": False,
        }

    hull_part = exact_int_hull_partition(ora["xs_int"], ora["ys_int"], s1_prim["rattlers"])

    stage2 = None
    if (ora["c_exact"] > c_base + ARM_A_GUARD) or (s1_prim["n_stage1_rattlers"] == 0):
        stage2 = run_stage2_diag(ora["P_norm"], tol=TOL_PRIMARY, s1_verts=s1_prim["S1"])

    sym_order = approx_o2_symmetry_order(ora["P_norm"])

    return {
        "n": target_n,
        "seed_id": seed_id,
        "family": family,
        "is_control": is_control,
        "rng_seed": rng_seed,
        "c_base": c_base,
        "c_exact": ora["c_exact"],
        "c_exact_str": ora["c_exact_str"],
        "delta_c": ora["c_exact"] - c_base,
        "D_ratio": ora["D_ratio"],
        "D_ratio_str": ora["D_ratio_str"],
        "frac_checks_passed": ora["frac_checks_passed"],
        "sltp_meta": {
            "iters_run": sltp_res["iters_run"],
            "n_accepted": sltp_res["n_accepted"],
            "n_rejected": sltp_res["n_rejected"],
            "n_lp_fail": sltp_res["n_lp_fail"],
            "stop_reason": sltp_res["stop_reason"],
        },
        "stage1_primary": {
            "status": s1_prim["status"],
            "n_S1": s1_prim["n_S1"],
            "n_stage1_rattlers": s1_prim["n_stage1_rattlers"],
            "rattlers": s1_prim["rattlers"],
        },
        "stage1_multitol": mt,
        "zero_rattler_robust": mt["zero_rattler_robust"],
        "rattler_hull_partition": hull_part,
        "stage2_diag": stage2,
        "approx_o2_sym_order": sym_order,
        "elapsed_sec": time.perf_counter() - t0,
        "_cert": {
            "Q": ora["Q"],
            "xs_int": ora["xs_int"],
            "ys_int": ora["ys_int"],
            "min_d2_int": str(ora["min_d2_int"]),
            "max_d2_int": str(ora["max_d2_int"]),
        },
    }


# ---------------------------------------------------------------------------
# Arm B1 & Arm B2 Single-Run Workers (Spec §4.3)
# ---------------------------------------------------------------------------

def run_arm_b1_d6_task(task: Dict[str, Any]) -> Dict[str, Any]:
    """Worker executing one strict D6-equivariant seed on a B1 target integer."""
    t0 = time.perf_counter()
    n = int(task["n"])
    assert_not_n_confirm(n, "arm_b1_d6")
    seed_idx = int(task["seed_idx"])
    orbits = task["orbits"]
    sltp_iters = int(task["sltp_iters"])
    polish_evals = int(task["polish_evals"])
    rng = np.random.default_rng(int(task["rng_seed"]))

    param = build_d6_lift_parameterization(orbits)
    L = param["L"]
    theta = param["theta0"].copy()
    dof_types = param["dof_types"]

    if seed_idx == 0:
        label = "d6_origin_shell"
    elif seed_idx == 1:
        label = "d6_radial_compress_0995"
        # Non-uniform quadratic radial compression (outer shells bowed inward by 0.5% relative to core)
        r_max = float(np.max(np.hypot(param["P0"][:, 0], param["P0"][:, 1])))
        i_d = 0
        while i_d < len(dof_types):
            dt = dof_types[i_d]
            if dt in ("axis0", "axis30"):
                frac = theta[i_d] / max(r_max, 1e-9)
                theta[i_d] *= (1.0 - 0.005 * frac * frac)
                i_d += 1
            elif dt == "gen_x":
                rad = math.hypot(theta[i_d], theta[i_d + 1])
                frac = rad / max(r_max, 1e-9)
                scale = 1.0 - 0.005 * frac * frac
                theta[i_d] *= scale
                theta[i_d + 1] *= scale
                i_d += 2
            else:
                i_d += 1
    elif seed_idx == 2:
        label = "d6_wedge_armchair_shift"
        # Differential radial + angular wedge bowing toward circular outer boundary
        r_max = float(np.max(np.hypot(param["P0"][:, 0], param["P0"][:, 1])))
        i_d = 0
        while i_d < len(dof_types):
            dt = dof_types[i_d]
            if dt == "axis0":
                frac = theta[i_d] / max(r_max, 1e-9)
                theta[i_d] *= (1.0 - 0.01 * frac)
                i_d += 1
            elif dt == "axis30":
                frac = theta[i_d] / max(r_max, 1e-9)
                theta[i_d] *= (1.0 + 0.005 * frac)
                i_d += 1
            elif dt == "gen_x":
                rad = math.hypot(theta[i_d], theta[i_d + 1])
                frac = rad / max(r_max, 1e-9)
                theta[i_d] *= (1.0 - 0.006 * frac)
                theta[i_d + 1] *= (1.0 + 0.006 * frac)
                i_d += 2
            else:
                i_d += 1
    else:
        sig = (0.015, 0.03, 0.05)[seed_idx - 3]
        label = f"d6_wedge_kick_{sig:.3f}"
        theta = theta + rng.normal(0.0, sig, size=theta.shape)

    sltp_res = run_sltp_d6(L, theta, max_iter=sltp_iters)
    P_pol = lbfgs_active_polish(sltp_res["P"], max_eval=polish_evals, lift_matrix=L, theta0=sltp_res["theta"])
    ora = exact_dyadic_oracle(P_pol)

    g_prim = build_active_graph_tol(ora["P_norm"], tol=TOL_PRIMARY)
    s1_prim = run_stage1_v4(g_prim)
    sym_order = approx_o2_symmetry_order(ora["P_norm"])

    return {
        "n": n,
        "role": task["role"],
        "mode": "d6_equivariant",
        "seed_idx": seed_idx,
        "seed_label": label,
        "c_exact": ora["c_exact"],
        "c_exact_str": ora["c_exact_str"],
        "D_ratio": ora["D_ratio"],
        "D_ratio_str": ora["D_ratio_str"],
        "frac_checks_passed": ora["frac_checks_passed"],
        "sltp_meta": {
            "iters_run": sltp_res["iters_run"],
            "n_accepted": sltp_res["n_accepted"],
            "n_rejected": sltp_res["n_rejected"],
            "n_lp_fail": sltp_res["n_lp_fail"],
            "stop_reason": sltp_res["stop_reason"],
        },
        "n_stage1_rattlers_1e7": s1_prim["n_stage1_rattlers"],
        "stage1_status_1e7": s1_prim["status"],
        "approx_o2_sym_order": sym_order,
        "elapsed_sec": time.perf_counter() - t0,
        "_P_norm": ora["P_norm"],
        "_cert": {
            "Q": ora["Q"],
            "xs_int": ora["xs_int"],
            "ys_int": ora["ys_int"],
            "min_d2_int": str(ora["min_d2_int"]),
            "max_d2_int": str(ora["max_d2_int"]),
        },
    }


def run_arm_b_unconstrained_task(task: Dict[str, Any]) -> Dict[str, Any]:
    """Worker executing one unconstrained seed for Arm B1, Arm B2, or B2 Calibration."""
    t0 = time.perf_counter()
    n = int(task["n"])
    assert_not_n_confirm(n, f"arm_{task['arm']}")
    seed_idx = int(task["seed_idx"])
    sltp_iters = int(task["sltp_iters"])
    polish_evals = int(task["polish_evals"])
    rng = np.random.default_rng(int(task["rng_seed"]))

    pts_grid228 = np.asarray(task["pts_grid228"], dtype=np.float64)
    pts_d6 = np.asarray(task["pts_d6"], dtype=np.float64) if task.get("pts_d6") is not None else None

    if seed_idx == 0:
        label = "uncon_grid228_best"
        P_init = pts_grid228.copy()
    elif seed_idx in (1, 2):
        sig = 0.02 if seed_idx == 1 else 0.05
        label = f"uncon_symbreak_kick_{sig:.2f}"
        base = pts_d6 if pts_d6 is not None else pts_grid228
        P_init = base + rng.normal(0.0, sig, size=base.shape)
    elif seed_idx == 3:
        label = "uncon_armchair_shifted_a2"
        P_init = make_shifted_a2_control(n, 0, rng)
    elif seed_idx == 4:
        label = "uncon_belt_hole_a2"
        P_init = make_shifted_a2_control(n, 1, rng)
    elif seed_idx == 5:
        label = "uncon_reul3_shear"
        P_init = make_shifted_a2_control(n, 2, rng)
    else:
        raise ValueError(f"Invalid seed_idx {seed_idx}")

    sltp_res = run_sltp_unconstrained(P_init, max_iter=sltp_iters)
    P_pol = lbfgs_active_polish(sltp_res["P"], max_eval=polish_evals)
    ora = exact_dyadic_oracle(P_pol)

    g_prim = build_active_graph_tol(ora["P_norm"], tol=TOL_PRIMARY)
    s1_prim = run_stage1_v4(g_prim)
    sym_order = approx_o2_symmetry_order(ora["P_norm"])

    return {
        "n": n,
        "arm": task["arm"],
        "role": task["role"],
        "mode": "unconstrained",
        "seed_idx": seed_idx,
        "seed_label": label,
        "c_exact": ora["c_exact"],
        "c_exact_str": ora["c_exact_str"],
        "D_ratio": ora["D_ratio"],
        "D_ratio_str": ora["D_ratio_str"],
        "frac_checks_passed": ora["frac_checks_passed"],
        "sltp_meta": {
            "iters_run": sltp_res["iters_run"],
            "n_accepted": sltp_res["n_accepted"],
            "n_rejected": sltp_res["n_rejected"],
            "n_lp_fail": sltp_res["n_lp_fail"],
            "stop_reason": sltp_res["stop_reason"],
        },
        "n_stage1_rattlers_1e7": s1_prim["n_stage1_rattlers"],
        "stage1_status_1e7": s1_prim["status"],
        "approx_o2_sym_order": sym_order,
        "elapsed_sec": time.perf_counter() - t0,
        "_P_norm": ora["P_norm"],
        "_cert": {
            "Q": ora["Q"],
            "xs_int": ora["xs_int"],
            "ys_int": ora["ys_int"],
            "min_d2_int": str(ora["min_d2_int"]),
            "max_d2_int": str(ora["max_d2_int"]),
        },
    }


# ---------------------------------------------------------------------------
# Arm A Exhaustive Gate Evaluation (Spec §3.3, T2-B2, T2-N7, R-N6)
# ---------------------------------------------------------------------------

def evaluate_arm_a_gate(runs: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Exhaustive 4-way gate evaluation on gate-eligible surgical runs only (excludes controls)."""
    surg = [r for r in runs if not r["is_control"]]
    imp_runs = [r for r in surg if r["c_exact"] >= r["c_base"] + ARM_A_IMP]
    imp_zero_robust = [r for r in imp_runs if r["zero_rattler_robust"]]
    above_guard = [r for r in surg if r["c_exact"] > r["c_base"] + ARM_A_GUARD]
    all_above_guard_rattler = all(
        (r["stage1_primary"]["n_stage1_rattlers"] >= 1) or (not r["zero_rattler_robust"])
        for r in above_guard
    )

    if imp_zero_robust:
        verdict = "PASS_H_C22_7_ZeroRattlerImprovement [E]"
    elif imp_runs and all_above_guard_rattler:
        verdict = "KILL_H_C22_7_RattlersPersistOnImprovement [E]"
    elif not imp_runs:
        verdict = "KILL_H_C22_7_NoImprovementFound [E]"
    else:
        verdict = "INCONCLUSIVE_H_C22_7_SubthresholdZeroRattler [E]"

    best_run = max(surg, key=lambda r: r["delta_c"]) if surg else None
    return {
        "verdict": verdict,
        "n_surgical_runs": len(surg),
        "n_improving_ge_1e5": len(imp_runs),
        "n_improving_zero_rattler_robust": len(imp_zero_robust),
        "n_above_guard_1e7": len(above_guard),
        "best_seed_id": best_run["seed_id"] if best_run else None,
        "best_n": best_run["n"] if best_run else None,
        "best_delta_c": best_run["delta_c"] if best_run else None,
        "best_c_exact": best_run["c_exact"] if best_run else None,
        "best_n_rat_1e7": best_run["stage1_primary"]["n_stage1_rattlers"] if best_run else None,
        "best_zero_rattler_robust": best_run["zero_rattler_robust"] if best_run else None,
    }


# ---------------------------------------------------------------------------
# Pre-Seal Smoke Test (Spec §0.1, T2-N1, R-N4) — WRITES ZERO FILES
# ---------------------------------------------------------------------------

def run_smoke_test() -> None:
    t0 = time.perf_counter()
    print("=== Cycle 22 Track 2 SMOKE TEST (ZERO files written; NO target touch) ===")

    # 1. Load exposed n=127 a2_disk_0 from cycle15_sltp_pilot.json via open_tracked
    c15 = open_tracked(
        RESULTS_DIR / "cycle15_sltp_pilot.json",
        mode_smoke=True,
        keys_accessed=["127:a2_disk_0"],
    )
    run127 = None
    for r in c15["runs"]:
        if int(r["n"]) == 127 and str(r["seed_label"]) == "a2_disk_0":
            run127 = r
            break
    assert run127 is not None, "Missing exposed n=127 a2_disk_0 in cycle15_sltp_pilot.json"
    P127 = np.asarray(run127["pts"], dtype=np.float64)
    ora127 = exact_dyadic_oracle(P127)
    mt127 = run_stage1_multitol(ora127["P_norm"])
    s2_127 = run_stage2_diag(ora127["P_norm"], tol=TOL_PRIMARY)
    sym127 = approx_o2_symmetry_order(ora127["P_norm"])
    hull127 = exact_int_hull_partition(ora127["xs_int"], ora127["ys_int"], mt127["by_tol"]["1e-07"]["rattlers"])
    print(
        f"[smoke 1] C15 n=127 a2_disk_0: c_exact={ora127['c_exact']:.8f}, "
        f"frac_checks={ora127['frac_checks_passed']}, "
        f"rat(1e-8/1e-7/1e-6)=({mt127['n_rat_1e8']}/{mt127['n_rat_1e7']}/{mt127['n_rat_1e6']}), "
        f"s2={s2_127['stage2_status']} (gap={s2_127.get('svd_gap', 0.0):.2e}, E+={s2_127.get('e_plus_empty')}), "
        f"sym={sym127}, hull_ext={hull127['n_extreme_total']}"
    )

    # 2. Synthetic D6 shell at n=151: verify D6 orbit enumeration, lift invariance, and D6-SLTP + polish
    shells_small = enumerate_d6_shells(q_max_bound=120)
    cut151 = build_d6_origin_cut(151, shells_small)
    assert cut151 is not None, "n=151 must be D6-minimal-shell reachable"
    param151 = build_d6_lift_parameterization(cut151["orbits"])
    sym151_init = approx_o2_symmetry_order(normalize_unit_sep(param151["P0"]))
    assert sym151_init == 12, f"Expected D6 symmetry order 12 on n=151, got {sym151_init}"
    sltp151 = run_sltp_d6(param151["L"], param151["theta0"], max_iter=5)
    pol151 = lbfgs_active_polish(sltp151["P"], max_eval=15, lift_matrix=param151["L"], theta0=sltp151["theta"])
    ora151 = exact_dyadic_oracle(pol151)
    sym151_post = approx_o2_symmetry_order(ora151["P_norm"])
    assert sym151_post == 12, f"D6 symmetry broken after D6-SLTP+polish: {sym151_post}"
    print(
        f"[smoke 2] Synthetic n=151 D6: q_max={cut151['q_max']}, d_dof={param151['d_dof']}, "
        f"c_init={cut151['c_d6_origin']:.6f} -> c_post={ora151['c_exact']:.6f}, sym={sym151_post} (EXACT D6)"
    )

    # 3. Toy grid228 timing probe on n in [120, 151] (R-N4)
    t_grid = time.perf_counter()
    toy_n = list(range(120, 152))
    toy_g = compute_grid228_baseline(toy_n, n_workers=1, return_pts_for=set())
    dt_grid = time.perf_counter() - t_grid
    worst_toy = min(toy_g.values(), key=lambda d: (d["c_grid228"], d["n"]))
    print(
        f"[smoke 3] grid228 toy [120..151] (32 integers x 228 centers, 1 worker): "
        f"{dt_grid:.2f}s, deepest cliff n={worst_toy['n']} c={worst_toy['c_grid228']:.6f}"
    )

    elapsed = time.perf_counter() - t0
    print(f"=== SMOKE TEST PASSED in {elapsed:.2f}s (opened_inputs={len(_OPENED_INPUTS)}, 0 files written) ===")


# ---------------------------------------------------------------------------
# Full Sealed Execution (Spec §§0–5)
# ---------------------------------------------------------------------------

def run_sealed(n_workers: int = 8) -> None:
    t_start = time.perf_counter()
    start_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    print(f"=== Cycle 22 Track 2 SEALED EXECUTION ({SPEC_ID}) start={start_utc} workers={n_workers} ===")

    # ------------------------------------------------------------------
    # 1. Load & Regression-Assert Persisted Baselines (217 c0, 697 c2)
    # ------------------------------------------------------------------
    c20 = open_tracked(
        RESULTS_DIR / "cycle20_u8_highprec_coords.json.gz",
        mode_smoke=False,
        keys_accessed=["C15_n217_a2_reul3_1", "C16_n697_a2_disk_02"],
    )

    baselines: Dict[str, Any] = {}
    persisted_coords: Dict[str, Any] = {}

    for key, n_exp, s1_exp, c_exp in (
        ("C15_n217_a2_reul3_1", 217, 208, C_BASE_217),
        ("C16_n697_a2_disk_02", 697, 684, C_BASE_697),
    ):
        assert_not_n_confirm(n_exp, f"baseline_{key}")
        rec = c20[key]
        xs = [int(s) for s in rec["xs_int_str"]]
        ys = [int(s) for s in rec["ys_int_str"]]
        assert len(xs) == n_exp and len(ys) == n_exp
        exact_b = exact_c_from_bigints(xs, ys)
        assert abs(exact_b["c_exact"] - c_exp) < 1e-12, (
            f"Baseline c mismatch on {key}: {exact_b['c_exact']} vs {c_exp}"
        )
        # Run Stage-1 directly on persisted exact core active sets (T2-B3)
        g_exact = build_active_graph_from_pairs(
            exact_b["P_norm"], rec["core_active_struts"], rec["core_active_cables"]
        )
        s1_b = run_stage1_v4(g_exact)
        assert s1_b["status"] == "ok", f"Baseline Stage-1 non-ok on {key}"
        assert s1_b["n_S1"] == s1_exp, f"Expected |S1|={s1_exp}, got {s1_b['n_S1']}"
        assert s1_b["S1"] == sorted(int(v) for v in rec["s1_verts"]), (
            f"S1 mismatch vs persisted s1_verts on {key}"
        )
        rattlers_exp = sorted(set(range(n_exp)) - set(s1_b["S1"]))
        assert s1_b["rattlers"] == rattlers_exp

        # Exact Q = 10^85 integer hull partition regression assertions (T2-N12, T2-N13)
        hpart = exact_int_hull_partition(xs, ys, s1_b["rattlers"])
        if n_exp == 217:
            assert hpart["extreme_hull"] == [186, 188, 190, 195, 196, 197], (
                f"217 extreme rattler regression failed: {hpart}"
            )
            assert hpart["frontier_non_extreme"] == [], f"217 frontier regression failed: {hpart}"
            assert hpart["strict_interior"] == [126, 130, 131], f"217 interior regression failed: {hpart}"
        elif n_exp == 697:
            assert 680 in hpart["extreme_hull"], f"697 extreme rattler 680 missing: {hpart}"

        sym_b = approx_o2_symmetry_order(exact_b["P_norm"])
        baselines[str(n_exp)] = {
            "key": key,
            "n": n_exp,
            "c_base_spec": c_exp,
            "c_exact_reverified": exact_b["c_exact"],
            "c_exact_str": exact_b["c_exact_str"],
            "D_ratio": exact_b["D_ratio"],
            "n_S1": s1_b["n_S1"],
            "n_stage1_rattlers": s1_b["n_stage1_rattlers"],
            "rattlers": s1_b["rattlers"],
            "rattler_hull_partition_exact_1e85": hpart,
            "approx_o2_sym_order": sym_b,
            "_P_norm": exact_b["P_norm"],
            "_S1_verts": s1_b["S1"],
        }
        print(
            f"[baseline {n_exp}] PASS regression: c={exact_b['c_exact']:.12f}, |S1|={s1_b['n_S1']}, "
            f"rattlers={s1_b['n_stage1_rattlers']} (ext={hpart['counts']['extreme_hull']}, "
            f"front={hpart['counts']['frontier_non_extreme']}, int={hpart['counts']['strict_interior']}), "
            f"sym={sym_b}"
        )

    # ------------------------------------------------------------------
    # 2. Arm A — Vacancy-Relocation Surgery (32 surgical + 4 controls = 36 runs)
    # ------------------------------------------------------------------
    print("\n--- Running Arm A (32 surgical + 4 controls = 36 runs) ---")
    t_arm_a = time.perf_counter()
    arm_a_tasks: List[Dict[str, Any]] = []
    for n_str, sltp_it, pol_ev, seed_base in (("217", 60, 100, 22100), ("697", 40, 80, 22600)):
        b = baselines[n_str]
        for s_idx in range(16):
            fam = (
                "A1_boundary_pocket" if s_idx < 4
                else "A2_hybrid_delaunay_boundary" if s_idx < 8
                else "A3_core_relaxed_shear" if s_idx < 12
                else "A4_sequential_del1_ins1"
            )
            arm_a_tasks.append({
                "n": b["n"],
                "seed_id": f"n{b['n']}_surg_{s_idx:02d}",
                "family": fam,
                "is_control": False,
                "c_base": b["c_base_spec"],
                "D_base": b["D_ratio"],
                "P_base": b["_P_norm"],
                "s1_verts": b["_S1_verts"],
                "rattlers": b["rattlers"],
                "baseline_extreme_rattlers": b["rattler_hull_partition_exact_1e85"]["extreme_hull"],
                "baseline_interior_rattlers": b["rattler_hull_partition_exact_1e85"]["strict_interior"],
                "sltp_iters": sltp_it,
                "polish_evals": pol_ev,
                "rng_seed": seed_base + s_idx,
            })
        for c_idx in range(2):
            arm_a_tasks.append({
                "n": b["n"],
                "seed_id": f"ctrl_{c_idx}",
                "family": "ctrl_fresh_shifted_a2",
                "is_control": True,
                "c_base": b["c_base_spec"],
                "D_base": b["D_ratio"],
                "P_base": b["_P_norm"],
                "s1_verts": b["_S1_verts"],
                "rattlers": b["rattlers"],
                "baseline_extreme_rattlers": [],
                "baseline_interior_rattlers": [],
                "sltp_iters": sltp_it,
                "polish_evals": pol_ev,
                "rng_seed": seed_base + 100 + c_idx,
            })

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        arm_a_raw = list(ex.map(run_arm_a_single_task, arm_a_tasks))

    arm_a_surgical = [r for r in arm_a_raw if not r["is_control"]]
    arm_a_controls = [r for r in arm_a_raw if r["is_control"]]

    arm_a_verdict_pooled = evaluate_arm_a_gate(arm_a_surgical)
    arm_a_verdict_217 = evaluate_arm_a_gate([r for r in arm_a_surgical if r["n"] == 217])
    arm_a_verdict_697 = evaluate_arm_a_gate([r for r in arm_a_surgical if r["n"] == 697])

    # Persist certificates for best-per-family and any improving/0-rattler runs
    for n_val in (217, 697):
        sub = [r for r in arm_a_surgical if r["n"] == n_val]
        best_by_fam: Dict[str, Dict[str, Any]] = {}
        for r in sub:
            f = r["family"]
            if f not in best_by_fam or r["c_exact"] > best_by_fam[f]["c_exact"]:
                best_by_fam[f] = r
            if r["delta_c"] > ARM_A_GUARD or r["stage1_primary"]["n_stage1_rattlers"] == 0:
                persisted_coords[f"armA_{r['seed_id']}"] = r["_cert"]
        for r in best_by_fam.values():
            persisted_coords[f"armA_{r['seed_id']}"] = r["_cert"]
        for r in [x for x in arm_a_controls if x["n"] == n_val]:
            persisted_coords[f"armA_n{n_val}_{r['seed_id']}"] = r["_cert"]

    print(
        f"[Arm A done in {time.perf_counter() - t_arm_a:.1f}s] "
        f"POOLED={arm_a_verdict_pooled['verdict']} | "
        f"217={arm_a_verdict_217['verdict']} (best dC={arm_a_verdict_217['best_delta_c']:+.2e}, rat={arm_a_verdict_217['best_n_rat_1e7']}) | "
        f"697={arm_a_verdict_697['verdict']} (best dC={arm_a_verdict_697['best_delta_c']:+.2e}, rat={arm_a_verdict_697['best_n_rat_1e7']})"
    )

    # ------------------------------------------------------------------
    # 3. Arm B Enumeration on [1100, 1600] (Spec §4.1–§4.2)
    # ------------------------------------------------------------------
    print("\n--- Enumerating [1100, 1600] exact D6-reachable pool & grid228 all-shift baseline ---")
    t_enum = time.perf_counter()
    range_b = list(range(1100, 1601))
    for n_chk in range_b:
        assert_not_n_confirm(n_chk, "range_b")

    # 3a. Exact D6-minimal-shell reachable pool (R-N1, R-N2)
    shells_b = enumerate_d6_shells(q_max_bound=650)
    d6_pool: Dict[int, Dict[str, Any]] = {}
    for n in range_b:
        cut = build_d6_origin_cut(n, shells_b)
        if cut is not None:
            d6_pool[n] = cut

    # Deterministic B1 selection: top-2 peaks first, then bottom-2 cliffs (spacing >= 50, tie smaller n)
    b1_selected: List[Tuple[str, int]] = []
    chosen_b1_ns: List[int] = []
    # Peaks (descending c_d6_origin, tie smaller n)
    for n in sorted(d6_pool.keys(), key=lambda x: (-d6_pool[x]["c_d6_origin"], x)):
        if all(abs(n - prev) >= 50 for prev in chosen_b1_ns):
            b1_selected.append(("B1_peak", n))
            chosen_b1_ns.append(n)
            if len(chosen_b1_ns) == 2:
                break
    # Cliffs (ascending c_d6_origin, tie smaller n, spaced >= 50 from ALL previous B1 targets)
    for n in sorted(d6_pool.keys(), key=lambda x: (d6_pool[x]["c_d6_origin"], x)):
        if all(abs(n - prev) >= 50 for prev in chosen_b1_ns):
            b1_selected.append(("B1_cliff", n))
            chosen_b1_ns.append(n)
            if len(chosen_b1_ns) == 4:
                break
    assert len(b1_selected) == 4, f"Could not select 4 spaced B1 targets from {len(d6_pool)} reachable"

    # 3b. Exact grid228 all-shift baseline on [1100, 1600] + calibration controls (506, 697)
    calib_ns = [506, 697]
    for cn in calib_ns:
        assert_not_n_confirm(cn, "calibration")
    all_grid_ns = calib_ns + range_b
    grid228_all = compute_grid228_baseline(all_grid_ns, n_workers=n_workers, return_pts_for=None)

    # Select 4 deepest grid228 cliffs in [1100, 1600] (spacing >= 50, tie smaller n)
    b2_cliffs: List[int] = []
    for n in sorted(range_b, key=lambda x: (grid228_all[x]["c_grid228"], x)):
        if all(abs(n - prev) >= 50 for prev in b2_cliffs):
            b2_cliffs.append(n)
            if len(b2_cliffs) == 4:
                break
    assert len(b2_cliffs) == 4

    print(
        f"[Enumeration done in {time.perf_counter() - t_enum:.1f}s] "
        f"D6-reachable in [1100,1600]: {len(d6_pool)} integers; "
        f"B1={[(r, n, round(d6_pool[n]['c_d6_origin'], 4)) for r, n in b1_selected]}; "
        f"B2_cliffs={[(n, round(grid228_all[n]['c_grid228'], 4)) for n in b2_cliffs]}"
    )

    # ------------------------------------------------------------------
    # 4. Arm B1 — Matched-Budget D6 vs Unconstrained (48 runs)
    # ------------------------------------------------------------------
    print("\n--- Running Arm B1 (4 targets x (6 D6 + 6 unconstrained) = 48 runs) ---")
    t_b1 = time.perf_counter()
    b1_d6_tasks: List[Dict[str, Any]] = []
    b1_unc_tasks: List[Dict[str, Any]] = []

    for t_idx, (role, n) in enumerate(b1_selected):
        cut = d6_pool[n]
        pts_d6 = np.array([a2_int_to_xy(a, b) for (a, b) in cut["pts_int"]], dtype=np.float64)
        pts_g228 = np.array([a2_int_to_xy(a, b) for (a, b) in grid228_all[n]["pts_ab"]], dtype=np.float64)
        for s_idx in range(6):
            b1_d6_tasks.append({
                "n": n,
                "role": role,
                "seed_idx": s_idx,
                "orbits": cut["orbits"],
                "sltp_iters": 35,
                "polish_evals": 60,
                "rng_seed": 22300 + 20 * t_idx + s_idx,
            })
            b1_unc_tasks.append({
                "n": n,
                "arm": "B1",
                "role": role,
                "seed_idx": s_idx,
                "pts_grid228": pts_g228,
                "pts_d6": pts_d6,
                "sltp_iters": 35,
                "polish_evals": 60,
                "rng_seed": 22400 + 20 * t_idx + s_idx,
            })

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        b1_d6_runs = list(ex.map(run_arm_b1_d6_task, b1_d6_tasks))
        b1_unc_runs = list(ex.map(run_arm_b_unconstrained_task, b1_unc_tasks))

    # Post-process B1 winners with full multi-tol Stage-1 + Stage-2 diagnostics
    b1_summary: List[Dict[str, Any]] = []
    for role, n in b1_selected:
        d6_sub = [r for r in b1_d6_runs if r["n"] == n]
        unc_sub = [r for r in b1_unc_runs if r["n"] == n]
        w_d6 = max(d6_sub, key=lambda r: r["c_exact"])
        w_unc = max(unc_sub, key=lambda r: r["c_exact"])

        mt_d6 = run_stage1_multitol(w_d6["_P_norm"])
        s2_d6 = run_stage2_diag(w_d6["_P_norm"], tol=TOL_PRIMARY)
        s2_d6_1e8 = run_stage2_diag(w_d6["_P_norm"], tol=1e-8)

        mt_unc = run_stage1_multitol(w_unc["_P_norm"])
        s2_unc = run_stage2_diag(w_unc["_P_norm"], tol=TOL_PRIMARY)

        persisted_coords[f"armB1_n{n}_d6_winner"] = w_d6["_cert"]
        persisted_coords[f"armB1_n{n}_unc_winner"] = w_unc["_cert"]

        gap = w_unc["c_exact"] - w_d6["c_exact"]
        b1_summary.append({
            "n": n,
            "role": role,
            "c_d6_origin": d6_pool[n]["c_d6_origin"],
            "c_grid228": grid228_all[n]["c_grid228"],
            "c_best_D6": w_d6["c_exact"],
            "c_best_D6_str": w_d6["c_exact_str"],
            "d6_winner_seed": w_d6["seed_label"],
            "d6_winner_sym_order": w_d6["approx_o2_sym_order"],
            "d6_winner_multitol": mt_d6,
            "d6_winner_zero_rattler_robust": mt_d6["zero_rattler_robust"],
            "d6_winner_stage2_1e7": s2_d6,
            "d6_winner_stage2_1e8": s2_d6_1e8,
            "c_best_unconstrained": w_unc["c_exact"],
            "c_best_unconstrained_str": w_unc["c_exact_str"],
            "unc_winner_seed": w_unc["seed_label"],
            "unc_winner_sym_order": w_unc["approx_o2_sym_order"],
            "unc_winner_multitol": mt_unc,
            "unc_winner_stage2_1e7": s2_unc,
            "gap_unc_minus_D6": gap,
        })
        print(
            f"  [B1 {role} n={n}] D6={w_d6['c_exact']:.6f} (rat={mt_d6['n_rat_1e7']}, rob0={mt_d6['zero_rattler_robust']}, "
            f"s2={s2_d6['stage2_status']}/E+={s2_d6.get('e_plus_empty')}/svd={s2_d6.get('svd_full_rank')}, sym={w_d6['approx_o2_sym_order']}) | "
            f"UNC={w_unc['c_exact']:.6f} (rat={mt_unc['n_rat_1e7']}, sym={w_unc['approx_o2_sym_order']}) | gap={gap:+.6f}"
        )

    # Evaluate Arm B1 Gate (Spec §4.4)
    falsify_b1 = all(
        (row["gap_unc_minus_D6"] >= ARM_B1_GAP)
        and (row["unc_winner_sym_order"] <= 2 or (row["unc_winner_multitol"]["n_rat_1e7"] or 0) >= 1)
        for row in b1_summary
    )
    support_b1 = any(
        (row["role"] == "B1_peak")
        and (row["gap_unc_minus_D6"] < ARM_B1_GAP)
        and row["d6_winner_zero_rattler_robust"]
        and (row["d6_winner_stage2_1e7"]["stage2_status"] == "ok")
        and bool(row["d6_winner_stage2_1e7"].get("e_plus_empty"))
        and bool(row["d6_winner_stage2_1e7"].get("svd_full_rank"))
        for row in b1_summary
    )
    if falsify_b1:
        b1_verdict = "FALSIFY_H_C22_8_SymmetryBrokenAll4 [E]"
    elif support_b1:
        b1_verdict = "SUPPORT_H_C22_8_D6PeakSurvives [E]"
    else:
        b1_verdict = "INCONCLUSIVE_D6_RattlerOrTie [E]"
    print(f"[Arm B1 done in {time.perf_counter() - t_b1:.1f}s] VERDICT = {b1_verdict}")

    # ------------------------------------------------------------------
    # 5. Arm B2 — Deepest All-Shift Cliffs (24 runs) + Calibration (12 runs)
    # ------------------------------------------------------------------
    print("\n--- Running Arm B2 (4 cliffs x 6 seeds + 2 calibration controls x 6 seeds = 36 runs) ---")
    t_b2 = time.perf_counter()
    b2_tasks: List[Dict[str, Any]] = []
    for t_idx, n in enumerate(b2_cliffs):
        pts_g228 = np.array([a2_int_to_xy(a, b) for (a, b) in grid228_all[n]["pts_ab"]], dtype=np.float64)
        for s_idx in range(6):
            b2_tasks.append({
                "n": n,
                "arm": "B2",
                "role": "B2_cliff",
                "seed_idx": s_idx,
                "pts_grid228": pts_g228,
                "pts_d6": None,
                "sltp_iters": 35,
                "polish_evals": 60,
                "rng_seed": 22500 + 20 * t_idx + s_idx,
            })
    for c_idx, n in enumerate(calib_ns):
        pts_g228 = np.array([a2_int_to_xy(a, b) for (a, b) in grid228_all[n]["pts_ab"]], dtype=np.float64)
        for s_idx in range(6):
            b2_tasks.append({
                "n": n,
                "arm": "B2_calibration",
                "role": "calibration_control",
                "seed_idx": s_idx,
                "pts_grid228": pts_g228,
                "pts_d6": None,
                "sltp_iters": 35,
                "polish_evals": 60,
                "rng_seed": 22700 + 20 * c_idx + s_idx,
            })

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        b2_all_runs = list(ex.map(run_arm_b_unconstrained_task, b2_tasks))

    b2_cliff_runs = [r for r in b2_all_runs if r["arm"] == "B2"]
    b2_calib_runs = [r for r in b2_all_runs if r["arm"] == "B2_calibration"]

    b2_cliff_summary: List[Dict[str, Any]] = []
    for n in b2_cliffs:
        sub = [r for r in b2_cliff_runs if r["n"] == n]
        w = max(sub, key=lambda r: r["c_exact"])
        mt = run_stage1_multitol(w["_P_norm"])
        persisted_coords[f"armB2_cliff_n{n}_winner"] = w["_cert"]
        c_g = grid228_all[n]["c_grid228"]
        b2_cliff_summary.append({
            "n": n,
            "c_grid228": c_g,
            "c_best": w["c_exact"],
            "c_best_str": w["c_exact_str"],
            "delta_above_grid228": w["c_exact"] - c_g,
            "winner_seed": w["seed_label"],
            "winner_multitol": mt,
            "winner_sym_order": w["approx_o2_sym_order"],
        })
        print(
            f"  [B2 cliff n={n}] grid228={c_g:.6f} -> c_best={w['c_exact']:.6f} "
            f"(+{w['c_exact'] - c_g:.6f}, rat={mt['n_rat_1e7']}, sym={w['approx_o2_sym_order']})"
        )

    calib_refs = {506: C_REF_506, 697: C_REF_697}
    b2_calib_summary: List[Dict[str, Any]] = []
    for n in calib_ns:
        sub = [r for r in b2_calib_runs if r["n"] == n]
        w = max(sub, key=lambda r: r["c_exact"])
        mt = run_stage1_multitol(w["_P_norm"])
        persisted_coords[f"armB2_calib_n{n}_winner"] = w["_cert"]
        c_ref = calib_refs[n]
        c_g = grid228_all[n]["c_grid228"]
        b2_calib_summary.append({
            "n": n,
            "c_ref_audited": c_ref,
            "c_grid228": c_g,
            "c_best_6seed": w["c_exact"],
            "c_best_6seed_str": w["c_exact_str"],
            "shortfall_vs_ref": c_ref - w["c_exact"],
            "delta_above_grid228": w["c_exact"] - c_g,
            "winner_seed": w["seed_label"],
            "winner_n_rat_1e7": mt["n_rat_1e7"],
        })
        print(
            f"  [B2 calib n={n}] ref={c_ref:.6f}, grid228={c_g:.6f}, "
            f"6-seed best={w['c_exact']:.6f} (shortfall={c_ref - w['c_exact']:+.6f})"
        )

    c_bar_cliff = float(np.mean([row["c_best"] for row in b2_cliff_summary]))
    c_min_cliff = float(np.min([row["c_best"] for row in b2_cliff_summary]))
    delta_above_a2 = float(np.mean([row["delta_above_grid228"] for row in b2_cliff_summary]))
    mean_calib_shortfall = float(np.mean([row["shortfall_vs_ref"] for row in b2_calib_summary]))

    if c_bar_cliff >= 0.250 and c_min_cliff >= 0.220:
        b2_verdict = "CERTIFIED_HIGH_CLIFF_FLOOR_H_C22_5 [V/E]"
    elif c_bar_cliff < 0.220:
        b2_verdict = "BEST_FOUND_BELOW_0220_E [E]"
    else:
        b2_verdict = "INCONCLUSIVE_IntermediateBand [E]"

    print(
        f"[Arm B2 done in {time.perf_counter() - t_b2:.1f}s] "
        f"c_bar={c_bar_cliff:.6f}, c_min={c_min_cliff:.6f}, d_A2={delta_above_a2:+.6f}, "
        f"calib_shortfall={mean_calib_shortfall:+.6f} => VERDICT = {b2_verdict}"
    )

    # ------------------------------------------------------------------
    # 6. Strip transient numpy arrays & persist JSON + GZ certificates
    # ------------------------------------------------------------------
    def strip_private(d: Dict[str, Any]) -> Dict[str, Any]:
        return {k: v for k, v in d.items() if not k.startswith("_")}

    end_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    elapsed_total = time.perf_counter() - t_start

    grid228_stats = {
        "n_range": [1100, 1600],
        "n_centers": 228,
        "min_c_grid228": float(min(grid228_all[n]["c_grid228"] for n in range_b)),
        "max_c_grid228": float(max(grid228_all[n]["c_grid228"] for n in range_b)),
        "mean_c_grid228": float(np.mean([grid228_all[n]["c_grid228"] for n in range_b])),
        "argmin_n": min(range_b, key=lambda n: (grid228_all[n]["c_grid228"], n)),
        "argmax_n": max(range_b, key=lambda n: (grid228_all[n]["c_grid228"], -n)),
    }

    report = {
        "meta": {
            "spec_id": SPEC_ID,
            "git_head_sha": git_head_sha(),
            "spec_sha256": sha256_file(SPEC_PATH) if SPEC_PATH.exists() else None,
            "script_sha256": sha256_file(Path(__file__).resolve()),
            "opened_inputs": _OPENED_INPUTS,
            "confirm_peeks": CONFIRM_PEEKS_GUARD,
            "n_confirm_banned": sorted(N_CONFIRM),
            "start_utc": start_utc,
            "end_utc": end_utc,
            "elapsed_sec": elapsed_total,
            "n_workers": n_workers,
            "smoke_test": False,
            "highs_limits": {
                "threads": 1,
                "simplex_iteration_limit": SIMPLEX_ITER_LIMIT,
                "ipm_iteration_limit": IPM_ITER_LIMIT,
            },
            "calibration_constants": {
                "c_ref_506": C_REF_506,
                "c_ref_697": C_REF_697,
            },
        },
        "baselines": {k: strip_private(v) for k, v in baselines.items()},
        "arm_a": {
            "verdict_pooled_headline": arm_a_verdict_pooled,
            "verdict_n217": arm_a_verdict_217,
            "verdict_n697": arm_a_verdict_697,
            "surgical_runs": [strip_private(r) for r in arm_a_surgical],
            "arm_a_controls": [strip_private(r) for r in arm_a_controls],
        },
        "arm_b1": {
            "verdict": b1_verdict,
            "n_d6_reachable_in_1100_1600": len(d6_pool),
            "selected_targets": [{"role": role, "n": n} for role, n in b1_selected],
            "target_summaries": b1_summary,
            "d6_runs": [strip_private(r) for r in b1_d6_runs],
            "unconstrained_runs": [strip_private(r) for r in b1_unc_runs],
        },
        "arm_b2": {
            "verdict": b2_verdict,
            "grid228_stats_1100_1600": grid228_stats,
            "selected_cliff_ns": b2_cliffs,
            "c_bar_cliff": c_bar_cliff,
            "c_min_cliff": c_min_cliff,
            "delta_above_A2": delta_above_a2,
            "mean_calibration_shortfall": mean_calib_shortfall,
            "cliff_summaries": b2_cliff_summary,
            "calibration_summaries": b2_calib_summary,
            "cliff_runs": [strip_private(r) for r in b2_cliff_runs],
            "calibration_runs": [strip_private(r) for r in b2_calib_runs],
        },
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    with gzip.open(OUT_COORDS_GZ, "wt", encoding="utf-8") as gz:
        json.dump(
            {"spec_id": SPEC_ID, "git_head_sha": report["meta"]["git_head_sha"], "certificates": persisted_coords},
            gz,
        )

    print(
        f"\n=== SEALED EXECUTION COMPLETE in {elapsed_total:.1f}s ===\n"
        f"  JSON:   {OUT_JSON} ({OUT_JSON.stat().st_size} bytes)\n"
        f"  COORDS: {OUT_COORDS_GZ} ({OUT_COORDS_GZ.stat().st_size} bytes, {len(persisted_coords)} certs)\n"
        f"  Arm A (headline pooled): {arm_a_verdict_pooled['verdict']}\n"
        f"  Arm B1 (D6):             {b1_verdict}\n"
        f"  Arm B2 (all-shift):      {b2_verdict}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 22 Track 2 pre-registered audit")
    parser.add_argument("--smoke-test", action="store_true", help="Pre-seal smoke test only (0 files written)")
    parser.add_argument("--workers", type=int, default=8, help="Number of single-threaded worker processes")
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_test()
    else:
        run_sealed(n_workers=max(1, int(args.workers)))


if __name__ == "__main__":
    main()
