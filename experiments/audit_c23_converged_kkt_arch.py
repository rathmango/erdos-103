#!/usr/bin/env python3
"""
Cycle 23 Track 2 — Pre-Registered Converged KKT, Porous-Arch Rigidity, & Caveat C2/C3 Audit
Spec ID: cycle23-converged-kkt-arch-v2
Spec path: docs/specs/cycle23_converged_kkt_arch_spec.md

Self-contained script (ZERO imports from any audit_c19_* file; strict open_tracked allowlist;
confirm_peeks = 1 preserved; deterministic single-threaded BLAS/OMP/HiGHS pinning).
"""

from __future__ import annotations

import os

# Pin single-threaded BLAS/OMP/OpenMP BEFORE importing numpy/scipy (Spec §0.3)
for _env_var in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[_env_var] = "1"

import argparse
import functools
import gzip
import hashlib
import json
import math
import subprocess
import sys
import time
import warnings
from concurrent.futures import ProcessPoolExecutor, as_completed
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import mpmath as mp
import numpy as np
from scipy import linalg, optimize, sparse
from scipy.optimize import OptimizeWarning
from scipy.spatial import cKDTree

warnings.filterwarnings("ignore", message="Unrecognized options detected", category=OptimizeWarning)

# ---------------------------------------------------------------------------
# Constants, Allowlists, & Holdout Protection (Spec §0)
# ---------------------------------------------------------------------------

SPEC_ID = "cycle23-converged-kkt-arch-v2"
REPO_ROOT = Path(__file__).resolve().parent.parent
SPEC_PATH = REPO_ROOT / "docs" / "specs" / "cycle23_converged_kkt_arch_spec.md"
SCRIPT_PATH = Path(__file__).resolve()
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
OUT_JSON = RESULTS_DIR / "cycle23_converged_kkt_arch.json"
OUT_COORDS = RESULTS_DIR / "cycle23_converged_kkt_arch_coords.json.gz"

N_CONFIRM: Set[int] = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}
ALLOWLIST_SEALED: Set[str] = {
    "cycle20_u8_highprec_coords.json.gz",
    "cycle22_vacancy_d6_cliff.json",
    "cycle22_vacancy_d6_cliff_coords.json.gz",
}
ALLOWLIST_SMOKE: Set[str] = {"cycle15_sltp_pilot.json"}

SQRT3 = math.sqrt(3.0)
SQRT3_HALF = 0.5 * SQRT3

Q_DYADIC = 1 << 40
LIMB_MASK_20 = (1 << 20) - 1
DELTA_LIMIT = 1 << 52

MULTI_TOLS: Tuple[float, ...] = (1e-8, 1e-7, 1e-6)
TOL_PRIMARY = 1e-7
STAGE1_ESCAPE_THRESH = 1e-7
STAGE2_BOX = 1.0
STAGE2_TAU_SIGMA = 1e-7
STAGE2_SVD_GAP_MIN = 1e6
SYMMETRY_TOL = 1e-4

SIMPLEX_ITER_LIMIT = 50000
IPM_ITER_LIMIT = 500

# Cycle 21 verbatim Weyl/Farkas constants
Q0_BITS = 26
Q0_INT = 1 << Q0_BITS
LIMB_BITS_WEYL = 13
LIMB_MASK_WEYL = (1 << LIMB_BITS_WEYL) - 1
WORD_BITS = 30
L_UVM = 3
L_B = 5
DPS_SEARCH = 50
DPS_CERT = 120
DPS_GN = 100
Q_HP = 10**85

# Exact persisted reference values from allowlisted C22 JSON (Spec §0.2, §3.2, §4)
C22_SEED1_C_REF = 0.315362564253094753117083493542
C22_SEED1_RAT_REF = 10
C_REF_2A: Dict[int, float] = {
    506: 0.316918432796628761690255748486,
    697: 0.302871454675194008632785093515,
}
C22_GRID228_REF: Dict[int, float] = {
    506: 0.10490405193672434,
    697: 0.10032445153529242,
    1165: 0.16214014117636258,
    1261: 0.24823965945925047,
    1395: 0.09199494045904472,
    1483: 0.28839963995022416,
    1573: 0.06585142514387014,
}
C22_1165_UNCON_REF = 0.262340171790641862757217511237

OPENED_INPUTS: List[Dict[str, Any]] = []


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def git_head_sha() -> str:
    res = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout.strip()


def assert_not_n_confirm(n: int, context: str = "") -> None:
    if int(n) in N_CONFIRM:
        raise RuntimeError(f"HOLDOUT VIOLATION: n={n} is in N_CONFIRM ({context})")


def open_tracked(path: Path, mode_smoke: bool, keys_accessed: Sequence[str]) -> Any:
    resolved = path.resolve()
    name = resolved.name
    assert "cycle19" not in name.lower(), f"FORBIDDEN cycle19 access: {resolved}"
    allow = ALLOWLIST_SMOKE if mode_smoke else ALLOWLIST_SEALED
    assert name in allow, f"File {name} not in allowlist ({sorted(allow)})"
    OPENED_INPUTS.append({"file": name, "keys": list(keys_accessed)})
    if name.endswith(".gz"):
        with gzip.open(resolved, "rt", encoding="utf-8") as f:
            return json.load(f)
    with open(resolved, "r", encoding="utf-8") as f:
        return json.load(f)


def thue_area_term(n: int) -> float:
    return math.sqrt((2.0 * SQRT3 / math.pi) * float(n))


# ---------------------------------------------------------------------------
# 1. Exact Oracles (Q = 2^40 3-Limb + Q = 10^85 All-Pairs Big-Int)
# ---------------------------------------------------------------------------

def exact_dyadic_oracle(
    P: np.ndarray,
    Q: int = Q_DYADIC,
    n_frac_checks: int = 200,
    block_size: int = 128,
) -> Dict[str, Any]:
    """Overflow-free 3-limb base-2^20 exact uint64 all-pairs oracle at Q = 2^40 (Spec §2.1)."""
    P_arr = np.asarray(P, dtype=np.float64)
    n = int(P_arr.shape[0])
    assert n >= 2 and P_arr.shape == (n, 2)
    assert np.all(np.isfinite(P_arr)), "Non-finite coordinates in oracle"

    xs = [int(round(float(P_arr[i, 0]) * Q)) for i in range(n)]
    ys = [int(round(float(P_arr[i, 1]) * Q)) for i in range(n)]

    max_abs_coord = max(max(abs(x) for x in xs), max(abs(y) for y in ys))
    assert max_abs_coord < (DELTA_LIMIT // 2), (
        f"Coordinate magnitude {max_abs_coord} risks |delta| >= 2^52"
    )

    xa = np.array(xs, dtype=np.int64)
    ya = np.array(ys, dtype=np.int64)

    best_min_key: Optional[Tuple[int, int, int]] = None
    best_min_pair: Tuple[int, int] = (0, 1)
    best_max_key: Optional[Tuple[int, int, int]] = None
    best_max_pair: Tuple[int, int] = (0, 1)

    mask_u64 = np.uint64(LIMB_MASK_20)
    shift20 = np.uint64(20)
    shift40 = np.uint64(40)

    for i0 in range(0, n, block_size):
        i1 = min(n, i0 + block_size)
        if i0 >= n - 1:
            break
        dx_raw = np.abs(xa[i0:i1, None] - xa[None, i0 + 1 :])
        dy_raw = np.abs(ya[i0:i1, None] - ya[None, i0 + 1 :])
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

        rows_idx = np.arange(i1 - i0)[:, None]
        cols_idx = np.arange(n - (i0 + 1))[None, :]
        valid = cols_idx >= rows_idx
        if not np.any(valid):
            continue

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
    assert min_d2_int > 0, "Degenerate duplicate quantized points"

    total_pairs = n * (n - 1) // 2
    check_pairs: List[Tuple[int, int]] = [best_min_pair, best_max_pair]
    seen = {best_min_pair, best_max_pair}
    step = max(1, total_pairs // max(1, n_frac_checks - 2))

    def unrank_pair(k_idx: int) -> Tuple[int, int]:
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

    with mp.workdps(60):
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


def exact_c_from_bigints(xs: Sequence[int], ys: Sequence[int]) -> Dict[str, Any]:
    """Exact full all-pairs Python big-int ratio oracle for Q = 10^85 (Spec §2.2, B-P3)."""
    n = len(xs)
    min_d2: Optional[int] = None
    max_d2 = -1
    argmin_pair = (0, 1)
    argmax_pair = (0, 1)
    for i in range(n):
        xi, yi = xs[i], ys[i]
        for j in range(i + 1, n):
            dx = xi - xs[j]
            dy = yi - ys[j]
            d2 = dx * dx + dy * dy
            if min_d2 is None or d2 < min_d2:
                min_d2 = d2
                argmin_pair = (i, j)
            if d2 > max_d2:
                max_d2 = d2
                argmax_pair = (i, j)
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
            "argmin_pair": [argmin_pair[0], argmin_pair[1]],
            "argmax_pair": [argmax_pair[0], argmax_pair[1]],
            "D_ratio": float(d_ratio_mp),
            "D_ratio_str": mp.nstr(d_ratio_mp, 30),
            "c_exact": float(c_exact_mp),
            "c_exact_str": mp.nstr(c_exact_mp, 30),
            "P_norm": P_norm,
        }


# ---------------------------------------------------------------------------
# 2. Exact Integer Hull, Exact Integer Half-Plane Peeling (B-P2, R3), & rho_indiv (B-B2, R1)
# ---------------------------------------------------------------------------

def exact_int_convex_hull_indices(xs: Sequence[int], ys: Sequence[int]) -> List[int]:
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
    return lower[:-1] + upper[:-1]


def exact_int_hull_partition(
    xs: Sequence[int], ys: Sequence[int], query_indices: Sequence[int]
) -> Dict[str, Any]:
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


def _ray_half(bx: int, by: int) -> int:
    return 0 if (by > 0 or (by == 0 and bx > 0)) else 1


def _cmp_int_rays(a: Tuple[int, int], b: Tuple[int, int]) -> int:
    ha = _ray_half(a[0], a[1])
    hb = _ray_half(b[0], b[1])
    if ha != hb:
        return -1 if ha < hb else 1
    cross = a[0] * b[1] - a[1] * b[0]
    if cross > 0:
        return -1
    if cross < 0:
        return 1
    return 0


def _sort_and_dedup_int_rays(rays: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
    nz = [(bx, by) for (bx, by) in rays if bx != 0 or by != 0]
    if len(nz) <= 1:
        return nz
    nz.sort(key=functools.cmp_to_key(_cmp_int_rays))
    dedup: List[Tuple[int, int]] = [nz[0]]
    for r in nz[1:]:
        prev = dedup[-1]
        if prev[0] * r[1] - prev[1] * r[0] == 0 and prev[0] * r[0] + prev[1] * r[1] > 0:
            continue
        dedup.append(r)
    if len(dedup) >= 2:
        first, last = dedup[0], dedup[-1]
        if first[0] * last[1] - first[1] * last[0] == 0 and first[0] * last[0] + first[1] * last[1] > 0:
            dedup.pop()
    return dedup


def _int_ray_angle_f64(bx: int, by: int) -> float:
    mb = max(abs(bx).bit_length(), abs(by).bit_length())
    if mb > 500:
        sh = mb - 500
        return math.atan2(float(by >> sh), float(bx >> sh))
    return math.atan2(float(by), float(bx))


def _eval_int_ray_caging(rays: List[Tuple[int, int]]) -> Tuple[bool, float, bool]:
    """
    Exact integer closed-half-plane test (B-P2, N-d):
      Returns (peels_closed_halfplane, max_gap_f64, is_near_pi).
      Counts rays AFTER positive-collinear deduplication (N-d).
    """
    dedup = _sort_and_dedup_int_rays(rays)
    m = len(dedup)
    if m <= 1:
        return True, 2.0 * math.pi, False

    peels = False
    for j in range(m):
        ax, ay = dedup[j]
        bx, by = dedup[(j + 1) % m]
        det = ax * by - ay * bx
        dot = ax * bx + ay * by
        if det < 0 or (det == 0 and dot < 0):
            peels = True
            break

    angs = sorted(_int_ray_angle_f64(bx, by) for (bx, by) in dedup)
    max_gap = 0.0
    for j in range(m):
        nxt = angs[j + 1] if j + 1 < m else angs[0] + 2.0 * math.pi
        g = nxt - angs[j]
        if g > max_gap:
            max_gap = g
    is_near_pi = abs(max_gap - math.pi) < 1e-6
    return peels, max_gap, is_near_pi


def extract_active_pairs_norm(
    P_norm: np.ndarray, tol: float
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]], Optional[float], Optional[float], float, float]:
    """Fast exact active strut/cable pair extraction from normalized P_norm."""
    n = len(P_norm)
    iu, ju = np.triu_indices(n, k=1)
    diff = P_norm[iu] - P_norm[ju]
    dists = np.hypot(diff[:, 0], diff[:, 1])
    min_d = float(np.min(dists))
    max_d = float(np.max(dists))
    s_mask = dists <= min_d + tol
    c_mask = dists >= max_d - tol
    s_idx = np.flatnonzero(s_mask)
    c_idx = np.flatnonzero(c_mask)
    struts = [(int(iu[k]), int(ju[k])) for k in s_idx]
    cables = [(int(iu[k]), int(ju[k])) for k in c_idx]
    s_inact = dists[~s_mask] - min_d
    c_inact = max_d - dists[~c_mask]
    min_s_gap = float(np.min(s_inact)) if len(s_inact) > 0 else None
    min_c_gap = float(np.min(c_inact)) if len(c_inact) > 0 else None
    return struts, cables, min_s_gap, min_c_gap, min_d, max_d


def extract_active_pairs_exact_hp(
    xs_int: Sequence[int], ys_int: Sequence[int], min_d2_int: int, max_d2_int: int, tol_hp: float = 1e-50
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
    """Exact active pair extraction at tol = 1e-50 directly on Q = 10^85 integer coordinates."""
    n = len(xs_int)
    with mp.workdps(120):
        s_thresh_mp = mp.mpf(min_d2_int) * (mp.mpf(1) + mp.mpf(tol_hp)) ** 2
        c_thresh_mp = mp.mpf(max_d2_int) * (mp.mpf(1) - mp.mpf(tol_hp)) ** 2
        s_thresh = int(mp.ceil(s_thresh_mp))
        c_thresh = int(mp.floor(c_thresh_mp))
    struts: List[Tuple[int, int]] = []
    cables: List[Tuple[int, int]] = []
    for i in range(n):
        xi, yi = xs_int[i], ys_int[i]
        for j in range(i + 1, n):
            dx = xi - xs_int[j]
            dy = yi - ys_int[j]
            d2 = dx * dx + dy * dy
            if d2 <= s_thresh:
                struts.append((i, j))
            if d2 >= c_thresh:
                cables.append((i, j))
    return struts, cables


def run_stage1_exact_int(
    xs_int: Sequence[int],
    ys_int: Sequence[int],
    struts: Sequence[Tuple[int, int]],
    cables: Sequence[Tuple[int, int]],
) -> Dict[str, Any]:
    """
    Exact integer half-plane Stage-1 peeling (B-P2, R3, N-d):
      1) Standard closed-half-plane cascade -> S1, rattlers, near_pi_ambiguous survivors,
         n_rat_upper = |rattlers| + |near_pi_ambiguous|.
      2) Independent strict cascade (R3) that NEVER peels a near-pi vertex -> n_rat_strict.
    """
    n = len(xs_int)
    adj_s: List[List[int]] = [[] for _ in range(n)]
    adj_c: List[List[int]] = [[] for _ in range(n)]
    for i, j in struts:
        adj_s[i].append(j)
        adj_s[j].append(i)
    for i, j in cables:
        adj_c[i].append(j)
        adj_c[j].append(i)

    def rays_for(v: int, active_set: Set[int]) -> List[Tuple[int, int]]:
        xv, yv = xs_int[v], ys_int[v]
        out: List[Tuple[int, int]] = []
        for q in adj_s[v]:
            if q in active_set:
                out.append((xv - xs_int[q], yv - ys_int[q]))
        for q in adj_c[v]:
            if q in active_set:
                out.append((xs_int[q] - xv, ys_int[q] - yv))
        return out

    # Cascade 1: Standard closed-half-plane (gap >= pi)
    active = set(range(n))
    rounds: List[int] = []
    while True:
        to_peel: List[int] = []
        for v in sorted(active):
            peels, _, _ = _eval_int_ray_caging(rays_for(v, active))
            if peels:
                to_peel.append(v)
        if not to_peel:
            break
        rounds.append(len(to_peel))
        for v in to_peel:
            active.remove(v)

    s1_sorted = sorted(active)
    rattlers = sorted(set(range(n)) - active)
    near_pi_surv: List[int] = []
    for v in s1_sorted:
        _, _, is_np = _eval_int_ray_caging(rays_for(v, active))
        if is_np:
            near_pi_surv.append(v)

    # Cascade 2 (R3): Strict cascade never peeling any near-pi vertex
    active_strict = set(range(n))
    while True:
        to_peel_s: List[int] = []
        for v in sorted(active_strict):
            dedup = _sort_and_dedup_int_rays(rays_for(v, active_strict))
            if len(dedup) <= 1:
                to_peel_s.append(v)
            else:
                peels, _, is_np = _eval_int_ray_caging(dedup)
                if peels and not is_np:
                    to_peel_s.append(v)
        if not to_peel_s:
            break
        for v in to_peel_s:
            active_strict.remove(v)

    rattlers_strict = sorted(set(range(n)) - active_strict)
    s1_set = active
    core_struts = [(i, j) for (i, j) in struts if i in s1_set and j in s1_set]
    core_cables = [(i, j) for (i, j) in cables if i in s1_set and j in s1_set]

    return {
        "status": "ok",
        "S1": s1_sorted,
        "rattlers": rattlers,
        "near_pi_ambiguous": near_pi_surv,
        "rattlers_strict": rattlers_strict,
        "n_S1": len(s1_sorted),
        "n_peeled": len(rattlers),
        "n_near_pi_ambig": len(near_pi_surv),
        "n_rat_upper": len(rattlers) + len(near_pi_surv),
        "n_rat_strict": len(rattlers_strict),
        "stage1_rounds": rounds,
        "n_struts": len(struts),
        "n_cables": len(cables),
        "core_struts": core_struts,
        "core_cables": core_cables,
    }


def run_stage1_exact_multitol(
    ora: Dict[str, Any], tols: Sequence[float] = MULTI_TOLS
) -> Dict[str, Any]:
    xs_int = ora["xs_int"]
    ys_int = ora["ys_int"]
    P_norm = ora["P_norm"]
    by_tol: Dict[str, Any] = {}
    all_zero_upper = True
    for tol in tols:
        struts, cables, min_s_gap, min_c_gap, _, _ = extract_active_pairs_norm(P_norm, tol=tol)
        s1 = run_stage1_exact_int(xs_int, ys_int, struts, cables)
        key = f"{tol:.0e}"
        by_tol[key] = {
            "status": "ok",
            "n_S1": s1["n_S1"],
            "n_peeled": s1["n_peeled"],
            "n_near_pi_ambig": s1["n_near_pi_ambig"],
            "n_rat_upper": s1["n_rat_upper"],
            "n_rat_strict": s1["n_rat_strict"],
            "rattlers": s1["rattlers"],
            "near_pi_ambiguous": s1["near_pi_ambiguous"],
            "n_struts": s1["n_struts"],
            "n_cables": s1["n_cables"],
            "n_core_struts": len(s1["core_struts"]),
            "n_core_cables": len(s1["core_cables"]),
            "min_inactive_strut_gap": min_s_gap,
            "min_inactive_cable_gap": min_c_gap,
            "_core_struts": s1["core_struts"],
            "_core_cables": s1["core_cables"],
            "_all_struts": struts,
            "_all_cables": cables,
            "_S1": s1["S1"],
        }
        if s1["n_rat_upper"] != 0:
            all_zero_upper = False
    return {
        "by_tol": by_tol,
        "n_rat_upper_1e8": by_tol["1e-08"]["n_rat_upper"],
        "n_rat_upper_1e7": by_tol["1e-07"]["n_rat_upper"],
        "n_rat_upper_1e6": by_tol["1e-06"]["n_rat_upper"],
        "n_rat_peeled_1e7": by_tol["1e-07"]["n_peeled"],
        "n_rat_strict_1e7": by_tol["1e-07"]["n_rat_strict"],
        "n_near_pi_1e7": by_tol["1e-07"]["n_near_pi_ambig"],
        "zero_rattler_robust": bool(all_zero_upper and len(tols) == 3),
    }


def strip_private_multitol(mt: Dict[str, Any]) -> Dict[str, Any]:
    clean = {k: v for k, v in mt.items() if k != "by_tol"}
    clean["by_tol"] = {
        tk: {k2: v2 for k2, v2 in tv.items() if not k2.startswith("_")}
        for tk, tv in mt["by_tol"].items()
    }
    return clean


def certify_rattler_rho_indiv(
    xs_int: Sequence[int],
    ys_int: Sequence[int],
    Q: int,
    min_d2_int: int,
    max_d2_int: int,
    rattlers: Sequence[int],
    all_struts: Sequence[Tuple[int, int]],
    all_cables: Sequence[Tuple[int, int]],
) -> Dict[str, Any]:
    """
    Exact Fraction continuous-segment individual pocket certificate rho_indiv(p) [V]
    (Spec §2.4, B-B2, R1, N-d). Zero bisection; certifies ENTIRE segment [0, T_cert].
    """
    n = len(xs_int)
    adj_s: List[List[int]] = [[] for _ in range(n)]
    adj_c: List[List[int]] = [[] for _ in range(n)]
    for i, j in all_struts:
        adj_s[i].append(j)
        adj_s[j].append(i)
    for i, j in all_cables:
        adj_c[i].append(j)
        adj_c[j].append(i)

    per_rattler: List[Dict[str, Any]] = []
    w_fallback_count = 0

    for p in rattlers:
        xp, yp = xs_int[p], ys_int[p]
        raw_rays: List[Tuple[int, int]] = []
        for q in adj_s[p]:
            raw_rays.append((xp - xs_int[q], yp - ys_int[q]))
        for q in adj_c[p]:
            raw_rays.append((xs_int[q] - xp, ys_int[q] - yp))
        dedup = _sort_and_dedup_int_rays(raw_rays)
        m = len(dedup)
        w_fallback = False

        if m == 0:
            W = (1, 0)
        elif m == 1:
            W = dedup[0]
        else:
            angs = sorted(_int_ray_angle_f64(bx, by) for (bx, by) in dedup)
            best_gap = -1.0
            best_a = angs[0]
            for j in range(m):
                nxt = angs[j + 1] if j + 1 < m else angs[0] + 2.0 * math.pi
                g = nxt - angs[j]
                if g > best_gap:
                    best_gap = g
                    best_a = angs[j]
            # R1: unwrapped theta_b := theta_a + best_gap => theta_esc = theta_a + best_gap/2 + pi
            theta_esc = best_a + 0.5 * best_gap + math.pi
            wx = int(round(1_000_000.0 * math.cos(theta_esc)))
            wy = int(round(1_000_000.0 * math.sin(theta_esc)))
            W = (wx, wy) if (wx != 0 or wy != 0) else (1, 0)
            if best_gap >= math.pi - 1e-12:
                if min(W[0] * bx + W[1] * by for (bx, by) in dedup) < 0:
                    w_fallback = True
                    w_fallback_count += 1
                    W = (1, 0)

        wx, wy = W
        A_W = wx * wx + wy * wy
        norm_W = math.hypot(float(wx), float(wy))
        T_raw = 0.5 * float(Q) / norm_W

        # Closed-form minimum over all q != p (Spec §2.4 step 2)
        for q in range(n):
            if q == p:
                continue
            ux = xp - xs_int[q]
            uy = yp - ys_int[q]
            B_q = ux * wx + uy * wy
            C_q = ux * ux + uy * uy
            if B_q < 0:
                disc_s = B_q * B_q - A_W * (C_q - min_d2_int)
                if disc_s > 0:
                    t_s = (-float(B_q) - math.sqrt(float(disc_s))) / float(A_W)
                    if t_s < T_raw:
                        T_raw = t_s
            disc_c = B_q * B_q + A_W * (max_d2_int - C_q)
            if disc_c <= 0:
                T_raw = 0.0
                break
            t_c = (-float(B_q) + math.sqrt(float(disc_c))) / float(A_W)
            if t_c < T_raw:
                T_raw = t_c
            if T_raw <= 0.0:
                T_raw = 0.0
                break

        def verify_exact_segment(T_cand: Fraction) -> bool:
            if T_cand <= 0:
                return False
            A_f = Fraction(A_W)
            for q in range(n):
                if q == p:
                    continue
                ux = xp - xs_int[q]
                uy = yp - ys_int[q]
                B_q = ux * wx + uy * wy
                C_q = ux * ux + uy * uy
                # Cable endpoints (convexity => entire segment [0, T_cand])
                if C_q > max_d2_int:
                    return False
                val_end = A_f * T_cand * T_cand + 2 * B_q * T_cand + C_q
                if val_end > max_d2_int:
                    return False
                # Strut exact minimum on [0, T_cand]
                t_star = Fraction(-B_q, A_W)
                if t_star < 0:
                    t_star = Fraction(0)
                elif t_star > T_cand:
                    t_star = T_cand
                val_min = A_f * t_star * t_star + 2 * B_q * t_star + C_q
                if val_min < min_d2_int:
                    return False
            return True

        certified = False
        T_final = Fraction(0)
        if T_raw > 0.0:
            num_init = int(math.floor(0.999999 * T_raw * 1_000_000_000.0))
            if num_init > 0:
                T_cand = Fraction(num_init, 1_000_000_000)
                for _ in range(9):  # initial + up to 8 halvings (N-d)
                    if verify_exact_segment(T_cand):
                        certified = True
                        T_final = T_cand
                        break
                    T_cand = T_cand / 2
                    if T_cand == 0:
                        break

        rho_val = float(T_final) * norm_W / float(Q) if certified else 0.0
        per_rattler.append({
            "v": int(p),
            "W": [int(wx), int(wy)],
            "n_rays_dedup": m,
            "w_fallback": w_fallback,
            "segment_certified": certified,
            "T_cert_num": T_final.numerator,
            "T_cert_den": T_final.denominator,
            "rho_indiv": rho_val,
        })

    rhos = [r["rho_indiv"] for r in per_rattler]
    return {
        "n_rattlers": len(rattlers),
        "n_certified_pos": sum(1 for r in per_rattler if r["segment_certified"] and r["rho_indiv"] > 0.0),
        "max_rho_indiv": max(rhos) if rhos else 0.0,
        "min_rho_indiv": min(rhos) if rhos else 0.0,
        "median_rho_indiv": float(np.median(rhos)) if rhos else 0.0,
        "w_fallback_count": w_fallback_count,
        "per_rattler": per_rattler,
    }


def compute_k3_and_near6_anatomy(P_norm: np.ndarray, tol: float = TOL_PRIMARY, eta: float = 1e-5) -> Dict[str, Any]:
    """K3-domain decomposition (tol=1e-7) + micro-gap-immune |A \\ A_{6,eta}| at eta=1e-5 (Track 1C link)."""
    n = len(P_norm)
    tree = cKDTree(P_norm)
    # Unit edges at tol = 1e-7
    pairs_tol = tree.query_pairs(1.0 + tol, output_type="ndarray")
    adj: List[Set[int]] = [set() for _ in range(n)]
    if len(pairs_tol) > 0:
        for i, j in pairs_tol:
            ii, jj = int(i), int(j)
            adj[ii].add(jj)
            adj[jj].add(ii)

    # Unit triangles
    tris: List[Tuple[int, int, int]] = []
    edge_to_tris: Dict[Tuple[int, int], List[int]] = {}
    for i in range(n):
        for j in adj[i]:
            if j <= i:
                continue
            common = adj[i].intersection(adj[j])
            for k in common:
                if k <= j:
                    continue
                t_idx = len(tris)
                tris.append((i, j, k))
                for e in ((i, j), (i, k), (j, k)):
                    edge_to_tris.setdefault(e, []).append(t_idx)

    # Edge-sharing BFS components of unit triangles
    vis = [False] * len(tris)
    comp_vert_sizes: List[int] = []
    for t0 in range(len(tris)):
        if vis[t0]:
            continue
        q = [t0]
        vis[t0] = True
        verts: Set[int] = set()
        while q:
            cur = q.pop()
            a, b, c = tris[cur]
            verts.update((a, b, c))
            for e in ((a, b), (a, c), (b, c)):
                for nb in edge_to_tris[e]:
                    if not vis[nb]:
                        vis[nb] = True
                        q.append(nb)
        comp_vert_sizes.append(len(verts))
    comp_vert_sizes.sort(reverse=True)

    # Micro-gap-immune |A_{6, eta}| at eta = 1e-5
    pairs_eta = tree.query_pairs(1.0 + eta, output_type="ndarray")
    deg_eta = np.zeros(n, dtype=np.int32)
    if len(pairs_eta) > 0:
        np.add.at(deg_eta, pairs_eta[:, 0], 1)
        np.add.at(deg_eta, pairs_eta[:, 1], 1)
    n_near6 = int(np.sum(deg_eta == 6))
    return {
        "n_unit_triangles": len(tris),
        "n_k3_components": len(comp_vert_sizes),
        "largest_k3_domain_verts": comp_vert_sizes[0] if comp_vert_sizes else 0,
        "top5_k3_domain_verts": comp_vert_sizes[:5],
        "eta_near6": eta,
        "n_near_deg6": n_near6,
        "n_defect_sdiff_near_deg6": n - n_near6,
    }


def compute_bare_core_metrics(n_S1: int, ora: Dict[str, Any]) -> Dict[str, Any]:
    with mp.workdps(60):
        d_ratio_mp = mp.sqrt(mp.mpf(ora["max_d2_int"]) / mp.mpf(ora["min_d2_int"]))
        thue_s1 = mp.sqrt(mp.mpf(2) * mp.sqrt(mp.mpf(3)) / mp.pi * mp.mpf(n_S1))
        c_bare = thue_s1 - d_ratio_mp
        c_full = mp.sqrt(mp.mpf(2) * mp.sqrt(mp.mpf(3)) / mp.pi * mp.mpf(ora["n"])) - d_ratio_mp
        share = float((c_full - c_bare) / c_full) if abs(c_full) > mp.mpf("1e-15") else None
        return {
            "n_S1": n_S1,
            "c_bare_core": float(c_bare),
            "c_bare_core_str": mp.nstr(c_bare, 25),
            "rattler_defect_share": share,
        }


# ---------------------------------------------------------------------------
# 3. Deterministic HiGHS Wrapper, Float Stage-2, & O(2) Symmetry Order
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


def run_stage2_float_diag(
    P_norm: np.ndarray,
    s1_verts: Sequence[int],
    core_struts: Sequence[Tuple[int, int]],
    core_cables: Sequence[Tuple[int, int]],
) -> Dict[str, Any]:
    """Float64 Stage-2 bilateral SVD gap (>= 1e6) + HiGHS ds & ipm E+ LP check."""
    k = len(s1_verts)
    if k < 3:
        return {"stage2_status": "degenerate_core", "k": k, "e_plus_empty": False, "svd_full_rank": False}
    loc = {v: idx for idx, v in enumerate(s1_verts)}

    edges: List[Tuple[int, int, float, float, float]] = []
    for i, j in core_struts:
        dx = float(P_norm[i, 0] - P_norm[j, 0])
        dy = float(P_norm[i, 1] - P_norm[j, 1])
        d = math.hypot(dx, dy)
        edges.append((loc[i], loc[j], dx / d, dy / d, 1.0))
    for i, j in core_cables:
        dx = float(P_norm[i, 0] - P_norm[j, 0])
        dy = float(P_norm[i, 1] - P_norm[j, 1])
        d = math.hypot(dx, dy)
        edges.append((loc[i], loc[j], dx / d, dy / d, -1.0))
    m = len(edges)
    if m == 0:
        return {"stage2_status": "no_core_edges", "k": k, "e_plus_empty": False, "svd_full_rank": False}

    rows = np.empty(4 * m, dtype=np.int32)
    cols = np.empty(4 * m, dtype=np.int32)
    vals = np.empty(4 * m, dtype=np.float64)
    for e_idx, (li, lj, ux, uy, sgn) in enumerate(edges):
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

    sv = linalg.svdvals(neg_G.toarray())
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

    status = "ok" if (ds_ok and ipm_ok) else "solver_unknown"
    e_plus_empty = bool(status == "ok" and n_eplus_ds == 0 and n_eplus_ipm == 0)
    return {
        "stage2_status": status,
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
    pts = np.asarray(P_norm, dtype=np.float64)
    n = int(pts.shape[0])
    if n <= 1:
        return 1
    P = pts - pts.mean(axis=0)
    radii = np.hypot(P[:, 0], P[:, 1])
    rmax = float(np.max(radii))
    if rmax < 1e-12:
        return 1
    anchor = int(np.argmax(radii))
    ra = float(radii[anchor])
    cand_targets = [i for i in range(n) if abs(float(radii[i]) - ra) <= 2.0 * tol]
    a_ang = math.atan2(float(P[anchor, 1]), float(P[anchor, 0]))
    tree = cKDTree(P)

    found_mats: List[np.ndarray] = []
    for t in cand_targets:
        t_ang = math.atan2(float(P[t, 1]), float(P[t, 0]))
        for det_sign in (1, -1):
            if det_sign == 1:
                th = t_ang - a_ang
                c, s = math.cos(th), math.sin(th)
                M = np.array([[c, -s], [s, c]], dtype=np.float64)
            else:
                th = t_ang + a_ang
                c, s = math.cos(th), math.sin(th)
                M = np.array([[c, s], [s, -c]], dtype=np.float64)
            if any(float(np.max(np.abs(M - prev))) < 1e-3 for prev in found_mats):
                continue
            Q_pts = P @ M.T
            dists, idxs = tree.query(Q_pts, k=1)
            if float(np.max(dists)) <= tol and len(set(int(x) for x in idxs)) == n:
                found_mats.append(M)
    return max(1, len(found_mats))


# ---------------------------------------------------------------------------
# 4. Fast Provably-Safe Cycle 23 Optimization Engine (B-P1, R2) + Verbatim C22 Helpers
# ---------------------------------------------------------------------------

def pairwise_min_max_chunked(P: np.ndarray, block: int = 256) -> Tuple[float, float, float]:
    """Exact all-pairs float64 (min_d, max_d, ratio) in cache-friendly O(n*block) memory."""
    P = np.asarray(P, dtype=np.float64)
    n = len(P)
    min_d2 = float("inf")
    max_d2 = 0.0
    for i0 in range(0, n, block):
        i1 = min(n, i0 + block)
        if i0 >= n - 1:
            break
        dx = P[i0:i1, 0:1] - P[None, i0 + 1 :, 0]
        dy = P[i0:i1, 1:2] - P[None, i0 + 1 :, 1]
        d2 = dx * dx + dy * dy
        rows_idx = np.arange(i1 - i0)[:, None]
        cols_idx = np.arange(n - (i0 + 1))[None, :]
        valid = cols_idx >= rows_idx
        if not np.any(valid):
            continue
        dv = d2[valid]
        bmin = float(dv.min())
        bmax = float(dv.max())
        if bmin < min_d2:
            min_d2 = bmin
        if bmax > max_d2:
            max_d2 = bmax
    min_d = math.sqrt(max(min_d2, 0.0))
    max_d = math.sqrt(max(max_d2, 0.0))
    ratio = max_d / min_d if min_d > 0.0 else 1e9
    return min_d, max_d, ratio


def normalize_unit_sep_fast(P: np.ndarray) -> np.ndarray:
    P = np.asarray(P, dtype=np.float64) - np.mean(P, axis=0)
    min_d, _, _ = pairwise_min_max_chunked(P)
    if min_d > 0.0:
        P = P / min_d
    return P


def build_sltp_candidates(
    P: np.ndarray, D: float, r: float, band: float = 0.08, cable_band_min: float = 0.25
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Provably exact candidate supersets (Spec §3.1, B-P1):
      - Struts: cKDTree(P).query_pairs(1 + max(band, 4r))
      - Cables: outer shell {i : ||P_i - mu|| >= D - R_max - max(cable_band_min, 4r)},
        guaranteed by triangle inequality to contain BOTH endpoints of every pair
        with d_ij >= D - max(cable_band_min, 4r) (zero misses even for Reuleaux shapes).
    Returns (si, sj, sd2, ci, cj, cd2).
    """
    s_band = max(band, 4.0 * r)
    c_band = max(cable_band_min, 4.0 * r)
    tree = cKDTree(P)
    sp = tree.query_pairs(1.0 + s_band, output_type="ndarray")
    if len(sp) > 0:
        si = sp[:, 0].astype(np.int32)
        sj = sp[:, 1].astype(np.int32)
        sdiff = P[si] - P[sj]
        sd2 = sdiff[:, 0] ** 2 + sdiff[:, 1] ** 2
    else:
        si = np.empty(0, dtype=np.int32)
        sj = np.empty(0, dtype=np.int32)
        sd2 = np.empty(0, dtype=np.float64)

    mu = P.mean(axis=0)
    radii = np.hypot(P[:, 0] - mu[0], P[:, 1] - mu[1])
    R_max = float(np.max(radii))
    thresh_r = D - R_max - c_band
    outer = np.flatnonzero(radii >= thresh_r)
    m_out = len(outer)
    if m_out >= 2:
        oi, oj = np.triu_indices(m_out, k=1)
        P_out = P[outer]
        cdiff = P_out[oi] - P_out[oj]
        cd2_all = cdiff[:, 0] ** 2 + cdiff[:, 1] ** 2
        keep = np.flatnonzero(cd2_all >= max(0.0, D - c_band) ** 2)
        ci = outer[oi[keep]].astype(np.int32)
        cj = outer[oj[keep]].astype(np.int32)
        cd2 = cd2_all[keep]
    else:
        ci = np.empty(0, dtype=np.int32)
        cj = np.empty(0, dtype=np.int32)
        cd2 = np.empty(0, dtype=np.float64)
    return si, sj, sd2, ci, cj, cd2


def run_sltp_c23_unconstrained(
    P0: np.ndarray,
    max_iter: int,
    band: float = 0.08,
    r0: float = 0.06,
    r_conv_tol: float = 1e-10,
    r_min: float = 1e-11,
    lock_struts: Optional[Sequence[Tuple[int, int]]] = None,
    lock_cables: Optional[Sequence[Tuple[int, int]]] = None,
    lock_slack: float = 1e-9,
) -> Dict[str, Any]:
    """
    Cycle 23 cKDTree + B-P1 outer-shell damped SLTP with pinned R2 stop_reason vocabulary
    and optional jam-preserving Phase 2 contact locks (B-B3, N-c).
    """
    P = normalize_unit_sep_fast(P0)
    n = len(P)
    min_d, max_d, ratio = pairwise_min_max_chunked(P)
    ratio_init = ratio

    i0 = int(np.argmin(P[:, 0] ** 2 + P[:, 1] ** 2))
    i1 = int(np.argmax((P[:, 0] - P[i0, 0]) ** 2 + (P[:, 1] - P[i0, 1]) ** 2))

    r = r0
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    last_shrink_was_lp_fail = False
    stop_reason = "max_iter"
    iters_run = 0

    n_vars = 2 * n + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    ls_arr = np.array(lock_struts, dtype=np.int32) if (lock_struts and len(lock_struts) > 0) else np.empty((0, 2), dtype=np.int32)
    lc_arr = np.array(lock_cables, dtype=np.int32) if (lock_cables and len(lock_cables) > 0) else np.empty((0, 2), dtype=np.int32)
    nls = len(ls_arr)
    nlc = len(lc_arr)

    for it in range(max_iter):
        # R2 pinned loop-head termination check
        if r < r_conv_tol:
            stop_reason = "lp_fail_collapse" if last_shrink_was_lp_fail else "r_conv_tol"
            break
        iters_run = it + 1

        D = max_d
        D2 = D * D
        si, sj, sd2, ci, cj, cd2 = build_sltp_candidates(P, D, r, band=band)
        ns = len(si)
        nc = len(ci)
        # Locked contacts add upper bound for struts (<= 1 + slack) and lower bound for cables (>= D^2 + tau - slack)
        # (lower bound for struts and upper bound for cables are enforced alongside or explicitly added too)
        n_rows = ns + nc + 2 * nls + 2 * nlc
        nnz = 4 * ns + 5 * nc + 8 * nls + 10 * nlc

        rows = np.empty(nnz, dtype=np.int32)
        cols = np.empty(nnz, dtype=np.int32)
        vals = np.empty(nnz, dtype=np.float64)
        b_ub = np.empty(n_rows, dtype=np.float64)

        pos = 0
        row_off = 0
        if ns > 0:
            sd = P[si] - P[sj]
            r_ids = np.arange(row_off, row_off + ns, dtype=np.int32)
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si; vals[pos : pos + ns] = -2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si + 1; vals[pos : pos + ns] = -2.0 * sd[:, 1]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj; vals[pos : pos + ns] = 2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj + 1; vals[pos : pos + ns] = 2.0 * sd[:, 1]; pos += ns
            b_ub[row_off : row_off + ns] = sd2 - 1.0
            row_off += ns

        if nc > 0:
            cd = P[ci] - P[cj]
            r_ids = np.arange(row_off, row_off + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci; vals[pos : pos + nc] = 2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci + 1; vals[pos : pos + nc] = 2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj; vals[pos : pos + nc] = -2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj + 1; vals[pos : pos + nc] = -2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * n; vals[pos : pos + nc] = -1.0; pos += nc
            b_ub[row_off : row_off + nc] = D2 - cd2
            row_off += nc

        if nls > 0:
            li, lj = ls_arr[:, 0], ls_arr[:, 1]
            ld = P[li] - P[lj]
            ld2 = ld[:, 0] ** 2 + ld[:, 1] ** 2
            # d_lin^2 <= 1 + slack  <=>  2*ld*(dPi - dPj) <= 1 + slack - ld2
            r_ids = np.arange(row_off, row_off + nls, dtype=np.int32)
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * li; vals[pos : pos + nls] = 2.0 * ld[:, 0]; pos += nls
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * li + 1; vals[pos : pos + nls] = 2.0 * ld[:, 1]; pos += nls
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * lj; vals[pos : pos + nls] = -2.0 * ld[:, 0]; pos += nls
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * lj + 1; vals[pos : pos + nls] = -2.0 * ld[:, 1]; pos += nls
            b_ub[row_off : row_off + nls] = (1.0 + lock_slack) - ld2
            row_off += nls
            # d_lin^2 >= 1 - slack  <=>  -2*ld*(dPi - dPj) <= ld2 - (1 - slack)
            r_ids = np.arange(row_off, row_off + nls, dtype=np.int32)
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * li; vals[pos : pos + nls] = -2.0 * ld[:, 0]; pos += nls
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * li + 1; vals[pos : pos + nls] = -2.0 * ld[:, 1]; pos += nls
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * lj; vals[pos : pos + nls] = 2.0 * ld[:, 0]; pos += nls
            rows[pos : pos + nls] = r_ids; cols[pos : pos + nls] = 2 * lj + 1; vals[pos : pos + nls] = 2.0 * ld[:, 1]; pos += nls
            b_ub[row_off : row_off + nls] = ld2 - (1.0 - lock_slack)
            row_off += nls

        if nlc > 0:
            li, lj = lc_arr[:, 0], lc_arr[:, 1]
            ld = P[li] - P[lj]
            ld2 = ld[:, 0] ** 2 + ld[:, 1] ** 2
            # d_lin^2 <= D2 + tau + slack
            r_ids = np.arange(row_off, row_off + nlc, dtype=np.int32)
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * li; vals[pos : pos + nlc] = 2.0 * ld[:, 0]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * li + 1; vals[pos : pos + nlc] = 2.0 * ld[:, 1]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * lj; vals[pos : pos + nlc] = -2.0 * ld[:, 0]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * lj + 1; vals[pos : pos + nlc] = -2.0 * ld[:, 1]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * n; vals[pos : pos + nlc] = -1.0; pos += nlc
            b_ub[row_off : row_off + nlc] = (D2 + lock_slack) - ld2
            row_off += nlc
            # d_lin^2 >= D2 + tau - slack <=> -2*ld*(dPi - dPj) + tau <= ld2 - D2 + slack
            r_ids = np.arange(row_off, row_off + nlc, dtype=np.int32)
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * li; vals[pos : pos + nlc] = -2.0 * ld[:, 0]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * li + 1; vals[pos : pos + nlc] = -2.0 * ld[:, 1]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * lj; vals[pos : pos + nlc] = 2.0 * ld[:, 0]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * lj + 1; vals[pos : pos + nlc] = 2.0 * ld[:, 1]; pos += nlc
            rows[pos : pos + nlc] = r_ids; cols[pos : pos + nlc] = 2 * n; vals[pos : pos + nlc] = 1.0; pos += nlc
            b_ub[row_off : row_off + nlc] = ld2 - D2 + lock_slack
            row_off += nlc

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
            last_shrink_was_lp_fail = True
            continue

        tau = float(lp["res"].x[2 * n])
        pred = -tau
        if pred <= 1e-14:
            if r <= 1e-9:
                stop_reason = "pred_tol"
                break
            r *= 0.5
            n_rejected += 1
            last_shrink_was_lp_fail = False
            continue

        delta = lp["res"].x[: 2 * n].reshape((n, 2))
        P_cand = P + delta
        min_d_c, _, ratio_c = pairwise_min_max_chunked(P_cand)
        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            P = P_cand / min_d_c
            P = P - P.mean(axis=0)
            min_d, max_d, ratio = pairwise_min_max_chunked(P)
            n_accepted += 1
            last_shrink_was_lp_fail = False
            if rho > 0.75:
                r = min(r0, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            n_rejected += 1
            r *= 0.5
            last_shrink_was_lp_fail = False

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


def run_sltp_c23_d6(
    L: sparse.csc_matrix,
    theta_init: np.ndarray,
    max_iter: int,
    band: float = 0.08,
    r0: float = 0.06,
    r_conv_tol: float = 1e-10,
    r_min: float = 1e-11,
) -> Dict[str, Any]:
    """Cycle 23 cKDTree + B-P1 outer-shell strict D6-equivariant SLTP with R2 stop_reason."""
    n = L.shape[0] // 2
    d_dof = int(L.shape[1])

    theta = np.array(theta_init, dtype=np.float64)
    P = (L @ theta).reshape((n, 2))
    min_d, max_d, ratio = pairwise_min_max_chunked(P)
    if min_d > 0.0:
        theta = theta / min_d
        P = (L @ theta).reshape((n, 2))
        min_d, max_d, ratio = pairwise_min_max_chunked(P)
    ratio_init = ratio

    r = r0
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    last_shrink_was_lp_fail = False
    stop_reason = "max_iter"
    iters_run = 0

    c_obj = np.zeros(d_dof + 1, dtype=np.float64)
    c_obj[d_dof] = 1.0

    for it in range(max_iter):
        if r < r_conv_tol:
            stop_reason = "lp_fail_collapse" if last_shrink_was_lp_fail else "r_conv_tol"
            break
        iters_run = it + 1

        D = max_d
        D2 = D * D
        si, sj, sd2, ci, cj, cd2 = build_sltp_candidates(P, D, r, band=band)
        ns = len(si)
        nc = len(ci)
        n_rows = ns + nc
        nnz = 4 * (ns + nc)

        rows = np.empty(nnz, dtype=np.int32)
        cols = np.empty(nnz, dtype=np.int32)
        vals = np.empty(nnz, dtype=np.float64)
        b_ub = np.empty(n_rows, dtype=np.float64)

        pos = 0
        if ns > 0:
            sd = P[si] - P[sj]
            r_ids = np.arange(ns, dtype=np.int32)
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si; vals[pos : pos + ns] = -2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si + 1; vals[pos : pos + ns] = -2.0 * sd[:, 1]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj; vals[pos : pos + ns] = 2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj + 1; vals[pos : pos + ns] = 2.0 * sd[:, 1]; pos += ns
            b_ub[:ns] = sd2 - 1.0
        if nc > 0:
            cd = P[ci] - P[cj]
            r_ids = np.arange(ns, ns + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci; vals[pos : pos + nc] = 2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci + 1; vals[pos : pos + nc] = 2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj; vals[pos : pos + nc] = -2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj + 1; vals[pos : pos + nc] = -2.0 * cd[:, 1]; pos += nc
            b_ub[ns:] = D2 - cd2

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
            last_shrink_was_lp_fail = True
            continue

        tau = float(lp["res"].x[d_dof])
        pred = -tau
        if pred <= 1e-14:
            if r <= 1e-9:
                stop_reason = "pred_tol"
                break
            r *= 0.5
            n_rejected += 1
            last_shrink_was_lp_fail = False
            continue

        dtheta = lp["res"].x[:d_dof]
        theta_cand = theta + dtheta
        P_cand = (L @ theta_cand).reshape((n, 2))
        min_d_c, _, ratio_c = pairwise_min_max_chunked(P_cand)
        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            theta = theta_cand / min_d_c
            P = (L @ theta).reshape((n, 2))
            min_d, max_d, ratio = pairwise_min_max_chunked(P)
            n_accepted += 1
            last_shrink_was_lp_fail = False
            if rho > 0.75:
                r = min(r0, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            n_rejected += 1
            r *= 0.5
            last_shrink_was_lp_fail = False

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


def lbfgs_active_polish_c23(
    P0: np.ndarray,
    max_eval: int,
    lift_matrix: Optional[sparse.csc_matrix] = None,
    theta0: Optional[np.ndarray] = None,
    lock_struts: Optional[Sequence[Tuple[int, int]]] = None,
    lock_cables: Optional[Sequence[Tuple[int, int]]] = None,
    lock_weight: float = 1e4,
) -> np.ndarray:
    """Fast chunked monotonic L-BFGS-B active polish with optional Phase-2 contact lock penalty."""
    P_start = normalize_unit_sep_fast(P0) if lift_matrix is None else np.asarray(P0, dtype=np.float64)
    n = len(P_start)
    _, max_d_0, best_ratio = pairwise_min_max_chunked(P_start)
    best_P = P_start.copy()

    si, sj, _, ci, cj, _ = build_sltp_candidates(P_start, max_d_0, r=0.005, band=0.03, cable_band_min=0.03)
    if len(si) == 0 or len(ci) == 0:
        return best_P

    ls_arr = np.array(lock_struts, dtype=np.int32) if (lock_struts and len(lock_struts) > 0) else np.empty((0, 2), dtype=np.int32)
    lc_arr = np.array(lock_cables, dtype=np.int32) if (lock_cables and len(lock_cables) > 0) else np.empty((0, 2), dtype=np.int32)
    has_locks = (len(ls_arr) > 0 or len(lc_arr) > 0)

    beta = 200.0
    x0 = theta0.copy() if (lift_matrix is not None and theta0 is not None) else P_start.ravel().copy()
    best_lock_obj = float("inf")

    def fun_and_grad(x: np.ndarray) -> Tuple[float, np.ndarray]:
        nonlocal best_ratio, best_P, best_lock_obj
        P = (lift_matrix @ x).reshape((n, 2)) if lift_matrix is not None else x.reshape((n, 2))
        sd = P[si] - P[sj]
        sd2 = sd[:, 0] ** 2 + sd[:, 1] ** 2
        cd = P[ci] - P[cj]
        cd2 = cd[:, 0] ** 2 + cd[:, 1] ** 2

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

        denom = max(smin_s, 1e-6)
        val = smax_c / denom

        gP = np.zeros((n, 2), dtype=np.float64)
        coeff_c = (2.0 / denom) * wc
        np.add.at(gP, ci, coeff_c[:, None] * cd)
        np.add.at(gP, cj, -coeff_c[:, None] * cd)
        coeff_s = (-2.0 * smax_c / (denom * denom)) * ws
        np.add.at(gP, si, coeff_s[:, None] * sd)
        np.add.at(gP, sj, -coeff_s[:, None] * sd)

        pen = 0.0
        max_lock_res = 0.0
        if len(ls_arr) > 0:
            li, lj = ls_arr[:, 0], ls_arr[:, 1]
            ld = P[li] - P[lj]
            ld2 = ld[:, 0] ** 2 + ld[:, 1] ** 2
            res_s = ld2 - s_min
            pen += lock_weight * float(np.sum(res_s * res_s))
            max_lock_res = max(max_lock_res, float(np.max(np.abs(res_s))) / max(s_min, 1e-12))
            cs_l = 4.0 * lock_weight * res_s
            np.add.at(gP, li, cs_l[:, None] * ld)
            np.add.at(gP, lj, -cs_l[:, None] * ld)
        if len(lc_arr) > 0:
            li, lj = lc_arr[:, 0], lc_arr[:, 1]
            ld = P[li] - P[lj]
            ld2 = ld[:, 0] ** 2 + ld[:, 1] ** 2
            res_c = ld2 - c_max
            pen += lock_weight * float(np.sum(res_c * res_c))
            max_lock_res = max(max_lock_res, float(np.max(np.abs(res_c))) / max(c_max, 1e-12))
            cc_l = 4.0 * lock_weight * res_c
            np.add.at(gP, li, cc_l[:, None] * ld)
            np.add.at(gP, lj, -cc_l[:, None] * ld)

        val_tot = val + pen
        min_d_cur, _, ratio_cur = pairwise_min_max_chunked(P)
        if not has_locks:
            if ratio_cur < best_ratio:
                best_ratio = ratio_cur
                best_P = (P / min_d_cur).copy()
        else:
            if ratio_cur < best_ratio and max_lock_res <= 1e-6:
                best_ratio = ratio_cur
                best_P = (P / min_d_cur).copy()

        g_flat = gP.ravel()
        if lift_matrix is not None:
            return val_tot, np.asarray(lift_matrix.T @ g_flat, dtype=np.float64)
        return val_tot, g_flat

    try:
        optimize.minimize(
            fun_and_grad, x0, method="L-BFGS-B", jac=True,
            options={"maxfun": max_eval, "maxiter": max_eval, "ftol": 1e-15, "gtol": 1e-12},
        )
    except Exception:
        pass
    return best_P


# Verbatim Cycle 22 helpers STRICTLY for n=506 seed_idx=1 reproduction (B-B1, R2, N-a)
def _c22_pairwise_d2_ratio_fast(P: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> Tuple[np.ndarray, float, float, float]:
    diff = P[iu] - P[ju]
    d2 = diff[:, 0] * diff[:, 0] + diff[:, 1] * diff[:, 1]
    min_d = math.sqrt(max(float(np.min(d2)), 0.0))
    max_d = math.sqrt(max(float(np.max(d2)), 0.0))
    ratio = max_d / min_d if min_d > 0.0 else 1e9
    return d2, min_d, max_d, ratio


def _c22_run_sltp_unconstrained_verbatim(
    P0: np.ndarray, max_iter: int = 35, band: float = 0.08, r0: float = 0.08, r_min: float = 1e-11
) -> Dict[str, Any]:
    P = np.asarray(P0, dtype=np.float64) - np.mean(P0, axis=0)
    n = len(P)
    iu, ju = np.triu_indices(n, k=1)
    d2, min_d, max_d, ratio = _c22_pairwise_d2_ratio_fast(P, iu, ju)
    if min_d > 0.0:
        P = P / min_d
        d2, min_d, max_d, ratio = _c22_pairwise_d2_ratio_fast(P, iu, ju)

    i0 = int(np.argmin(P[:, 0] ** 2 + P[:, 1] ** 2))
    i1 = int(np.argmax((P[:, 0] - P[i0, 0]) ** 2 + (P[:, 1] - P[i0, 1]) ** 2))

    r = r0
    n_vars = 2 * n + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0
    stop_reason = "max_iter"
    for _ in range(max_iter):
        if r < r_min:
            stop_reason = "r_below_r_min"
            break
        D = max_d
        D2 = D * D
        cur_band = max(band, 4.0 * r)
        s_idx = np.flatnonzero(d2 <= (1.0 + cur_band) ** 2)
        c_idx = np.flatnonzero(d2 >= max(0.0, D - cur_band) ** 2)
        ns, nc = len(s_idx), len(c_idx)
        n_rows = ns + nc
        nnz = 4 * ns + 5 * nc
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
            r *= 0.5
            continue
        pred = -float(lp["res"].x[2 * n])
        if pred <= 1e-14:
            if r <= 1e-9:
                stop_reason = "pred_zero_converged"
                break
            r *= 0.5
            continue
        delta = lp["res"].x[: 2 * n].reshape((n, 2))
        P_cand = P + delta
        _, min_d_c, _, ratio_c = _c22_pairwise_d2_ratio_fast(P_cand, iu, ju)
        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            P = P_cand / min_d_c
            P = P - P.mean(axis=0)
            d2, min_d, max_d, ratio = _c22_pairwise_d2_ratio_fast(P, iu, ju)
            if rho > 0.75:
                r = min(r0, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            r *= 0.5
    return {"P": P, "stop_reason": stop_reason}


def _c22_lbfgs_polish_verbatim(P0: np.ndarray, max_eval: int = 60) -> np.ndarray:
    P_start = normalize_unit_sep_fast(P0)
    n = len(P_start)
    iu, ju = np.triu_indices(n, k=1)
    d2_0, _, max_d_0, best_ratio = _c22_pairwise_d2_ratio_fast(P_start, iu, ju)
    best_P = P_start.copy()
    s_mask = d2_0 <= (1.0 + 0.03) ** 2
    c_mask = d2_0 >= max(0.0, max_d_0 - 0.03) ** 2
    si, sj = iu[s_mask], ju[s_mask]
    ci, cj = iu[c_mask], ju[c_mask]
    if len(si) == 0 or len(ci) == 0:
        return best_P
    beta = 200.0

    def fun_and_grad(x: np.ndarray) -> Tuple[float, np.ndarray]:
        nonlocal best_ratio, best_P
        P = x.reshape((n, 2))
        sd = P[si] - P[sj]
        sd2 = sd[:, 0] ** 2 + sd[:, 1] ** 2
        cd = P[ci] - P[cj]
        cd2 = cd[:, 0] ** 2 + cd[:, 1] ** 2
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
        denom = max(smin_s, 1e-6)
        val = smax_c / denom
        _, min_d_cur, _, ratio_cur = _c22_pairwise_d2_ratio_fast(P, iu, ju)
        if ratio_cur < best_ratio:
            best_ratio = ratio_cur
            best_P = (P / min_d_cur).copy()
        gP = np.zeros((n, 2), dtype=np.float64)
        coeff_c = (2.0 / denom) * wc
        np.add.at(gP, ci, coeff_c[:, None] * cd)
        np.add.at(gP, cj, -coeff_c[:, None] * cd)
        coeff_s = (-2.0 * smax_c / (denom * denom)) * ws
        np.add.at(gP, si, coeff_s[:, None] * sd)
        np.add.at(gP, sj, -coeff_s[:, None] * sd)
        return val, gP.ravel()

    try:
        optimize.minimize(
            fun_and_grad, P_start.ravel().copy(), method="L-BFGS-B", jac=True,
            options={"maxfun": max_eval, "maxiter": max_eval, "ftol": 1e-15, "gtol": 1e-12},
        )
    except Exception:
        pass
    return best_P


def _c22_run_stage1_v4_verbatim(P_norm: np.ndarray, tol: float = TOL_PRIMARY) -> int:
    """Verbatim C22 LP Stage-1 rattler count strictly for N-a seed-1 reproduction assertion."""
    struts, cables, _, _, _, _ = extract_active_pairs_norm(P_norm, tol=tol)
    n = len(P_norm)
    active = set(range(n))
    c_obj = np.array([0.0, 0.0, -1.0], dtype=np.float64)
    bounds = [(-1.0, 1.0), (-1.0, 1.0), (0.0, 1.0)]
    while True:
        inc: Dict[int, List[Tuple[float, float]]] = {i: [] for i in active}
        for i, j in struts:
            if i in active and j in active:
                dx = float(P_norm[i, 0] - P_norm[j, 0])
                dy = float(P_norm[i, 1] - P_norm[j, 1])
                d = math.hypot(dx, dy)
                ux, uy = dx / d, dy / d
                inc[i].append((-ux, -uy))
                inc[j].append((ux, uy))
        for i, j in cables:
            if i in active and j in active:
                dx = float(P_norm[i, 0] - P_norm[j, 0])
                dy = float(P_norm[i, 1] - P_norm[j, 1])
                d = math.hypot(dx, dy)
                ux, uy = dx / d, dy / d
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
            lp = solve_lp_deterministic(c_obj, A_ub=A_ub, b_ub=np.zeros(m), bounds=bounds)
            if lp["outcome"] != "ok":
                return -1
            if float(lp["res"].x[2]) > STAGE1_ESCAPE_THRESH:
                to_peel.append(i)
        if not to_peel:
            break
        for i in to_peel:
            active.remove(i)
    return n - len(active)


# ---------------------------------------------------------------------------
# 5. Exact Seed Generators (Verbatim C22 grid228, D6, armchair, radial_bow; B-P6)
# ---------------------------------------------------------------------------

def a2_int_to_xy(a: int, b: int) -> Tuple[float, float]:
    return (float(a) + 0.5 * float(b), SQRT3_HALF * float(b))


def d6_integer_orbit(a: int, b: int) -> List[Tuple[int, int]]:
    pts: Set[Tuple[int, int]] = set()
    cur = (a, b)
    for _ in range(6):
        pts.add(cur)
        pts.add((cur[0] + cur[1], -cur[1]))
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


def enumerate_d6_shells(q_max_bound: int = 620) -> Dict[int, List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]]:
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
            wedge_reps = [(u, v) for (u, v) in orb if u >= 0 and v >= 0 and v <= u]
            rep = min(wedge_reps) if wedge_reps else min(orb)
            orbits.append((len(orb), rep, orb))
        orbits.sort(key=lambda item: (item[0], item[1]))
        shells[q] = orbits
    return shells


def build_d6_origin_cut(
    n: int, shells: Dict[int, List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]]
) -> Optional[Dict[str, Any]]:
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
        return {"n": n, "q_max": q, "orbits": all_orbs, "pts_int": pts_int}
    return None


def build_d6_lift_parameterization(
    orbits: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]]
) -> Dict[str, Any]:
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
                assert a == b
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


def apply_d6_radial_bow(param: Dict[str, Any], coeff: float) -> Tuple[np.ndarray, np.ndarray]:
    """Quadratic radial bowing on D6 DOF vector theta0 (coeff=0.005 for 0995, 0.008 for 0992; B-P6)."""
    L = param["L"]
    theta = param["theta0"].copy()
    dof_types = param["dof_types"]
    r_max = float(np.max(np.hypot(param["P0"][:, 0], param["P0"][:, 1])))
    i_d = 0
    while i_d < len(dof_types):
        dt = dof_types[i_d]
        if dt in ("axis0", "axis30"):
            frac = theta[i_d] / max(r_max, 1e-9)
            theta[i_d] *= (1.0 - coeff * frac * frac)
            i_d += 1
        elif dt == "gen_x":
            rad = math.hypot(theta[i_d], theta[i_d + 1])
            frac = rad / max(r_max, 1e-9)
            scale = 1.0 - coeff * frac * frac
            theta[i_d] *= scale
            theta[i_d + 1] *= scale
            i_d += 2
        else:
            i_d += 1
    P = (L @ theta).reshape((L.shape[0] // 2, 2))
    return theta, P


def grid228_centers_uv() -> List[Tuple[int, int]]:
    centers: List[Tuple[int, int]] = [(2 * i, 2 * j) for i in range(15) for j in range(15)]
    for extra in ((15, 0), (0, 15), (15, 15)):
        if extra not in centers:
            centers.append(extra)
    assert len(centers) == 228
    return centers


def _a2_int_hull_akltoussaint(pts_ab: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
    n = len(pts_ab)
    if n <= 3:
        return list(pts_ab)
    xys = [(2 * a + b, b, a, b) for (a, b) in pts_ab]
    p_minx = min(xys, key=lambda t: (t[0], t[1]))
    p_maxx = max(xys, key=lambda t: (t[0], t[1]))
    p_miny = min(xys, key=lambda t: (t[1], t[0]))
    p_maxy = max(xys, key=lambda t: (t[1], t[0]))
    quad = [p_minx, p_miny, p_maxx, p_maxy]
    q_uniq: List[Tuple[int, int, int, int]] = []
    for qp in quad:
        if not q_uniq or (qp[0], qp[1]) != (q_uniq[-1][0], q_uniq[-1][1]):
            q_uniq.append(qp)
    if len(q_uniq) > 1 and (q_uniq[0][0], q_uniq[0][1]) == (q_uniq[-1][0], q_uniq[-1][1]):
        q_uniq.pop()
    if len(q_uniq) >= 3:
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
    sorted_sites: List[Tuple[int, int, int]], n: int, max_steps: int = 10
) -> Tuple[int, List[Tuple[int, int]]]:
    cur_map: Dict[Tuple[int, int], int] = {(a, b): K for (K, a, b) in sorted_sites[:n]}
    cur_list: List[Tuple[int, int]] = [(a, b) for (_, a, b) in sorted_sites[:n]]
    hull = _a2_int_hull_akltoussaint(cur_list)
    best_q, deg = _a2_hull_diameter_and_deg(hull)
    next_idx = n
    for _ in range(max_steps):
        if next_idx >= len(sorted_sites):
            break
        drop_pt = max(deg.keys(), key=lambda pt: (deg[pt], cur_map[pt], pt))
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


def compute_grid228_baseline(n_list: List[int], n_workers: int = 8) -> Dict[int, Dict[str, Any]]:
    centers = grid228_centers_uv()
    max_n = max(n_list)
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
            pts_xy = np.array([a2_int_to_xy(a, b) for (a, b) in pts_ab], dtype=np.float64)
            out[n] = {
                "n": n,
                "q_max": q_val,
                "center_uv30": [uv[0], uv[1]],
                "c_grid228": c_val,
                "pts_xy": pts_xy,
            }
    return out


def make_armchair_shifted_a2(n: int, rng: np.random.Generator) -> np.ndarray:
    """Verbatim C22 make_shifted_a2_control(n, 0, rng) (B-P6)."""
    R_n = math.sqrt(n * SQRT3 / (2.0 * math.pi))
    r_lim = int(R_n + 6)
    pts_list: List[Tuple[float, float]] = []
    cx, cy = 0.5, 0.0
    for a in range(-r_lim, r_lim + 1):
        for b in range(-r_lim, r_lim + 1):
            pts_list.append((a + 0.5 * b - cx, SQRT3_HALF * b - cy))
    arr = np.array(pts_list, dtype=np.float64)
    r2 = arr[:, 0] ** 2 + arr[:, 1] ** 2
    order = np.lexsort((arr[:, 1], arr[:, 0], r2))
    P = arr[order[:n]].copy()
    P = P + rng.normal(0.0, 1e-3, size=P.shape)
    return normalize_unit_sep_fast(P)


def make_radial_bow(P_base: np.ndarray, coeff: float, sigma: float, rng: np.random.Generator) -> np.ndarray:
    """Quadratic radial bowing around centroid mu with r_max = max ||P_i - mu|| (B-P6)."""
    P = np.asarray(P_base, dtype=np.float64).copy()
    mu = P.mean(axis=0)
    rel = P - mu[None, :]
    rad = np.hypot(rel[:, 0], rel[:, 1])
    r_max = max(float(np.max(rad)), 1e-9)
    scale = 1.0 - coeff * (rad / r_max) ** 2
    P = mu[None, :] + rel * scale[:, None]
    P = normalize_unit_sep_fast(P)
    if sigma > 0.0:
        P = P + rng.normal(0.0, sigma, size=P.shape)
        P = normalize_unit_sep_fast(P)
    return P


# ---------------------------------------------------------------------------
# 6. Arm 2A High-Precision 100-Digit Gauss-Newton & Verbatim C21 Weyl/Farkas (B-P3)
# ---------------------------------------------------------------------------

def _iv_lo(x_iv: Any) -> mp.mpf:
    return mp.mpf(x_iv.a)


def _iv_hi(x_iv: Any) -> mp.mpf:
    return mp.mpf(x_iv.b)


def _split_limbs_weyl(X_int64: np.ndarray, n_limbs: int) -> List[np.ndarray]:
    assert X_int64.dtype == np.int64
    sign = np.where(X_int64 < 0, -1, 1).astype(np.int64)
    rem = np.abs(X_int64).astype(np.int64)
    limbs: List[np.ndarray] = []
    for _ in range(n_limbs):
        d = (rem & LIMB_MASK_WEYL) * sign
        assert (int(np.max(np.abs(d))) if d.size > 0 else 0) < (1 << LIMB_BITS_WEYL)
        limbs.append(d.astype(np.float64))
        rem >>= LIMB_BITS_WEYL
    assert (int(np.max(rem)) if rem.size > 0 else 0) == 0
    return limbs


def _exact_limb_matmul_int64(A_limbs: List[np.ndarray], B_limbs: List[np.ndarray], inner_dim: int) -> np.ndarray:
    assert inner_dim * (1 << (2 * LIMB_BITS_WEYL)) < (1 << 53)
    out = np.zeros((A_limbs[0].shape[0], B_limbs[0].shape[1]), dtype=np.int64)
    for la, Al in enumerate(A_limbs):
        for lb, Bl in enumerate(B_limbs):
            P = Al @ Bl
            if P.size > 0:
                assert float(np.max(np.abs(P))) < float(1 << 53)
                assert bool(np.all(P == np.trunc(P)))
            out += P.astype(np.int64) << (LIMB_BITS_WEYL * (la + lb))
    return out


def _normalize_words4(
    w0: np.ndarray, w1: np.ndarray, w2: np.ndarray, w3: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    c0 = w0 >> WORD_BITS
    w0 = w0 - (c0 << WORD_BITS)
    w1 = w1 + c0
    c1 = w1 >> WORD_BITS
    w1 = w1 - (c1 << WORD_BITS)
    w2 = w2 + c1
    c2 = w2 >> WORD_BITS
    w2 = w2 - (c2 << WORD_BITS)
    w3 = w3 + c2
    return w0, w1, w2, w3


def _exact_limb_matmul_words4(
    A_limbs: List[np.ndarray], B_limbs: List[np.ndarray], inner_dim: int
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    assert inner_dim * (1 << (2 * LIMB_BITS_WEYL)) < (1 << 53)
    r1, c2 = A_limbs[0].shape[0], B_limbs[0].shape[1]
    words = [np.zeros((r1, c2), dtype=np.int64) for _ in range(4)]
    for la, Al in enumerate(A_limbs):
        for lb, Bl in enumerate(B_limbs):
            P = Al @ Bl
            if P.size > 0:
                assert float(np.max(np.abs(P))) < float(1 << 53)
                assert bool(np.all(P == np.trunc(P)))
            Pi = P.astype(np.int64)
            q_word, rem_bits = divmod(LIMB_BITS_WEYL * (la + lb), WORD_BITS)
            assert q_word <= 2
            p_hi = Pi >> WORD_BITS
            p_lo = Pi - (p_hi << WORD_BITS)
            words[q_word] += p_lo << rem_bits
            words[q_word + 1] += p_hi << rem_bits
            words[0], words[1], words[2], words[3] = _normalize_words4(
                words[0], words[1], words[2], words[3]
            )
    return words[0], words[1], words[2], words[3]


def _build_core_geometry_c21(
    xs_int: Sequence[int],
    ys_int: Sequence[int],
    Q: int,
    s1_verts: Sequence[int],
    core_struts: Sequence[Tuple[int, int]],
    core_cables: Sequence[Tuple[int, int]],
) -> Dict[str, Any]:
    mp.mp.dps = DPS_CERT
    mp.iv.dps = DPS_CERT
    k = len(s1_verts)
    g2l = {v: idx for idx, v in enumerate(s1_verts)}
    edges = [(i, j, 1) for i, j in core_struts] + [(i, j, -1) for i, j in core_cables]
    m = len(edges)
    Q_mp = mp.mpf(Q)
    Q_iv = mp.iv.mpf(Q)
    pts_core_mp = [(mp.mpf(xs_int[v]) / Q_mp, mp.mpf(ys_int[v]) / Q_mp) for v in s1_verts]
    pts_core_iv = [(mp.iv.mpf(xs_int[v]) / Q_iv, mp.iv.mpf(ys_int[v]) / Q_iv) for v in s1_verts]

    edge_li = np.empty(m, dtype=np.int64)
    edge_lj = np.empty(m, dtype=np.int64)
    edge_sign = np.empty(m, dtype=np.int64)
    ux_mp: List[mp.mpf] = []
    uy_mp: List[mp.mpf] = []
    ux_iv: List[Any] = []
    uy_iv: List[Any] = []
    d_iv_list: List[Any] = []
    M_f64 = np.zeros((2 * k, m), dtype=np.float64)

    for e_idx, (ig, jg, s_e) in enumerate(edges):
        li, lj = g2l[ig], g2l[jg]
        edge_li[e_idx] = li
        edge_lj[e_idx] = lj
        edge_sign[e_idx] = s_e
        dxm = pts_core_mp[li][0] - pts_core_mp[lj][0]
        dym = pts_core_mp[li][1] - pts_core_mp[lj][1]
        dm = mp.hypot(dxm, dym)
        uxm, uym = dxm / dm, dym / dm
        ux_mp.append(uxm)
        uy_mp.append(uym)
        dxi = pts_core_iv[li][0] - pts_core_iv[lj][0]
        dyi = pts_core_iv[li][1] - pts_core_iv[lj][1]
        di = mp.iv.sqrt(dxi * dxi + dyi * dyi)
        ux_iv.append(dxi / di)
        uy_iv.append(dyi / di)
        d_iv_list.append(di)
        uxf, uyf = float(uxm), float(uym)
        M_f64[2 * li, e_idx] = -s_e * uxf
        M_f64[2 * li + 1, e_idx] = -s_e * uyf
        M_f64[2 * lj, e_idx] = s_e * uxf
        M_f64[2 * lj + 1, e_idx] = s_e * uyf

    return {
        "k": k, "m": m, "ns": len(core_struts), "r_max": 2 * k - 3,
        "edge_li": edge_li, "edge_lj": edge_lj, "edge_sign": edge_sign,
        "ux_mp": ux_mp, "uy_mp": uy_mp, "ux_iv": ux_iv, "uy_iv": uy_iv,
        "d_iv": d_iv_list, "M_f64": M_f64,
    }


def _apply_M_unit_mp(geom: Dict[str, Any], omega: Sequence[mp.mpf]) -> List[mp.mpf]:
    k = geom["k"]
    out = [mp.mpf(0)] * (2 * k)
    li_arr, lj_arr, s_arr = geom["edge_li"], geom["edge_lj"], geom["edge_sign"]
    ux_mp, uy_mp = geom["ux_mp"], geom["uy_mp"]
    for e in range(geom["m"]):
        w = omega[e]
        if w == 0:
            continue
        li, lj, s = int(li_arr[e]), int(lj_arr[e]), int(s_arr[e])
        fx = (s * w) * ux_mp[e]
        fy = (s * w) * uy_mp[e]
        out[2 * li] -= fx
        out[2 * li + 1] -= fy
        out[2 * lj] += fx
        out[2 * lj + 1] += fy
    return out


def _eval_M_unit_norm2_iv(geom: Dict[str, Any], omega_mp: Sequence[mp.mpf]) -> mp.mpf:
    mp.mp.dps = DPS_CERT
    mp.iv.dps = DPS_CERT
    k = geom["k"]
    acc = [mp.iv.mpf(0)] * (2 * k)
    li_arr, lj_arr, s_arr = geom["edge_li"], geom["edge_lj"], geom["edge_sign"]
    ux_iv, uy_iv = geom["ux_iv"], geom["uy_iv"]
    for e in range(geom["m"]):
        w_iv = mp.iv.mpf(omega_mp[e])
        li, lj, s = int(li_arr[e]), int(lj_arr[e]), int(s_arr[e])
        fx = (s * w_iv) * ux_iv[e]
        fy = (s * w_iv) * uy_iv[e]
        acc[2 * li] -= fx
        acc[2 * li + 1] -= fy
        acc[2 * lj] += fx
        acc[2 * lj + 1] += fy
    sq_sum = mp.iv.mpf(0)
    for val in acc:
        sq_sum += val * val
    return _iv_hi(mp.iv.sqrt(sq_sum))


def certify_weyl_rank_c21(geom: Dict[str, Any], target_r: int) -> Dict[str, Any]:
    """Verbatim Cycle 21 limb-split integer + mpmath.iv Weyl singular-value certificate (B-P3)."""
    mp.mp.dps = DPS_CERT
    mp.iv.dps = DPS_CERT
    M_f64 = geom["M_f64"]
    two_k, m = M_f64.shape
    if m < target_r or two_k < target_r:
        return {"passed": False, "reason": f"dims ({two_k}x{m}) < {target_r}", "sigma_low": 0.0}
    U_full, s_f64, Vt_full = np.linalg.svd(M_f64, full_matrices=False)
    U = U_full[:, :target_r].copy()
    V = Vt_full[:target_r, :].T.copy()
    diag_f64 = np.sum(U * (M_f64 @ V), axis=0)
    V = V * np.where(diag_f64 < 0.0, -1.0, 1.0)[None, :]

    U_hat = np.rint(U * float(Q0_INT)).astype(np.int64)
    V_hat = np.rint(V * float(Q0_INT)).astype(np.int64)
    li_arr, lj_arr, s_arr = geom["edge_li"], geom["edge_lj"], geom["edge_sign"]
    ux_hat = np.rint(np.array([float(x) for x in geom["ux_mp"]], dtype=np.float64) * float(Q0_INT)).astype(np.int64)
    uy_hat = np.rint(np.array([float(y) for y in geom["uy_mp"]], dtype=np.float64) * float(Q0_INT)).astype(np.int64)

    Ut_limbs = _split_limbs_weyl(U_hat.T, L_UVM)
    U_limbs = _split_limbs_weyl(U_hat, L_UVM)
    Vt_limbs = _split_limbs_weyl(V_hat.T, L_UVM)
    V_limbs = _split_limbs_weyl(V_hat, L_UVM)
    G_U = _exact_limb_matmul_int64(Ut_limbs, U_limbs, two_k)
    G_V = _exact_limb_matmul_int64(Vt_limbs, V_limbs, m)

    B_hat = (
        (U_hat[2 * lj_arr, :].T - U_hat[2 * li_arr, :].T) * (s_arr * ux_hat)[None, :]
        + (U_hat[2 * lj_arr + 1, :].T - U_hat[2 * li_arr + 1, :].T) * (s_arr * uy_hat)[None, :]
    )
    assert int(np.max(np.abs(B_hat))) < (1 << 55)
    B_limbs = _split_limbs_weyl(B_hat, L_B)
    A0, A1, A2, A3 = _exact_limb_matmul_words4(B_limbs, V_limbs, m)

    S0, S1, S2, S3 = _normalize_words4(A0 + A0.T, A1 + A1.T, A2 + A2.T, A3 + A3.T)
    neg_mask = S3 < 0
    abs0, abs1, abs2, abs3 = _normalize_words4(
        np.where(neg_mask, -S0, S0), np.where(neg_mask, -S1, S1),
        np.where(neg_mask, -S2, S2), np.where(neg_mask, -S3, S3),
    )
    diag_idx = np.arange(target_r)
    abs0[diag_idx, diag_idx] = 0
    abs1[diag_idx, diag_idx] = 0
    abs2[diag_idx, diag_idx] = 0
    abs3[diag_idx, diag_idx] = 0
    cs0 = np.sum(abs0, axis=0, dtype=np.int64)
    cs1 = np.sum(abs1, axis=0, dtype=np.int64)
    cs2 = np.sum(abs2, axis=0, dtype=np.int64)
    cs3 = np.sum(abs3, axis=0, dtype=np.int64)

    min_num: Optional[int] = None
    for j in range(target_r):
        a_jj = int(A0[j, j]) + (int(A1[j, j]) << WORD_BITS) + (int(A2[j, j]) << (2 * WORD_BITS)) + (int(A3[j, j]) << (3 * WORD_BITS))
        off_j = int(cs0[j]) + (int(cs1[j]) << WORD_BITS) + (int(cs2[j]) << (2 * WORD_BITS)) + (int(cs3[j]) << (3 * WORD_BITS))
        num_j = 2 * a_jj - off_j
        if min_num is None or num_j < min_num:
            min_num = num_j
    assert min_num is not None
    Q0_sq = Q0_INT * Q0_INT
    Q0_cube = Q0_sq * Q0_INT
    D_U = G_U.copy(); D_U[diag_idx, diag_idx] -= Q0_sq
    D_V = G_V.copy(); D_V[diag_idx, diag_idx] -= Q0_sq
    sum_sq_U = sum(int(x) for x in np.sum(D_U * D_U, axis=1, dtype=np.int64))
    sum_sq_V = sum(int(x) for x in np.sum(D_V * D_V, axis=1, dtype=np.int64))
    eps_U_iv = mp.iv.sqrt(mp.iv.mpf(sum_sq_U)) / mp.iv.mpf(Q0_sq)
    eps_V_iv = mp.iv.sqrt(mp.iv.mpf(sum_sq_V)) / mp.iv.mpf(Q0_sq)
    u_max_hi = _iv_hi(mp.iv.sqrt(mp.iv.mpf(1) + eps_U_iv))
    v_max_hi = _iv_hi(mp.iv.sqrt(mp.iv.mpf(1) + eps_V_iv))

    Q0_iv = mp.iv.mpf(Q0_INT)
    eta_sq_iv = mp.iv.mpf(0)
    for e in range(m):
        dux = geom["ux_iv"][e] - mp.iv.mpf(int(ux_hat[e])) / Q0_iv
        duy = geom["uy_iv"][e] - mp.iv.mpf(int(uy_hat[e])) / Q0_iv
        eta_sq_iv += mp.iv.mpf(2) * (dux * dux + duy * duy)
    eta_M_hi = _iv_hi(mp.iv.sqrt(eta_sq_iv))
    alpha_lo = _iv_lo(mp.iv.mpf(min_num) / mp.iv.mpf(2 * Q0_cube))
    num_iv = mp.iv.mpf(alpha_lo) - mp.iv.mpf(u_max_hi) * mp.iv.mpf(eta_M_hi) * mp.iv.mpf(v_max_hi)
    den_iv = mp.iv.mpf(u_max_hi) * mp.iv.mpf(v_max_hi)
    sigma_low = _iv_lo(num_iv / den_iv)
    return {
        "passed": bool(alpha_lo > 0 and sigma_low > 0),
        "target_r": target_r,
        "float_s_r": float(s_f64[target_r - 1]),
        "float_s_r_plus_1": float(s_f64[target_r]) if len(s_f64) > target_r else 0.0,
        "sigma_low": float(sigma_low),
        "sigma_low_str": mp.nstr(sigma_low, 30),
        "_sigma_low_mp": sigma_low,
    }


def _refine_kernel_vec_mp(
    geom: Dict[str, Any], M_pinv_f64: np.ndarray, vec: Sequence[mp.mpf], n_steps: int, dps: int
) -> Tuple[List[mp.mpf], mp.mpf]:
    mp.mp.dps = dps
    w = [mp.mpf(x) for x in vec]
    m = geom["m"]
    res_inf = mp.mpf("inf")
    for _ in range(n_steps):
        r = _apply_M_unit_mp(geom, w)
        res_inf = max((abs(v) for v in r), default=mp.mpf(0))
        if res_inf == 0 or res_inf < mp.mpf(10) ** (-(dps - 10)):
            break
        r_f64 = np.array([float(v / res_inf) for v in r], dtype=np.float64)
        corr_f64 = M_pinv_f64 @ r_f64
        for e in range(m):
            w[e] -= res_inf * mp.mpf(float(corr_f64[e]))
    r_final = _apply_M_unit_mp(geom, w)
    return w, max((abs(v) for v in r_final), default=mp.mpf(0))


def certify_farkas_stress_c21(geom: Dict[str, Any], weyl_res: Dict[str, Any]) -> Dict[str, Any]:
    """Find strictly positive equilibrium stress omega > 0 and certify delta_cert > 0 at dps=120."""
    if not weyl_res.get("passed"):
        return {"certified": False, "reason": "weyl_failed"}
    M_f64 = geom["M_f64"]
    r_rank = geom["r_max"]
    m = geom["m"]
    ns = geom["ns"]
    nc = m - ns
    if nc == 0:
        return {"certified": False, "reason": "no_core_cables"}

    # Initial feasible stress via HiGHS LP: max delta s.t. M_f64 omega = 0, sum_cables omega = 1, omega >= delta
    c_lp = np.zeros(m + 1, dtype=np.float64)
    c_lp[m] = -1.0
    A_eq = np.zeros((2 * geom["k"] + 1, m + 1), dtype=np.float64)
    A_eq[: 2 * geom["k"], :m] = M_f64
    A_eq[2 * geom["k"], ns:m] = 1.0
    b_eq = np.zeros(2 * geom["k"] + 1, dtype=np.float64)
    b_eq[2 * geom["k"]] = 1.0
    A_ub = sparse.hstack([-sparse.eye(m, format="csc"), sparse.csc_matrix(np.ones((m, 1)))], format="csc")
    b_ub = np.zeros(m, dtype=np.float64)
    bounds = [(0.0, None)] * m + [(None, None)]
    lp = solve_lp_deterministic(c_lp, A_ub=A_ub, b_ub=b_ub, A_eq=sparse.csc_matrix(A_eq), b_eq=b_eq, bounds=bounds)
    if lp["outcome"] != "ok":
        return {"certified": False, "reason": f"stress_lp_{lp['outcome']}"}
    w0_f64 = lp["res"].x[:m]
    if float(np.sum(w0_f64[ns:])) <= 0.0:
        return {"certified": False, "reason": "nonpos_cable_sum"}

    U, s, Vt = np.linalg.svd(M_f64, full_matrices=True)
    M_pinv = (Vt[:r_rank, :].T / s[:r_rank][None, :]) @ U[:, :r_rank].T
    V_ker = Vt[r_rank:, :].T.copy()

    # Refine to dps=120; if min_omega already > 0, check immediately, else run C21 barrier search
    mp.mp.dps = DPS_CERT
    w_init = [mp.mpf(float(x)) for x in w0_f64]
    w_ref, _ = _refine_kernel_vec_mp(geom, M_pinv, w_init, n_steps=10, dps=DPS_CERT)
    cab_sum = sum(w_ref[ns:], mp.mpf(0))
    if cab_sum <= 0:
        return {"certified": False, "reason": "refined_nonpos_cable_sum"}
    w_ref = [x / cab_sum for x in w_ref]
    min_w = min(w_ref)

    if min_w <= mp.mpf("1e-18") and V_ker.shape[1] >= 2:
        # Run C21 QR primal-dual barrier search at dps=50
        mp.mp.dps = DPS_SEARCH
        c_vec = np.zeros(m, dtype=np.float64)
        c_vec[ns:] = 1.0
        q_cab = V_ker.T @ c_vec
        if float(np.linalg.norm(q_cab)) >= 1e-14:
            Q_q, _ = np.linalg.qr(q_cab[:, None], mode="complete")
            Z_aff = V_ker @ Q_q[:, 1:]
            p_dim = Z_aff.shape[1]
            A_b = np.empty((m, p_dim + 1), dtype=np.float64)
            A_b[:, :p_dim] = Z_aff
            A_b[:, p_dim] = -1.0
            c_b = np.zeros(p_dim + 1, dtype=np.float64)
            c_b[p_dim] = 1.0
            omega = [mp.mpf(x) for x in w_ref]
            w0_s = list(omega)
            delta = min(omega) - mp.mpf(1)
            s_v = [omega[e] - delta for e in range(m)]
            lam = [mp.mpf(1) / mp.mpf(m) for _ in range(m)]
            best_w = list(omega)
            best_min = min(omega)
            for it in range(60):
                mu_cur = sum(s_v[e] * lam[e] for e in range(m)) / mp.mpf(m)
                mw = min(omega)
                if mw > best_min:
                    best_min = mw
                    best_w = list(omega)
                if mu_cur <= mp.mpf("1e-26") or (it >= 15 and best_min > mp.mpf("1e-12") and mu_cur < mp.mpf("1e-20")):
                    break
                mu = (mp.mpf("0.15") if it >= 2 else mp.mpf("0.3")) * mu_cur
                sqrt_w = [mp.sqrt(lam[e] / s_v[e]) for e in range(m)]
                sw_max = max(sqrt_w)
                sw_f64 = np.maximum(np.array([float(x / sw_max) for x in sqrt_w], dtype=np.float64), 1e-150)
                rd_f64 = -c_b - A_b.T @ np.array([float(x) for x in lam], dtype=np.float64)
                bw_mp = [(mu - s_v[e] * lam[e]) / mp.sqrt(s_v[e] * lam[e]) for e in range(m)]
                bw_sc = max((abs(x) for x in bw_mp), default=mp.mpf(1)) or mp.mpf(1)
                bw_f64 = np.array([float(x / bw_sc) for x in bw_mp], dtype=np.float64)
                try:
                    Q_w, R_w = np.linalg.qr(sw_f64[:, None] * A_b, mode="reduced")
                    dx_c = linalg.solve_triangular(R_w, Q_w.T @ bw_f64, lower=False, check_finite=False)
                    rd_n = float(np.linalg.norm(rd_f64))
                    if rd_n > 0.0:
                        z_rd = linalg.solve_triangular(R_w.T, rd_f64 / rd_n, lower=True, check_finite=False)
                        dx_r = linalg.solve_triangular(R_w, z_rd, lower=False, check_finite=False)
                        dx_mp = [(bw_sc / sw_max) * mp.mpf(float(dx_c[j])) - (mp.mpf(rd_n) / (sw_max * sw_max)) * mp.mpf(float(dx_r[j])) for j in range(p_dim + 1)]
                    else:
                        dx_mp = [(bw_sc / sw_max) * mp.mpf(float(dx_c[j])) for j in range(p_dim + 1)]
                except Exception:
                    break
                du_sc = max((abs(dx_mp[j]) for j in range(p_dim)), default=mp.mpf(0))
                ddelta = dx_mp[p_dim]
                if du_sc > 0:
                    dw_raw = Z_aff @ np.array([float(dx_mp[j] / du_sc) for j in range(p_dim)], dtype=np.float64)
                    dw_mp, _ = _refine_kernel_vec_mp(geom, M_pinv, [du_sc * mp.mpf(float(x)) for x in dw_raw], 4, DPS_SEARCH)
                    dw_c = sum(dw_mp[ns:], mp.mpf(0))
                    if dw_c != 0:
                        for e in range(m):
                            dw_mp[e] -= dw_c * w0_s[e]
                else:
                    dw_mp = [mp.mpf(0)] * m
                ds_mp = [dw_mp[e] - ddelta for e in range(m)]
                dlam_mp = [(mu - s_v[e] * lam[e] - lam[e] * ds_mp[e]) / s_v[e] for e in range(m)]
                ap, ad = mp.mpf(1), mp.mpf(1)
                for e in range(m):
                    if ds_mp[e] < 0:
                        ap = min(ap, -mp.mpf("0.995") * s_v[e] / ds_mp[e])
                    if dlam_mp[e] < 0:
                        ad = min(ad, -mp.mpf("0.995") * lam[e] / dlam_mp[e])
                if ap <= mp.mpf("1e-18") and ad <= mp.mpf("1e-18"):
                    break
                for e in range(m):
                    omega[e] += ap * dw_mp[e]
                    lam[e] += ad * dlam_mp[e]
                delta += ap * ddelta
                s_v = [omega[e] - delta for e in range(m)]
                if min(s_v) <= 0:
                    delta = min(omega) - mp.mpf("1e-40")
                    s_v = [omega[e] - delta for e in range(m)]
                ls = sum(lam, mp.mpf(0))
                if ls > 0:
                    lam = [x / ls for x in lam]
            mp.mp.dps = DPS_CERT
            w_ref, _ = _refine_kernel_vec_mp(geom, M_pinv, best_w, n_steps=10, dps=DPS_CERT)
            cab_sum = sum(w_ref[ns:], mp.mpf(0))
            if cab_sum > 0:
                w_ref = [x / cab_sum for x in w_ref]
                min_w = min(w_ref)

    mp.mp.dps = DPS_CERT
    R_hi = _eval_M_unit_norm2_iv(geom, w_ref)
    sigma_low_mp = weyl_res["_sigma_low_mp"]
    delta_cert = min_w - R_hi / sigma_low_mp
    certified = bool(min_w > 0 and delta_cert > 0)
    return {
        "certified": certified,
        "min_omega": float(min_w),
        "min_omega_str": mp.nstr(min_w, 25),
        "R_hi": float(R_hi),
        "R_hi_str": mp.nstr(R_hi, 25),
        "delta_cert": float(delta_cert),
        "delta_cert_str": mp.nstr(delta_cert, 25),
    }


def run_arm2a_hp_gauss_newton_and_stage2(
    P_norm: np.ndarray,
    ora_q40: Dict[str, Any],
    mt_q40: Dict[str, Any],
    rho_res_q40: Dict[str, Any],
) -> Dict[str, Any]:
    """
    Arm 2A 100-digit Gauss-Newton on (P_core, D) + rattler nudge + exact Q = 10^85 ratio
    + verbatim Cycle 21 Weyl/Farkas Stage-2 certification (Spec §2.2, B-P3).
    """
    t0 = time.perf_counter()
    n = len(P_norm)
    e8 = (set(mt_q40["by_tol"]["1e-08"]["_core_struts"]), set(mt_q40["by_tol"]["1e-08"]["_core_cables"]))
    e7 = (set(mt_q40["by_tol"]["1e-07"]["_core_struts"]), set(mt_q40["by_tol"]["1e-07"]["_core_cables"]))
    e6 = (set(mt_q40["by_tol"]["1e-06"]["_core_struts"]), set(mt_q40["by_tol"]["1e-06"]["_core_cables"]))
    active_set_stable = bool(e8 == e7 and e7 == e6)

    s1_verts = mt_q40["by_tol"]["1e-07"]["_S1"]
    core_struts = mt_q40["by_tol"]["1e-07"]["_core_struts"]
    core_cables = mt_q40["by_tol"]["1e-07"]["_core_cables"]
    rattlers = mt_q40["by_tol"]["1e-07"]["rattlers"]

    if len(s1_verts) < 3 or len(core_cables) == 0:
        return {
            "active_set_stable": active_set_stable,
            "hp_converged": False,
            "reason": "no_core_cables_or_small_core",
            "elapsed_sec": round(time.perf_counter() - t0, 3),
        }

    # Gauge transform so core cable (a, b) lies at p_a = (0, 0), p_b = (D, 0)
    a, b = core_cables[0]
    mp.mp.dps = DPS_GN
    pts_hp = [(mp.mpf(float(P_norm[i, 0])), mp.mpf(float(P_norm[i, 1]))) for i in range(n)]
    pa = pts_hp[a]
    dxab = pts_hp[b][0] - pa[0]
    dyab = pts_hp[b][1] - pa[1]
    D_hp = mp.hypot(dxab, dyab)
    c_rot = dxab / D_hp
    s_rot = dyab / D_hp
    pts_rot: List[Tuple[mp.mpf, mp.mpf]] = []
    for x, y in pts_hp:
        tx, ty = x - pa[0], y - pa[1]
        pts_rot.append((c_rot * tx + s_rot * ty, -s_rot * tx + c_rot * ty))
    pts_rot[a] = (mp.mpf(0), mp.mpf(0))
    pts_rot[b] = (D_hp, mp.mpf(0))

    # Build variable map for core unknowns (P_core, D) (n_var = 2*|S1| - 3)
    vmap: Dict[int, Tuple[Optional[int], Optional[int]]] = {}
    cur = 0
    for v in s1_verts:
        if v == a:
            vmap[v] = (None, None)
        elif v == b:
            continue
        else:
            vmap[v] = (cur, cur + 1)
            cur += 2
    d_idx = cur
    vmap[b] = (d_idx, None)
    n_var = cur + 1

    def eval_F(pts_c: Sequence[Tuple[mp.mpf, mp.mpf]], D_c: mp.mpf) -> List[mp.mpf]:
        one = mp.mpf(1)
        D2 = D_c * D_c
        F: List[mp.mpf] = []
        for i, j in core_struts:
            dx = pts_c[i][0] - pts_c[j][0]
            dy = pts_c[i][1] - pts_c[j][1]
            F.append(dx * dx + dy * dy - one)
        for i, j in core_cables:
            dx = pts_c[i][0] - pts_c[j][0]
            dy = pts_c[i][1] - pts_c[j][1]
            F.append(dx * dx + dy * dy - D2)
        return F

    def build_J_pinv(pts_c: Sequence[Tuple[mp.mpf, mp.mpf]], D_c: mp.mpf) -> np.ndarray:
        ns_l, nc_l = len(core_struts), len(core_cables)
        J = np.zeros((ns_l + nc_l, n_var), dtype=np.float64)
        for row, (i, j) in enumerate(core_struts):
            dx = 2.0 * float(pts_c[i][0] - pts_c[j][0])
            dy = 2.0 * float(pts_c[i][1] - pts_c[j][1])
            ix, iy = vmap[i]
            jx, jy = vmap[j]
            if ix is not None: J[row, ix] += dx
            if iy is not None: J[row, iy] += dy
            if jx is not None: J[row, jx] -= dx
            if jy is not None: J[row, jy] -= dy
        Df = float(D_c)
        for ke, (i, j) in enumerate(core_cables):
            row = ns_l + ke
            dx = 2.0 * float(pts_c[i][0] - pts_c[j][0])
            dy = 2.0 * float(pts_c[i][1] - pts_c[j][1])
            ix, iy = vmap[i]
            jx, jy = vmap[j]
            if ix is not None: J[row, ix] += dx
            if iy is not None: J[row, iy] += dy
            if jx is not None: J[row, jx] -= dx
            if jy is not None: J[row, jy] -= dy
            J[row, d_idx] -= 2.0 * Df
        U, S, Vt = np.linalg.svd(J, full_matrices=False)
        if len(S) == 0 or S[0] == 0.0:
            return np.zeros((n_var, ns_l + nc_l), dtype=np.float64)
        cutoff = 1e-11 * float(S[0])
        S_inv = np.where(S >= cutoff, 1.0 / np.maximum(S, 1e-300), 0.0)
        return (Vt.T * S_inv) @ U.T

    F = eval_F(pts_rot, D_hp)
    f_inf = max((abs(v) for v in F), default=mp.mpf(0))
    f_sq = sum((v * v for v in F), mp.mpf(0))
    J_pinv: Optional[np.ndarray] = None
    need_refresh = True
    gn_iters = 0
    for it in range(25):
        if f_inf < mp.mpf("1e-60") or f_inf == 0:
            break
        if need_refresh or J_pinv is None:
            J_pinv = build_J_pinv(pts_rot, D_hp)
            need_refresh = False
        scale = f_inf
        f_sc = np.array([float(v / scale) for v in F], dtype=np.float64)
        du_sc = -(J_pinv @ f_sc)
        du_max = float(np.max(np.abs(du_sc)))
        if du_max == 0.0 or not np.isfinite(du_max):
            break
        alpha = mp.mpf(1)
        if mp.mpf(du_max) * scale > mp.mpf("0.1"):
            alpha = mp.mpf("0.1") / (mp.mpf(du_max) * scale)
        accepted = False
        best_st = None
        for _ in range(18):
            fac = scale * alpha
            cand_D = D_hp + mp.mpf(float(du_sc[d_idx])) * fac
            cand_pts = list(pts_rot)
            cand_pts[a] = (mp.mpf(0), mp.mpf(0))
            cand_pts[b] = (cand_D, mp.mpf(0))
            for v in s1_verts:
                if v != a and v != b:
                    ix, iy = vmap[v]
                    assert ix is not None and iy is not None
                    cand_pts[v] = (
                        pts_rot[v][0] + mp.mpf(float(du_sc[ix])) * fac,
                        pts_rot[v][1] + mp.mpf(float(du_sc[iy])) * fac,
                    )
            cand_F = eval_F(cand_pts, cand_D)
            cand_sq = sum((v * v for v in cand_F), mp.mpf(0))
            if cand_sq < f_sq * (mp.mpf(1) - mp.mpf("1e-12")):
                best_st = (cand_pts, cand_D, cand_F, max((abs(v) for v in cand_F), default=mp.mpf(0)), cand_sq)
                accepted = True
                break
            alpha *= mp.mpf("0.5")
        if not accepted:
            break
        assert best_st is not None
        prev_inf = f_inf
        pts_rot, D_hp, F, f_inf, f_sq = best_st
        gn_iters = it + 1
        if f_inf > prev_inf * mp.mpf("0.1"):
            need_refresh = True

    # Check max distance residual on active core edges
    max_act_res = mp.mpf(0)
    for i, j in core_struts:
        d = mp.hypot(pts_rot[i][0] - pts_rot[j][0], pts_rot[i][1] - pts_rot[j][1])
        r_e = abs(d - mp.mpf(1))
        if r_e > max_act_res:
            max_act_res = r_e
    for i, j in core_cables:
        d = mp.hypot(pts_rot[i][0] - pts_rot[j][0], pts_rot[i][1] - pts_rot[j][1])
        r_e = abs(d - D_hp)
        if r_e > max_act_res:
            max_act_res = r_e

    if max_act_res >= mp.mpf("1e-50"):
        return {
            "active_set_stable": active_set_stable,
            "hp_converged": False,
            "gn_iters": gn_iters,
            "max_act_res_f64": float(max_act_res),
            "reason": "gn_residual_above_1e-50",
            "elapsed_sec": round(time.perf_counter() - t0, 3),
        }

    # Rattler re-placement along rotated certified escape direction W if GN core shift touched a rattler (B-P3)
    rho_by_v = {r["v"]: r for r in rho_res_q40["per_rattler"]}
    n_rattlers_nudged = 0
    for r_v in rattlers:
        info = rho_by_v.get(r_v)
        if info is None or not info["segment_certified"] or info["rho_indiv"] <= 0.0:
            continue
        # Check if r_v currently violates d < 1 - 1e-45 or d > D + 1e-45
        needs_nudge = False
        xr, yr = pts_rot[r_v]
        for q in range(n):
            if q == r_v:
                continue
            d = mp.hypot(xr - pts_rot[q][0], yr - pts_rot[q][1])
            if d < mp.mpf(1) - mp.mpf("1e-45") or d > D_hp + mp.mpf("1e-45"):
                needs_nudge = True
                break
        if needs_nudge:
            wx_orig, wy_orig = mp.mpf(info["W"][0]), mp.mpf(info["W"][1])
            wn = mp.hypot(wx_orig, wy_orig)
            if wn > 0:
                # Rotate W into pts_rot gauge frame
                ux_w = (c_rot * wx_orig + s_rot * wy_orig) / wn
                uy_w = (-s_rot * wx_orig + c_rot * wy_orig) / wn
                step = min(mp.mpf("1e-6"), mp.mpf("0.5") * mp.mpf(info["rho_indiv"]))
                pts_rot[r_v] = (xr + step * ux_w, yr + step * uy_w)
                n_rattlers_nudged += 1

    # Check inactive pair violations
    core_s_set = set(core_struts)
    core_c_set = set(core_cables)
    n_inact_viol = 0
    for i in range(n):
        xi, yi = pts_rot[i]
        for j in range(i + 1, n):
            d = mp.hypot(xi - pts_rot[j][0], yi - pts_rot[j][1])
            if (i, j) not in core_s_set and d < mp.mpf(1) - mp.mpf("1e-45"):
                n_inact_viol += 1
            if (i, j) not in core_c_set and d > D_hp + mp.mpf("1e-45"):
                n_inact_viol += 1

    if n_inact_viol > 0:
        return {
            "active_set_stable": active_set_stable,
            "hp_converged": False,
            "gn_iters": gn_iters,
            "max_act_res_f64": float(max_act_res),
            "n_rattlers_nudged": n_rattlers_nudged,
            "n_inact_viol": n_inact_viol,
            "reason": "inactive_pair_violation_after_gn",
            "elapsed_sec": round(time.perf_counter() - t0, 3),
        }

    # Quantize to Q = 10^85 exact integers & verify full all-pairs ratio (B-P3)
    xs_85 = [int(mp.nint(pts_rot[i][0] * Q_HP)) for i in range(n)]
    ys_85 = [int(mp.nint(pts_rot[i][1] * Q_HP)) for i in range(n)]
    ora_85 = exact_c_from_bigints(xs_85, ys_85)

    # Exact Stage-1 at 1e-50 on Q = 10^85
    st_50, cab_50 = extract_active_pairs_exact_hp(xs_85, ys_85, ora_85["min_d2_int"], ora_85["max_d2_int"], tol_hp=1e-50)
    s1_50 = run_stage1_exact_int(xs_85, ys_85, st_50, cab_50)

    # Verbatim C21 Weyl + 120-digit Farkas certificate on S1
    geom_c21 = _build_core_geometry_c21(xs_85, ys_85, Q_HP, s1_verts, core_struts, core_cables)
    weyl_res = certify_weyl_rank_c21(geom_c21, geom_c21["r_max"])
    farkas_res = certify_farkas_stress_c21(geom_c21, weyl_res)

    return {
        "active_set_stable": active_set_stable,
        "hp_converged": True,
        "gn_iters": gn_iters,
        "max_act_res_f64": float(max_act_res),
        "n_rattlers_nudged": n_rattlers_nudged,
        "Q_hp": str(Q_HP),
        "D_ratio_1e85": ora_85["D_ratio"],
        "D_ratio_1e85_str": ora_85["D_ratio_str"],
        "c_exact_1e85": ora_85["c_exact"],
        "c_exact_1e85_str": ora_85["c_exact_str"],
        "stage1_1e50": {
            "n_S1": s1_50["n_S1"],
            "n_peeled": s1_50["n_peeled"],
            "n_near_pi_ambig": s1_50["n_near_pi_ambig"],
            "n_rat_upper": s1_50["n_rat_upper"],
            "n_rat_strict": s1_50["n_rat_strict"],
        },
        "weyl": {k: v for k, v in weyl_res.items() if not k.startswith("_")},
        "farkas": farkas_res,
        "e_plus_empty_certified_v": bool(weyl_res.get("passed") and farkas_res.get("certified")),
        "_cert_1e85": {
            "Q_str": str(Q_HP),
            "xs_int_str": [str(x) for x in xs_85],
            "ys_int_str": [str(y) for y in ys_85],
            "min_d2_int_str": str(ora_85["min_d2_int"]),
            "max_d2_int_str": str(ora_85["max_d2_int"]),
        },
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 7. Arm 2B Jam-Preserving `cage_collapse_clamp` (Spec §3.4, B-B3, N-c, N-e)
# ---------------------------------------------------------------------------

def run_cage_collapse_clamp(P0: np.ndarray, max_phase1: int = 100, max_phase2: int = 150, polish_evals: int = 150) -> Dict[str, Any]:
    """
    Deterministic jam-preserving cage_collapse_clamp (B-B3, N-c, N-e):
      - R0 = peeled rattlers union near_pi_ambiguous survivors at 1e-7 (N-e).
      - Phase 1: 100 well-scaled squared-distance pull-in LP steps (lambda = 5*D / max(1, |R0|))
        with exact all-pairs merit J(P) acceptance; certified at Q = 2^40 (clamp_effective).
      - Phase 2: 150 jam-preserving locked SLTP + 150 locked L-BFGS-B; certified at Q = 2^40.
      - Final selection NEVER undoes a Phase-1 zero_rattler_robust jam.
    """
    P_init = normalize_unit_sep_fast(P0)
    ora0 = exact_dyadic_oracle(P_init)
    mt0 = run_stage1_exact_multitol(ora0)

    if mt0["n_rat_upper_1e7"] == 0:
        return {
            "already_jammed": True,
            "clamp_effective": bool(mt0["zero_rattler_robust"]),
            "phase1_iters": 0,
            "phase1_c_exact": ora0["c_exact"],
            "phase1_n_rat_upper_1e7": mt0["n_rat_upper_1e7"],
            "phase1_zero_rattler_robust": mt0["zero_rattler_robust"],
            "phase2_stop_reason": "skipped_already_jammed",
            "phase2_c_exact": ora0["c_exact"],
            "phase2_n_rat_upper_1e7": mt0["n_rat_upper_1e7"],
            "phase2_zero_rattler_robust": mt0["zero_rattler_robust"],
            "selected_phase": "input",
            "P_final": P_init,
            "ora_final": ora0,
            "mt_final": mt0,
        }

    # R0 includes near_pi_ambiguous survivors (N-e); S1_core = remaining core
    R0 = sorted(set(mt0["by_tol"]["1e-07"]["rattlers"]) | set(mt0["by_tol"]["1e-07"]["near_pi_ambiguous"]))
    S1_core = [v for v in range(len(P_init)) if v not in set(R0)]
    if len(S1_core) < 3:
        S1_core = list(range(len(P_init)))

    hull_part = exact_int_hull_partition(ora0["xs_int"], ora0["ys_int"], R0)
    ext_set = set(hull_part["extreme_hull"])

    # Assign deterministic pull-in targets N_pull(p) and antipodal targets N_anti(p) (tie-break by vertex index)
    pull_pairs: List[Tuple[int, int]] = []
    anti_pairs: List[Tuple[int, int]] = []
    for p in R0:
        dists_to_s1 = [(float(np.hypot(P_init[p, 0] - P_init[q, 0], P_init[p, 1] - P_init[q, 1])), q) for q in S1_core if q != p]
        dists_to_s1.sort(key=lambda t: (t[0], t[1]))
        if p in ext_set:
            for _, q in dists_to_s1[:2]:
                pull_pairs.append((p, q))
            q_anti = max(dists_to_s1, key=lambda t: (t[0], -t[1]))[1]
            anti_pairs.append((p, q_anti))
        else:
            for _, q in dists_to_s1[:3]:
                pull_pairs.append((p, q))

    # Phase 1: 100 pull-in trust-region LP steps in consistent squared-distance units
    P = P_init.copy()
    n = len(P)
    _, max_d, ratio = pairwise_min_max_chunked(P)
    lam_clamp = 5.0 * max_d / float(max(1, len(R0)))

    def eval_merit_J(P_cur: np.ndarray, rat_cur: float) -> float:
        D2_c = rat_cur * rat_cur
        pen = 0.0
        for p, q in pull_pairs:
            d2_pq = float((P_cur[p, 0] - P_cur[q, 0]) ** 2 + (P_cur[p, 1] - P_cur[q, 1]) ** 2)
            if d2_pq > 1.0:
                pen += d2_pq - 1.0
        for p, q in anti_pairs:
            d2_pq = float((P_cur[p, 0] - P_cur[q, 0]) ** 2 + (P_cur[p, 1] - P_cur[q, 1]) ** 2)
            if D2_c > d2_pq:
                pen += D2_c - d2_pq
        return D2_c + lam_clamp * pen

    J_cur = eval_merit_J(P, ratio)
    i0 = int(np.argmin(P[:, 0] ** 2 + P[:, 1] ** 2))
    i1 = int(np.argmax((P[:, 0] - P[i0, 0]) ** 2 + (P[:, 1] - P[i0, 1]) ** 2))
    r_clamp = 0.03
    r_min_c = 1e-9
    p1_accepted = 0
    p1_iters = 0

    for it in range(max_phase1):
        if r_clamp < r_min_c:
            break
        p1_iters = it + 1
        D = max_d
        D2 = D * D
        si, sj, sd2, ci, cj, cd2 = build_sltp_candidates(P, D, r_clamp, band=0.08)
        ns, nc = len(si), len(ci)
        n_vars = 2 * n + 1
        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[2 * n] = 1.0
        for p, q in pull_pairs:
            dx_raw = float(P[p, 0] - P[q, 0])
            dy_raw = float(P[p, 1] - P[q, 1])
            if dx_raw * dx_raw + dy_raw * dy_raw > 1.0 + 1e-12:
                dx = 2.0 * lam_clamp * dx_raw
                dy = 2.0 * lam_clamp * dy_raw
                c_obj[2 * p] += dx; c_obj[2 * p + 1] += dy
                c_obj[2 * q] -= dx; c_obj[2 * q + 1] -= dy
        for p, q in anti_pairs:
            dx_raw = float(P[p, 0] - P[q, 0])
            dy_raw = float(P[p, 1] - P[q, 1])
            if dx_raw * dx_raw + dy_raw * dy_raw < D2 - 1e-12:
                dx = 2.0 * lam_clamp * dx_raw
                dy = 2.0 * lam_clamp * dy_raw
                c_obj[2 * p] -= dx; c_obj[2 * p + 1] -= dy
                c_obj[2 * q] += dx; c_obj[2 * q + 1] += dy
                c_obj[2 * n] += lam_clamp  # d(D^2 - d^2(p,q)) includes +dD2

        n_rows = ns + nc
        nnz = 4 * ns + 5 * nc
        rows = np.empty(nnz, dtype=np.int32)
        cols = np.empty(nnz, dtype=np.int32)
        vals = np.empty(nnz, dtype=np.float64)
        b_ub = np.empty(n_rows, dtype=np.float64)
        pos = 0
        if ns > 0:
            sd = P[si] - P[sj]
            r_ids = np.arange(ns, dtype=np.int32)
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si; vals[pos : pos + ns] = -2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * si + 1; vals[pos : pos + ns] = -2.0 * sd[:, 1]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj; vals[pos : pos + ns] = 2.0 * sd[:, 0]; pos += ns
            rows[pos : pos + ns] = r_ids; cols[pos : pos + ns] = 2 * sj + 1; vals[pos : pos + ns] = 2.0 * sd[:, 1]; pos += ns
            b_ub[:ns] = sd2 - 1.0
        if nc > 0:
            cd = P[ci] - P[cj]
            r_ids = np.arange(ns, ns + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci; vals[pos : pos + nc] = 2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * ci + 1; vals[pos : pos + nc] = 2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj; vals[pos : pos + nc] = -2.0 * cd[:, 0]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * cj + 1; vals[pos : pos + nc] = -2.0 * cd[:, 1]; pos += nc
            rows[pos : pos + nc] = r_ids; cols[pos : pos + nc] = 2 * n; vals[pos : pos + nc] = -1.0; pos += nc
            b_ub[ns:] = D2 - cd2

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(n_rows, n_vars))
        dv = P[i1] - P[i0]
        A_eq = sparse.csc_matrix(
            (np.array([1.0, 1.0, -dv[1], dv[0]], dtype=np.float64),
             (np.array([0, 1, 2, 2], dtype=np.int32),
              np.array([2 * i0, 2 * i0 + 1, 2 * i1, 2 * i1 + 1], dtype=np.int32))),
            shape=(3, n_vars),
        )
        bounds = [(-r_clamp, r_clamp)] * (2 * n) + [(None, None)]
        lp = solve_lp_deterministic(
            c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.zeros(3), bounds=bounds,
            extra_opts={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
        )
        if lp["outcome"] != "ok":
            r_clamp *= 0.5
            continue
        pred_J = -float(c_obj @ lp["res"].x)
        if pred_J <= 1e-14:
            if r_clamp <= 1e-9:
                break
            r_clamp *= 0.5
            continue
        delta = lp["res"].x[: 2 * n].reshape((n, 2))
        P_try = normalize_unit_sep_fast(P + delta)
        _, max_d_t, ratio_t = pairwise_min_max_chunked(P_try)
        J_try = eval_merit_J(P_try, ratio_t)
        if J_try < J_cur - 1e-12:
            rho_j = (J_cur - J_try) / pred_J if pred_J > 0.0 else 0.0
            P = P_try
            max_d = max_d_t
            ratio = ratio_t
            J_cur = J_try
            p1_accepted += 1
            if rho_j > 0.75:
                r_clamp = min(0.06, 1.2 * r_clamp)
            elif rho_j < 0.25:
                r_clamp = max(r_min_c * 0.5, 0.5 * r_clamp)
        else:
            r_clamp *= 0.5

    P_p1 = P.copy()
    ora_p1 = exact_dyadic_oracle(P_p1)
    mt_p1 = run_stage1_exact_multitol(ora_p1)
    clamp_effective = bool(mt_p1["zero_rattler_robust"])

    # Phase 2: Lock active struts/cables incident to R0 at tol=1e-6 in P_p1 (B-B3, N-c)
    R0_set = set(R0)
    lock_struts = [(i, j) for (i, j) in mt_p1["by_tol"]["1e-06"]["_all_struts"] if (i in R0_set or j in R0_set)]
    lock_cables = [(i, j) for (i, j) in mt_p1["by_tol"]["1e-06"]["_all_cables"] if (i in R0_set or j in R0_set)]
    sltp_p2 = run_sltp_c23_unconstrained(
        P_p1, max_iter=max_phase2, r0=0.06, lock_struts=lock_struts, lock_cables=lock_cables, lock_slack=1e-9
    )
    P_p2 = lbfgs_active_polish_c23(
        sltp_p2["P"], max_eval=polish_evals, lock_struts=lock_struts, lock_cables=lock_cables, lock_weight=1e4
    )
    ora_p2 = exact_dyadic_oracle(P_p2)
    mt_p2 = run_stage1_exact_multitol(ora_p2)

    # Final non-undoable jam selection (Spec §3.4)
    z1, z2 = mt_p1["zero_rattler_robust"], mt_p2["zero_rattler_robust"]
    if z1 and z2:
        choose_p2 = ora_p2["c_exact"] > ora_p1["c_exact"]
    elif z2 and not z1:
        choose_p2 = True
    elif z1 and not z2:
        choose_p2 = False
    else:
        r1_u, r2_u = mt_p1["n_rat_upper_1e7"], mt_p2["n_rat_upper_1e7"]
        choose_p2 = (r2_u < r1_u) or (r2_u == r1_u and ora_p2["c_exact"] > ora_p1["c_exact"])

    if choose_p2:
        sel = ("phase2", P_p2, ora_p2, mt_p2)
    else:
        sel = ("phase1", P_p1, ora_p1, mt_p1)

    return {
        "already_jammed": False,
        "n_R0_initial": len(R0),
        "n_lock_struts": len(lock_struts),
        "n_lock_cables": len(lock_cables),
        "clamp_effective": clamp_effective,
        "phase1_iters": p1_iters,
        "phase1_accepted": p1_accepted,
        "phase1_c_exact": ora_p1["c_exact"],
        "phase1_n_rat_upper_1e7": mt_p1["n_rat_upper_1e7"],
        "phase1_zero_rattler_robust": z1,
        "phase2_stop_reason": sltp_p2["stop_reason"],
        "phase2_iters": sltp_p2["iters_run"],
        "phase2_c_exact": ora_p2["c_exact"],
        "phase2_n_rat_upper_1e7": mt_p2["n_rat_upper_1e7"],
        "phase2_zero_rattler_robust": z2,
        "selected_phase": sel[0],
        "P_final": sel[1],
        "ora_final": sel[2],
        "mt_final": sel[3],
    }


# ---------------------------------------------------------------------------
# 8. Shared Run Summarizer & Parallel Worker Tasks (39 Runs Total)
# ---------------------------------------------------------------------------

def _summarize_certified_config(
    ora: Dict[str, Any],
    mt: Dict[str, Any],
    run_stage2: bool = False,
    compute_rho: bool = True,
) -> Dict[str, Any]:
    t1e7 = mt["by_tol"]["1e-07"]
    rattlers_1e7 = t1e7["rattlers"]
    hull_part = exact_int_hull_partition(ora["xs_int"], ora["ys_int"], rattlers_1e7)
    bare_core = compute_bare_core_metrics(t1e7["n_S1"], ora)
    k3_near6 = compute_k3_and_near6_anatomy(ora["P_norm"])
    sym_ord = approx_o2_symmetry_order(ora["P_norm"])
    rho_res = (
        certify_rattler_rho_indiv(
            ora["xs_int"], ora["ys_int"], ora["Q"], ora["min_d2_int"], ora["max_d2_int"],
            rattlers_1e7, t1e7["_all_struts"], t1e7["_all_cables"],
        )
        if compute_rho
        else None
    )
    st2 = (
        run_stage2_float_diag(ora["P_norm"], t1e7["_S1"], t1e7["_core_struts"], t1e7["_core_cables"])
        if run_stage2
        else None
    )
    out: Dict[str, Any] = {
        "n": ora["n"],
        "D_ratio": ora["D_ratio"],
        "D_ratio_str": ora["D_ratio_str"],
        "c_exact": ora["c_exact"],
        "c_exact_str": ora["c_exact_str"],
        "frac_checks_passed": ora["frac_checks_passed"],
        "multitol": strip_private_multitol(mt),
        "zero_rattler_robust": mt["zero_rattler_robust"],
        "n_rat_upper_1e7": mt["n_rat_upper_1e7"],
        "n_rat_peeled_1e7": mt["n_rat_peeled_1e7"],
        "n_rat_strict_1e7": mt["n_rat_strict_1e7"],
        "n_near_pi_1e7": mt["n_near_pi_1e7"],
        "n_active_cables_1e7": t1e7["n_cables"],
        "rattler_hull_partition": hull_part,
        "bare_core": bare_core,
        "k3_and_near6": k3_near6,
        "sym_order": sym_ord,
    }
    if rho_res is not None:
        out["rho_indiv_summary"] = {k: v for k, v in rho_res.items() if k != "per_rattler"}
        out["rho_indiv_top5"] = sorted(rho_res["per_rattler"], key=lambda r: -r["rho_indiv"])[:5]
    if st2 is not None:
        out["stage2_float"] = st2
    return out


def _cert_payload_q40(ora: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "Q": ora["Q"],
        "xs_int": ora["xs_int"],
        "ys_int": ora["ys_int"],
        "min_d2_int": ora["min_d2_int"],
        "max_d2_int": ora["max_d2_int"],
        "D_ratio_str": ora["D_ratio_str"],
        "c_exact_str": ora["c_exact_str"],
    }


def worker_arm2a_task(task: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    run_id = task["run_id"]
    n = int(task["n"])
    assert_not_n_confirm(n, run_id)
    sltp_iters = int(task["sltp_iters"])
    polish_evals = int(task["polish_evals"])

    repro_meta: Dict[str, Any] = {}
    if task["mode"] == "persisted_q40":
        P_init = np.asarray(task["P_init"], dtype=np.float64)
        c_seed = float(task["c_seed"])
    elif task["mode"] == "repro_c22_s1":
        rng = np.random.default_rng(22701)
        pts_g228 = np.asarray(task["pts_grid228"], dtype=np.float64)
        P_s0 = pts_g228 + rng.normal(0.0, 0.02, size=pts_g228.shape)
        r_sltp = _c22_run_sltp_unconstrained_verbatim(P_s0, max_iter=35, band=0.08, r0=0.08)
        P_init = _c22_lbfgs_polish_verbatim(r_sltp["P"], max_eval=60)
        ora_repro = exact_dyadic_oracle(P_init)
        mt_repro = run_stage1_exact_multitol(ora_repro)
        n_rat_c22 = _c22_run_stage1_v4_verbatim(ora_repro["P_norm"], tol=TOL_PRIMARY)
        s1_match = bool(abs(ora_repro["c_exact"] - C22_SEED1_C_REF) <= 1e-9 and n_rat_c22 == C22_SEED1_RAT_REF)
        c_seed = ora_repro["c_exact"]
        repro_meta = {
            "c_repro": ora_repro["c_exact"],
            "c_repro_str": ora_repro["c_exact_str"],
            "c_ref_c22": C22_SEED1_C_REF,
            "n_rat_1e7_repro_c22": n_rat_c22,
            "n_rat_1e7_repro_c23_upper": mt_repro["n_rat_upper_1e7"],
            "s1_repro_match": s1_match,
            "repro_tag": "exact C22 seed-1 reproduction" if s1_match else "C22-seed-1-like [E]",
        }
    else:
        raise ValueError(f"Unknown Arm 2A mode {task['mode']}")

    sltp = run_sltp_c23_unconstrained(P_init, max_iter=sltp_iters, r0=0.06)
    P_pol = lbfgs_active_polish_c23(sltp["P"], max_eval=polish_evals)
    ora = exact_dyadic_oracle(P_pol)
    mt = run_stage1_exact_multitol(ora)
    summ = _summarize_certified_config(ora, mt, run_stage2=True, compute_rho=True)
    # Run 100-digit Gauss-Newton + Q = 10^85 Weyl/Farkas certificate
    t1e7 = mt["by_tol"]["1e-07"]
    rho_full = certify_rattler_rho_indiv(
        ora["xs_int"], ora["ys_int"], ora["Q"], ora["min_d2_int"], ora["max_d2_int"],
        t1e7["rattlers"], t1e7["_all_struts"], t1e7["_all_cables"],
    )
    hp_res = run_arm2a_hp_gauss_newton_and_stage2(ora["P_norm"], ora, mt, rho_full)
    cert_1e85 = hp_res.pop("_cert_1e85", None)

    e_plus_empty_final = bool(
        hp_res.get("e_plus_empty_certified_v")
        or (summ["stage2_float"]["e_plus_empty"] and summ["stage2_float"]["svd_full_rank"])
    )
    return {
        "run_id": run_id,
        "arm": "2A",
        "n": n,
        "c_seed": c_seed,
        "repro_meta": repro_meta,
        "sltp": {k: v for k, v in sltp.items() if k != "P"},
        "stop_reason": sltp["stop_reason"],
        **summ,
        "hp_stage2": hp_res,
        "e_plus_empty_final": e_plus_empty_final,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "_cert_q40": _cert_payload_q40(ora),
        "_cert_1e85": cert_1e85,
    }


def worker_unconstrained_task(task: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    run_id = task["run_id"]
    n = int(task["n"])
    assert_not_n_confirm(n, run_id)
    rng = np.random.default_rng(int(task["rng_seed"]))
    seed_kind = task["seed_kind"]

    if seed_kind == "armchair":
        P_init = make_armchair_shifted_a2(n, rng)
    elif seed_kind == "grid228_jitter":
        pts_g = np.asarray(task["pts_grid228"], dtype=np.float64)
        P_init = normalize_unit_sep_fast(pts_g + rng.normal(0.0, 1e-4, size=pts_g.shape))
    elif seed_kind == "radial_bow_grid228":
        pts_g = np.asarray(task["pts_grid228"], dtype=np.float64)
        P_init = make_radial_bow(pts_g, coeff=float(task["coeff"]), sigma=float(task["sigma"]), rng=rng)
    elif seed_kind == "d6_matched_kick":
        P_base = np.asarray(task["P_d6_bowed"], dtype=np.float64)
        P_init = normalize_unit_sep_fast(P_base + rng.normal(0.0, float(task["sigma"]), size=P_base.shape))
    else:
        raise ValueError(f"Unknown seed_kind {seed_kind}")

    sltp = run_sltp_c23_unconstrained(P_init, max_iter=int(task["sltp_iters"]), r0=0.06)
    P_pol = lbfgs_active_polish_c23(sltp["P"], max_eval=int(task["polish_evals"]))
    ora = exact_dyadic_oracle(P_pol)
    mt = run_stage1_exact_multitol(ora)
    summ = _summarize_certified_config(
        ora, mt, run_stage2=bool(task.get("run_stage2", False)), compute_rho=bool(task.get("compute_rho", True))
    )
    return {
        "run_id": run_id,
        "arm": task["arm"],
        "sub_arm": task.get("sub_arm", ""),
        "n": n,
        "seed_label": task["seed_label"],
        "rng_seed": int(task["rng_seed"]),
        "sltp": {k: v for k, v in sltp.items() if k != "P"},
        "stop_reason": sltp["stop_reason"],
        **summ,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "_P_final": P_pol,
        "_cert_q40": _cert_payload_q40(ora),
    }


def worker_d6_task(task: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    run_id = task["run_id"]
    n = int(task["n"])
    assert_not_n_confirm(n, run_id)
    orbits = task["orbits"]
    coeff = float(task["coeff"])
    param = build_d6_lift_parameterization(orbits)
    theta_init, _ = apply_d6_radial_bow(param, coeff=coeff)
    sltp = run_sltp_c23_d6(param["L"], theta_init, max_iter=int(task["sltp_iters"]), r0=0.06)
    P_pol = lbfgs_active_polish_c23(
        sltp["P"], max_eval=int(task["polish_evals"]), lift_matrix=param["L"], theta0=sltp["theta"]
    )
    ora = exact_dyadic_oracle(P_pol)
    mt = run_stage1_exact_multitol(ora)
    summ = _summarize_certified_config(ora, mt, run_stage2=False, compute_rho=False)
    return {
        "run_id": run_id,
        "arm": "2C",
        "sub_arm": "2C-B1-D6",
        "n": n,
        "seed_label": task["seed_label"],
        "coeff": coeff,
        "sltp": {k: v for k, v in sltp.items() if k not in ("P", "theta")},
        "stop_reason": sltp["stop_reason"],
        **summ,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "_cert_q40": _cert_payload_q40(ora),
    }


def worker_arm2b_clamp_task(task: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    run_id = task["run_id"]
    n = int(task["n"])
    assert_not_n_confirm(n, run_id)
    P_in = np.asarray(task["P_init"], dtype=np.float64)
    cl = run_cage_collapse_clamp(P_in, max_phase1=100, max_phase2=150, polish_evals=150)
    ora = cl["ora_final"]
    mt = cl["mt_final"]
    summ = _summarize_certified_config(ora, mt, run_stage2=True, compute_rho=True)
    diag = {k: v for k, v in cl.items() if k not in ("P_final", "ora_final", "mt_final")}
    return {
        "run_id": run_id,
        "arm": "2B",
        "sub_arm": "2B-clamp",
        "n": n,
        "source_label": task["source_label"],
        "c_input": float(task["c_input"]),
        "clamp_diag": diag,
        **summ,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "_cert_q40": _cert_payload_q40(ora),
    }


# ---------------------------------------------------------------------------
# 9. Exhaustive Ordered Pre-Registered Decision Gates (Spec v2 §4; First Match Wins)
# ---------------------------------------------------------------------------

def evaluate_gate_2a(arm2a_runs: List[Dict[str, Any]]) -> Dict[str, Any]:
    # 1. SUPPORT_H5_ZeroRattlerConverged [E]
    h5_hits = [
        r["run_id"] for r in arm2a_runs
        if r["zero_rattler_robust"] and r["c_exact"] >= C_REF_2A[r["n"]] - 1e-7
    ]
    if h5_hits:
        return {"verdict": "SUPPORT_H5_ZeroRattlerConverged [E]", "hits": h5_hits}

    # 2. SUPPORT_H1_PorousArchRigidCore [E]
    sub_reasons: List[str] = []
    per_n: Dict[str, Any] = {}
    all_h1_pass = True
    for target_n in (506, 697):
        cand = [r for r in arm2a_runs if r["n"] == target_n]
        best = max(cand, key=lambda r: r["c_exact"])
        c_ref = C_REF_2A[target_n]
        cond_conv = (best["stop_reason"] in ("r_conv_tol", "pred_tol")) and (best["c_exact"] >= c_ref - 1e-9)
        cond_rat = best["n_rat_strict_1e7"] >= 5
        max_rho = best["rho_indiv_summary"]["max_rho_indiv"]
        cond_rho = max_rho >= 1e-6
        c_bare = best["bare_core"]["c_bare_core"]
        cond_bare = c_bare < 0.12
        cond_rigid = bool(best["e_plus_empty_final"])
        per_n[str(target_n)] = {
            "best_run_id": best["run_id"],
            "c_exact": best["c_exact"],
            "c_ref": c_ref,
            "stop_reason": best["stop_reason"],
            "cond_conv": cond_conv,
            "n_rat_strict_1e7": best["n_rat_strict_1e7"],
            "cond_rat": cond_rat,
            "max_rho_indiv": max_rho,
            "cond_rho": cond_rho,
            "c_bare_core": c_bare,
            "cond_bare": cond_bare,
            "cond_rigid": cond_rigid,
        }
        if not (cond_conv and cond_rat and cond_rho and cond_bare and cond_rigid):
            all_h1_pass = False
            if not cond_conv: sub_reasons.append(f"n{target_n}:unconverged_or_regressed")
            if not cond_rat: sub_reasons.append(f"n{target_n}:low_rattler_count")
            if not cond_rho: sub_reasons.append(f"n{target_n}:zero_or_small_rho_indiv")
            if not cond_bare: sub_reasons.append(f"n{target_n}:high_bare_core")
            if not cond_rigid: sub_reasons.append(f"n{target_n}:core_flex_or_unverified")

    if all_h1_pass:
        return {"verdict": "SUPPORT_H1_PorousArchRigidCore [E]", "per_n": per_n}
    return {"verdict": "INCONCLUSIVE_Arm2A_MixedOrFlex [E]", "sub_reasons": sub_reasons, "per_n": per_n}


def evaluate_gate_2b(
    arm2a_runs: List[Dict[str, Any]],
    arm2b_runs: List[Dict[str, Any]],
    baselines_c: Dict[int, List[float]],
) -> Dict[str, Any]:
    targets = (217, 506, 697)
    c_best_all: Dict[int, float] = {}
    per_n: Dict[str, Any] = {}
    any_falsify = False
    all_have_zero_rat = True
    all_zero_rat_ge_002 = True
    any_small_penalty = False

    for n in targets:
        vals_all = list(baselines_c.get(n, []))
        vals_all.extend(r["c_exact"] for r in arm2a_runs if r["n"] == n)
        vals_all.extend(r["c_exact"] for r in arm2b_runs if r["n"] == n)
        c_max = max(vals_all)
        c_best_all[n] = c_max

        b_runs_n = [r for r in arm2b_runs if r["n"] == n]
        z_runs = [r for r in b_runs_n if r["zero_rattler_robust"]]
        if not z_runs:
            all_have_zero_rat = False
        pens = [c_max - r["c_exact"] for r in z_runs]
        for p in pens:
            if p <= 1e-4:
                any_falsify = True
            if p < 0.02:
                all_zero_rat_ge_002 = False
            if 1e-4 < p < 0.02:
                any_small_penalty = True
        per_n[str(n)] = {
            "c_best_all": c_max,
            "n_arm2b_runs": len(b_runs_n),
            "n_zero_rattler_robust": len(z_runs),
            "min_penalty_zero_rat": min(pens) if pens else None,
            "zero_rat_run_ids": [r["run_id"] for r in z_runs],
        }

    if any_falsify:
        verdict = "FALSIFY_H1_ZeroRattlerCompetitive [E]"
    elif all_have_zero_rat and all_zero_rat_ge_002:
        verdict = "SUPPORT_H1_ClampingPenalty [E]"
    elif any_small_penalty:
        verdict = "INCONCLUSIVE_Arm2B_SmallPenalty [E]"
    else:
        verdict = "INCONCLUSIVE_Arm2B_ClampIneffective [E]"
    return {"verdict": verdict, "per_n": per_n}


def evaluate_gate_2c(arm2c_runs: List[Dict[str, Any]]) -> Dict[str, Any]:
    # Sub-Gate 2C-B1 (peaks 1261, 1483; cliff 1165 descriptive)
    b1_summary: Dict[str, Any] = {}
    for n in (1165, 1261, 1483):
        d6_r = [r for r in arm2c_runs if r["sub_arm"] == "2C-B1-D6" and r["n"] == n]
        un_r = [r for r in arm2c_runs if r["sub_arm"] == "2C-B1-uncon" and r["n"] == n]
        w_d6 = max(d6_r, key=lambda r: r["c_exact"])
        w_un = max(un_r, key=lambda r: r["c_exact"])
        entry: Dict[str, Any] = {
            "c_best_d6": w_d6["c_exact"],
            "d6_winner_id": w_d6["run_id"],
            "d6_zero_rattler_robust": w_d6["zero_rattler_robust"],
            "d6_n_rat_upper_1e7": w_d6["n_rat_upper_1e7"],
            "c_best_uncon": w_un["c_exact"],
            "uncon_winner_id": w_un["run_id"],
            "uncon_zero_rattler_robust": w_un["zero_rattler_robust"],
            "uncon_n_rat_upper_1e7": w_un["n_rat_upper_1e7"],
            "diff_d6_minus_uncon": w_d6["c_exact"] - w_un["c_exact"],
        }
        if n == 1165:
            entry["c22_uncon_control_ref"] = C22_1165_UNCON_REF
        b1_summary[str(n)] = entry

    peaks = ("1261", "1483")
    if all(b1_summary[p]["diff_d6_minus_uncon"] >= 1e-4 and b1_summary[p]["d6_zero_rattler_robust"] for p in peaks):
        v_b1 = "SUPPORT_D6_SuperiorAndJammed [E]"
    elif all(b1_summary[p]["c_best_uncon"] >= b1_summary[p]["c_best_d6"] - 1e-4 for p in peaks):
        v_b1 = "FALSIFY_D6_Advantage_SeedArtifact [E]"
    else:
        v_b1 = "INCONCLUSIVE_D6_PorousTieOrSplit [E]"

    # Sub-Gate 2C-B2 (cliffs 1395, 1573)
    b2_summary: Dict[str, Any] = {}
    for n in (1395, 1573):
        c_r = [r for r in arm2c_runs if r["sub_arm"] == "2C-B2" and r["n"] == n]
        w = max(c_r, key=lambda r: r["c_exact"])
        b2_summary[str(n)] = {
            "winner_id": w["run_id"],
            "c_best": w["c_exact"],
            "c_best_str": w["c_exact_str"],
            "stop_reason": w["stop_reason"],
            "n_active_cables_1e7": w["n_active_cables_1e7"],
            "n_rat_upper_1e7": w["n_rat_upper_1e7"],
            "zero_rattler_robust": w["zero_rattler_robust"],
        }
    both_conv = all(
        b2_summary[k]["n_active_cables_1e7"] >= 2
        and b2_summary[k]["stop_reason"] in ("r_conv_tol", "pred_tol")
        for k in ("1395", "1573")
    )
    min_c_b2 = min(b2_summary["1395"]["c_best"], b2_summary["1573"]["c_best"])
    if both_conv and min_c_b2 >= 0.23:
        v_b2 = "CLIFF_LIFT_ABOVE_023 [V/E]"
    elif both_conv and min_c_b2 < 0.23:
        v_b2 = "PERSISTENT_DEEP_CLIFF_BELOW_023 [E]"
    else:
        v_b2 = "UNCONVERGED_AT_120_SLTP [E]"

    return {
        "gate_2c_b1_verdict": v_b1,
        "b1_summary": b1_summary,
        "gate_2c_b2_verdict": v_b2,
        "b2_summary": b2_summary,
        "min_c_b2": min_c_b2,
    }


# ---------------------------------------------------------------------------
# 10. Pre-Seal Smoke Test (n=127 & Synthetic n=151; Writes ZERO Files) & Sealed Runner
# ---------------------------------------------------------------------------

def run_smoke_test(timing_probe: bool = False) -> None:
    t0 = time.perf_counter()
    print(f"[SMOKE] Spec ID: {SPEC_ID} — zero target integers touched, zero files written.")
    data = open_tracked(RESULTS_DIR / "cycle15_sltp_pilot.json", mode_smoke=True, keys_accessed=["127:a2_disk_0"])
    pts127 = None
    for rec in data.get("runs", []):
        if int(rec.get("n", -1)) == 127 and rec.get("seed_label") == "a2_disk_0":
            pts127 = np.asarray(rec["pts"], dtype=np.float64)
            break
    assert pts127 is not None and pts127.shape == (127, 2), "Failed to load 127:a2_disk_0 from cycle15_sltp_pilot.json"

    P127 = normalize_unit_sep_fast(pts127)
    _, D127, _ = pairwise_min_max_chunked(P127)

    # 1) Verify B-P1 cKDTree + outer-shell candidates match all-pairs EXACTLY on n=127 and synthetic n=151
    rng = np.random.default_rng(23999)
    P151 = make_armchair_shifted_a2(151, rng)
    for label, P_chk in (("n127", P127), ("n151", P151)):
        _, D_c, _ = pairwise_min_max_chunked(P_chk)
        r_test = 0.05
        si, sj, _, ci, cj, _ = build_sltp_candidates(P_chk, D_c, r_test, band=0.08, cable_band_min=0.25)
        iu, ju = np.triu_indices(len(P_chk), k=1)
        d2, _, _, _ = _c22_pairwise_d2_ratio_fast(P_chk, iu, ju)
        ref_s = set(zip(iu[d2 <= (1.0 + max(0.08, 4 * r_test)) ** 2].tolist(), ju[d2 <= (1.0 + max(0.08, 4 * r_test)) ** 2].tolist()))
        ref_c = set(zip(iu[d2 >= max(0.0, D_c - max(0.25, 4 * r_test)) ** 2].tolist(), ju[d2 >= max(0.0, D_c - max(0.25, 4 * r_test)) ** 2].tolist()))
        got_s = set(zip(si.tolist(), sj.tolist()))
        got_c = set(zip(ci.tolist(), cj.tolist()))
        assert got_s == ref_s, f"Strut candidate mismatch on {label}: {len(got_s)} vs {len(ref_s)}"
        assert got_c == ref_c, f"Cable candidate mismatch on {label}: {len(got_c)} vs {len(ref_c)}"
    print("[SMOKE] B-P1 cKDTree + outer-shell exactness verified on n=127 & n=151.")

    # 2) Test unconstrained SLTP (R2 stop_reason) + exact dyadic oracle + exact int Stage-1 + rho_indiv + clamp on n=151
    sltp_151 = run_sltp_c23_unconstrained(P151, max_iter=80, r0=0.06)
    assert sltp_151["stop_reason"] in ("r_conv_tol", "pred_tol", "lp_fail_collapse", "max_iter")
    P151_pol = lbfgs_active_polish_c23(sltp_151["P"], max_eval=50)
    ora_151 = exact_dyadic_oracle(P151_pol)
    mt_151 = run_stage1_exact_multitol(ora_151)
    t7 = mt_151["by_tol"]["1e-07"]
    rho_151 = certify_rattler_rho_indiv(
        ora_151["xs_int"], ora_151["ys_int"], ora_151["Q"], ora_151["min_d2_int"], ora_151["max_d2_int"],
        t7["rattlers"], t7["_all_struts"], t7["_all_cables"],
    )
    print(f"[SMOKE] n=151 SLTP stop={sltp_151['stop_reason']} c={ora_151['c_exact']:.6f} "
          f"n_rat_upper={mt_151['n_rat_upper_1e7']} n_rat_strict={mt_151['n_rat_strict_1e7']} "
          f"max_rho_indiv={rho_151['max_rho_indiv']:.3e}")

    # Test B-B2 toy: 2 unit struts with gap 300 deg must certify positive rho_indiv > 0!
    xs_toy = [0, -Q_DYADIC, Q_DYADIC // 2]
    ys_toy = [0, 0, int(round(SQRT3_HALF * Q_DYADIC))]
    # Center 0 has struts to (-1, 0) and (1/2, sqrt(3)/2), gap 240 deg => escape pointing away from both
    d2_list = [(xs_toy[i] - xs_toy[j]) ** 2 + (ys_toy[i] - ys_toy[j]) ** 2 for i in range(3) for j in range(i + 1, 3)]
    rho_toy = certify_rattler_rho_indiv(xs_toy, ys_toy, Q_DYADIC, min(d2_list), max(d2_list) + Q_DYADIC * Q_DYADIC, [0], [(0, 1), (0, 2)], [])
    assert rho_toy["max_rho_indiv"] > 0.1, f"B-B2 toy escape failed: {rho_toy}"
    # Test B-P2 antipodal k=2 exact pi tie must peel!
    peels_anti, gap_anti, _ = _eval_int_ray_caging([(1, 0), (-1, 0)])
    assert peels_anti and abs(gap_anti - math.pi) < 1e-12, "B-P2 antipodal exact-pi test failed"
    print(f"[SMOKE] B-B2 toy rho_indiv={rho_toy['max_rho_indiv']:.4f} & B-P2 exact-pi antipodal peel verified.")

    # 3) Test Arm 2B jam-preserving clamp on n=151
    cl_151 = run_cage_collapse_clamp(P151_pol, max_phase1=60, max_phase2=60, polish_evals=40)
    print(f"[SMOKE] n=151 clamp selected={cl_151['selected_phase']} p1_rat={cl_151['phase1_n_rat_upper_1e7']} "
          f"p2_rat={cl_151['phase2_n_rat_upper_1e7']} c_final={cl_151['ora_final']['c_exact']:.6f}")

    # 4) Test D6 parameterization + radial bow + D6 SLTP on n=127
    shells = enumerate_d6_shells(q_max_bound=100)
    d6_127 = build_d6_origin_cut(127, shells)
    assert d6_127 is not None
    param127 = build_d6_lift_parameterization(d6_127["orbits"])
    th127, _ = apply_d6_radial_bow(param127, coeff=0.005)
    sltp_d6 = run_sltp_c23_d6(param127["L"], th127, max_iter=50, r0=0.06)
    ora_d6 = exact_dyadic_oracle(sltp_d6["P"])
    mt_d6 = run_stage1_exact_multitol(ora_d6)
    print(f"[SMOKE] n=127 D6 SLTP stop={sltp_d6['stop_reason']} c={ora_d6['c_exact']:.6f} "
          f"rat={mt_d6['n_rat_upper_1e7']}")

    # 5) Test Arm 2A HP Gauss-Newton + C21 Weyl/Farkas directly on converged C15 127:a2_disk_0!
    ora_127 = exact_dyadic_oracle(P127)
    mt_127 = run_stage1_exact_multitol(ora_127)
    t7_127 = mt_127["by_tol"]["1e-07"]
    rho_127 = certify_rattler_rho_indiv(
        ora_127["xs_int"], ora_127["ys_int"], ora_127["Q"], ora_127["min_d2_int"], ora_127["max_d2_int"],
        t7_127["rattlers"], t7_127["_all_struts"], t7_127["_all_cables"],
    )
    hp_127 = run_arm2a_hp_gauss_newton_and_stage2(ora_127["P_norm"], ora_127, mt_127, rho_127)
    print(f"[SMOKE] C15 n=127:a2_disk_0 HP GN hp_converged={hp_127['hp_converged']} "
          f"weyl={hp_127.get('weyl', {}).get('passed')} farkas={hp_127.get('farkas', {}).get('certified')} "
          f"e_plus_v={hp_127.get('e_plus_empty_certified_v')} c_1e85={hp_127.get('c_exact_1e85')}")

    # 6) Optional non-target timing probe at n=1501 (B-P9)
    if timing_probe:
        assert_not_n_confirm(1501, "timing_probe")
        tp0 = time.perf_counter()
        P1501 = make_armchair_shifted_a2(1501, np.random.default_rng(23888))
        sltp_p = run_sltp_c23_unconstrained(P1501, max_iter=15, r0=0.06)
        dt_p = time.perf_counter() - tp0
        print(f"[SMOKE-TIMING] n=1501 15 SLTP iters in {dt_p:.2f}s (est 120 iters ~ {dt_p * 8:.1f}s), stop={sltp_p['stop_reason']}")

    # 7) Holdout ban assertion test
    caught_holdout = False
    try:
        assert_not_n_confirm(247, "smoke_self_test")
    except RuntimeError:
        caught_holdout = True
    assert caught_holdout, "Holdout ban did not fire!"
    print(f"[SMOKE] ALL CHECKS PASSED in {time.perf_counter() - t0:.2f}s (zero files written).")


def run_sealed(n_workers: int = 8) -> None:
    t_start = time.perf_counter()
    start_utc = datetime.now(timezone.utc).isoformat()
    head_sha = git_head_sha()
    spec_sha = sha256_file(SPEC_PATH)
    script_sha = sha256_file(SCRIPT_PATH)
    print(f"[SEALED] {SPEC_ID} | HEAD={head_sha[:10]} | workers={n_workers}", flush=True)

    # 1. Load allowlisted baselines (strict open_tracked, zero cycle19)
    c20_data = open_tracked(
        RESULTS_DIR / "cycle20_u8_highprec_coords.json.gz",
        mode_smoke=False,
        keys_accessed=["C15_n217_a2_reul3_1", "C16_n697_a2_disk_02"],
    )
    c22_coords = open_tracked(
        RESULTS_DIR / "cycle22_vacancy_d6_cliff_coords.json.gz",
        mode_smoke=False,
        keys_accessed=['certificates["armB2_calib_n506_winner"]', 'certificates["armB2_calib_n697_winner"]'],
    )
    c22_json = open_tracked(
        RESULTS_DIR / "cycle22_vacancy_d6_cliff.json",
        mode_smoke=False,
        keys_accessed=["arm_b1.target_summaries", "arm_b2.calibration_summaries", "arm_b2.calibration_runs", "arm_b2.cliff_summaries"],
    )
    _ = c22_json["arm_b2"]["calibration_summaries"]

    # Extract persisted P_init coordinates
    def load_c20_pts(key: str) -> Tuple[np.ndarray, float]:
        rec = c20_data[key]
        xs = [int(s) for s in rec["xs_int_str"]]
        ys = [int(s) for s in rec["ys_int_str"]]
        ora = exact_c_from_bigints(xs, ys)
        return ora["P_norm"], ora["c_exact"]

    def load_c22_cert_pts(key: str) -> Tuple[np.ndarray, float]:
        rec = c22_coords["certificates"][key]
        xs = [int(x) for x in rec["xs_int"]]
        ys = [int(y) for y in rec["ys_int"]]
        Q = int(rec["Q"])
        P = np.column_stack([np.array(xs, dtype=np.float64) / Q, np.array(ys, dtype=np.float64) / Q])
        ora = exact_dyadic_oracle(P, Q=Q)
        return ora["P_norm"], ora["c_exact"]

    P_217_c0, c_217_c0 = load_c20_pts("C15_n217_a2_reul3_1")
    P_697_c2, c_697_c2 = load_c20_pts("C16_n697_a2_disk_02")
    P_506_c22win, c_506_c22win = load_c22_cert_pts("armB2_calib_n506_winner")
    P_697_c22win, c_697_c22win = load_c22_cert_pts("armB2_calib_n697_winner")
    assert abs(c_506_c22win - C_REF_2A[506]) < 1e-12
    assert abs(c_697_c22win - C_REF_2A[697]) < 1e-12
    print(f"[SEALED] Loaded baselines: 217c0={c_217_c0:.6f}, 697c2={c_697_c2:.6f}, "
          f"506win={c_506_c22win:.6f}, 697win={c_697_c22win:.6f}", flush=True)

    # 2. Compute verbatim grid228_best for all required n & assert exact C22 reproduction (B-P6, N-b)
    all_grid228_ns = [217, 506, 697, 1165, 1261, 1395, 1483, 1573]
    for n_chk in all_grid228_ns:
        assert_not_n_confirm(n_chk, "grid228_precompute")
    print(f"[SEALED] Computing verbatim grid228 baselines for {all_grid228_ns}...", flush=True)
    g228 = compute_grid228_baseline(all_grid228_ns, n_workers=n_workers)
    for n_ref, c_ref in C22_GRID228_REF.items():
        diff = abs(g228[n_ref]["c_grid228"] - c_ref)
        assert diff <= 1e-12, f"grid228 reproduction mismatch at n={n_ref}: got {g228[n_ref]['c_grid228']} vs {c_ref}"
    print("[SEALED] All 7 C22 c_grid228 reproduction assertions PASSED (<= 1e-12)!", flush=True)

    # 3. Precompute D6 shells for Arm 2C-B1 targets [1165, 1261, 1483]
    shells = enumerate_d6_shells(q_max_bound=620)
    b1_targets = [1165, 1261, 1483]
    d6_cuts: Dict[int, Dict[str, Any]] = {}
    d6_bowed_coords: Dict[Tuple[int, float], np.ndarray] = {}
    for n in b1_targets:
        cut = build_d6_origin_cut(n, shells)
        assert cut is not None, f"D6 origin cut missing for n={n}"
        d6_cuts[n] = cut
        param = build_d6_lift_parameterization(cut["orbits"])
        for coeff in (0.005, 0.008):
            _, P_bow = apply_d6_radial_bow(param, coeff=coeff)
            d6_bowed_coords[(n, coeff)] = P_bow

    # 4. Build all non-dependent tasks (3 Arm 2A + 9 Arm 2B fresh + 2 Arm 2B archived clamps + 22 Arm 2C = 36 tasks)
    #    Followed by 3 Arm 2B fresh-winner clamps (total 39 runs!)
    arm2a_tasks = [
        {"run_id": "arm2a_n506_c22win", "n": 506, "mode": "persisted_q40", "P_init": P_506_c22win, "c_seed": c_506_c22win, "sltp_iters": 350, "polish_evals": 300},
        {"run_id": "arm2a_n506_s1", "n": 506, "mode": "repro_c22_s1", "pts_grid228": g228[506]["pts_xy"], "sltp_iters": 350, "polish_evals": 300},
        {"run_id": "arm2a_n697_c22win", "n": 697, "mode": "persisted_q40", "P_init": P_697_c22win, "c_seed": c_697_c22win, "sltp_iters": 350, "polish_evals": 300},
    ]

    arm2b_fresh_tasks: List[Dict[str, Any]] = []
    for n in (217, 506, 697):
        arm2b_fresh_tasks.append({
            "run_id": f"arm2b_n{n}_s0_armchair", "arm": "2B", "sub_arm": "2B-fresh", "n": n,
            "seed_kind": "armchair", "seed_label": "s0_armchair", "rng_seed": 23200 + n,
            "sltp_iters": 250, "polish_evals": 150, "run_stage2": True, "compute_rho": True,
        })
        arm2b_fresh_tasks.append({
            "run_id": f"arm2b_n{n}_s1_grid228", "arm": "2B", "sub_arm": "2B-fresh", "n": n,
            "seed_kind": "grid228_jitter", "seed_label": "s1_grid228", "rng_seed": 23300 + n,
            "pts_grid228": g228[n]["pts_xy"],
            "sltp_iters": 250, "polish_evals": 150, "run_stage2": True, "compute_rho": True,
        })
        arm2b_fresh_tasks.append({
            "run_id": f"arm2b_n{n}_s2_radial_bow", "arm": "2B", "sub_arm": "2B-fresh", "n": n,
            "seed_kind": "radial_bow_grid228", "seed_label": "s2_radial_bow", "rng_seed": 23400 + n,
            "pts_grid228": g228[n]["pts_xy"], "coeff": 0.005, "sigma": 1e-5,
            "sltp_iters": 250, "polish_evals": 150, "run_stage2": True, "compute_rho": True,
        })

    arm2b_arch_clamp_tasks = [
        {"run_id": "arm2b_clamp_217_c0", "n": 217, "source_label": "C15_n217_a2_reul3_1", "P_init": P_217_c0, "c_input": c_217_c0},
        {"run_id": "arm2b_clamp_697_c2", "n": 697, "source_label": "C16_n697_a2_disk_02", "P_init": P_697_c2, "c_input": c_697_c2},
    ]

    arm2c_d6_tasks: List[Dict[str, Any]] = []
    arm2c_uncon_tasks: List[Dict[str, Any]] = []
    k_map = [(0, 0.005, 1e-5, "0995_1e-5"), (1, 0.005, 1e-3, "0995_1e-3"), (2, 0.008, 1e-5, "0992_1e-5"), (3, 0.008, 1e-3, "0992_1e-3")]
    for idx, n in enumerate(b1_targets):
        for coeff, lbl in ((0.005, "d6_rad_0995"), (0.008, "d6_rad_0992")):
            arm2c_d6_tasks.append({
                "run_id": f"arm2c_b1_n{n}_{lbl}", "n": n, "orbits": d6_cuts[n]["orbits"],
                "coeff": coeff, "seed_label": lbl, "sltp_iters": 120, "polish_evals": 150,
            })
        for k, coeff, sig, klbl in k_map:
            arm2c_uncon_tasks.append({
                "run_id": f"arm2c_b1_n{n}_uncon_{klbl}", "arm": "2C", "sub_arm": "2C-B1-uncon", "n": n,
                "seed_kind": "d6_matched_kick", "seed_label": f"uncon_{klbl}",
                "rng_seed": 23500 + 10 * idx + k, "P_d6_bowed": d6_bowed_coords[(n, coeff)], "sigma": sig,
                "sltp_iters": 120, "polish_evals": 150, "run_stage2": False, "compute_rho": False,
            })

    for n in (1395, 1573):
        arm2c_uncon_tasks.append({
            "run_id": f"arm2c_b2_n{n}_s0_armchair", "arm": "2C", "sub_arm": "2C-B2", "n": n,
            "seed_kind": "armchair", "seed_label": "s0_armchair", "rng_seed": 23600 + n,
            "sltp_iters": 120, "polish_evals": 150, "run_stage2": False, "compute_rho": False,
        })
        arm2c_uncon_tasks.append({
            "run_id": f"arm2c_b2_n{n}_s1_rad_0995", "arm": "2C", "sub_arm": "2C-B2", "n": n,
            "seed_kind": "radial_bow_grid228", "seed_label": "s1_rad_0995", "rng_seed": 23700 + n,
            "pts_grid228": g228[n]["pts_xy"], "coeff": 0.005, "sigma": 1e-5,
            "sltp_iters": 120, "polish_evals": 150, "run_stage2": False, "compute_rho": False,
        })

    # 5. Execute Wave 1 (36 independent tasks) on ProcessPoolExecutor(max_workers=n_workers),
    #    scheduling heaviest tasks (Arm 2C n=1573/1483/1395 + Arm 2A) first for minimal tail latency!
    arm2a_runs: List[Dict[str, Any]] = []
    arm2b_fresh_runs: List[Dict[str, Any]] = []
    arm2b_clamp_runs: List[Dict[str, Any]] = []
    arm2c_runs: List[Dict[str, Any]] = []
    certs_to_save: Dict[str, Any] = {}

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        fut_map = {}
        # Submit Arm 2B fresh first (fast & needed for Wave 2 clamps), plus Arm 2A & Arm 2C
        for t in arm2b_fresh_tasks:
            fut_map[ex.submit(worker_unconstrained_task, t)] = ("2B_fresh", t["run_id"])
        for t in arm2a_tasks:
            fut_map[ex.submit(worker_arm2a_task, t)] = ("2A", t["run_id"])
        for t in arm2b_arch_clamp_tasks:
            fut_map[ex.submit(worker_arm2b_clamp_task, t)] = ("2B_clamp", t["run_id"])
        # Sort Arm 2C largest n first
        for t in sorted(arm2c_uncon_tasks, key=lambda x: -x["n"]):
            fut_map[ex.submit(worker_unconstrained_task, t)] = ("2C", t["run_id"])
        for t in sorted(arm2c_d6_tasks, key=lambda x: -x["n"]):
            fut_map[ex.submit(worker_d6_task, t)] = ("2C", t["run_id"])

        done_cnt = 0
        total_w1 = len(fut_map)
        fresh_by_n: Dict[int, List[Dict[str, Any]]] = {217: [], 506: [], 697: []}
        w2_submitted: Set[int] = set()

        # Dynamic loop: as soon as all 3 fresh runs for a target n in {217, 506, 697} finish,
        # IMMEDIATELY submit its fresh-winner clamp task into the same pool (zero idle gap!)
        pending = set(fut_map.keys())
        while pending:
            for fut in as_completed(list(pending)):
                pending.remove(fut)
                kind, rid = fut_map[fut]
                res = fut.result()
                done_cnt += 1
                print(f"[DONE {done_cnt}/39] {rid}: c={res['c_exact']:.6f} rat_u={res['n_rat_upper_1e7']} "
                      f"zero_rob={res['zero_rattler_robust']} stop={res.get('stop_reason', res.get('clamp_diag', {}).get('selected_phase', '-'))} "
                      f"({res['elapsed_sec']:.1f}s)", flush=True)
                if kind == "2A":
                    certs_to_save[f"{rid}_q40"] = res.pop("_cert_q40")
                    c85 = res.pop("_cert_1e85", None)
                    if c85 is not None:
                        certs_to_save[f"{rid}_1e85"] = c85
                    arm2a_runs.append(res)
                elif kind == "2B_fresh":
                    fresh_by_n[res["n"]].append(res)
                    arm2b_fresh_runs.append(res)
                    n_done = res["n"]
                    if len(fresh_by_n[n_done]) == 3 and n_done not in w2_submitted:
                        w2_submitted.add(n_done)
                        win_f = max(fresh_by_n[n_done], key=lambda r: r["c_exact"])
                        cl_task = {
                            "run_id": f"arm2b_clamp_n{n_done}_freshwin",
                            "n": n_done,
                            "source_label": win_f["run_id"],
                            "P_init": win_f["_P_final"],
                            "c_input": win_f["c_exact"],
                        }
                        nf = ex.submit(worker_arm2b_clamp_task, cl_task)
                        fut_map[nf] = ("2B_clamp", cl_task["run_id"])
                        pending.add(nf)
                elif kind == "2B_clamp":
                    certs_to_save[f"{rid}_q40"] = res.pop("_cert_q40")
                    arm2b_clamp_runs.append(res)
                elif kind == "2C":
                    arm2c_runs.append(res)
                break  # re-enter as_completed with updated pending set

    # Persist best-per-target Arm 2B fresh & Arm 2C winners, strip _P_final / _cert_q40 before JSON dump
    for n in (217, 506, 697):
        w_f = max([r for r in arm2b_fresh_runs if r["n"] == n], key=lambda r: r["c_exact"])
        certs_to_save[f"arm2b_n{n}_fresh_winner_q40"] = w_f["_cert_q40"]
    for r in arm2b_fresh_runs:
        r.pop("_P_final", None)
        r.pop("_cert_q40", None)

    for sub in ("2C-B1-D6", "2C-B1-uncon", "2C-B2"):
        ns_sub = sorted({r["n"] for r in arm2c_runs if r["sub_arm"] == sub})
        for n in ns_sub:
            w = max([r for r in arm2c_runs if r["sub_arm"] == sub and r["n"] == n], key=lambda r: r["c_exact"])
            certs_to_save[f"{sub}_n{n}_winner_q40"] = w["_cert_q40"]
    for r in arm2c_runs:
        r.pop("_P_final", None)
        r.pop("_cert_q40", None)

    # Sort deterministically by run_id
    arm2a_runs.sort(key=lambda r: r["run_id"])
    arm2b_all_runs = sorted(arm2b_fresh_runs + arm2b_clamp_runs, key=lambda r: r["run_id"])
    arm2c_runs.sort(key=lambda r: r["run_id"])
    assert len(arm2a_runs) == 3 and len(arm2b_all_runs) == 14 and len(arm2c_runs) == 22

    # 6. Evaluate Exhaustive Pre-Registered Gates (Spec v2 §4)
    gate_2a = evaluate_gate_2a(arm2a_runs)
    gate_2b = evaluate_gate_2b(
        arm2a_runs,
        arm2b_all_runs,
        baselines_c={217: [c_217_c0], 506: [c_506_c22win], 697: [c_697_c2, c_697_c22win]},
    )
    gate_2c = evaluate_gate_2c(arm2c_runs)

    end_utc = datetime.now(timezone.utc).isoformat()
    elapsed_sec = round(time.perf_counter() - t_start, 2)

    out_payload = {
        "meta": {
            "spec_id": SPEC_ID,
            "git_head_sha": head_sha,
            "spec_sha256": spec_sha,
            "script_sha256": script_sha,
            "opened_inputs": OPENED_INPUTS,
            "confirm_peeks": 1,
            "n_confirm_forbidden": sorted(N_CONFIRM),
            "start_utc": start_utc,
            "end_utc": end_utc,
            "elapsed_sec": elapsed_sec,
            "n_workers": n_workers,
            "highs_limits": {
                "threads": 1,
                "simplex_iteration_limit": SIMPLEX_ITER_LIMIT,
                "ipm_iteration_limit": IPM_ITER_LIMIT,
            },
            "smoke_test": False,
            "n_total_runs": 39,
        },
        "baselines": {
            "c_217_c0": c_217_c0,
            "c_697_c2": c_697_c2,
            "c_506_c22win": c_506_c22win,
            "c_697_c22win": c_697_c22win,
            "grid228_verified": {str(k): {"q_max": v["q_max"], "center_uv30": v["center_uv30"], "c_grid228": v["c_grid228"]} for k, v in g228.items()},
        },
        "gate_2a": gate_2a,
        "gate_2b": gate_2b,
        "gate_2c": gate_2c,
        "arm_2a_runs": arm2a_runs,
        "arm_2b_runs": arm2b_all_runs,
        "arm_2c_runs": arm2c_runs,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(out_payload, f, indent=2)
    with gzip.open(OUT_COORDS, "wt", encoding="utf-8") as f:
        json.dump({"spec_id": SPEC_ID, "git_head_sha": head_sha, "certificates": certs_to_save}, f)

    print("\n================ CYCLE 23 TRACK 2 VERDICTS ================")
    print(f"Gate 2A   : {gate_2a['verdict']}")
    print(f"Gate 2B   : {gate_2b['verdict']}")
    print(f"Gate 2C-B1: {gate_2c['gate_2c_b1_verdict']}")
    print(f"Gate 2C-B2: {gate_2c['gate_2c_b2_verdict']} (min_c_b2={gate_2c['min_c_b2']:.6f})")
    print(f"Elapsed   : {elapsed_sec:.1f}s | Persisted {len(certs_to_save)} certificates -> {OUT_COORDS.name}")
    print("===========================================================", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 23 Track 2 Pre-Registered Audit")
    parser.add_argument("--smoke-test", action="store_true", help="Pre-seal smoke test on n=127 & synthetic n=151 (writes 0 files)")
    parser.add_argument("--timing-probe", action="store_true", help="With --smoke-test, also run synthetic n=1501 15-iter timing probe")
    parser.add_argument("--workers", type=int, default=8, help="Parallel single-threaded worker processes")
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_test(timing_probe=args.timing_probe)
    else:
        run_sealed(n_workers=args.workers)


if __name__ == "__main__":
    main()
