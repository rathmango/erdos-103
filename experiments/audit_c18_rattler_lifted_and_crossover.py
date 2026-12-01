#!/usr/bin/env python3
"""
Cycle 18 Track 3 (H5 + H4) — Sealed Pre-Registered Rattler-Lifted `H4a v4` /
`SLTP2` Exact Quadratic-Arc Audit & Stratified `[63, 136]` Jamming-Crossover Scan.

Strictly implements `docs/specs/cycle18_h5_h4_spec.md` (`cycle18-h5-h4-v2.1`):
  - Completely self-contained (pinned SLTP, KKT certifier, exact dyadic-integer
    all-pairs oracle, and all 6 deterministic structural seed generators inside
    this sealed file; zero imports from other `experiments/*.py` modules).
  - Part 3A (`H5`):
      * All 71 eligible Tier-A runs (`28` C15 + `43` C16) + 1 supplemental row
        (`C16 n=902 a2_reul3_09`, reported separately).
      * Pre-registered `assay I5.d` regression oracle comparing `v4` Stages 1–2
        against Cycle 17 `v3.1` (`cycle17_h4a_jamming_census.json`), where a
        discrepancy is explained ONLY by a logged `status == 2` solver-retry
        event on that exact run and stage.
      * Full-`n` untruncated rattler-lifted witness LP with exact-`Fraction`
        canonical anchor, common-denominator exact-integer all-pairs + O(n)
        `sqSum` oracle, contact-monotonicity robustness check, and mandatory
        brute-force all-pairs cross-checks on all 9 per-file winners and all
        certified `n <= 697` runs.
      * On all 9 per-file Tier-A winners: Stage-3 SVD + `100`-draw admissible
        direction sweep + 3-DOF-gauge primal second-order descent LP + single
        fixed L1 rattler-lift LP + full brute-force exact-integer quadratic-arc
        ladder (`t = 10^-2 .. 10^-7`) with scale-aware classification + `SLTP2`
        nullspace-kick polish diagnostic.
  - Part 3B (`H4`):
      * Stratified 18-integer grid (`N_gate = [97, 103, 115, 121]`,
        `N_desc = [63, 64, 67, 73, 79, 85]`,
        `N_exp = [91, 109, 125, 126, 128, 130, 132]`, `N_bridge_unexp = [136]`).
      * Fixed 6-Seed Structural Portfolio (`108` runs total, `curved_hex_ctrl`
        marked `is_control = True`), pinned SLTP (`max_iter = 300`), KKT check,
        full-`n` `H4a v4` Stages 1–2 + exact-integer cert + Stage-3 SVD.
      * Mutually exclusive and exhaustive pre-registered primary gate evaluation
        strictly on `N_gate = {97, 103, 115, 121}`.

Run with `/usr/bin/python3 experiments/audit_c18_rattler_lifted_and_crossover.py`.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import math
import os
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, getcontext
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
from scipy import sparse
from scipy.optimize import linprog, minimize

getcontext().prec = 50

ROOT = pathlib.Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "experiments" / "results"
SPEC_PATH = ROOT / "docs" / "specs" / "cycle18_h5_h4_spec.md"
OUT_PATH = RESULTS_DIR / "cycle18_h5_h4_audit.json"

SPEC_ID = "cycle18-h5-h4-v2.1"
THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
MASTER_SEED = 20261202
MAX_WORKERS = min(14, os.cpu_count() or 1)
LP_TIME_LIMIT = 10.0

EXACT_EPS_EXPONENTS = [2, 3, 4, 5, 6, 7, 8]
QUAD_T_EXPONENTS = [2, 3, 4, 5, 6, 7]
QUAD_N_DRAWS = 100

N_GATE = [97, 103, 115, 121]
N_DESC = [63, 64, 67, 73, 79, 85]
N_EXP = [91, 109, 125, 126, 128, 130, 132]
N_BRIDGE_UNEXP = [136]
ALL_PART3B_NS = sorted(N_GATE + N_DESC + N_EXP + N_BRIDGE_UNEXP)
assert len(ALL_PART3B_NS) == 18

ACTIVE_BAND = 0.08
R_CAP = 0.025
R_MIN = 1e-13


# ---------------------------------------------------------------------------
# Hashing & basic utilities
# ---------------------------------------------------------------------------

def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def sha256_vec(v: np.ndarray) -> str:
    """Canonical IEEE-754 little-endian float64 vector hash (Spec §1.2.1)."""
    return hashlib.sha256(np.asarray(v, dtype="<f8").tobytes()).hexdigest()


def pair_indices(n: int) -> Tuple[np.ndarray, np.ndarray]:
    return np.triu_indices(n, k=1)


def pairwise_dists(P: np.ndarray) -> np.ndarray:
    diff = P[:, None, :] - P[None, :, :]
    d2 = np.sum(diff * diff, axis=-1)
    iu, ju = pair_indices(len(P))
    return np.sqrt(np.maximum(d2[iu, ju], 0.0))


def normalize_unit_sep(P: np.ndarray) -> Tuple[np.ndarray, float]:
    P = P - np.mean(P, axis=0)
    d = pairwise_dists(P)
    dmin = float(np.min(d))
    if dmin <= 0.0:
        return P, float("inf")
    Pn = P / dmin
    dn = pairwise_dists(Pn)
    return Pn, float(np.max(dn))


def gauge_fix(P: np.ndarray) -> np.ndarray:
    P = P - P[0]
    v = P[1]
    ang = math.atan2(v[1], v[0])
    c, s = math.cos(-ang), math.sin(-ang)
    R = np.array([[c, -s], [s, c]], dtype=np.float64)
    Q = P @ R.T
    Q[0] = 0.0
    Q[1, 1] = 0.0
    return Q


def pairwise_d2_and_ratio(
    P: np.ndarray, iu: np.ndarray, ju: np.ndarray
) -> Tuple[np.ndarray, float, float, float]:
    diff = P[iu] - P[ju]
    d2 = np.sum(diff * diff, axis=1)
    min_d2 = float(np.min(d2))
    max_d2 = float(np.max(d2))
    min_d = math.sqrt(max(min_d2, 0.0))
    max_d = math.sqrt(max(max_d2, 0.0))
    ratio = max_d / min_d if min_d > 0.0 else 1e9
    return d2, min_d, max_d, ratio


# ---------------------------------------------------------------------------
# 3-step solver fallback chain (Spec §1.2.1: allow_status2_fallback = True)
# ---------------------------------------------------------------------------

def solve_lp_fallback(
    c: np.ndarray,
    A_ub=None,
    b_ub=None,
    A_eq=None,
    b_eq=None,
    bounds=None,
    time_limit: float = LP_TIME_LIMIT,
    extra_opts: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """
    3-step deterministic HiGHS fallback chain (`highs-ds -> highs-ipm -> highs-ds presolve=False`).
    Always retries on ANY non-optimal status including `status == 2` (`allow_status2_fallback = True`).
    Distinguishes `"ok"`, `"infeasible_all_solvers"` (all 3 returned status 2), and `"solver_unknown"`.
    """
    base_extra = dict(extra_opts) if extra_opts else {}
    attempts = [
        ("highs-ds", {**base_extra, "time_limit": time_limit}),
        ("highs-ipm", {**base_extra, "time_limit": time_limit}),
        ("highs-ds-nopresolve", {**base_extra, "presolve": False, "time_limit": time_limit}),
    ]
    statuses: List[Optional[int]] = []
    status2_retry = False
    last_res = None

    for idx, (label, opts) in enumerate(attempts):
        method = "highs-ipm" if label == "highs-ipm" else "highs-ds"
        try:
            res = linprog(
                c,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=b_eq,
                bounds=bounds,
                method=method,
                options=opts,
            )
            last_res = res
            statuses.append(int(res.status))
            if res.success and res.x is not None:
                return {
                    "res": res,
                    "outcome": "ok",
                    "method": label,
                    "fallback_used": idx > 0,
                    "status2_retry": status2_retry,
                    "statuses": statuses,
                }
            if idx == 0 and int(res.status) == 2:
                status2_retry = True
        except Exception:
            last_res = None
            statuses.append(None)

    all_infeas = len(statuses) == 3 and all(st == 2 for st in statuses)
    return {
        "res": last_res,
        "outcome": "infeasible_all_solvers" if all_infeas else "solver_unknown",
        "method": "infeasible_all_solvers" if all_infeas else "solver_unknown",
        "fallback_used": True,
        "status2_retry": status2_retry,
        "statuses": statuses,
    }


# ---------------------------------------------------------------------------
# Common-denominator exact-integer all-pairs & O(n) sqSum oracle (Spec §1.2.6)
# ---------------------------------------------------------------------------

def _dyadic_max_pow2(arr: np.ndarray) -> int:
    max_den = 1
    for x in arr.ravel():
        den = Fraction(float(x)).denominator
        if den > max_den:
            max_den = den
    return max_den


def _exact_int_coords_base(pts: np.ndarray) -> Tuple[List[int], List[int], int]:
    """Scale IEEE-754 float64 coordinates by exact power-of-two common denominator Q."""
    Q = _dyadic_max_pow2(pts)
    n = pts.shape[0]
    xs = [int(Fraction(float(pts[i, 0])) * Q) for i in range(n)]
    ys = [int(Fraction(float(pts[i, 1])) * Q) for i in range(n)]
    return xs, ys, Q


def _exact_int_coords_linear(
    pts: np.ndarray, v_norm: np.ndarray, k_exp: int
) -> Tuple[List[int], List[int], int]:
    """Exact integer coordinates of `pts + (1/10^k) * v_norm` with common denominator Q."""
    pow2 = max(_dyadic_max_pow2(pts), _dyadic_max_pow2(v_norm))
    ten_k = 10 ** k_exp
    Q = pow2 * ten_k
    n = pts.shape[0]
    xs = [
        int(Fraction(float(pts[i, 0])) * pow2) * ten_k
        + int(Fraction(float(v_norm[i, 0])) * pow2)
        for i in range(n)
    ]
    ys = [
        int(Fraction(float(pts[i, 1])) * pow2) * ten_k
        + int(Fraction(float(v_norm[i, 1])) * pow2)
        for i in range(n)
    ]
    return xs, ys, Q


def _exact_int_coords_quadratic(
    pts: np.ndarray, v_lift: np.ndarray, a_lift: np.ndarray, k_exp: int
) -> Tuple[List[int], List[int], int]:
    """Exact integer coordinates of `pts + t * v_lift + (1/2) t^2 * a_lift` (`t = 1/10^k`)."""
    pow2 = max(_dyadic_max_pow2(pts), _dyadic_max_pow2(v_lift), _dyadic_max_pow2(a_lift))
    ten_k = 10 ** k_exp
    ten_2k = ten_k * ten_k
    Q = 2 * pow2 * ten_2k
    n = pts.shape[0]
    xs = [
        int(Fraction(float(pts[i, 0])) * pow2) * (2 * ten_2k)
        + int(Fraction(float(v_lift[i, 0])) * pow2) * (2 * ten_k)
        + int(Fraction(float(a_lift[i, 0])) * pow2)
        for i in range(n)
    ]
    ys = [
        int(Fraction(float(pts[i, 1])) * pow2) * (2 * ten_2k)
        + int(Fraction(float(v_lift[i, 1])) * pow2) * (2 * ten_k)
        + int(Fraction(float(a_lift[i, 1])) * pow2)
        for i in range(n)
    ]
    return xs, ys, Q


def exact_sqSum_int_O_n(xs: List[int], ys: List[int]) -> int:
    """Exact O(n) integer identity: sum_{i<j} ||X_i - X_j||^2 = n * sum ||X_i||^2 - ||sum X_i||^2."""
    n = len(xs)
    sum_sq = 0
    sx = 0
    sy = 0
    for x, y in zip(xs, ys):
        sum_sq += x * x + y * y
        sx += x
        sy += y
    return n * sum_sq - (sx * sx + sy * sy)


def exact_min_max_d2_int(
    pts_float: np.ndarray,
    xs: List[int],
    ys: List[int],
    Q: int,
    brute_force: bool = False,
    band: float = 1e-3,
) -> Tuple[int, int]:
    """
    Exact integer global min_d2 and max_d2 over ALL n(n-1)/2 pairs.
    If `brute_force=True` or `n <= 220`, evaluates every pair directly in exact Python int.
    Otherwise uses float64 screening with rigorous `band = 1e-3` margin (float64 error on d^2
    for |coords| < 500 is < 1e-9 << band) and asserts strict interiority.
    """
    n = len(xs)
    if brute_force or n <= 220:
        min_d2: Optional[int] = None
        max_d2 = -1
        for i in range(n):
            xi = xs[i]
            yi = ys[i]
            for j in range(i + 1, n):
                dx = xi - xs[j]
                dy = yi - ys[j]
                d2 = dx * dx + dy * dy
                if min_d2 is None or d2 < min_d2:
                    min_d2 = d2
                if d2 > max_d2:
                    max_d2 = d2
        assert min_d2 is not None and max_d2 >= 0
        return min_d2, max_d2

    max_coord = float(np.max(np.abs(pts_float)))
    assert max_coord < 500.0, f"Unexpectedly large coordinate {max_coord}"
    diff = pts_float[:, None, :] - pts_float[None, :, :]
    d2_mat = np.sum(diff * diff, axis=2)
    iu, ju = np.triu_indices(n, k=1)
    d2_flat = d2_mat[iu, ju]
    min_f = float(np.min(d2_flat))
    max_f = float(np.max(d2_flat))
    err_bound = 1e-6

    min_idxs = np.nonzero(d2_flat <= min_f + band)[0]
    max_idxs = np.nonzero(d2_flat >= max_f - band)[0]
    assert len(min_idxs) > 0 and len(max_idxs) > 0

    min_d2 = None
    for idx in min_idxs:
        i = int(iu[idx])
        j = int(ju[idx])
        dx = xs[i] - xs[j]
        dy = ys[i] - ys[j]
        d2 = dx * dx + dy * dy
        if min_d2 is None or d2 < min_d2:
            min_d2 = d2

    max_d2 = -1
    for idx in max_idxs:
        i = int(iu[idx])
        j = int(ju[idx])
        dx = xs[i] - xs[j]
        dy = ys[i] - ys[j]
        d2 = dx * dx + dy * dy
        if d2 > max_d2:
            max_d2 = d2

    assert min_d2 is not None and max_d2 >= 0
    Q2 = Q * Q
    min_exact_f = float(Fraction(min_d2, Q2))
    max_exact_f = float(Fraction(max_d2, Q2))
    assert min_exact_f < min_f + band - err_bound, (min_exact_f, min_f)
    assert max_exact_f > max_f - band + err_bound, (max_exact_f, max_f)
    return min_d2, max_d2


def exact_contact_monotonicity(
    xs0: List[int],
    ys0: List[int],
    Q0: int,
    xst: List[int],
    yst: List[int],
    Qt: int,
    struts: List[Tuple[int, int, float, float, float]],
    cables: List[Tuple[int, int, float, float, float]],
) -> Dict[str, Any]:
    """Exact integer check: every active strut non-decreasing and every active cable non-increasing."""
    Q0_sq = Q0 * Q0
    Qt_sq = Qt * Qt
    n_strut_viol = 0
    n_cable_viol = 0
    for i, j, _, _, _ in struts:
        d2_0 = (xs0[i] - xs0[j]) ** 2 + (ys0[i] - ys0[j]) ** 2
        d2_t = (xst[i] - xst[j]) ** 2 + (yst[i] - yst[j]) ** 2
        if d2_t * Q0_sq < d2_0 * Qt_sq:
            n_strut_viol += 1
    for i, j, _, _, _ in cables:
        d2_0 = (xs0[i] - xs0[j]) ** 2 + (ys0[i] - ys0[j]) ** 2
        d2_t = (xst[i] - xst[j]) ** 2 + (yst[i] - yst[j]) ** 2
        if d2_t * Q0_sq > d2_0 * Qt_sq:
            n_cable_viol += 1
    return {
        "contact_monotone_robust": (n_strut_viol == 0 and n_cable_viol == 0),
        "n_strut_violations": n_strut_viol,
        "n_cable_violations": n_cable_viol,
    }


def exact_fraction_oracle(P: np.ndarray, brute_force: bool = True) -> Dict[str, Any]:
    """Bit-exact all-pair squared distance oracle using exact IEEE-754 dyadic integers."""
    n = len(P)
    xs, ys, Q = _exact_int_coords_base(P)
    min_d2_int, max_d2_int = exact_min_max_d2_int(P, xs, ys, Q, brute_force=brute_force)
    assert min_d2_int > 0
    Q2 = Q * Q
    min_d2_frac = Fraction(min_d2_int, Q2)
    max_d2_frac = Fraction(max_d2_int, Q2)
    ratio_sq = Fraction(max_d2_int, min_d2_int)
    min_d2_minus_1 = min_d2_frac - 1

    ratio_sq_dec = Decimal(ratio_sq.numerator) / Decimal(ratio_sq.denominator)
    D_ratio_dec = ratio_sq_dec.sqrt()
    D_ratio_exact = float(D_ratio_dec)
    c_n_ratio_exact = THUE_COEFF * math.sqrt(n) - D_ratio_exact

    return {
        "min_d2_exact_float": float(min_d2_frac),
        "max_d2_exact_float": float(max_d2_frac),
        "min_d2_minus_1_exact": float(min_d2_minus_1),
        "strictly_unit_separated": bool(min_d2_int >= Q2),
        "ratio_sq_float": float(ratio_sq),
        "D_ratio_exact": D_ratio_exact,
        "D_ratio_exact_str": f"{D_ratio_dec:.18f}",
        "c_n_ratio_exact": c_n_ratio_exact,
    }


def enforce_exact_unit_sep(P: np.ndarray) -> np.ndarray:
    """Scale P in float64 so exact dyadic integer min_d2 >= 1."""
    Q, _ = normalize_unit_sep(P)
    for _ in range(12):
        ora = exact_fraction_oracle(Q, brute_force=(len(Q) <= 220))
        if ora["strictly_unit_separated"]:
            return Q
        scale = 1.0 / math.sqrt(ora["min_d2_exact_float"])
        Q = Q * (scale * (1.0 + 4.440892098500626e-16))
    return Q


# ---------------------------------------------------------------------------
# Pinned SLTP optimizer, KKT certifier & 6 structural seed generators (M7.f)
# ---------------------------------------------------------------------------

def run_sltp(
    P0: np.ndarray,
    max_iter: int,
    band: float = ACTIVE_BAND,
    r0: float = R_CAP,
    r_cap: float = R_CAP,
    r_min: float = R_MIN,
) -> Dict[str, Any]:
    """Pinned sparse O(n) Sequential Linear Tensegrity Programming (SLTP) via HiGHS."""
    n = len(P0)
    iu, ju = pair_indices(n)
    P, _ = normalize_unit_sep(P0)
    P = P - P.mean(axis=0)
    d2, min_d, max_d, ratio = pairwise_d2_and_ratio(P, iu, ju)
    ratio_init = ratio

    i0 = int(np.argmin(np.sum(P * P, axis=1)))
    i1 = int(np.argmax(np.sum((P - P[i0]) ** 2, axis=1)))

    r = min(r0, r_cap)
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    last_pred = None
    stop_reason = "max_iter"

    n_vars = 2 * n + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    iters_run = 0
    for it in range(max_iter):
        iters_run = it + 1
        if r < r_min:
            stop_reason = "r_below_r_min"
            break

        D = max_d
        D2 = D * D
        strut_thresh2 = (1.0 + band) ** 2
        cable_thresh2 = max(0.0, D - band) ** 2

        s_idx = np.flatnonzero(d2 <= strut_thresh2)
        c_idx = np.flatnonzero(d2 >= cable_thresh2)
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
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * si
            vals[pos : pos + ns] = -2.0 * sd[:, 0]
            pos += ns
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * si + 1
            vals[pos : pos + ns] = -2.0 * sd[:, 1]
            pos += ns
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * sj
            vals[pos : pos + ns] = 2.0 * sd[:, 0]
            pos += ns
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * sj + 1
            vals[pos : pos + ns] = 2.0 * sd[:, 1]
            pos += ns
            b_ub[:ns] = d2[s_idx] - 1.0

        if nc > 0:
            ci = iu[c_idx]
            cj = ju[c_idx]
            cd = P[ci] - P[cj]
            r_ids = np.arange(ns, ns + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * ci
            vals[pos : pos + nc] = 2.0 * cd[:, 0]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * ci + 1
            vals[pos : pos + nc] = 2.0 * cd[:, 1]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * cj
            vals[pos : pos + nc] = -2.0 * cd[:, 0]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * cj + 1
            vals[pos : pos + nc] = -2.0 * cd[:, 1]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * n
            vals[pos : pos + nc] = -1.0
            pos += nc
            b_ub[ns:] = D2 - d2[c_idx]

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(n_rows, n_vars))

        dv = P[i1] - P[i0]
        eq_rows = np.array([0, 1, 2, 2], dtype=np.int32)
        eq_cols = np.array([2 * i0, 2 * i0 + 1, 2 * i1, 2 * i1 + 1], dtype=np.int32)
        eq_vals = np.array([1.0, 1.0, -dv[1], dv[0]], dtype=np.float64)
        A_eq = sparse.csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(3, n_vars))
        b_eq = np.zeros(3, dtype=np.float64)

        bounds = [(-r, r)] * (2 * n) + [(None, 0.0)]
        res = linprog(
            c_obj,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options={
                "primal_feasibility_tolerance": 1e-10,
                "dual_feasibility_tolerance": 1e-10,
                "time_limit": LP_TIME_LIMIT,
            },
        )
        if (not res.success or res.x is None) and res.status == 1:
            res = linprog(
                c_obj,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=b_eq,
                bounds=bounds,
                method="highs-ipm",
                options={
                    "primal_feasibility_tolerance": 1e-10,
                    "dual_feasibility_tolerance": 1e-10,
                    "time_limit": LP_TIME_LIMIT,
                },
            )

        if not res.success or res.x is None:
            n_lp_fail += 1
            r *= 0.5
            continue

        tau = float(res.x[2 * n])
        pred = -tau
        last_pred = pred
        if pred <= 1e-15:
            if r <= 1e-10:
                stop_reason = "pred_zero_converged"
                break
            r *= 0.5
            n_rejected += 1
            continue

        delta = res.x[: 2 * n].reshape(n, 2)
        P_cand = P + delta
        _, min_d_c, _, ratio_c = pairwise_d2_and_ratio(P_cand, iu, ju)

        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            P = P_cand / min_d_c
            d2, min_d, max_d, ratio = pairwise_d2_and_ratio(P, iu, ju)
            n_accepted += 1
            if rho > 0.75:
                r = min(r_cap, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            n_rejected += 1
            r *= 0.5

    P = enforce_exact_unit_sep(gauge_fix(P))
    return {
        "P": P,
        "ratio_init": ratio_init,
        "ratio_final": ratio,
        "iters_run": iters_run,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "final_r": r,
        "last_pred": last_pred,
        "stop_reason": stop_reason,
    }


def certify_kkt_basic(P: np.ndarray, tol: float = 1e-9) -> Dict[str, Any]:
    """Pinned first-order KKT certifier (`tol = 1e-9`, `stress_inf_res <= 1e-9`, `motzkin_ok`)."""
    n = len(P)
    iu, ju = pair_indices(n)
    diff = P[iu] - P[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])
    min_d = float(np.min(d))
    max_d = float(np.max(d))
    s_idx = np.flatnonzero(d <= min_d + tol)
    c_idx = np.flatnonzero(d >= max_d - tol)
    ns = len(s_idx)
    nc = len(c_idx)
    m_e = ns + nc

    R_full = np.zeros((m_e, 2 * n), dtype=np.float64)
    for k, idx in enumerate(s_idx):
        i, j = int(iu[idx]), int(ju[idx])
        R_full[k, 2 * i : 2 * i + 2] = diff[idx]
        R_full[k, 2 * j : 2 * j + 2] = -diff[idx]
    for k, idx in enumerate(c_idx):
        i, j = int(iu[idx]), int(ju[idx])
        R_full[ns + k, 2 * i : 2 * i + 2] = diff[idx]
        R_full[ns + k, 2 * j : 2 * j + 2] = -diff[idx]

    M = np.zeros((2 * n, m_e), dtype=np.float64)
    if ns > 0:
        M[:, :ns] = -R_full[:ns].T
    if nc > 0:
        M[:, ns:] = R_full[ns:].T

    stress_ok = False
    stress_inf_res = float("inf")
    if nc > 0:
        n_v = m_e + 1
        A_ub = np.zeros((4 * n, n_v), dtype=np.float64)
        A_ub[: 2 * n, :m_e] = M
        A_ub[: 2 * n, m_e] = -1.0
        A_ub[2 * n :, :m_e] = -M
        A_ub[2 * n :, m_e] = -1.0
        b_ub = np.zeros(4 * n, dtype=np.float64)
        A_eq = np.zeros((1, n_v), dtype=np.float64)
        A_eq[0, ns:m_e] = 1.0
        b_eq = np.array([1.0], dtype=np.float64)
        c_lp = np.zeros(n_v, dtype=np.float64)
        c_lp[m_e] = 1.0
        lp1 = solve_lp_fallback(
            c_lp,
            A_ub=sparse.csc_matrix(A_ub),
            b_ub=b_ub,
            A_eq=sparse.csc_matrix(A_eq),
            b_eq=b_eq,
            bounds=[(0.0, None)] * n_v,
            extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        if lp1["outcome"] == "ok":
            stress_inf_res = float(np.max(np.abs(M @ lp1["res"].x[:m_e])))
            stress_ok = stress_inf_res <= 1e-9

    motzkin_ok = False
    motzkin_delta = float("-inf")
    if nc > 0:
        n_v2 = 2 * n + 1
        A_m = np.zeros((m_e, n_v2), dtype=np.float64)
        if ns > 0:
            A_m[:ns, : 2 * n] = -R_full[:ns]
        A_m[ns:, : 2 * n] = R_full[ns:]
        A_m[ns:, 2 * n] = -1.0
        b_m = np.zeros(m_e, dtype=np.float64)
        c_m = np.zeros(n_v2, dtype=np.float64)
        c_m[2 * n] = 1.0
        lp2 = solve_lp_fallback(
            c_m,
            A_ub=sparse.csc_matrix(A_m),
            b_ub=b_m,
            bounds=[(-1.0, 1.0)] * (2 * n) + [(None, 0.0)],
            extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        if lp2["outcome"] == "ok":
            motzkin_delta = float(lp2["res"].x[2 * n])
            motzkin_ok = motzkin_delta >= -1e-11

    return {
        "tol": tol,
        "kkt_certified": bool(stress_ok and motzkin_ok),
        "stress_ok": stress_ok,
        "stress_ok_strict_1e10": bool(stress_inf_res < 1e-10),
        "stress_inf_res": stress_inf_res,
        "motzkin_ok": motzkin_ok,
        "motzkin_delta": motzkin_delta,
        "n_struts": ns,
        "n_cables": nc,
    }


def a2_grid(rad: float) -> np.ndarray:
    R = int(math.ceil(rad / (math.sqrt(3.0) / 2.0))) + 3
    pts = []
    r2_lim = (rad + 1.5) ** 2
    for b in range(-R, R + 1):
        y = b * (math.sqrt(3.0) / 2.0)
        for a in range(-R, R + 1):
            x = a + 0.5 * b
            if x * x + y * y <= r2_lim:
                pts.append((x, y))
    return np.array(pts, dtype=np.float64)


def constant_width_cut_a2(
    n: int, shift: Tuple[float, float], rot: float, m_harm: int, eps: float
) -> np.ndarray:
    R_est = 0.5 * THUE_COEFF * math.sqrt(n) + 2.5
    grid = a2_grid(R_est) - np.array(shift, dtype=np.float64)
    c, s = math.cos(rot), math.sin(rot)
    rot_m = np.array([[c, -s], [s, c]], dtype=np.float64)
    pts = grid @ rot_m.T
    r = np.hypot(pts[:, 0], pts[:, 1])
    th = np.arctan2(pts[:, 1], pts[:, 0])
    if m_harm == 0 or eps == 0.0:
        score = r
    else:
        score = r / (1.0 + eps * np.cos(m_harm * th))
    idx = np.argsort(score)[:n]
    return pts[idx].copy()


def lg_curved_hex_k(k: int, perm: Tuple[int, ...]) -> np.ndarray:
    step = math.pi / (3.0 * k)
    u = np.array([[math.cos(m * step), math.sin(m * step)] for m in range(6 * k)], dtype=np.float64)
    pts = [np.zeros(2, dtype=np.float64)]
    for r in range(1, k + 1):
        Sr = set(perm[:r])
        seen: List[np.ndarray] = []
        for m in range(6 * k):
            if (m % k) in Sr:
                v = np.zeros(2, dtype=np.float64)
                for j in range(k):
                    idx = (m + j) % (6 * k)
                    if (idx % k) in Sr:
                        v += u[idx]
                if all(np.linalg.norm(v - q) > 1e-9 for q in seen):
                    seen.append(v)
        pts.extend(seen)
    arr = np.array(pts, dtype=np.float64)
    assert len(arr) == 1 + 3 * k * (k + 1)
    return arr


def stage1_diam_smooth(P0: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> np.ndarray:
    n = len(P0)
    x = P0.astype(np.float64).ravel().copy()
    schedule = [(10.0, 200.0, 120), (40.0, 2000.0, 150), (150.0, 20000.0, 220)]
    for beta, mu, maxiter in schedule:
        def fun_and_grad(vec: np.ndarray) -> Tuple[float, np.ndarray]:
            Q = vec.reshape(n, 2)
            diff = Q[iu] - Q[ju]
            d2 = np.sum(diff * diff, axis=1)
            d2_max = float(np.max(d2))
            ex = np.exp(beta * (d2 - d2_max))
            s_ex = float(np.sum(ex))
            f_max = d2_max + math.log(s_ex) / beta
            w_max = ex / s_ex
            viol = np.maximum(0.0, 1.0 - d2)
            f_pen = mu * float(np.sum(viol * viol))
            w_pen = -2.0 * mu * viol
            w = 2.0 * (w_max + w_pen)
            g_pairs = w[:, None] * diff
            G = np.zeros((n, 2), dtype=np.float64)
            np.add.at(G, iu, g_pairs)
            np.add.at(G, ju, -g_pairs)
            return f_max + f_pen, G.ravel()

        res = minimize(fun_and_grad, x, method="L-BFGS-B", jac=True, options={"maxiter": maxiter, "ftol": 1e-12})
        x = res.x
    Q, _ = normalize_unit_sep(x.reshape(n, 2))
    return Q


def generate_fixed_6seed_portfolio(n: int) -> List[Dict[str, Any]]:
    """Fixed 6-Seed Structural Portfolio (Spec §2.2)."""
    s3_6 = math.sqrt(3.0) / 6.0
    seeds: List[Dict[str, Any]] = []

    a2_specs = [
        ("a2_disk_origin", False, (0.0, 0.0), 0.0, 0, 0.0),
        ("a2_disk_wyckoff", False, (0.5, s3_6), 0.0, 0, 0.0),
        ("a2_reul3_origin", False, (0.0, 0.0), 0.0, 3, 0.04),
        ("a2_reul3_wyckoff", False, (0.5, s3_6), math.pi / 12.0, 3, 0.045),
    ]
    for idx, (label, is_ctrl, shift, rot, mh, eps) in enumerate(a2_specs):
        rng = np.random.default_rng(MASTER_SEED * 1000 + n * 10 + idx)
        P0 = constant_width_cut_a2(n, shift, rot, mh, eps)
        r = np.hypot(P0[:, 0], P0[:, 1])
        rmax = float(np.max(r))
        sig = np.where(r > 0.75 * rmax, 0.03, 0.01)[:, None]
        P0 = P0 + rng.normal(0.0, 1.0, size=P0.shape) * sig
        P0, _ = normalize_unit_sep(P0)
        seeds.append({"n": n, "seed_label": label, "is_control": is_ctrl, "P0": P0})

    # Seed 5: rand_relax_0 (`default_rng(20261202 + n)`)
    rng_rand = np.random.default_rng(MASTER_SEED + n)
    R_est = 0.5 * THUE_COEFF * math.sqrt(n)
    u = rng_rand.uniform(0.0, 1.0, size=n)
    th = rng_rand.uniform(0.0, 2.0 * math.pi, size=n)
    rad = R_est * np.sqrt(u)
    P_rand = np.column_stack([rad * np.cos(th), rad * np.sin(th)])
    iu, ju = pair_indices(n)
    P_rand = stage1_diam_smooth(P_rand, iu, ju)
    seeds.append({"n": n, "seed_label": "rand_relax_0", "is_control": False, "P0": P_rand})

    # Seed 6: curved_hex_ctrl (`is_control = True`)
    rng_ch = np.random.default_rng(MASTER_SEED * 1000 + n * 10 + 5)
    k_ch = 1
    while 1 + 3 * k_ch * (k_ch + 1) < n:
        k_ch += 1
    P_ch = lg_curved_hex_k(k_ch, tuple(range(k_ch)))
    if len(P_ch) > n:
        r_ch = np.hypot(P_ch[:, 0], P_ch[:, 1]) + rng_ch.normal(0.0, 1e-3, size=len(P_ch))
        P_ch = P_ch[np.argsort(r_ch)[:n]]
    P_ch = P_ch + rng_ch.normal(0.0, 0.015, size=P_ch.shape)
    P_ch, _ = normalize_unit_sep(P_ch)
    seeds.append({"n": n, "seed_label": "curved_hex_ctrl", "is_control": True, "P0": P_ch})

    return seeds


# ---------------------------------------------------------------------------
# Active graph, Stage 1, Stage 2, Full-n Rattler-Lifted Witness & Exact Cert
# ---------------------------------------------------------------------------

def build_active_graph(pts: np.ndarray, tol: float) -> Dict[str, Any]:
    n = pts.shape[0]
    diff = pts[:, None, :] - pts[None, :, :]
    d2 = np.sum(diff * diff, axis=2)
    iu, ju = np.triu_indices(n, k=1)
    dists = np.sqrt(d2[iu, ju])
    min_d = float(np.min(dists))
    max_d = float(np.max(dists))

    s_idx = np.nonzero(dists <= min_d + tol)[0]
    c_idx = np.nonzero(dists >= max_d - tol)[0]

    struts: List[Tuple[int, int, float, float, float]] = []
    for idx in s_idx:
        i = int(iu[idx])
        j = int(ju[idx])
        d = float(dists[idx])
        ux = float((pts[i, 0] - pts[j, 0]) / d)
        uy = float((pts[i, 1] - pts[j, 1]) / d)
        struts.append((i, j, ux, uy, d))

    cables: List[Tuple[int, int, float, float, float]] = []
    for idx in c_idx:
        i = int(iu[idx])
        j = int(ju[idx])
        d = float(dists[idx])
        ux = float((pts[i, 0] - pts[j, 0]) / d)
        uy = float((pts[i, 1] - pts[j, 1]) / d)
        cables.append((i, j, ux, uy, d))

    return {
        "n": n,
        "min_d": min_d,
        "max_d": max_d,
        "struts": struts,
        "cables": cables,
    }


def run_stage1_v4(graph: Dict[str, Any]) -> Dict[str, Any]:
    """
    Stage 1 (Spec §1.2.3, M6): Strict max-min-slack peeling against all other active
    vertices in S_r (including same-round rattlers), with `allow_status2_fallback = True`.
    Stores per-peeled-vertex round index and unit-normalized escape direction.
    """
    n = graph["n"]
    struts = graph["struts"]
    cables = graph["cables"]

    active = set(range(n))
    rounds: List[int] = []
    peeled_meta: List[Dict[str, Any]] = []
    fallback_used = False
    status2_retry_event = False
    solver_unknown = False

    c_obj = np.array([0.0, 0.0, -1.0], dtype=float)
    bounds = [(-1.0, 1.0), (-1.0, 1.0), (0.0, 1.0)]

    round_idx = 0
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

        to_peel: List[Tuple[int, List[float], float]] = []
        for i in sorted(active):
            rows = inc[i]
            if not rows:
                to_peel.append((i, [1.0, 0.0], 1.0))
                continue
            m = len(rows)
            A_ub = np.empty((m, 3), dtype=float)
            for r_idx, (ax, ay) in enumerate(rows):
                A_ub[r_idx, 0] = ax
                A_ub[r_idx, 1] = ay
                A_ub[r_idx, 2] = 1.0
            b_ub = np.zeros(m, dtype=float)
            lp = solve_lp_fallback(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
            if lp["fallback_used"]:
                fallback_used = True
            if lp["status2_retry"]:
                status2_retry_event = True
            if lp["outcome"] != "ok":
                solver_unknown = True
                break
            x = lp["res"].x
            delta_star = float(x[2])
            if delta_star > 1e-9:
                vx, vy = float(x[0]), float(x[1])
                vnorm = math.hypot(vx, vy)
                w_dir = [vx / vnorm, vy / vnorm] if vnorm > 0 else [1.0, 0.0]
                to_peel.append((i, w_dir, delta_star))

        if solver_unknown or not to_peel:
            break
        rounds.append(len(to_peel))
        for i, w_dir, delta_star in to_peel:
            peeled_meta.append({
                "vertex": i,
                "round": round_idx,
                "delta_star": delta_star,
                "w_dir": w_dir,
            })
            active.remove(i)
        round_idx += 1

    s1_sorted = sorted(active)
    return {
        "status": "solver_unknown" if solver_unknown else "ok",
        "S1": s1_sorted,
        "n_S1": len(s1_sorted),
        "n_stage1_rattlers": n - len(s1_sorted),
        "stage1_rounds": rounds,
        "peeled_meta": peeled_meta,
        "fallback_used": fallback_used,
        "status2_retry_event": status2_retry_event,
    }


def extract_subframework(graph: Dict[str, Any], verts: List[int]) -> Dict[str, Any]:
    loc_of = {orig: idx for idx, orig in enumerate(verts)}
    edges: List[Dict[str, Any]] = []
    for i, j, ux, uy, d in graph["struts"]:
        if i in loc_of and j in loc_of:
            edges.append({
                "kind": "strut",
                "orig_i": i,
                "orig_j": j,
                "loc_i": loc_of[i],
                "loc_j": loc_of[j],
                "ux": ux,
                "uy": uy,
                "d": d,
                "sign": 1.0,
            })
    for i, j, ux, uy, d in graph["cables"]:
        if i in loc_of and j in loc_of:
            edges.append({
                "kind": "cable",
                "orig_i": i,
                "orig_j": j,
                "loc_i": loc_of[i],
                "loc_j": loc_of[j],
                "ux": ux,
                "uy": uy,
                "d": d,
                "sign": -1.0,
            })
    return {"s1": verts, "loc_of": loc_of, "edges": edges}


def build_neg_G_sparse(k: int, edges: List[Dict[str, Any]]) -> sparse.csc_matrix:
    m = len(edges)
    if m == 0:
        return sparse.csc_matrix((0, 2 * k), dtype=float)
    rows = np.empty(4 * m, dtype=np.int32)
    cols = np.empty(4 * m, dtype=np.int32)
    vals = np.empty(4 * m, dtype=float)
    for e_idx, e in enumerate(edges):
        li = e["loc_i"]
        lj = e["loc_j"]
        s = -e["sign"]
        ux = s * e["ux"]
        uy = s * e["uy"]
        base = 4 * e_idx
        rows[base : base + 4] = e_idx
        cols[base] = 2 * li
        vals[base] = ux
        cols[base + 1] = 2 * li + 1
        vals[base + 1] = uy
        cols[base + 2] = 2 * lj
        vals[base + 2] = -ux
        cols[base + 3] = 2 * lj + 1
        vals[base + 3] = -uy
    return sparse.csc_matrix((vals, (rows, cols)), shape=(m, 2 * k))


def run_stage2_eplus_v4(
    subfw: Dict[str, Any],
    box_B: float = 10.0,
    tau_sigma: float = 1e-6,
    max_rounds: int = 50,
) -> Dict[str, Any]:
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    m = len(edges)

    if k == 0 or m == 0:
        return {
            "status": "ok",
            "E_plus": [],
            "n_E_plus": 0,
            "n_V_E_plus": 0,
            "n_struts_in_E_plus": 0,
            "n_cables_in_E_plus": 0,
            "n_completion_rounds": 0,
            "n_fractional_sigma": 0,
            "fallback_used": False,
            "status2_retry_event": False,
            "methods_used": [],
        }

    neg_G = build_neg_G_sparse(k, edges)
    E_plus_set = set()
    n_rounds = 0
    n_frac = 0
    fallback_used = False
    status2_retry_event = False
    methods_used: List[str] = []

    while n_rounds < max_rounds:
        U = [e for e in range(m) if e not in E_plus_set]
        if not U:
            break
        nu = len(U)
        c_obj = np.zeros(2 * k + nu, dtype=float)
        c_obj[2 * k :] = -1.0

        s_rows = np.array(U, dtype=np.int32)
        s_cols = np.arange(nu, dtype=np.int32)
        s_vals = np.ones(nu, dtype=float)
        S_U = sparse.csc_matrix((s_vals, (s_rows, s_cols)), shape=(m, nu))
        A_ub = sparse.hstack([neg_G, S_U], format="csc")
        b_ub = np.zeros(m, dtype=float)

        bounds = [(-box_B, box_B)] * (2 * k) + [(0.0, 1.0)] * nu
        lp = solve_lp_fallback(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
        methods_used.append(lp["method"])
        if lp["fallback_used"]:
            fallback_used = True
        if lp["status2_retry"]:
            status2_retry_event = True
        if lp["outcome"] != "ok":
            return {
                "status": lp["outcome"],
                "E_plus": sorted(E_plus_set),
                "n_E_plus": len(E_plus_set),
                "n_V_E_plus": 0,
                "n_struts_in_E_plus": 0,
                "n_cables_in_E_plus": 0,
                "n_completion_rounds": n_rounds,
                "n_fractional_sigma": n_frac,
                "fallback_used": fallback_used,
                "status2_retry_event": status2_retry_event,
                "methods_used": sorted(set(methods_used)),
            }

        sigma = lp["res"].x[2 * k :]
        n_rounds += 1
        n_frac += int(np.sum((sigma > 1e-6) & (sigma < 1.0 - 1e-6)))
        E_new = [U[u_idx] for u_idx in range(nu) if sigma[u_idx] > tau_sigma]
        if not E_new:
            break
        E_plus_set.update(E_new)

    E_plus = sorted(E_plus_set)
    verts_inc = set()
    n_s_plus = 0
    n_c_plus = 0
    for e_idx in E_plus:
        e = edges[e_idx]
        verts_inc.add(e["orig_i"])
        verts_inc.add(e["orig_j"])
        if e["kind"] == "strut":
            n_s_plus += 1
        else:
            n_c_plus += 1

    return {
        "status": "ok",
        "E_plus": E_plus,
        "n_E_plus": len(E_plus),
        "n_V_E_plus": len(verts_inc),
        "n_struts_in_E_plus": n_s_plus,
        "n_cables_in_E_plus": n_c_plus,
        "n_completion_rounds": n_rounds,
        "n_fractional_sigma": n_frac,
        "fallback_used": fallback_used,
        "status2_retry_event": status2_retry_event,
        "methods_used": sorted(set(methods_used)),
    }


def compute_kkt_stress_on_E_plus(
    pts: np.ndarray,
    graph: Dict[str, Any],
    subfw: Dict[str, Any],
    E_plus: List[int],
) -> Dict[str, Any]:
    """Complementary-slackness diagnostic (Spec §1.2.4): max KKT stress on edges in E+."""
    n = graph["n"]
    struts = graph["struts"]
    cables = graph["cables"]
    ns = len(struts)
    nc = len(cables)
    m_e = ns + nc
    if nc == 0:
        return {"status": "no_cables", "stress_inf_res": float("inf"), "max_kkt_stress_on_E_plus": None}

    rows = []
    cols = []
    vals = []
    for k_e, (i, j, _, _, _) in enumerate(struts):
        dx = float(pts[i, 0] - pts[j, 0])
        dy = float(pts[i, 1] - pts[j, 1])
        # Strut pushes apart: -R_e^T
        rows.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
        cols.extend([k_e, k_e, k_e, k_e])
        vals.extend([-dx, -dy, dx, dy])
    for k_e, (i, j, _, _, _) in enumerate(cables):
        col = ns + k_e
        dx = float(pts[i, 0] - pts[j, 0])
        dy = float(pts[i, 1] - pts[j, 1])
        # Cable pulls together: +R_e^T
        rows.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
        cols.extend([col, col, col, col])
        vals.extend([dx, dy, -dx, -dy])

    M = sparse.csc_matrix((vals, (rows, cols)), shape=(2 * n, m_e))
    neg_one = sparse.csc_matrix(-np.ones((2 * n, 1), dtype=float))
    A_ub = sparse.vstack(
        [
            sparse.hstack([M, neg_one], format="csc"),
            sparse.hstack([-M, neg_one], format="csc"),
        ],
        format="csc",
    )
    b_ub = np.zeros(4 * n, dtype=float)
    A_eq = sparse.csc_matrix(
        (np.ones(nc, dtype=float), (np.zeros(nc, dtype=np.int32), np.arange(ns, m_e, dtype=np.int32))),
        shape=(1, m_e + 1),
    )
    b_eq = np.array([1.0], dtype=float)
    c_obj = np.zeros(m_e + 1, dtype=float)
    c_obj[m_e] = 1.0
    lp = solve_lp_fallback(
        c_obj,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=[(0.0, None)] * (m_e + 1),
        extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
    )
    if lp["outcome"] != "ok":
        return {"status": lp["outcome"], "stress_inf_res": None, "max_kkt_stress_on_E_plus": None}

    omega = lp["res"].x[:m_e]
    stress_inf_res = float(np.max(np.abs(M @ omega)))

    if not E_plus:
        return {"status": "ok", "stress_inf_res": stress_inf_res, "max_kkt_stress_on_E_plus": 0.0}

    eplus_keys = set()
    for e_idx in E_plus:
        e = subfw["edges"][e_idx]
        eplus_keys.add((e["kind"], e["orig_i"], e["orig_j"]))

    max_on_ep = 0.0
    for k_e, (i, j, _, _, _) in enumerate(struts):
        if ("strut", i, j) in eplus_keys:
            if float(omega[k_e]) > max_on_ep:
                max_on_ep = float(omega[k_e])
    for k_e, (i, j, _, _, _) in enumerate(cables):
        if ("cable", i, j) in eplus_keys:
            if float(omega[ns + k_e]) > max_on_ep:
                max_on_ep = float(omega[ns + k_e])

    return {
        "status": "ok",
        "stress_inf_res": stress_inf_res,
        "max_kkt_stress_on_E_plus": max_on_ep,
    }


def select_exact_canonical_anchor(
    pts: np.ndarray, subfw: Dict[str, Any], E_plus: List[int]
) -> Optional[Tuple[int, int]]:
    """
    Canonical anchor `(a, b) in E_c(S_1) \\ E+`: maximize exact `Fraction` d^2(p_a, p_b),
    breaking ties by lexicographically smallest `(a, b)` (`a < b`) (Spec §1.2.4).
    """
    edges = subfw["edges"]
    E_plus_set = set(E_plus)
    tight_cables = [
        e_idx for e_idx, e in enumerate(edges) if e["kind"] == "cable" and e_idx not in E_plus_set
    ]
    if not tight_cables:
        return None

    xs, ys, _ = _exact_int_coords_base(pts)
    best_pair: Optional[Tuple[int, int]] = None
    best_d2: int = -1
    for e_idx in tight_cables:
        e = edges[e_idx]
        a, b = (e["orig_i"], e["orig_j"]) if e["orig_i"] < e["orig_j"] else (e["orig_j"], e["orig_i"])
        dx = xs[a] - xs[b]
        dy = ys[a] - ys[b]
        d2 = dx * dx + dy * dy
        if d2 > best_d2 or (d2 == best_d2 and (best_pair is None or (a, b) < best_pair)):
            best_d2 = d2
            best_pair = (a, b)
    return best_pair


def extract_full_n_lifted_witness(
    pts: np.ndarray,
    graph: Dict[str, Any],
    subfw: Dict[str, Any],
    E_plus: List[int],
) -> Dict[str, Any]:
    """Full-n untruncated rattler-lifted witness LP (Spec §1.2.5)."""
    n = graph["n"]
    if not E_plus:
        return {
            "status": "empty_E_plus",
            "kkt_anomaly": False,
            "anchor_orig": None,
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_full": None,
        }

    anchor = select_exact_canonical_anchor(pts, subfw, E_plus)
    if anchor is None:
        return {
            "status": "kkt_anomaly_all_cables_in_E_plus",
            "kkt_anomaly": True,
            "anchor_orig": None,
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_full": None,
        }

    a_orig, b_orig = anchor
    full_fw = extract_subframework(graph, list(range(n)))
    full_edges = full_fw["edges"]
    m_full = len(full_edges)

    eplus_keys = set()
    for e_idx in E_plus:
        e = subfw["edges"][e_idx]
        eplus_keys.add((e["kind"], e["orig_i"], e["orig_j"]))

    neg_G_full = build_neg_G_sparse(n, full_edges)
    I_2n = sparse.eye(2 * n, format="csc")
    Z_m_2n = sparse.csc_matrix((m_full, 2 * n), dtype=float)

    A_ub = sparse.vstack(
        [
            sparse.hstack([neg_G_full, Z_m_2n], format="csc"),
            sparse.hstack([I_2n, -I_2n], format="csc"),
            sparse.hstack([-I_2n, -I_2n], format="csc"),
        ],
        format="csc",
    )
    b_ub = np.zeros(m_full + 4 * n, dtype=float)
    eplus_full_idxs = []
    for e_idx, e in enumerate(full_edges):
        if (e["kind"], e["orig_i"], e["orig_j"]) in eplus_keys:
            b_ub[e_idx] = -1.0
            eplus_full_idxs.append(e_idx)

    c_obj = np.zeros(4 * n, dtype=float)
    c_obj[2 * n :] = 1.0
    bounds = [(None, None)] * (2 * n) + [(0.0, None)] * (2 * n)
    for orig in (a_orig, b_orig):
        bounds[2 * orig] = (0.0, 0.0)
        bounds[2 * orig + 1] = (0.0, 0.0)

    lp = solve_lp_fallback(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
    if lp["outcome"] != "ok":
        return {
            "status": lp["outcome"],
            "kkt_anomaly": False,
            "anchor_orig": [a_orig, b_orig],
            "solver_method": lp["method"],
            "fallback_used": lp["fallback_used"],
            "status2_retry": lp["status2_retry"],
            "statuses": lp["statuses"],
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_full": None,
        }

    x = lp["res"].x
    v_full = x[: 2 * n].reshape((n, 2))
    l1_obj = float(np.sum(np.abs(v_full)))
    norms = np.linalg.norm(v_full, axis=1)
    max_norm = float(np.max(norms)) if n > 0 else 0.0

    # Constraint violation check: (-G_full v)_e - b_ub[e] <= 0
    gv = -(neg_G_full @ x[: 2 * n])
    req = np.zeros(m_full, dtype=float)
    for idx in eplus_full_idxs:
        req[idx] = 1.0
    max_viol = float(np.max(np.maximum(0.0, req - gv))) if m_full > 0 else 0.0

    if max_norm <= 0.0:
        return {
            "status": "zero_witness",
            "kkt_anomaly": False,
            "anchor_orig": [a_orig, b_orig],
            "solver_method": lp["method"],
            "l1_obj": l1_obj,
            "max_norm": max_norm,
            "max_constraint_violation": max_viol,
            "v_sha256": sha256_vec(v_full),
            "fallback_used": lp["fallback_used"],
            "status2_retry": lp["status2_retry"],
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_full": v_full,
        }

    M_orig = [i for i in range(n) if norms[i] > 1e-6 * max_norm]
    return {
        "status": "ok",
        "kkt_anomaly": False,
        "anchor_orig": [a_orig, b_orig],
        "solver_method": lp["method"],
        "l1_obj": l1_obj,
        "max_norm": max_norm,
        "max_constraint_violation": max_viol,
        "v_sha256": sha256_vec(v_full),
        "fallback_used": lp["fallback_used"],
        "status2_retry": lp["status2_retry"],
        "n_M_canon": len(M_orig),
        "M_canon_orig": M_orig,
        "v_full": v_full,
    }


def certify_exact_full_n_release(
    pts: np.ndarray,
    graph: Dict[str, Any],
    witness: Dict[str, Any],
    force_brute_force_at_cert: bool = False,
) -> Dict[str, Any]:
    """
    Common-denominator exact-integer all-pairs & O(n) sqSum certification (Spec §1.2.6, M8).
    Zero truncation across all n vertices; computes contact-monotonicity robustness.
    """
    if witness["status"] != "ok" or witness.get("v_full") is None:
        return {
            "certified_full_n_release": False,
            "eps_cert_max_str": None,
            "strict_diameter_decrease_at_cert": False,
            "any_strict_diameter_decrease": False,
            "contact_monotone_robust_at_cert": False,
            "brute_force_verified_at_cert": False,
            "ladder": [],
        }

    n = pts.shape[0]
    v_full = witness["v_full"]
    max_norm = witness["max_norm"]
    v_norm = (v_full / max_norm).astype(np.float64)

    xs0, ys0, Q0 = _exact_int_coords_base(pts)
    min0, max0 = exact_min_max_d2_int(pts, xs0, ys0, Q0, brute_force=(n <= 220))
    sq0 = exact_sqSum_int_O_n(xs0, ys0)

    ladder_out: List[Dict[str, Any]] = []
    eps_cert_max_str: Optional[str] = None
    eps_cert_max_k: Optional[int] = None
    strict_at_cert = False
    any_strict = False
    contact_mono_at_cert = False
    cert_pair_ints: Optional[Tuple[int, int]] = None

    for k_exp in EXACT_EPS_EXPONENTS:
        eps_f = 10.0 ** (-k_exp)
        pts_e_f = pts + eps_f * v_norm
        xse, yse, Qe = _exact_int_coords_linear(pts, v_norm, k_exp)
        min_e, max_e = exact_min_max_d2_int(pts_e_f, xse, yse, Qe, brute_force=(n <= 220))
        sq_e = exact_sqSum_int_O_n(xse, yse)

        lhs = max_e * min0
        rhs = max0 * min_e
        ratio_noninc = (min_e > 0) and (lhs <= rhs)
        strict_dec = (min_e > 0) and (lhs < rhs)
        non_congruent = (min_e > 0) and (sq_e * min0 != sq0 * min_e)
        both_ok = ratio_noninc and non_congruent
        cmono = exact_contact_monotonicity(
            xs0, ys0, Q0, xse, yse, Qe, graph["struts"], graph["cables"]
        )

        if strict_dec:
            any_strict = True
        if both_ok and eps_cert_max_str is None:
            eps_cert_max_str = f"1/10^{k_exp}"
            eps_cert_max_k = k_exp
            strict_at_cert = strict_dec
            contact_mono_at_cert = cmono["contact_monotone_robust"]
            cert_pair_ints = (min_e, max_e)

        ladder_out.append({
            "eps_str": f"1/10^{k_exp}",
            "ratio_non_increasing": ratio_noninc,
            "strict_diameter_decrease": strict_dec,
            "non_congruent_certified": non_congruent,
            "certified_both": both_ok,
            "contact_monotone_robust": cmono["contact_monotone_robust"],
            "n_strut_violations": cmono["n_strut_violations"],
            "n_cable_violations": cmono["n_cable_violations"],
        })

    # Mandatory brute-force all-n(n-1)/2-pair cross-check at eps_cert_max (Spec §1.2.6, M8)
    bf_verified = False
    if eps_cert_max_k is not None:
        if n <= 220:
            bf_verified = True
        elif force_brute_force_at_cert or n <= 697:
            min0_bf, max0_bf = exact_min_max_d2_int(pts, xs0, ys0, Q0, brute_force=True)
            assert min0_bf == min0 and max0_bf == max0
            xse_bf, yse_bf, Qe_bf = _exact_int_coords_linear(pts, v_norm, eps_cert_max_k)
            min_e_bf, max_e_bf = exact_min_max_d2_int(
                pts + (10.0 ** (-eps_cert_max_k)) * v_norm,
                xse_bf,
                yse_bf,
                Qe_bf,
                brute_force=True,
            )
            assert cert_pair_ints == (min_e_bf, max_e_bf), (cert_pair_ints, (min_e_bf, max_e_bf))
            bf_verified = True

    return {
        "certified_full_n_release": eps_cert_max_str is not None,
        "eps_cert_max_str": eps_cert_max_str,
        "strict_diameter_decrease_at_cert": strict_at_cert,
        "any_strict_diameter_decrease": any_strict,
        "contact_monotone_robust_at_cert": contact_mono_at_cert,
        "brute_force_verified_at_cert": bf_verified,
        "ladder": ladder_out,
    }


# ---------------------------------------------------------------------------
# Stage 3 SVD (used in BOTH Part 3A and Part 3B)
# ---------------------------------------------------------------------------

def run_stage3_svd(
    pts: np.ndarray, subfw: Dict[str, Any], E_plus: List[int]
) -> Dict[str, Any]:
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    E_plus_set = set(E_plus)
    tight_edges = [e for e_idx, e in enumerate(edges) if e_idx not in E_plus_set]
    m_tight = len(tight_edges)

    if k <= 1:
        return {
            "status": "ok",
            "n_S1": k,
            "m_tight": m_tight,
            "rank": 0,
            "nullity_bilateral": 0,
            "d_eff": 0,
            "sigma_max": 0.0,
            "sigma_min_nonzero_ratio": None,
            "B_flex": np.zeros((2 * k, 0), dtype=float),
        }

    R = np.zeros((m_tight, 2 * k), dtype=float)
    for row_idx, e in enumerate(tight_edges):
        li, lj = e["loc_i"], e["loc_j"]
        R[row_idx, 2 * li] = e["ux"]
        R[row_idx, 2 * li + 1] = e["uy"]
        R[row_idx, 2 * lj] = -e["ux"]
        R[row_idx, 2 * lj + 1] = -e["uy"]

    if m_tight == 0:
        sigma_max = 0.0
        rank = 0
        Vt = np.eye(2 * k, dtype=float)
        sigma_min_ratio = None
    else:
        _, S, Vt = np.linalg.svd(R, full_matrices=True)
        sigma_max = float(S[0]) if len(S) > 0 else 0.0
        rank = int(np.sum(S >= 1e-8 * sigma_max)) if sigma_max > 0 else 0
        if len(S) >= 2 * k - 3 and 2 * k >= 4 and sigma_max > 0:
            sigma_min_ratio = float(S[2 * k - 4] / sigma_max)
        else:
            sigma_min_ratio = None

    nullity = max(0, 2 * k - rank - 3)
    if nullity == 0:
        return {
            "status": "ok",
            "n_S1": k,
            "m_tight": m_tight,
            "rank": rank,
            "nullity_bilateral": 0,
            "d_eff": 0,
            "sigma_max": sigma_max,
            "sigma_min_nonzero_ratio": sigma_min_ratio,
            "B_flex": np.zeros((2 * k, 0), dtype=float),
        }

    pts_s1 = pts[s1]
    centroid = np.mean(pts_s1, axis=0)
    shifted = pts_s1 - centroid
    B_se2 = np.zeros((2 * k, 3), dtype=float)
    B_se2[0::2, 0] = 1.0
    B_se2[1::2, 1] = 1.0
    B_se2[0::2, 2] = -shifted[:, 1]
    B_se2[1::2, 2] = shifted[:, 0]
    Q_se2, R_se2 = np.linalg.qr(B_se2, mode="reduced")
    se2_rank = int(np.sum(np.abs(np.diag(R_se2)) > 1e-10))
    Q_se2 = Q_se2[:, :se2_rank]

    V_ker = Vt[rank:, :].T
    V_proj = V_ker - Q_se2 @ (Q_se2.T @ V_ker)
    U_p, S_p, _ = np.linalg.svd(V_proj, full_matrices=False)
    d_eff = int(np.sum(S_p > 1e-6))
    B_flex = U_p[:, :d_eff]

    return {
        "status": "ok",
        "n_S1": k,
        "m_tight": m_tight,
        "rank": rank,
        "nullity_bilateral": nullity,
        "d_eff": d_eff,
        "sigma_max": sigma_max,
        "sigma_min_nonzero_ratio": sigma_min_ratio,
        "B_flex": B_flex,
    }


# ---------------------------------------------------------------------------
# Full H4a v4 audit of a single packing (Stages 1, 2, exact cert, Stage-3 SVD)
# ---------------------------------------------------------------------------

def audit_packing_v4(
    pts: np.ndarray,
    tol: float = 1e-9,
    force_brute_force_at_cert: bool = False,
) -> Dict[str, Any]:
    graph = build_active_graph(pts, tol)
    s1 = run_stage1_v4(graph)
    out: Dict[str, Any] = {
        "n": graph["n"],
        "tol": tol,
        "min_d": graph["min_d"],
        "max_d": graph["max_d"],
        "n_active_struts": len(graph["struts"]),
        "n_active_cables": len(graph["cables"]),
        "stage1": {
            "status": s1["status"],
            "n_S1": s1["n_S1"],
            "n_stage1_rattlers": s1["n_stage1_rattlers"],
            "stage1_rounds": s1["stage1_rounds"],
            "fallback_used": s1["fallback_used"],
            "status2_retry_event": s1["status2_retry_event"],
        },
    }
    if s1["status"] != "ok":
        out["overall_solver_unknown"] = True
        out["completely_unilaterally_jammed"] = False
        return out

    subfw = extract_subframework(graph, s1["S1"])
    s2 = run_stage2_eplus_v4(subfw, box_B=10.0, tau_sigma=1e-6)
    s2_out: Dict[str, Any] = {
        "status": s2["status"],
        "n_E_plus": s2["n_E_plus"],
        "n_V_E_plus": s2["n_V_E_plus"],
        "n_struts_in_E_plus": s2["n_struts_in_E_plus"],
        "n_cables_in_E_plus": s2["n_cables_in_E_plus"],
        "n_completion_rounds": s2["n_completion_rounds"],
        "n_fractional_sigma": s2["n_fractional_sigma"],
        "fallback_used": s2["fallback_used"],
        "status2_retry_event": s2["status2_retry_event"],
        "methods_used": s2["methods_used"],
    }

    any_unknown = s2["status"] != "ok"
    s3_out: Dict[str, Any] = {}

    if s2["status"] == "ok":
        cs_diag = compute_kkt_stress_on_E_plus(pts, graph, subfw, s2["E_plus"])
        s2_out["kkt_stress_diag"] = cs_diag

        witness = extract_full_n_lifted_witness(pts, graph, subfw, s2["E_plus"])
        s2_out["witness"] = {k: v for k, v in witness.items() if k != "v_full"}
        if witness["status"] == "solver_unknown":
            any_unknown = True

        cert = certify_exact_full_n_release(
            pts, graph, witness, force_brute_force_at_cert=force_brute_force_at_cert
        )
        s2_out["exact_cert"] = cert

        s3 = run_stage3_svd(pts, subfw, s2["E_plus"])
        s3_out = {k: v for k, v in s3.items() if k != "B_flex"}

    out["stage2"] = s2_out
    out["stage3_svd"] = s3_out
    out["overall_solver_unknown"] = any_unknown
    out["completely_unilaterally_jammed"] = bool(
        (s1["status"] == "ok")
        and (s1["n_stage1_rattlers"] == 0)
        and (s2["status"] == "ok")
        and (s2["n_E_plus"] == 0)
        and (s3_out.get("status") == "ok")
        and (s3_out.get("nullity_bilateral", -1) == 0)
    )
    return out


# ---------------------------------------------------------------------------
# Part 3A §1.3: Full-n Lifted Quadratic-Arc Verification & SLTP2 Polish
# ---------------------------------------------------------------------------

def run_winner_quadratic_arc_and_sltp2(
    pts: np.ndarray,
    c_n_baseline: float,
    stress_inf_res_archived: float,
    tol: float = 1e-9,
) -> Dict[str, Any]:
    """
    Implements Spec §1.3 (B1, B3, M2–M5, C1, C2, m2) on a single Tier-A winner:
      1. Stage-3 SVD on G_tight -> B_flex (d = d_eff).
      2. W_cand = d columns of B_flex + (if d >= 2) exact 100 unit draws (`default_rng(20261202)`),
         filtered to unilaterally admissible directions.
      3. Primal 3-DOF-gauge second-order descent LP with `w`-tight rows (`E_s/c^{w-tight}`).
      4. Single fixed L1 rattler-lift LP on `w_best` (if `kappa* > 1e-7`), followed by FULL
         BRUTE-FORCE ALL-PAIRS EXACT INTEGER evaluation across `t = 10^-2 .. 10^-7` and
         exhaustive scale-aware classification.
      5. `SLTP2` nullspace-kick polish (`0`-kick control + `3` kicks along `B_flex`,
         `max_iter = 200`, exact-Fraction `c_n` oracle).
    """
    n = pts.shape[0]
    graph = build_active_graph(pts, tol)
    s1 = run_stage1_v4(graph)
    if s1["status"] != "ok":
        return {"status": "stage1_failed"}
    subfw = extract_subframework(graph, s1["S1"])
    s2 = run_stage2_eplus_v4(subfw, box_B=10.0, tau_sigma=1e-6)
    if s2["status"] != "ok":
        return {"status": "stage2_failed"}
    s3 = run_stage3_svd(pts, subfw, s2["E_plus"])

    s1_verts = subfw["s1"]
    loc_of = subfw["loc_of"]
    edges = subfw["edges"]
    k = len(s1_verts)
    E_plus_set = set(s2["E_plus"])
    B_flex = s3["B_flex"]
    d_eff = s3["d_eff"]

    # Choose 3-DOF gauge pair `(a_loc, b_loc)` on S_1 (Spec §1.3, B1)
    anchor_orig = select_exact_canonical_anchor(pts, subfw, s2["E_plus"])
    gauge_pair_orig: Optional[Tuple[int, int]] = None
    if anchor_orig is not None:
        gauge_pair_orig = anchor_orig
    elif k >= 2:
        gauge_pair_orig = (s1_verts[0], s1_verts[1])

    quad_out: Dict[str, Any] = {
        "n_S1": k,
        "n_rattlers": n - k,
        "n_E_plus": s2["n_E_plus"],
        "nullity_bilateral": s3["nullity_bilateral"],
        "d_eff": d_eff,
        "gauge_pair_orig": list(gauge_pair_orig) if gauge_pair_orig is not None else None,
        "n_cand_drawn": 0,
        "n_cand_admissible": 0,
        "kappa_best": 0.0,
        "quadratic_descent_certificate": "certificate_not_found",
        "qualifying_pair_reported": None,
        "rattler_lift": None,
        "exact_quadratic_ladder": [],
    }

    if d_eff > 0:
        # Build candidate directions W_cand (M4)
        cand_list: List[np.ndarray] = [B_flex[:, j].copy() for j in range(d_eff)]
        if d_eff >= 2:
            rng = np.random.default_rng(MASTER_SEED)
            Z = rng.standard_normal((QUAD_N_DRAWS, d_eff))
            Z_norms = np.linalg.norm(Z, axis=1, keepdims=True)
            Z = Z / np.maximum(Z_norms, 1e-15)
            for row in Z:
                cand_list.append(B_flex @ row)
        quad_out["n_cand_drawn"] = len(cand_list)

        # Build G matrix on S_1 to filter unilateral admissibility & w-tight E+ edges
        neg_G_s1 = build_neg_G_sparse(k, edges)
        eplus_idxs = sorted(E_plus_set)

        admissible_w: List[np.ndarray] = []
        for w in cand_list:
            if not eplus_idxs:
                admissible_w.append(w)
            else:
                gw_ep = -(neg_G_s1[eplus_idxs] @ w)
                if float(np.min(gw_ep)) >= -1e-9:
                    admissible_w.append(w)
                elif float(np.max(gw_ep)) <= 1e-9:
                    admissible_w.append(-w)
        quad_out["n_cand_admissible"] = len(admissible_w)

        # Evaluate primal 3-DOF-gauge second-order descent LP over admissible directions
        best_kappa = -1.0
        best_w: Optional[np.ndarray] = None
        best_a: Optional[np.ndarray] = None
        best_lp_meta: Dict[str, Any] = {}
        n_lp_unknown = 0
        n_lp_infeas = 0

        # Precompute 3-DOF equality constraints on `a` (vars: [a (2k), kappa (1)])
        n_vars = 2 * k + 1
        if gauge_pair_orig is not None:
            a_loc = loc_of[gauge_pair_orig[0]]
            b_loc = loc_of[gauge_pair_orig[1]]
            dp_ab = pts[gauge_pair_orig[1]] - pts[gauge_pair_orig[0]]
            # J(dp) = (-dp_y, dp_x): <a_b, J(p_b - p_a)> = -dp_y * a_{b,x} + dp_x * a_{b,y} = 0
            A_eq = sparse.csc_matrix(
                (
                    np.array([1.0, 1.0, -float(dp_ab[1]), float(dp_ab[0])], dtype=float),
                    (
                        np.array([0, 1, 2, 2], dtype=np.int32),
                        np.array([2 * a_loc, 2 * a_loc + 1, 2 * b_loc, 2 * b_loc + 1], dtype=np.int32),
                    ),
                ),
                shape=(3, n_vars),
            )
            b_eq = np.zeros(3, dtype=float)
        else:
            A_eq = None
            b_eq = None

        c_lp = np.zeros(n_vars, dtype=float)
        c_lp[2 * k] = -1.0
        bounds_a = [(-100.0, 100.0)] * (2 * k) + [(0.0, 10.0)]

        for w in admissible_w:
            gw_all = -(neg_G_s1 @ w) if len(edges) > 0 else np.zeros(0, dtype=float)
            w_mat = w.reshape((k, 2))
            # C2: E^{w-tight} := (E(S_1) \ E+) \cup {e in E+ : |(Gw)_e| <= 1e-8}
            tight_idxs = [
                e_idx
                for e_idx in range(len(edges))
                if (e_idx not in E_plus_set) or (abs(float(gw_all[e_idx])) <= 1e-8)
            ]
            m_wt = len(tight_idxs)
            if m_wt == 0:
                continue

            rows = np.empty(5 * m_wt, dtype=np.int32)
            cols = np.empty(5 * m_wt, dtype=np.int32)
            vals = np.empty(5 * m_wt, dtype=float)
            b_ub = np.empty(m_wt, dtype=float)

            for r_i, e_idx in enumerate(tight_idxs):
                e = edges[e_idx]
                li, lj = e["loc_i"], e["loc_j"]
                oi, oj = e["orig_i"], e["orig_j"]
                dp = pts[oi] - pts[oj]
                dw = w_mat[li] - w_mat[lj]
                dw_sq = float(dw[0] * dw[0] + dw[1] * dw[1])
                base = 5 * r_i
                rows[base : base + 5] = r_i
                if e["kind"] == "strut":
                    # <dp, a_i - a_j> + ||dw||^2 >= kappa  =>  -<dp, a_i - a_j> + kappa <= ||dw||^2
                    cols[base] = 2 * li
                    vals[base] = -float(dp[0])
                    cols[base + 1] = 2 * li + 1
                    vals[base + 1] = -float(dp[1])
                    cols[base + 2] = 2 * lj
                    vals[base + 2] = float(dp[0])
                    cols[base + 3] = 2 * lj + 1
                    vals[base + 3] = float(dp[1])
                    cols[base + 4] = 2 * k
                    vals[base + 4] = 1.0
                    b_ub[r_i] = dw_sq
                else:
                    # <dp, a_i - a_j> + ||dw||^2 <= -kappa  =>  <dp, a_i - a_j> + kappa <= -||dw||^2
                    cols[base] = 2 * li
                    vals[base] = float(dp[0])
                    cols[base + 1] = 2 * li + 1
                    vals[base + 1] = float(dp[1])
                    cols[base + 2] = 2 * lj
                    vals[base + 2] = -float(dp[0])
                    cols[base + 3] = 2 * lj + 1
                    vals[base + 3] = -float(dp[1])
                    cols[base + 4] = 2 * k
                    vals[base + 4] = 1.0
                    b_ub[r_i] = -dw_sq

            A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(m_wt, n_vars))
            lp = solve_lp_fallback(
                c_lp,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=b_eq,
                bounds=bounds_a,
                extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
            )
            if lp["outcome"] == "ok":
                kap = float(lp["res"].x[2 * k])
                if kap > best_kappa:
                    best_kappa = kap
                    best_w = w.copy()
                    best_a = lp["res"].x[: 2 * k].copy()
                    best_lp_meta = {
                        "solver_method": lp["method"],
                        "fallback_used": lp["fallback_used"],
                        "n_w_tight_rows": m_wt,
                    }
            elif lp["outcome"] == "infeasible_all_solvers":
                n_lp_infeas += 1
            else:
                n_lp_unknown += 1

        quad_out["kappa_best"] = max(0.0, best_kappa)
        quad_out["n_descent_lp_infeasible"] = n_lp_infeas
        quad_out["n_descent_lp_unknown"] = n_lp_unknown
        quad_out["best_descent_lp_meta"] = best_lp_meta

        if best_w is not None and best_a is not None and best_kappa > 1e-7:
            # Single fixed L1 rattler-lift LP (Spec §1.3, B3)
            rattlers = [i for i in range(n) if i not in loc_of]
            n_rat = len(rattlers)
            v_lift = np.zeros((n, 2), dtype=float)
            a_lift = np.zeros((n, 2), dtype=float)
            w_s1_mat = best_w.reshape((k, 2))
            a_s1_mat = best_a.reshape((k, 2))
            for loc, orig in enumerate(s1_verts):
                v_lift[orig] = w_s1_mat[loc]
                a_lift[orig] = a_s1_mat[loc]

            lift_ok = True
            if n_rat == 0:
                quad_out["rattler_lift"] = {
                    "status": "no_rattlers",
                    "solver_method": None,
                    "l1_obj": 0.0,
                    "max_v_lift_norm": float(np.max(np.linalg.norm(v_lift, axis=1))),
                    "max_constraint_violation": 0.0,
                    "v_lift_sha256": sha256_vec(v_lift),
                }
            else:
                rat_loc = {orig: idx for idx, orig in enumerate(rattlers)}
                full_fw = extract_subframework(graph, list(range(n)))
                inc_edges = [
                    e for e in full_fw["edges"] if (e["orig_i"] in rat_loc or e["orig_j"] in rat_loc)
                ]
                m_inc = len(inc_edges)
                if m_inc == 0:
                    quad_out["rattler_lift"] = {
                        "status": "ok",
                        "solver_method": "trivial_no_incident_edges",
                        "l1_obj": 0.0,
                        "max_v_lift_norm": float(np.max(np.linalg.norm(v_lift, axis=1))),
                        "max_constraint_violation": 0.0,
                        "v_lift_sha256": sha256_vec(v_lift),
                    }
                else:
                    # Vars: [v_rat (2*n_rat), t_rat (2*n_rat)]
                    # Constraint for each e in inc_edges: (G_full v_lift)_e >= 1.0
                    # => -(G_rat v_rat)_e <= (G_s1 v_s1)_e - 1.0
                    g_rows = []
                    g_cols = []
                    g_vals = []
                    b_g = np.empty(m_inc, dtype=float)
                    for r_idx, e in enumerate(inc_edges):
                        oi, oj = e["orig_i"], e["orig_j"]
                        s = e["sign"]
                        ux, uy = e["ux"], e["uy"]
                        # (G v)_e = s * (ux*(v_i,x - v_j,x) + uy*(v_i,y - v_j,y)) >= 1
                        fixed_part = 0.0
                        if oi in rat_loc:
                            ri = rat_loc[oi]
                            g_rows.extend([r_idx, r_idx])
                            g_cols.extend([2 * ri, 2 * ri + 1])
                            g_vals.extend([-s * ux, -s * uy])
                        else:
                            fixed_part += s * (ux * float(v_lift[oi, 0]) + uy * float(v_lift[oi, 1]))
                        if oj in rat_loc:
                            rj = rat_loc[oj]
                            g_rows.extend([r_idx, r_idx])
                            g_cols.extend([2 * rj, 2 * rj + 1])
                            g_vals.extend([s * ux, s * uy])
                        else:
                            fixed_part -= s * (ux * float(v_lift[oj, 0]) + uy * float(v_lift[oj, 1]))
                        b_g[r_idx] = fixed_part - 1.0

                    G_rat_neg = sparse.csc_matrix((g_vals, (g_rows, g_cols)), shape=(m_inc, 2 * n_rat))
                    Z_m = sparse.csc_matrix((m_inc, 2 * n_rat), dtype=float)
                    I_2r = sparse.eye(2 * n_rat, format="csc")
                    A_lift = sparse.vstack(
                        [
                            sparse.hstack([G_rat_neg, Z_m], format="csc"),
                            sparse.hstack([I_2r, -I_2r], format="csc"),
                            sparse.hstack([-I_2r, -I_2r], format="csc"),
                        ],
                        format="csc",
                    )
                    b_lift = np.concatenate([b_g, np.zeros(4 * n_rat, dtype=float)])
                    c_lift = np.zeros(4 * n_rat, dtype=float)
                    c_lift[2 * n_rat :] = 1.0
                    bounds_lift = [(None, None)] * (2 * n_rat) + [(0.0, None)] * (2 * n_rat)

                    lp_lift = solve_lp_fallback(c_lift, A_ub=A_lift, b_ub=b_lift, bounds=bounds_lift)
                    if lp_lift["outcome"] != "ok":
                        lift_ok = False
                        quad_out["rattler_lift"] = {
                            "status": lp_lift["outcome"],
                            "solver_method": lp_lift["method"],
                            "statuses": lp_lift["statuses"],
                            "fallback_used": lp_lift["fallback_used"],
                        }
                    else:
                        vr = lp_lift["res"].x[: 2 * n_rat].reshape((n_rat, 2))
                        for idx_r, orig in enumerate(rattlers):
                            v_lift[orig] = vr[idx_r]
                        l1_lift = float(np.sum(np.abs(vr)))
                        # Compute exact constraint violation on inc_edges
                        res_vec = G_rat_neg @ lp_lift["res"].x[: 2 * n_rat] - b_g
                        max_viol = float(np.max(np.maximum(0.0, res_vec)))
                        quad_out["rattler_lift"] = {
                            "status": "ok",
                            "solver_method": lp_lift["method"],
                            "fallback_used": lp_lift["fallback_used"],
                            "l1_obj": l1_lift,
                            "max_v_lift_norm": float(np.max(np.linalg.norm(v_lift, axis=1))),
                            "max_constraint_violation": max_viol,
                            "v_lift_sha256": sha256_vec(v_lift),
                        }

            if lift_ok:
                # FULL BRUTE-FORCE ALL-PAIRS EXACT INTEGER evaluation across t = 10^-2 .. 10^-7 (M2, C1)
                xs0, ys0, Q0 = _exact_int_coords_base(pts)
                min0, max0 = exact_min_max_d2_int(pts, xs0, ys0, Q0, brute_force=True)
                rho0_sq = Fraction(max0, min0)

                q_ladder: List[Dict[str, Any]] = []
                for k_exp in QUAD_T_EXPONENTS:
                    t_frac = Fraction(1, 10 ** k_exp)
                    t_f = float(t_frac)
                    pts_t_f = pts + t_f * v_lift + 0.5 * (t_f * t_f) * a_lift
                    xst, yst, Qt = _exact_int_coords_quadratic(pts, v_lift, a_lift, k_exp)
                    min_t, max_t = exact_min_max_d2_int(pts_t_f, xst, yst, Qt, brute_force=True)
                    cmono = exact_contact_monotonicity(
                        xs0, ys0, Q0, xst, yst, Qt, graph["struts"], graph["cables"]
                    )

                    strict_dec = (min_t > 0) and (max_t * min0 < max0 * min_t)
                    if min_t > 0:
                        rhot_sq = Fraction(max_t, min_t)
                        rel_delta = float((rhot_sq - rho0_sq) / rho0_sq)
                        q_val = float((rho0_sq - rhot_sq) / (rho0_sq * t_frac * t_frac))
                    else:
                        rel_delta = float("inf")
                        q_val = float("-inf")
                    cond1 = bool(strict_dec and cmono["contact_monotone_robust"])
                    q_ladder.append({
                        "t_str": f"1/10^{k_exp}",
                        "k_exp": k_exp,
                        "strict_rho2_decrease": strict_dec,
                        "contact_monotone_robust": cmono["contact_monotone_robust"],
                        "n_strut_violations": cmono["n_strut_violations"],
                        "n_cable_violations": cmono["n_cable_violations"],
                        "cond1_holds": cond1,
                        "rel_delta_rho2": rel_delta,
                        "q_normalized_curvature": q_val,
                    })

                quad_out["exact_quadratic_ladder"] = q_ladder

                # Exhaustive mutually exclusive scale-aware certificate (Spec §1.3, M2, C1)
                thr_kkt = 10.0 * max(1e-9, float(stress_inf_res_archived))
                quad_out["thr_kkt"] = thr_kkt
                qualifying_pairs: List[Dict[str, Any]] = []
                for idx_p in range(len(q_ladder) - 1):
                    r_hi = q_ladder[idx_p]      # larger t_k
                    r_lo = q_ladder[idx_p + 1]  # smaller t_{k+1}
                    if r_hi["cond1_holds"] and r_lo["cond1_holds"]:
                        q1 = r_hi["q_normalized_curvature"]
                        q2 = r_lo["q_normalized_curvature"]
                        if q1 > 0.0 and q2 > 0.0:
                            q_ratio = max(q1, q2) / min(q1, q2)
                            if q_ratio <= 2.0:
                                qualifying_pairs.append({
                                    "t_hi_str": r_hi["t_str"],
                                    "t_lo_str": r_lo["t_str"],
                                    "abs_rel_delta_at_t_hi": abs(r_hi["rel_delta_rho2"]),
                                    "q_hi": q1,
                                    "q_lo": q2,
                                    "q_ratio": q_ratio,
                                })

                cert_pairs = [p for p in qualifying_pairs if p["abs_rel_delta_at_t_hi"] >= thr_kkt]
                sub_pairs = [
                    p
                    for p in qualifying_pairs
                    if 1e-12 <= p["abs_rel_delta_at_t_hi"] < thr_kkt
                ]
                if cert_pairs:
                    quad_out["quadratic_descent_certificate"] = "certificate_found"
                    quad_out["qualifying_pair_reported"] = cert_pairs[0]
                elif sub_pairs:
                    quad_out["quadratic_descent_certificate"] = "sub_kkt_quadratic_scaling_detected"
                    quad_out["qualifying_pair_reported"] = sub_pairs[0]
                else:
                    quad_out["quadratic_descent_certificate"] = "certificate_not_found"
                    quad_out["qualifying_pair_reported"] = qualifying_pairs[0] if qualifying_pairs else None

    # SLTP2 nullspace-kick polish diagnostic (Spec §1.3.3)
    sltp2_runs: List[Dict[str, Any]] = []
    # 0-kick control
    ctrl_res = run_sltp(pts, max_iter=200)
    ctrl_ora = exact_fraction_oracle(ctrl_res["P"], brute_force=(n <= 220))
    sltp2_runs.append({
        "kick_label": "kick_0_control",
        "strictly_unit_separated": ctrl_ora["strictly_unit_separated"],
        "c_n_polished": ctrl_ora["c_n_ratio_exact"],
        "delta_c_n": ctrl_ora["c_n_ratio_exact"] - c_n_baseline,
        "stop_reason": ctrl_res["stop_reason"],
    })
    if d_eff > 0:
        rng_k = np.random.default_rng(MASTER_SEED)
        for kick_idx in range(3):
            coef = rng_k.standard_normal(d_eff)
            w_s1 = (B_flex @ coef).reshape((k, 2))
            max_abs = float(np.max(np.abs(w_s1)))
            if max_abs > 0.0:
                w_s1 = (1e-3 / max_abs) * w_s1
            P_k = pts.copy()
            for loc, orig in enumerate(s1_verts):
                P_k[orig] += w_s1[loc]
            pol_res = run_sltp(P_k, max_iter=200)
            pol_ora = exact_fraction_oracle(pol_res["P"], brute_force=(n <= 220))
            sltp2_runs.append({
                "kick_label": f"kick_{kick_idx + 1}",
                "strictly_unit_separated": pol_ora["strictly_unit_separated"],
                "c_n_polished": pol_ora["c_n_ratio_exact"],
                "delta_c_n": pol_ora["c_n_ratio_exact"] - c_n_baseline,
                "stop_reason": pol_res["stop_reason"],
            })

    valid_pol = [r for r in sltp2_runs if r["strictly_unit_separated"]]
    best_pol = max(valid_pol, key=lambda r: r["c_n_polished"]) if valid_pol else None

    return {
        "status": "ok",
        "quadratic_arc": quad_out,
        "sltp2_polish": {
            "epistemic_label": "[E] diagnostic_polish_with_[V]_exact_c_n",
            "c_n_baseline": c_n_baseline,
            "best_c_n_polished": best_pol["c_n_polished"] if best_pol else None,
            "best_delta_c_n": best_pol["delta_c_n"] if best_pol else None,
            "best_kick_label": best_pol["kick_label"] if best_pol else None,
            "kicks": sltp2_runs,
        },
    }


# ---------------------------------------------------------------------------
# Parallel worker entry points
# ---------------------------------------------------------------------------

def _worker_tier_a(args: Tuple[np.ndarray, bool]) -> Dict[str, Any]:
    pts, is_winner = args
    return audit_packing_v4(pts, tol=1e-9, force_brute_force_at_cert=is_winner)


def _worker_winner_quad(args: Tuple[np.ndarray, float, float]) -> Dict[str, Any]:
    pts, c_n_base, stress_res = args
    return run_winner_quadratic_arc_and_sltp2(pts, c_n_base, stress_res, tol=1e-9)


def _worker_part3b_run(task: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.time()
    n = task["n"]
    sltp = run_sltp(task["P0"], max_iter=300)
    P = sltp["P"]
    ora = exact_fraction_oracle(P, brute_force=True)
    kkt = certify_kkt_basic(P, tol=1e-9)
    audit = audit_packing_v4(P, tol=1e-9, force_brute_force_at_cert=True)
    return {
        "n": n,
        "seed_label": task["seed_label"],
        "is_control": task["is_control"],
        "elapsed_sec": time.time() - t0,
        "sltp_meta": {
            "ratio_init": sltp["ratio_init"],
            "ratio_final": sltp["ratio_final"],
            "iters_run": sltp["iters_run"],
            "final_r": sltp["final_r"],
            "stop_reason": sltp["stop_reason"],
        },
        "exact_oracle": ora,
        "kkt": kkt,
        "audit": audit,
        "pts": P.tolist(),
    }


# ---------------------------------------------------------------------------
# Part 3B stratum summaries & pre-registered primary gate evaluation
# ---------------------------------------------------------------------------

def summarize_stratum(
    ns: List[int], runs_by_n: Dict[int, List[Dict[str, Any]]]
) -> Dict[str, Any]:
    per_n: List[Dict[str, Any]] = []
    for n in ns:
        runs = runs_by_n[n]
        strictly_sep_runs = [r for r in runs if r["exact_oracle"]["strictly_unit_separated"]]
        best_overall_any = (
            max(strictly_sep_runs, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"])
            if strictly_sep_runs
            else None
        )
        # Non-control KKT-certified & strictly unit-separated candidates (Spec §2.3, M7.b)
        elig_nonctrl = [
            r
            for r in strictly_sep_runs
            if (not r["is_control"]) and r["kkt"]["kkt_certified"]
        ]
        winner = (
            max(elig_nonctrl, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"])
            if elig_nonctrl
            else None
        )
        ctrl_runs = [r for r in runs if r["is_control"]]
        ctrl = ctrl_runs[0] if ctrl_runs else None

        if winner is None:
            per_n.append({
                "n": n,
                "winner_seed": None,
                "winner_evaluable": False,
                "winner_jammed": None,
                "beaten_by_gt_1e4": None,
                "best_overall_seed": best_overall_any["seed_label"] if best_overall_any else None,
                "best_overall_c_n": best_overall_any["exact_oracle"]["c_n_ratio_exact"] if best_overall_any else None,
                "control_seed": ctrl["seed_label"] if ctrl else None,
                "control_c_n": ctrl["exact_oracle"]["c_n_ratio_exact"] if ctrl else None,
                "control_jammed": ctrl["audit"]["completely_unilaterally_jammed"] if ctrl else None,
            })
            continue

        w_cn = winner["exact_oracle"]["c_n_ratio_exact"]
        w_aud = winner["audit"]
        evaluable = bool(
            w_aud["stage1"]["status"] == "ok"
            and w_aud.get("stage2", {}).get("status") == "ok"
            and w_aud.get("stage3_svd", {}).get("status") == "ok"
        )
        # Beat check against ALL 6 strictly unit-separated runs at n (Spec §2.3, M7.c)
        beaters = [
            r
            for r in strictly_sep_runs
            if (r["exact_oracle"]["c_n_ratio_exact"] - w_cn) > 1e-4
        ]
        beaten = len(beaters) > 0
        per_n.append({
            "n": n,
            "winner_seed": winner["seed_label"],
            "winner_c_n": w_cn,
            "winner_D_exact": winner["exact_oracle"]["D_ratio_exact"],
            "winner_evaluable": evaluable,
            "winner_n_rattlers": w_aud["stage1"]["n_stage1_rattlers"],
            "winner_n_E_plus": w_aud.get("stage2", {}).get("n_E_plus"),
            "winner_nullity": w_aud.get("stage3_svd", {}).get("nullity_bilateral"),
            "winner_certified_full_n_release": w_aud.get("stage2", {})
            .get("exact_cert", {})
            .get("certified_full_n_release"),
            "winner_jammed": w_aud["completely_unilaterally_jammed"] if evaluable else None,
            "beaten_by_gt_1e4": beaten,
            "beater_seeds": [r["seed_label"] for r in beaters],
            "best_overall_seed": best_overall_any["seed_label"] if best_overall_any else None,
            "best_overall_c_n": best_overall_any["exact_oracle"]["c_n_ratio_exact"] if best_overall_any else None,
            "control_seed": ctrl["seed_label"] if ctrl else None,
            "control_c_n": ctrl["exact_oracle"]["c_n_ratio_exact"] if ctrl else None,
            "control_kkt_certified": ctrl["kkt"]["kkt_certified"] if ctrl else None,
            "control_jammed": ctrl["audit"]["completely_unilaterally_jammed"] if ctrl else None,
        })

    n_eval = sum(1 for row in per_n if row["winner_evaluable"])
    n_jammed_all = sum(1 for row in per_n if row["winner_evaluable"] and row["winner_jammed"])
    n_jammed_unbeaten = sum(
        1
        for row in per_n
        if row["winner_evaluable"] and row["winner_jammed"] and (not row["beaten_by_gt_1e4"])
    )
    n_jammed_but_beaten = sum(
        1
        for row in per_n
        if row["winner_evaluable"] and row["winner_jammed"] and row["beaten_by_gt_1e4"]
    )
    return {
        "ns": ns,
        "n_total": len(ns),
        "n_evaluable": n_eval,
        "n_unknown": len(ns) - n_eval,
        "n_jammed_evaluable": n_jammed_all,
        "n_jammed_unbeaten": n_jammed_unbeaten,
        "n_jammed_but_beaten": n_jammed_but_beaten,
        "per_n": per_n,
    }


def evaluate_n_gate(gate_summary: Dict[str, Any]) -> Dict[str, Any]:
    """
    Mutually exclusive AND exhaustive pre-registered outcomes on `N_gate = {97, 103, 115, 121}`
    (Spec §2.3, NB1(a), NB2).
    """
    k_eval = gate_summary["n_evaluable"]
    n_tot = gate_summary["n_total"]
    assert n_tot == 4
    n_jam_unbeaten = gate_summary["n_jammed_unbeaten"]
    n_jam_all = gate_summary["n_jammed_evaluable"]
    n_jam_beaten = gate_summary["n_jammed_but_beaten"]

    if n_jam_unbeaten >= 1:
        outcome = "Gate H4-Null"
        detail = f"{n_jam_unbeaten} unbeaten jammed evaluable winner(s) among {k_eval}/{n_tot} evaluable in N_gate"
    elif n_jam_all == 0 and k_eval >= 3:
        outcome = "Gate H4-Death"
        detail = f"0 jammed among {k_eval} evaluable winners, n_unknown = {n_tot - k_eval}"
    else:
        outcome = "Inconclusive"
        detail = (
            f"Neither Gate H4-Null nor Gate H4-Death fired: k_evaluable={k_eval}/{n_tot}, "
            f"n_jammed_unbeaten={n_jam_unbeaten}, n_jammed_but_beaten={n_jam_beaten}"
        )

    return {
        "epistemic_label": "[E] optimizer_completeness_caveat",
        "outcome": outcome,
        "detail": detail,
        "k_evaluable": k_eval,
        "n_total": n_tot,
        "n_unknown": n_tot - k_eval,
        "n_jammed_unbeaten": n_jam_unbeaten,
        "n_jammed_but_beaten": n_jam_beaten,
    }


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def load_json(name: str) -> Any:
    return json.loads((RESULTS_DIR / name).read_text())


def main() -> None:
    t_start = time.time()
    print(f"[C18] Starting Cycle 18 H5+H4 Audit ({SPEC_ID}, workers={MAX_WORKERS})", flush=True)

    # =========================================================================
    # PART 3A: Tier-A Full-n Rattler-Lifted H4a v4 & Exact Quadratic-Arc Audit
    # =========================================================================
    c15 = load_json("cycle15_sltp_pilot.json")
    c16 = load_json("cycle16_h5_scaling.json")
    c17 = load_json("cycle17_h4a_jamming_census.json")

    tier_a_entries: List[Dict[str, Any]] = []
    supplemental_902 = None

    for idx, r in enumerate(c15["runs"]):
        if bool(r["kkt"]["kkt_certified"]) and bool(r["exact_oracle"]["strictly_unit_separated"]):
            tier_a_entries.append({
                "source_file": "cycle15_sltp_pilot.json",
                "run_idx": idx,
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n_ratio_exact": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "D_ratio_exact": float(r["exact_oracle"]["D_ratio_exact"]),
                "stress_inf_res_archived": float(r["kkt"]["stress_inf_res"]),
                "pts": np.array(r["pts"], dtype=np.float64),
            })

    for idx, r in enumerate(c16["runs"]):
        kkt_ok = bool(r["kkt"]["kkt_certified"])
        sep_ok = bool(r["exact_oracle"]["strictly_unit_separated"])
        if int(r["n"]) == 902 and r["seed_label"] == "a2_reul3_09":
            supplemental_902 = {
                "source_file": "cycle16_h5_scaling.json",
                "run_idx": idx,
                "n": 902,
                "seed_label": "a2_reul3_09",
                "c_n_ratio_exact": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "D_ratio_exact": float(r["exact_oracle"]["D_ratio_exact"]),
                "stress_inf_res_archived": float(r["kkt"]["stress_inf_res"]),
                "pts": np.array(r["pts"], dtype=np.float64),
            }
        if kkt_ok and sep_ok:
            tier_a_entries.append({
                "source_file": "cycle16_h5_scaling.json",
                "run_idx": idx,
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n_ratio_exact": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "D_ratio_exact": float(r["exact_oracle"]["D_ratio_exact"]),
                "stress_inf_res_archived": float(r["kkt"]["stress_inf_res"]),
                "pts": np.array(r["pts"], dtype=np.float64),
            })

    assert len(tier_a_entries) == 71, f"Expected 71 Tier-A runs, got {len(tier_a_entries)}"
    assert supplemental_902 is not None

    per_file_winners: Dict[Tuple[str, int], Dict[str, Any]] = {}
    for e in tier_a_entries:
        key = (e["source_file"], e["n"])
        if key not in per_file_winners or e["c_n_ratio_exact"] > per_file_winners[key]["c_n_ratio_exact"]:
            per_file_winners[key] = e
    assert len(per_file_winners) == 9

    print("[C18 Part 3A] Running full-n H4a v4 across 71 Tier-A runs + 1 supplemental...", flush=True)
    t_3a = time.time()
    tier_a_args = [
        (e["pts"], per_file_winners[(e["source_file"], e["n"])] is e)
        for e in tier_a_entries
    ]
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        tier_a_audits = list(pool.map(_worker_tier_a, tier_a_args))

    supp_902_audit = audit_packing_v4(
        supplemental_902["pts"], tol=1e-9, force_brute_force_at_cert=True
    )

    # Pre-registered I5.d regression oracle vs Cycle 17 v3.1 (Spec §1.1, M7.g, C3)
    c17_by_key = {
        (row["source_file"], row["run_idx"]): row for row in c17["tier_a"]["runs"]
    }
    explained_discrepancies: List[Dict[str, Any]] = []
    unexplained_discrepancies: List[Dict[str, Any]] = []

    tier_a_rows: List[Dict[str, Any]] = []
    for e, aud in zip(tier_a_entries, tier_a_audits):
        is_w = per_file_winners[(e["source_file"], e["n"])] is e
        c17_row = c17_by_key[(e["source_file"], e["run_idx"])]["audit"]

        # Compare Stage 1
        s1_c17_st = c17_row["stage1"]["status"]
        s1_c17_rat = c17_row["stage1"]["n_stage1_rattlers"]
        s1_v4_st = aud["stage1"]["status"]
        s1_v4_rat = aud["stage1"]["n_stage1_rattlers"]
        if (s1_v4_st != s1_c17_st) or (s1_v4_rat != s1_c17_rat):
            rec = {
                "source_file": e["source_file"],
                "run_idx": e["run_idx"],
                "n": e["n"],
                "seed_label": e["seed_label"],
                "stage": "stage1",
                "c17": {"status": s1_c17_st, "n_stage1_rattlers": s1_c17_rat},
                "v4": {
                    "status": s1_v4_st,
                    "n_stage1_rattlers": s1_v4_rat,
                    "status2_retry_event": aud["stage1"]["status2_retry_event"],
                },
            }
            if aud["stage1"]["status2_retry_event"]:
                explained_discrepancies.append(rec)
            else:
                unexplained_discrepancies.append(rec)

        # Compare Stage 2 (only when Stage 1 matched ok in both)
        if s1_c17_st == "ok" and s1_v4_st == "ok" and s1_c17_rat == s1_v4_rat:
            s2_c17_st = c17_row.get("stage2", {}).get("status")
            s2_c17_ep = c17_row.get("stage2", {}).get("n_E_plus")
            s2_v4_st = aud.get("stage2", {}).get("status")
            s2_v4_ep = aud.get("stage2", {}).get("n_E_plus")
            if (s2_v4_st != s2_c17_st) or (s2_v4_ep != s2_c17_ep):
                rec = {
                    "source_file": e["source_file"],
                    "run_idx": e["run_idx"],
                    "n": e["n"],
                    "seed_label": e["seed_label"],
                    "stage": "stage2",
                    "c17": {"status": s2_c17_st, "n_E_plus": s2_c17_ep},
                    "v4": {
                        "status": s2_v4_st,
                        "n_E_plus": s2_v4_ep,
                        "status2_retry_event": aud.get("stage2", {}).get("status2_retry_event"),
                    },
                }
                if aud.get("stage2", {}).get("status2_retry_event"):
                    explained_discrepancies.append(rec)
                else:
                    unexplained_discrepancies.append(rec)

        tier_a_rows.append({
            "source_file": e["source_file"],
            "run_idx": e["run_idx"],
            "n": e["n"],
            "seed_label": e["seed_label"],
            "c_n_ratio_exact": e["c_n_ratio_exact"],
            "D_ratio_exact": e["D_ratio_exact"],
            "is_per_file_winner": is_w,
            "audit": aud,
        })

    oracle_reg_certified = len(unexplained_discrepancies) == 0
    print(
        f"[C18 Part 3A] Tier-A v4 complete in {time.time() - t_3a:.1f}s | "
        f"regression_certified={oracle_reg_certified} "
        f"(explained={len(explained_discrepancies)}, unexplained={len(unexplained_discrepancies)})",
        flush=True,
    )

    # Part 3A §1.3: All 9 per-file Tier-A winners (quadratic-arc exact brute-force + SLTP2 polish)
    winner_entries = [per_file_winners[k] for k in sorted(per_file_winners.keys())]
    print("[C18 Part 3A §1.3] Auditing all 9 Tier-A winners (quadratic-arc + SLTP2)...", flush=True)
    t_w = time.time()
    winner_args = [
        (e["pts"], e["c_n_ratio_exact"], e["stress_inf_res_archived"]) for e in winner_entries
    ]
    with ProcessPoolExecutor(max_workers=min(9, MAX_WORKERS)) as pool:
        winner_quad_results = list(pool.map(_worker_winner_quad, winner_args))

    winner_deep_rows: List[Dict[str, Any]] = []
    for e, qres in zip(winner_entries, winner_quad_results):
        winner_deep_rows.append({
            "source_file": e["source_file"],
            "run_idx": e["run_idx"],
            "n": e["n"],
            "seed_label": e["seed_label"],
            "c_n_ratio_exact": e["c_n_ratio_exact"],
            "stress_inf_res_archived": e["stress_inf_res_archived"],
            **qres,
        })
        qa = qres.get("quadratic_arc", {})
        pol = qres.get("sltp2_polish", {})
        print(
            f"  winner {e['source_file'][:7]} n={e['n']:4d} {e['seed_label']:14s}: "
            f"null={qa.get('nullity_bilateral')} kap={qa.get('kappa_best', 0):.2e} "
            f"quad={qa.get('quadratic_descent_certificate')} "
            f"sltp2_dc={pol.get('best_delta_c_n')}",
            flush=True,
        )
    print(f"[C18 Part 3A §1.3] Complete in {time.time() - t_w:.1f}s", flush=True)

    # Honest summary accounting for Part 3A (Spec §1.2.2)
    ta_s1_ok = [r for r in tier_a_rows if r["audit"]["stage1"]["status"] == "ok"]
    ta_s1_zero = [r for r in ta_s1_ok if r["audit"]["stage1"]["n_stage1_rattlers"] == 0]
    ta_s2_ok = [r for r in tier_a_rows if r["audit"].get("stage2", {}).get("status") == "ok"]
    ta_s2_ep_pos = [r for r in ta_s2_ok if r["audit"]["stage2"]["n_E_plus"] > 0]
    ta_cert_full = [
        r
        for r in ta_s2_ok
        if r["audit"]["stage2"].get("exact_cert", {}).get("certified_full_n_release")
    ]
    ta_mono_robust = [
        r
        for r in ta_cert_full
        if r["audit"]["stage2"]["exact_cert"].get("contact_monotone_robust_at_cert")
    ]
    ta_winners_ep_pos = [
        r for r in tier_a_rows if r["is_per_file_winner"] and r["audit"].get("stage2", {}).get("n_E_plus", 0) > 0
    ]
    ta_winners_cert = [
        r
        for r in ta_winners_ep_pos
        if r["audit"]["stage2"].get("exact_cert", {}).get("certified_full_n_release")
    ]
    ta_summary = {
        "n_tier_a_total": len(tier_a_rows),
        "n_stage1_ok": len(ta_s1_ok),
        "n_stage1_unknown": len(tier_a_rows) - len(ta_s1_ok),
        "n_stage1_zero_rattlers": len(ta_s1_zero),
        "n_stage2_ok": len(ta_s2_ok),
        "n_stage2_E_plus_positive": len(ta_s2_ep_pos),
        "n_witness_infeasible_all_solvers": sum(
            1
            for r in ta_s2_ok
            if r["audit"]["stage2"].get("witness", {}).get("status") == "infeasible_all_solvers"
        ),
        "n_witness_solver_unknown": sum(
            1
            for r in ta_s2_ok
            if r["audit"]["stage2"].get("witness", {}).get("status") == "solver_unknown"
        ),
        "n_unknown_run_level": sum(1 for r in tier_a_rows if r["audit"]["overall_solver_unknown"]),
        "n_certified_full_n_release": len(ta_cert_full),
        "n_contact_monotone_robust": len(ta_mono_robust),
        "n_completely_unilaterally_jammed": sum(
            1 for r in tier_a_rows if r["audit"]["completely_unilaterally_jammed"]
        ),
        "n_per_file_winners_E_plus_positive": len(ta_winners_ep_pos),
        "n_per_file_winners_certified_full_n_release": len(ta_winners_cert),
        "n_winners_quadratic_certificate_found": sum(
            1
            for r in winner_deep_rows
            if r.get("quadratic_arc", {}).get("quadratic_descent_certificate") == "certificate_found"
        ),
        "n_winners_sub_kkt_quadratic_scaling": sum(
            1
            for r in winner_deep_rows
            if r.get("quadratic_arc", {}).get("quadratic_descent_certificate")
            == "sub_kkt_quadratic_scaling_detected"
        ),
    }

    # =========================================================================
    # PART 3B: Pre-Registered Stratified [63, 136] Jamming-Crossover Scan (H4)
    # =========================================================================
    print(f"[C18 Part 3B] Generating 6x18 = 108 seeds across {ALL_PART3B_NS}...", flush=True)
    t_3b = time.time()
    part3b_tasks: List[Dict[str, Any]] = []
    for n_val in ALL_PART3B_NS:
        part3b_tasks.extend(generate_fixed_6seed_portfolio(n_val))
    assert len(part3b_tasks) == 108

    print(f"[C18 Part 3B] Running 108 SLTP + KKT + H4a v4 tasks on {MAX_WORKERS} workers...", flush=True)
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        part3b_runs = list(pool.map(_worker_part3b_run, part3b_tasks))
    print(f"[C18 Part 3B] All 108 runs finished in {time.time() - t_3b:.1f}s", flush=True)

    runs_by_n: Dict[int, List[Dict[str, Any]]] = {n_val: [] for n_val in ALL_PART3B_NS}
    for run in part3b_runs:
        runs_by_n[run["n"]].append(run)

    stratum_gate = summarize_stratum(N_GATE, runs_by_n)
    stratum_desc = summarize_stratum(N_DESC, runs_by_n)
    stratum_exp = summarize_stratum(N_EXP, runs_by_n)
    stratum_bridge = summarize_stratum(N_BRIDGE_UNEXP, runs_by_n)
    primary_gate_verdict = evaluate_n_gate(stratum_gate)

    run_level_accounting_3b = {
        "n_runs_total": len(part3b_runs),
        "n_strictly_unit_separated": sum(
            1 for r in part3b_runs if r["exact_oracle"]["strictly_unit_separated"]
        ),
        "n_kkt_certified": sum(1 for r in part3b_runs if r["kkt"]["kkt_certified"]),
        "n_unknown_run_level": sum(1 for r in part3b_runs if r["audit"]["overall_solver_unknown"]),
        "n_stage1_zero_rattlers": sum(
            1
            for r in part3b_runs
            if r["audit"]["stage1"]["status"] == "ok"
            and r["audit"]["stage1"]["n_stage1_rattlers"] == 0
        ),
        "n_completely_unilaterally_jammed_all_runs": sum(
            1 for r in part3b_runs if r["audit"]["completely_unilaterally_jammed"]
        ),
        "n_completely_unilaterally_jammed_controls": sum(
            1
            for r in part3b_runs
            if r["is_control"] and r["audit"]["completely_unilaterally_jammed"]
        ),
    }

    payload: Dict[str, Any] = {
        "metadata": {
            "spec_id": SPEC_ID,
            "spec_path": str(SPEC_PATH.relative_to(ROOT)),
            "spec_sha256": sha256_file(SPEC_PATH),
            "script_path": str(pathlib.Path(__file__).resolve().relative_to(ROOT)),
            "script_sha256": sha256_file(pathlib.Path(__file__).resolve()),
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "elapsed_total_sec": time.time() - t_start,
            "max_workers": MAX_WORKERS,
            "python_version": sys.version,
        },
        "part3a_h5": {
            "epistemic_label": "[V] exact_integer_certificates" if oracle_reg_certified else "[E] regression_failed",
            "regression_oracle_vs_c17": {
                "oracle_regression_certified": oracle_reg_certified,
                "n_explained_status2_retry": len(explained_discrepancies),
                "n_unexplained": len(unexplained_discrepancies),
                "explained_discrepancies": explained_discrepancies,
                "unexplained_discrepancies": unexplained_discrepancies,
            },
            "summary": ta_summary,
            "tier_a_runs": tier_a_rows,
            "supplemental_902_a2_reul3_09": {
                "epistemic_label": "[E] non_kkt_supplemental",
                "source_file": supplemental_902["source_file"],
                "run_idx": supplemental_902["run_idx"],
                "n": 902,
                "seed_label": "a2_reul3_09",
                "c_n_ratio_exact": supplemental_902["c_n_ratio_exact"],
                "audit": supp_902_audit,
            },
            "winner_deep_audit": winner_deep_rows,
        },
        "part3b_h4": {
            "exposure_stratification": {
                "N_gate_unexposed": N_GATE,
                "N_desc_lower_n85_seed_baseline_disclosed": N_DESC,
                "N_exp_disclosed_prior_exposure": N_EXP,
                "N_bridge_unexposed": N_BRIDGE_UNEXP,
            },
            "primary_gate_verdict": primary_gate_verdict,
            "run_level_accounting": run_level_accounting_3b,
            "strata": {
                "N_gate": stratum_gate,
                "N_desc": stratum_desc,
                "N_exp": stratum_exp,
                "N_bridge_unexp": stratum_bridge,
            },
            "runs": part3b_runs,
        },
    }

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(payload, indent=2))
    print(f"\n[C18] Saved {OUT_PATH} ({OUT_PATH.stat().st_size / 1e6:.2f} MB) in {time.time() - t_start:.1f}s")
    print(f"[C18] Part 3A Summary: {json.dumps(ta_summary, indent=2)}")
    print(f"[C18] Part 3B N_gate Verdict: {json.dumps(primary_gate_verdict, indent=2)}", flush=True)


if __name__ == "__main__":
    main()
