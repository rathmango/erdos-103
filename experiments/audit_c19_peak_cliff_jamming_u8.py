#!/usr/bin/env python3
"""
Cycle 19 Track 2 — Co-Sealed Pre-Registered Empirical Audit (`v2.1`):
  - Part A (`H2` vs `H3`): 5 matched unexposed peak/cliff pairs `N_confirm`
    (`[(247,264), (384,364), (499,517), (690,704), (913,928)]`, 10 integers x 16
    deterministic multi-topology seeds `T1..T4` = 160 runs, equal budget, read-once).
  - Part B (`F1`/`F3` replication + unobserved `[U]` #8 local-minimum closure +
    `n = 1057` status-4 resolution):
      * Step B1 (pre-documented replication): 71 Tier-A KKT runs + archived
        `cycle18_c16_506_kick2_polished.json` + 18 Part-3B winners with both
        `E+_raw`/`E+_robust` (`max_slack >= 1e-3`) and separate collective vs
        Round-0 rattler exact full-`n` release certificates.
      * Step B2.1 (pre-documented replication): all-`S_1`-active-edges bounded-`a`
        (`[-2, 2]`) second-order LP on archived `C15 n=217 a2_reul3_1` and
        `C16 n=697 a2_disk_02`.
      * Step B2.2 (unobserved confirmatory local-minimum audit): post-collision
        high-precision SLTP polish (`r_min = 1e-14`, `max_iter = 600`) and 5-way
        mutually exclusive `[U]` #8 classification on `217` and `697`.
      * Step B3 (unobserved diagnostic): `box in {1.0, 5.0, 10.0}` x 3 HiGHS
        methods on `C16 n=1057 a2_disk_06` and `a2_reul3_15`.
  - Part C (`H1` vs `H4`): Gate C strictly on `N_confirm` 160 runs (`jammed_robust`
    with `jammed_raw` reported alongside), plus strictly separate descriptive table
    of 8 exposed origin runs (`a2_disk_origin`, `a2_reul3_origin`, `max_iter = 600`)
    on `[103, 127, 169, 217]` (zero extra runs at `247`).

Co-sealed alongside `docs/specs/cycle19_peak_cliff_jamming_and_u8_spec.md` (`v2.1`).
Run with:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    /usr/bin/python3 experiments/audit_c19_peak_cliff_jamming_u8.py
"""

from __future__ import annotations

import argparse
import datetime as dt
import gzip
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
SPEC_PATH = ROOT / "docs" / "specs" / "cycle19_peak_cliff_jamming_and_u8_spec.md"
OUT_JSON = RESULTS_DIR / "cycle19_peak_cliff_jamming_u8.json"
OUT_ARCHIVE_GZ = RESULTS_DIR / "cycle19_witnesses_and_coords.json.gz"

SPEC_ID = "cycle19-peak-cliff-jamming-u8-v2.1"
THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
MASTER_SEED_QUAD = 20261202
MAX_WORKERS = min(14, os.cpu_count() or 1)
LP_TIME_LIMIT = 10.0

N_CONFIRM_PAIRS: List[Tuple[int, int]] = [
    (247, 264),
    (384, 364),
    (499, 517),
    (690, 704),
    (913, 928),
]
N_CONFIRM: List[int] = [n for pair in N_CONFIRM_PAIRS for n in pair]
PART_C_EXPOSED_NS: List[int] = [103, 127, 169, 217]

EXACT_EPS_EXPONENTS = [2, 3, 4, 5, 6, 7, 8]
QUAD_T_EXPONENTS = [2, 3, 4, 5, 6, 7]
QUAD_N_DRAWS = 100

SLTP_ACTIVE_BAND = 0.08
SLTP_R_INIT = 0.05
SLTP_R_MIN = 1e-12
SLTP_MAX_ITER = 600
ROBUST_SLACK_MIN = 1e-3

SEED_TABLE: List[Dict[str, Any]] = [
    {"seed_id": 0, "seed_label": "t1_a2_origin", "topology": "T1", "center": (0.0, 0.0), "kind": "disk", "jitter": 0.0},
    {"seed_id": 1, "seed_label": "t1_a2_deep_hole", "topology": "T1", "center": (0.5, math.sqrt(3.0) / 6.0), "kind": "disk", "jitter": 1e-3},
    {"seed_id": 2, "seed_label": "t1_a2_edge_mid", "topology": "T1", "center": (0.5, 0.0), "kind": "disk", "jitter": 1e-3},
    {"seed_id": 3, "seed_label": "t1_a2_reul3_origin", "topology": "T1", "center": (0.0, 0.0), "kind": "reul3", "jitter": 1e-3},
    {"seed_id": 4, "seed_label": "t2_belt_origin_h48", "topology": "T2", "center": (0.0, 0.0), "h": 0.48},
    {"seed_id": 5, "seed_label": "t2_belt_origin_h52", "topology": "T2", "center": (0.0, 0.0), "h": 0.52},
    {"seed_id": 6, "seed_label": "t2_belt_hole_h48", "topology": "T2", "center": (0.5, math.sqrt(3.0) / 6.0), "h": 0.48},
    {"seed_id": 7, "seed_label": "t2_belt_hole_h52", "topology": "T2", "center": (0.5, math.sqrt(3.0) / 6.0), "h": 0.52},
    {"seed_id": 8, "seed_label": "t3_vac3_origin", "topology": "T3", "center": (0.0, 0.0), "k_vac": 3},
    {"seed_id": 9, "seed_label": "t3_vac6_origin", "topology": "T3", "center": (0.0, 0.0), "k_vac": 6},
    {"seed_id": 10, "seed_label": "t3_vac3_hole", "topology": "T3", "center": (0.5, math.sqrt(3.0) / 6.0), "k_vac": 3},
    {"seed_id": 11, "seed_label": "t3_vac6_hole", "topology": "T3", "center": (0.5, math.sqrt(3.0) / 6.0), "k_vac": 6},
    {"seed_id": 12, "seed_label": "t4_wedge3_10deg", "topology": "T4", "M": 3, "alpha_deg": 5.0},
    {"seed_id": 13, "seed_label": "t4_wedge3_20deg", "topology": "T4", "M": 3, "alpha_deg": 10.0},
    {"seed_id": 14, "seed_label": "t4_wedge6_15deg", "topology": "T4", "M": 6, "alpha_deg": 7.5},
    {"seed_id": 15, "seed_label": "t4_wedge6_30deg", "topology": "T4", "M": 6, "alpha_deg": 15.0},
]
assert len(SEED_TABLE) == 16


# ---------------------------------------------------------------------------
# Basic hashing & geometry utilities
# ---------------------------------------------------------------------------

def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def sha256_vec(v: np.ndarray) -> str:
    return hashlib.sha256(np.asarray(v, dtype="<f8").tobytes()).hexdigest()


def pair_indices(n: int) -> Tuple[np.ndarray, np.ndarray]:
    return np.triu_indices(n, k=1)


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


def normalize_unit_sep(P: np.ndarray) -> Tuple[np.ndarray, float]:
    P = np.asarray(P, dtype=np.float64) - np.mean(P, axis=0)
    iu, ju = pair_indices(len(P))
    _, min_d, _, _ = pairwise_d2_and_ratio(P, iu, ju)
    if min_d <= 0.0:
        return P, float("inf")
    Pn = P / min_d
    _, _, max_dn, _ = pairwise_d2_and_ratio(Pn, iu, ju)
    return Pn, max_dn


def rescale_if_below_unit(P: np.ndarray) -> np.ndarray:
    P = np.asarray(P, dtype=np.float64)
    iu, ju = pair_indices(len(P))
    _, min_d, _, _ = pairwise_d2_and_ratio(P, iu, ju)
    if min_d > 0.0 and min_d < 1.0:
        P = P / min_d
    return P


def gauge_fix(P: np.ndarray) -> np.ndarray:
    P = np.asarray(P, dtype=np.float64) - P[0]
    v = P[1]
    ang = math.atan2(float(v[1]), float(v[0]))
    c, s = math.cos(-ang), math.sin(-ang)
    R = np.array([[c, -s], [s, c]], dtype=np.float64)
    Q = P @ R.T
    Q[0] = 0.0
    Q[1, 1] = 0.0
    return Q


# ---------------------------------------------------------------------------
# 3-step LP fallback chain (Spec §2.3: log status2_retry on BOTH Step 1 & Step 2)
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
            st = int(res.status)
            statuses.append(st)
            if res.success and res.x is not None:
                return {
                    "res": res,
                    "outcome": "ok",
                    "method": label,
                    "fallback_used": idx > 0,
                    "status2_retry": status2_retry,
                    "statuses": statuses,
                }
            if idx in (0, 1) and st == 2:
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
# Exact dyadic-integer separation, diameter, c_n & O(n) sqSum oracle (Spec §2.1)
# ---------------------------------------------------------------------------

def _dyadic_max_pow2(arr: np.ndarray) -> int:
    max_den = 1
    for x in np.asarray(arr, dtype=np.float64).ravel():
        den = Fraction(float(x)).denominator
        if den > max_den:
            max_den = den
    return max_den


def _exact_int_coords_base(pts: np.ndarray) -> Tuple[List[int], List[int], int]:
    Q = _dyadic_max_pow2(pts)
    n = pts.shape[0]
    xs = [int(Fraction(float(pts[i, 0])) * Q) for i in range(n)]
    ys = [int(Fraction(float(pts[i, 1])) * Q) for i in range(n)]
    return xs, ys, Q


def _exact_int_coords_linear(
    pts: np.ndarray, v_norm: np.ndarray, k_exp: int
) -> Tuple[List[int], List[int], int]:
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
) -> Tuple[int, int, bool]:
    """
    Exact integer global min_d2 and max_d2 over ALL n(n-1)/2 pairs.
    Returns `(min_d2, max_d2, used_brute_force)`.
    Spec §2.1: full all-pairs brute force for `n <= 400` or when `brute_force=True`.
    """
    n = len(xs)
    if brute_force or n <= 400:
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
        return min_d2, max_d2, True

    max_coord = float(np.max(np.abs(pts_float)))
    assert max_coord < 1000.0, f"Unexpectedly large coordinate {max_coord}"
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
    return min_d2, max_d2, False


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


def exact_fraction_oracle(P: np.ndarray, brute_force: bool = False) -> Dict[str, Any]:
    n = len(P)
    xs, ys, Q = _exact_int_coords_base(P)
    min_d2_int, max_d2_int, used_bf = exact_min_max_d2_int(P, xs, ys, Q, brute_force=brute_force)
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
        "strictly_unit_separated_exact": bool(min_d2_int >= Q2),
        "ratio_sq_float": float(ratio_sq),
        "D_ratio_exact": D_ratio_exact,
        "D_ratio_exact_str": f"{D_ratio_dec:.18f}",
        "c_n_ratio_exact": c_n_ratio_exact,
        "brute_force_verified": used_bf,
    }


def enforce_exact_unit_sep(P: np.ndarray) -> np.ndarray:
    Q, _ = normalize_unit_sep(P)
    for _ in range(12):
        ora = exact_fraction_oracle(Q, brute_force=(len(Q) <= 400))
        if ora["strictly_unit_separated_exact"]:
            return Q
        scale = 1.0 / math.sqrt(ora["min_d2_exact_float"])
        Q = Q * (scale * (1.0 + 4.440892098500626e-16))
    return Q


# ---------------------------------------------------------------------------
# Multi-topology deterministic 16-seed generators (Spec §3.1, B2, R1)
# ---------------------------------------------------------------------------

def a2_grid_shifted(rad: float, center: Tuple[float, float]) -> np.ndarray:
    cx, cy = center
    R = int(math.ceil((rad + math.hypot(cx, cy) + 2.5) / (math.sqrt(3.0) / 2.0))) + 4
    pts: List[Tuple[float, float]] = []
    r2_lim = (rad + 2.0) ** 2
    s3_2 = math.sqrt(3.0) / 2.0
    for b in range(-R, R + 1):
        y = b * s3_2 - cy
        for a in range(-R, R + 1):
            x = a + 0.5 * b - cx
            if x * x + y * y <= r2_lim:
                pts.append((x, y))
    return np.array(pts, dtype=np.float64)


def _deterministic_sort_indices(pts: np.ndarray, keys: np.ndarray) -> List[int]:
    """Deterministic tie-break tuple `(key, atan2(y, x), x, y)` (Spec §3.1)."""
    tuples = [
        (float(keys[i]), math.atan2(float(pts[i, 1]), float(pts[i, 0])), float(pts[i, 0]), float(pts[i, 1]), i)
        for i in range(len(pts))
    ]
    tuples.sort()
    return [t[4] for t in tuples]


def lbfgs_prerelax(P0: np.ndarray, R_n: float, maxiter: int = 200) -> np.ndarray:
    """
    Spec §3.1 exact smooth pre-relaxation for T3 & T4:
      J(X) = (1/beta) log sum_{i<j} exp(beta ||x_i - x_j||^2)
             + 50 sum_{i<j} max(0, 1.02^2 - ||x_i - x_j||^2)^2,
      beta = 20 / R_n^2, 200 iterations of L-BFGS-B.
    """
    n = len(P0)
    iu, ju = pair_indices(n)
    beta = 20.0 / (R_n * R_n)
    mu = 50.0
    target_d2 = 1.02 * 1.02
    x0 = np.asarray(P0, dtype=np.float64).ravel().copy()

    def fun_and_grad(vec: np.ndarray) -> Tuple[float, np.ndarray]:
        Q = vec.reshape((n, 2))
        diff = Q[iu] - Q[ju]
        d2 = np.sum(diff * diff, axis=1)
        d2_max = float(np.max(d2))
        ex = np.exp(beta * (d2 - d2_max))
        s_ex = float(np.sum(ex))
        f_max = d2_max + math.log(s_ex) / beta
        w_max = ex / s_ex

        viol = np.maximum(0.0, target_d2 - d2)
        f_pen = mu * float(np.sum(viol * viol))
        w_pen = -2.0 * mu * viol

        w = 2.0 * (w_max + w_pen)
        g_pairs = w[:, None] * diff
        G = np.zeros((n, 2), dtype=np.float64)
        np.add.at(G, iu, g_pairs)
        np.add.at(G, ju, -g_pairs)
        return f_max + f_pen, G.ravel()

    res = minimize(
        fun_and_grad,
        x0,
        method="L-BFGS-B",
        jac=True,
        options={"maxiter": maxiter, "ftol": 1e-12},
    )
    Q = res.x.reshape((n, 2))
    Q = rescale_if_below_unit(Q)
    return Q


def generate_seed(n: int, seed_spec: Dict[str, Any]) -> np.ndarray:
    """Authoritative deterministic seed generator for Seeds 0..15 (Spec §3.1, R1)."""
    seed_id = int(seed_spec["seed_id"])
    topo = seed_spec["topology"]
    rng = np.random.default_rng(190000 + 100 * n + seed_id)
    R_n = 0.5 * THUE_COEFF * math.sqrt(n)

    if topo == "T1":
        center = seed_spec["center"]
        grid = a2_grid_shifted(R_n + 3.0, center)
        if seed_spec["kind"] == "disk":
            keys = grid[:, 0] * grid[:, 0] + grid[:, 1] * grid[:, 1]
        else:
            # Three-fold Reuleaux-like weight `r_reul3(theta) = 1 + 0.04 cos(3 theta)`
            r = np.hypot(grid[:, 0], grid[:, 1])
            th = np.arctan2(grid[:, 1], grid[:, 0])
            keys = r / (1.0 + 0.04 * np.cos(3.0 * th))
        order = _deterministic_sort_indices(grid, keys)
        pts = grid[order[:n]].copy()
        jitter = float(seed_spec["jitter"])
        if jitter > 0.0:
            pts = pts + rng.normal(0.0, jitter, size=pts.shape)
        pts = rescale_if_below_unit(pts)
        return pts

    if topo == "T2":
        center = seed_spec["center"]
        h = float(seed_spec["h"])
        grid = a2_grid_shifted(R_n + 6.0, center)
        r2 = grid[:, 0] * grid[:, 0] + grid[:, 1] * grid[:, 1]
        core_mask = r2 <= (R_n - h) ** 2
        core_pts = grid[core_mask]
        rem_pts = grid[~core_mask]

        ring_pts: List[np.ndarray] = []
        dtheta = 2.0 * math.asin(min(1.0, 1.0 / (2.0 * R_n))) + 1e-9
        theta = 0.0
        while theta < 2.0 * math.pi - 1e-12:
            cand = np.array([R_n * math.cos(theta), R_n * math.sin(theta)], dtype=np.float64)
            ok = True
            if len(core_pts) > 0:
                d2_c = np.sum((core_pts - cand) ** 2, axis=1)
                if float(np.min(d2_c)) < 1.0:
                    ok = False
            if ok and ring_pts:
                arr_r = np.array(ring_pts, dtype=np.float64)
                d2_r = np.sum((arr_r - cand) ** 2, axis=1)
                if float(np.min(d2_r)) < 1.0:
                    ok = False
            if ok:
                ring_pts.append(cand)
            theta += dtheta

        n_core = len(core_pts)
        n_ring = len(ring_pts)
        if n_core >= n:
            core_keys = core_pts[:, 0] ** 2 + core_pts[:, 1] ** 2
            c_ord = _deterministic_sort_indices(core_pts, core_keys)
            pts = core_pts[c_ord[:n]].copy()
        elif n_core + n_ring >= n:
            # Trim excess ring points with largest scan index
            keep_ring = n - n_core
            if keep_ring > 0:
                pts = np.vstack([core_pts, np.array(ring_pts[:keep_ring], dtype=np.float64)])
            else:
                pts = core_pts.copy()
        else:
            # Pad with closest remaining A2 - c points sorted by `(r^2, atan2, x, y)`
            # satisfying `dist >= 1` from all already-selected points
            selected: List[np.ndarray] = [core_pts[i] for i in range(n_core)] + list(ring_pts)
            rem_keys = rem_pts[:, 0] ** 2 + rem_pts[:, 1] ** 2
            r_ord = _deterministic_sort_indices(rem_pts, rem_keys)
            for idx in r_ord:
                cand = rem_pts[idx]
                arr_sel = np.array(selected, dtype=np.float64)
                if len(arr_sel) == 0 or float(np.min(np.sum((arr_sel - cand) ** 2, axis=1))) >= 1.0 - 1e-12:
                    selected.append(cand)
                    if len(selected) == n:
                        break
            pts = np.array(selected, dtype=np.float64)

        assert len(pts) == n, f"T2 cardinality mismatch: {len(pts)} != {n}"
        pts = pts + rng.normal(0.0, 1e-3, size=pts.shape)
        pts = rescale_if_below_unit(pts)
        return pts

    if topo == "T3":
        center = seed_spec["center"]
        k_vac = int(seed_spec["k_vac"])
        grid = a2_grid_shifted(R_n + 3.5, center)
        keys = grid[:, 0] ** 2 + grid[:, 1] ** 2
        order = _deterministic_sort_indices(grid, keys)
        pts_big = grid[order[: n + k_vac]].copy()
        radii = np.hypot(pts_big[:, 0], pts_big[:, 1])
        ann_idxs = [i for i in range(n + k_vac) if 0.35 * R_n <= float(radii[i]) <= 0.85 * R_n]
        if len(ann_idxs) < k_vac:
            ann_idxs = list(range(n + k_vac))
        drop = set(int(x) for x in rng.choice(ann_idxs, size=k_vac, replace=False))
        keep = [i for i in range(n + k_vac) if i not in drop]
        pts = pts_big[keep].copy()
        assert len(pts) == n
        pts = pts + rng.normal(0.0, 2e-2, size=pts.shape)
        pts = lbfgs_prerelax(pts, R_n, maxiter=200)
        return pts

    if topo == "T4":
        M = int(seed_spec["M"])
        alpha = math.radians(float(seed_spec["alpha_deg"]))
        rad_cap = 1.15 * R_n
        sector_w = 2.0 * math.pi / M

        while True:
            base_grid = a2_grid_shifted(rad_cap + 1.5, (0.0, 0.0))
            cand_list: List[np.ndarray] = []
            for j in range(M):
                ang = alpha if (j % 2 == 0) else -alpha
                c, s = math.cos(ang), math.sin(ang)
                rot_m = np.array([[c, -s], [s, c]], dtype=np.float64)
                rot_pts = base_grid @ rot_m.T
                r2 = rot_pts[:, 0] ** 2 + rot_pts[:, 1] ** 2
                th = np.mod(np.arctan2(rot_pts[:, 1], rot_pts[:, 0]), 2.0 * math.pi)
                lo = j * sector_w
                hi = (j + 1) * sector_w
                if j == 0:
                    # Include origin in sector 0 once
                    in_sec = (r2 <= rad_cap * rad_cap) & ((r2 < 1e-18) | ((th >= lo) & (th < hi)))
                else:
                    in_sec = (r2 <= rad_cap * rad_cap) & (r2 >= 1e-18) & (th >= lo) & (th < hi)
                if np.any(in_sec):
                    cand_list.append(rot_pts[in_sec])
            cands = np.vstack(cand_list)
            c_keys = cands[:, 0] ** 2 + cands[:, 1] ** 2
            order = _deterministic_sort_indices(cands, c_keys)
            accepted: List[np.ndarray] = []
            thresh2 = 0.95 * 0.95
            for idx in order:
                pt = cands[idx]
                if not accepted:
                    accepted.append(pt)
                else:
                    arr = np.array(accepted, dtype=np.float64)
                    d2 = np.sum((arr - pt) ** 2, axis=1)
                    if float(np.min(d2)) >= thresh2:
                        accepted.append(pt)
                if len(accepted) == n:
                    break
            if len(accepted) == n:
                pts = np.array(accepted, dtype=np.float64)
                break
            rad_cap += 1.0

        pts = lbfgs_prerelax(pts, R_n, maxiter=200)
        return pts

    raise ValueError(f"Unknown topology: {topo}")


# ---------------------------------------------------------------------------
# Pinned SLTP optimizer & strict KKT certifier (Spec §2.2, §2.6)
# ---------------------------------------------------------------------------

def run_sltp(
    P0: np.ndarray,
    max_iter: int = SLTP_MAX_ITER,
    band: float = SLTP_ACTIVE_BAND,
    r0: float = SLTP_R_INIT,
    r_cap: float = SLTP_R_INIT,
    r_min: float = SLTP_R_MIN,
    pred_tol: float = 1e-15,
    r_conv_tol: float = 1e-10,
) -> Dict[str, Any]:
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
        if pred <= pred_tol:
            if r <= r_conv_tol:
                stop_reason = "pred_zero_converged"
                break
            r *= 0.5
            n_rejected += 1
            continue

        delta = res.x[: 2 * n].reshape((n, 2))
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


def certify_kkt_c19(
    P: np.ndarray,
    strictly_unit_sep_exact: bool,
    tol: float = 1e-9,
) -> Dict[str, Any]:
    """
    Exact Spec §2.2 (`C2`) KKT certifier:
      `kkt_certified == True` iff ALL four hold simultaneously:
        1. `strictly_unit_separated_exact == True`
        2. `stress_inf_res <= 1e-10`
        3. `motzkin_ok == True` (`motzkin_delta <= 1e-10`)
        4. both active LPs returned `"ok"`.
    """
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

    # Sparse equilibrium & Motzkin matrices (O(n) memory even at n = 928)
    m_rows: List[int] = []
    m_cols: List[int] = []
    m_vals: List[float] = []
    r_rows: List[int] = []
    r_cols: List[int] = []
    r_vals: List[float] = []

    for k_e, idx in enumerate(s_idx):
        i, j = int(iu[idx]), int(ju[idx])
        dx, dy = float(diff[idx, 0]), float(diff[idx, 1])
        m_rows.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
        m_cols.extend([k_e, k_e, k_e, k_e])
        m_vals.extend([-dx, -dy, dx, dy])
        r_rows.extend([k_e, k_e, k_e, k_e])
        r_cols.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
        r_vals.extend([-dx, -dy, dx, dy])

    for k_e, idx in enumerate(c_idx):
        row = ns + k_e
        i, j = int(iu[idx]), int(ju[idx])
        dx, dy = float(diff[idx, 0]), float(diff[idx, 1])
        m_rows.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
        m_cols.extend([row, row, row, row])
        m_vals.extend([dx, dy, -dx, -dy])
        r_rows.extend([row, row, row, row, row])
        r_cols.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1, 2 * n])
        r_vals.extend([dx, dy, -dx, -dy, -1.0])

    stress_status = "no_cables"
    stress_inf_res = float("inf")
    stress_ok = False
    if nc > 0:
        M = sparse.csc_matrix((m_vals, (m_rows, m_cols)), shape=(2 * n, m_e))
        neg_one = sparse.csc_matrix(-np.ones((2 * n, 1), dtype=np.float64))
        A_ub = sparse.vstack(
            [
                sparse.hstack([M, neg_one], format="csc"),
                sparse.hstack([-M, neg_one], format="csc"),
            ],
            format="csc",
        )
        b_ub = np.zeros(4 * n, dtype=np.float64)
        A_eq = sparse.csc_matrix(
            (np.ones(nc, dtype=np.float64), (np.zeros(nc, dtype=np.int32), np.arange(ns, m_e, dtype=np.int32))),
            shape=(1, m_e + 1),
        )
        b_eq = np.array([1.0], dtype=np.float64)
        c_lp = np.zeros(m_e + 1, dtype=np.float64)
        c_lp[m_e] = 1.0
        lp1 = solve_lp_fallback(
            c_lp,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=[(0.0, None)] * (m_e + 1),
            extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        stress_status = lp1["outcome"]
        if lp1["outcome"] == "ok":
            stress_inf_res = float(np.max(np.abs(M @ lp1["res"].x[:m_e])))
            stress_ok = stress_inf_res <= 1e-10

    motzkin_status = "no_cables"
    motzkin_delta = float("inf")
    motzkin_ok = False
    if nc > 0:
        A_m = sparse.csc_matrix((r_vals, (r_rows, r_cols)), shape=(m_e, 2 * n + 1))
        b_m = np.zeros(m_e, dtype=np.float64)
        c_m = np.zeros(2 * n + 1, dtype=np.float64)
        c_m[2 * n] = 1.0
        lp2 = solve_lp_fallback(
            c_m,
            A_ub=A_m,
            b_ub=b_m,
            bounds=[(-1.0, 1.0)] * (2 * n) + [(None, 0.0)],
            extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        motzkin_status = lp2["outcome"]
        if lp2["outcome"] == "ok":
            # Nonnegative maximum simultaneous shrinkage `-x[2*n]` (Spec §2.2: <= 1e-10)
            motzkin_delta = float(-lp2["res"].x[2 * n])
            motzkin_ok = motzkin_delta <= 1e-10

    lp_ok = (stress_status == "ok") and (motzkin_status == "ok")
    kkt_cert = bool(strictly_unit_sep_exact and lp_ok and stress_ok and motzkin_ok)
    return {
        "tol": tol,
        "kkt_certified": kkt_cert,
        "lp_status": "ok" if lp_ok else f"stress:{stress_status}|motzkin:{motzkin_status}",
        "stress_ok": stress_ok,
        "stress_inf_res": stress_inf_res,
        "motzkin_ok": motzkin_ok,
        "motzkin_delta": motzkin_delta,
        "n_struts": ns,
        "n_cables": nc,
    }


def count_near_active_gaps(P: np.ndarray, lo: float = 1e-10, hi: float = 1e-6) -> Dict[str, Any]:
    """Counts inactive distance gaps in `(1e-10, 1e-6)` from `min_d` or `max_d` (Spec §4.3)."""
    n = len(P)
    iu, ju = pair_indices(n)
    diff = P[iu] - P[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])
    min_d = float(np.min(d))
    max_d = float(np.max(d))
    sg = d - min_d
    cg = max_d - d
    s_in = sg[(sg > lo) & (sg < hi)]
    c_in = cg[(cg > lo) & (cg < hi)]
    return {
        "n_strut_gaps_in_band": int(len(s_in)),
        "n_cable_gaps_in_band": int(len(c_in)),
        "n_total_gaps_in_band": int(len(s_in) + len(c_in)),
        "min_strut_gap_gt_1e10": float(np.min(sg[sg > lo])) if np.any(sg > lo) else None,
        "min_cable_gap_gt_1e10": float(np.min(cg[cg > lo])) if np.any(cg > lo) else None,
    }


# ---------------------------------------------------------------------------
# Active graph, Stage 1, Stage 2 (raw + robust E+), Stage 3 SVD, F1 witnesses
# ---------------------------------------------------------------------------

def build_active_graph(pts: np.ndarray, tol: float = 1e-9) -> Dict[str, Any]:
    n = pts.shape[0]
    diff = pts[:, None, :] - pts[None, :, :]
    d2 = np.sum(diff * diff, axis=2)
    iu, ju = np.triu_indices(n, k=1)
    dists = np.sqrt(np.maximum(d2[iu, ju], 0.0))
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
    n_r0 = rounds[0] if rounds else 0
    return {
        "status": "solver_unknown" if solver_unknown else "ok",
        "S1": s1_sorted,
        "n_S1": len(s1_sorted),
        "n_stage1_rattlers": n - len(s1_sorted),
        "n_round0_rattlers": n_r0,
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


def run_stage2_raw_and_robust(
    subfw: Dict[str, Any],
    box_B: float = 10.0,
    tau_sigma: float = 1e-6,
    robust_min: float = ROBUST_SLACK_MIN,
    max_rounds: int = 50,
) -> Dict[str, Any]:
    """
    Computes BOTH `E+_raw` (Cycle-18-compatible sigma-capped LP, `tau_sigma = 1e-6`)
    AND `E+_robust := {e in E+_raw : s_max(e) >= 1e-3}` (Spec §2.4, C7).
    """
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    m = len(edges)

    if k == 0 or m == 0:
        return {
            "status": "ok",
            "robust_status": "ok",
            "E_plus_raw": [],
            "E_plus_robust": [],
            "n_E_plus_raw": 0,
            "n_E_plus_robust": 0,
            "n_E_plus_dropped": 0,
            "n_completion_rounds": 0,
            "fallback_used": False,
            "status2_retry_event": False,
            "methods_used": [],
            "min_robust_slack": None,
            "max_dropped_slack": None,
        }

    neg_G = build_neg_G_sparse(k, edges)
    E_plus_set = set()
    witnessed_slack: Dict[int, float] = {}
    n_rounds = 0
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
                "robust_status": "not_run",
                "E_plus_raw": sorted(E_plus_set),
                "E_plus_robust": [],
                "n_E_plus_raw": len(E_plus_set),
                "n_E_plus_robust": 0,
                "n_E_plus_dropped": 0,
                "n_completion_rounds": n_rounds,
                "fallback_used": fallback_used,
                "status2_retry_event": status2_retry_event,
                "methods_used": sorted(set(methods_used)),
                "min_robust_slack": None,
                "max_dropped_slack": None,
            }

        v_sol = lp["res"].x[: 2 * k]
        sigma = lp["res"].x[2 * k :]
        # Exact primal violation check on `neg_G @ v <= 0`
        gv_all = -(neg_G @ v_sol)
        primal_viol = float(np.max(np.maximum(0.0, -gv_all)))
        n_rounds += 1
        E_new = [U[u_idx] for u_idx in range(nu) if sigma[u_idx] > tau_sigma]
        if primal_viol <= 1e-9:
            for e_idx in E_new:
                val = float(gv_all[e_idx])
                if val > witnessed_slack.get(e_idx, -1.0):
                    witnessed_slack[e_idx] = val
        if not E_new:
            break
        E_plus_set.update(E_new)

    E_plus_raw = sorted(E_plus_set)
    if not E_plus_raw:
        return {
            "status": "ok",
            "robust_status": "ok",
            "E_plus_raw": [],
            "E_plus_robust": [],
            "n_E_plus_raw": 0,
            "n_E_plus_robust": 0,
            "n_E_plus_dropped": 0,
            "n_completion_rounds": n_rounds,
            "fallback_used": fallback_used,
            "status2_retry_event": status2_retry_event,
            "methods_used": sorted(set(methods_used)),
            "min_robust_slack": None,
            "max_dropped_slack": None,
        }

    # Exact s_max(e) filter for `E+_robust`:
    # Any edge already witnessed >= 2 * robust_min by a clean feasible Stage-2 v (primal_viol <= 1e-9)
    # is mathematically guaranteed `s_max(e) >= 2e-3 > 1e-3`; every other edge (and ALL edges when
    # `|E_plus_raw| <= 20`) gets its own exact individual max-slack LP `max (G v)_e` on `[-box_B, box_B]^{2k}`.
    E_plus_robust: List[int] = []
    robust_slacks: List[float] = []
    dropped_slacks: List[float] = []
    robust_status = "ok"
    v_bounds = [(-box_B, box_B)] * (2 * k)
    b_zero = np.zeros(m, dtype=float)
    check_all_indiv = len(E_plus_raw) <= 20

    for e_idx in E_plus_raw:
        w_val = witnessed_slack.get(e_idx, -1.0)
        if (not check_all_indiv) and (w_val >= 2.0 * robust_min):
            E_plus_robust.append(e_idx)
            robust_slacks.append(w_val)
            continue
        c_e = np.asarray(neg_G[e_idx].todense(), dtype=float).ravel()
        lp_e = solve_lp_fallback(c_e, A_ub=neg_G, b_ub=b_zero, bounds=v_bounds)
        if lp_e["fallback_used"]:
            fallback_used = True
        if lp_e["status2_retry"]:
            status2_retry_event = True
        if lp_e["outcome"] != "ok":
            robust_status = lp_e["outcome"]
            continue
        s_max = float(-(c_e @ lp_e["res"].x))
        if s_max >= robust_min:
            E_plus_robust.append(e_idx)
            robust_slacks.append(s_max)
        else:
            dropped_slacks.append(s_max)

    return {
        "status": "ok",
        "robust_status": robust_status,
        "E_plus_raw": E_plus_raw,
        "E_plus_robust": E_plus_robust,
        "n_E_plus_raw": len(E_plus_raw),
        "n_E_plus_robust": len(E_plus_robust),
        "n_E_plus_dropped": len(E_plus_raw) - len(E_plus_robust),
        "n_completion_rounds": n_rounds,
        "fallback_used": fallback_used,
        "status2_retry_event": status2_retry_event,
        "methods_used": sorted(set(methods_used)),
        "min_robust_slack": float(min(robust_slacks)) if robust_slacks else None,
        "max_dropped_slack": float(max(dropped_slacks)) if dropped_slacks else None,
    }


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
    else:
        _, S, Vt = np.linalg.svd(R, full_matrices=True)
        sigma_max = float(S[0]) if len(S) > 0 else 0.0
        rank = int(np.sum(S >= 1e-8 * sigma_max)) if sigma_max > 0 else 0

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
        "B_flex": B_flex,
    }


def select_exact_canonical_anchor(
    pts: np.ndarray, subfw: Dict[str, Any], E_plus: List[int]
) -> Optional[Tuple[int, int]]:
    edges = subfw["edges"]
    E_plus_set = set(E_plus)
    tight_cables = [
        e_idx for e_idx, e in enumerate(edges) if e["kind"] == "cable" and e_idx not in E_plus_set
    ]
    if not tight_cables:
        return None
    xs, ys, _ = _exact_int_coords_base(pts)
    best_pair: Optional[Tuple[int, int]] = None
    best_d2 = -1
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
    n = graph["n"]
    if not E_plus:
        return {
            "status": "empty_E_plus",
            "anchor_orig": None,
            "n_M_canon": 0,
            "v_full": None,
        }

    anchor = select_exact_canonical_anchor(pts, subfw, E_plus)
    if anchor is None:
        return {
            "status": "kkt_anomaly_all_cables_in_E_plus",
            "anchor_orig": None,
            "n_M_canon": 0,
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
            "anchor_orig": [a_orig, b_orig],
            "solver_method": lp["method"],
            "statuses": lp["statuses"],
            "n_M_canon": 0,
            "v_full": None,
        }

    x = lp["res"].x
    v_full = x[: 2 * n].reshape((n, 2))
    norms = np.linalg.norm(v_full, axis=1)
    max_norm = float(np.max(norms)) if n > 0 else 0.0
    if max_norm <= 0.0:
        return {
            "status": "zero_witness",
            "anchor_orig": [a_orig, b_orig],
            "solver_method": lp["method"],
            "max_norm": max_norm,
            "v_sha256": sha256_vec(v_full),
            "n_M_canon": 0,
            "v_full": None,
        }

    M_orig = [i for i in range(n) if norms[i] > 1e-6 * max_norm]
    return {
        "status": "ok",
        "anchor_orig": [a_orig, b_orig],
        "solver_method": lp["method"],
        "l1_obj": float(np.sum(np.abs(v_full))),
        "max_norm": max_norm,
        "v_sha256": sha256_vec(v_full),
        "n_M_canon": len(M_orig),
        "v_full": v_full,
    }


def certify_linear_witness_exact(
    pts: np.ndarray,
    graph: Dict[str, Any],
    v_full: Optional[np.ndarray],
    force_brute_force_at_cert: bool = True,
) -> Dict[str, Any]:
    """
    Exact dyadic-integer all-pairs + O(n) `sqSum` non-congruence certification across
    `eps in {10^-2..10^-8}` with mandatory brute-force verification at `eps_cert_max`.
    """
    if v_full is None:
        return {
            "certified": False,
            "eps_cert_max_str": None,
            "strict_diameter_decrease_at_cert": False,
            "contact_monotone_robust_at_cert": False,
            "brute_force_verified_at_cert": False,
        }

    n = pts.shape[0]
    max_norm = float(np.max(np.linalg.norm(v_full, axis=1)))
    if max_norm <= 0.0:
        return {
            "certified": False,
            "eps_cert_max_str": None,
            "strict_diameter_decrease_at_cert": False,
            "contact_monotone_robust_at_cert": False,
            "brute_force_verified_at_cert": False,
        }

    v_norm = (v_full / max_norm).astype(np.float64)
    xs0, ys0, Q0 = _exact_int_coords_base(pts)
    min0, max0, bf0 = exact_min_max_d2_int(pts, xs0, ys0, Q0, brute_force=(n <= 400))
    sq0 = exact_sqSum_int_O_n(xs0, ys0)

    eps_cert_max_str: Optional[str] = None
    eps_cert_max_k: Optional[int] = None
    strict_at_cert = False
    cmono_at_cert = False
    cert_pair: Optional[Tuple[int, int]] = None

    for k_exp in EXACT_EPS_EXPONENTS:
        eps_f = 10.0 ** (-k_exp)
        pts_e_f = pts + eps_f * v_norm
        xse, yse, Qe = _exact_int_coords_linear(pts, v_norm, k_exp)
        min_e, max_e, _ = exact_min_max_d2_int(pts_e_f, xse, yse, Qe, brute_force=(n <= 400))
        sq_e = exact_sqSum_int_O_n(xse, yse)

        lhs = max_e * min0
        rhs = max0 * min_e
        ratio_noninc = (min_e > 0) and (lhs <= rhs)
        strict_dec = (min_e > 0) and (lhs < rhs)
        non_cong = (min_e > 0) and (sq_e * min0 != sq0 * min_e)
        if ratio_noninc and non_cong:
            cmono = exact_contact_monotonicity(
                xs0, ys0, Q0, xse, yse, Qe, graph["struts"], graph["cables"]
            )
            eps_cert_max_str = f"1/10^{k_exp}"
            eps_cert_max_k = k_exp
            strict_at_cert = strict_dec
            cmono_at_cert = cmono["contact_monotone_robust"]
            cert_pair = (min_e, max_e)
            break

    bf_verified = False
    if eps_cert_max_k is not None:
        if n <= 400:
            bf_verified = True
        elif force_brute_force_at_cert:
            min0_bf, max0_bf, _ = exact_min_max_d2_int(pts, xs0, ys0, Q0, brute_force=True)
            assert (min0_bf, max0_bf) == (min0, max0)
            xse_bf, yse_bf, Qe_bf = _exact_int_coords_linear(pts, v_norm, eps_cert_max_k)
            min_e_bf, max_e_bf, _ = exact_min_max_d2_int(
                pts + (10.0 ** (-eps_cert_max_k)) * v_norm,
                xse_bf,
                yse_bf,
                Qe_bf,
                brute_force=True,
            )
            assert cert_pair == (min_e_bf, max_e_bf)
            bf_verified = True

    return {
        "certified": eps_cert_max_str is not None,
        "eps_cert_max_str": eps_cert_max_str,
        "strict_diameter_decrease_at_cert": strict_at_cert,
        "contact_monotone_robust_at_cert": cmono_at_cert,
        "brute_force_verified_at_cert": bf_verified,
        "v_norm_sha256": sha256_vec(v_norm),
    }


def certify_round0_rattler_exact(
    pts: np.ndarray,
    graph: Dict[str, Any],
    stage1_res: Dict[str, Any],
    force_brute_force_at_cert: bool = True,
) -> Tuple[Dict[str, Any], Optional[Dict[str, Any]]]:
    """
    Complete `F1` Round-0 single-vertex rattler release certification (Spec §2.5, C6).
    Tests up to 5 Round-0 rattlers sorted deterministically by `(-delta_star, vertex)`.
    """
    r0_list = [m for m in stage1_res["peeled_meta"] if m["round"] == 0]
    if not r0_list:
        return {
            "certified": False,
            "tested_vertex": None,
            "eps_cert_max_str": None,
            "strict_diameter_decrease_at_cert": False,
            "contact_monotone_robust_at_cert": False,
            "brute_force_verified_at_cert": False,
        }, None

    r0_list.sort(key=lambda m: (-float(m["delta_star"]), int(m["vertex"])))
    n = pts.shape[0]
    for cand in r0_list[:5]:
        v_idx = int(cand["vertex"])
        w_dir = cand["w_dir"]
        v_r0 = np.zeros((n, 2), dtype=np.float64)
        v_r0[v_idx, 0] = float(w_dir[0])
        v_r0[v_idx, 1] = float(w_dir[1])
        cert = certify_linear_witness_exact(
            pts, graph, v_r0, force_brute_force_at_cert=force_brute_force_at_cert
        )
        if cert["certified"]:
            cert["tested_vertex"] = v_idx
            cert["delta_star"] = float(cand["delta_star"])
            payload = {
                "kind": "round0_single_vertex_rattler",
                "vertex": v_idx,
                "w_dir": [float(w_dir[0]), float(w_dir[1])],
                "eps_cert_max_str": cert["eps_cert_max_str"],
                "sha256": cert["v_norm_sha256"],
            }
            return cert, payload

    return {
        "certified": False,
        "tested_vertex": int(r0_list[0]["vertex"]),
        "eps_cert_max_str": None,
        "strict_diameter_decrease_at_cert": False,
        "contact_monotone_robust_at_cert": False,
        "brute_force_verified_at_cert": False,
    }, None


def audit_packing_c19(
    pts: np.ndarray,
    tol: float = 1e-9,
    force_brute_force_at_cert: bool = True,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """
    Full Cycle 19 structural & release audit returning `(summary_dict, witness_payload)`.
    Reports `E+_raw`, `E+_robust`, `jammed_raw`, `jammed_robust`,
    `certified_collective_release`, `certified_round0_rattler_release`, and
    `certified_any_full_n_release`.
    """
    graph = build_active_graph(pts, tol)
    s1 = run_stage1_v4(graph)
    witness_payload: Dict[str, Any] = {}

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
            "n_round0_rattlers": s1["n_round0_rattlers"],
            "stage1_rounds": s1["stage1_rounds"],
            "fallback_used": s1["fallback_used"],
            "status2_retry_event": s1["status2_retry_event"],
        },
    }
    if s1["status"] != "ok":
        out["overall_solver_unknown"] = True
        out["jammed_raw"] = False
        out["jammed_robust"] = False
        out["certified_collective_release"] = False
        out["certified_round0_rattler_release"] = False
        out["certified_any_full_n_release"] = False
        return out, witness_payload

    subfw = extract_subframework(graph, s1["S1"])
    s2 = run_stage2_raw_and_robust(subfw, box_B=10.0, tau_sigma=1e-6, robust_min=ROBUST_SLACK_MIN)
    s2_out: Dict[str, Any] = {
        k: v for k, v in s2.items() if k not in ("E_plus_raw", "E_plus_robust")
    }
    any_unknown = (s2["status"] != "ok") or (s2["robust_status"] != "ok")

    s3_raw_out: Dict[str, Any] = {}
    s3_rob_out: Dict[str, Any] = {}
    coll_cert: Dict[str, Any] = {"certified": False, "eps_cert_max_str": None}
    coll_witness_meta: Dict[str, Any] = {"status": "not_run"}

    if s2["status"] == "ok":
        s3_raw = run_stage3_svd(pts, subfw, s2["E_plus_raw"])
        s3_raw_out = {k: v for k, v in s3_raw.items() if k != "B_flex"}
        if s2["E_plus_robust"] == s2["E_plus_raw"]:
            s3_rob_out = dict(s3_raw_out)
        else:
            s3_rob = run_stage3_svd(pts, subfw, s2["E_plus_robust"])
            s3_rob_out = {k: v for k, v in s3_rob.items() if k != "B_flex"}

        if s2["robust_status"] == "ok" and s2["n_E_plus_robust"] > 0:
            wit = extract_full_n_lifted_witness(pts, graph, subfw, s2["E_plus_robust"])
            coll_witness_meta = {k: v for k, v in wit.items() if k != "v_full"}
            if wit["status"] == "solver_unknown":
                any_unknown = True
            coll_cert = certify_linear_witness_exact(
                pts, graph, wit.get("v_full"), force_brute_force_at_cert=force_brute_force_at_cert
            )
            if coll_cert["certified"] and wit.get("v_full") is not None:
                witness_payload["collective"] = {
                    "anchor_orig": wit["anchor_orig"],
                    "eps_cert_max_str": coll_cert["eps_cert_max_str"],
                    "sha256": coll_cert["v_norm_sha256"],
                    "v_full": wit["v_full"].tolist(),
                }

    r0_cert, r0_payload = certify_round0_rattler_exact(
        pts, graph, s1, force_brute_force_at_cert=force_brute_force_at_cert
    )
    if r0_payload is not None:
        witness_payload["round0_rattler"] = r0_payload

    cert_coll = bool(coll_cert.get("certified", False))
    cert_r0 = bool(r0_cert.get("certified", False))
    cert_any = bool(cert_coll or cert_r0)

    jammed_raw = bool(
        (s1["status"] == "ok")
        and (s1["n_stage1_rattlers"] == 0)
        and (s2["status"] == "ok")
        and (s2["n_E_plus_raw"] == 0)
        and (s3_raw_out.get("status") == "ok")
        and (s3_raw_out.get("nullity_bilateral", -1) == 0)
    )
    jammed_robust = bool(
        (s1["status"] == "ok")
        and (s1["n_stage1_rattlers"] == 0)
        and (s2["status"] == "ok")
        and (s2["robust_status"] == "ok")
        and (s2["n_E_plus_robust"] == 0)
        and (s3_rob_out.get("status") == "ok")
        and (s3_rob_out.get("nullity_bilateral", -1) == 0)
    )

    out["stage2"] = s2_out
    out["stage2_collective_witness"] = coll_witness_meta
    out["stage2_collective_cert"] = coll_cert
    out["round0_rattler_cert"] = r0_cert
    out["stage3_svd_raw"] = s3_raw_out
    out["stage3_svd_robust"] = s3_rob_out
    out["overall_solver_unknown"] = any_unknown
    out["jammed_raw"] = jammed_raw
    out["jammed_robust"] = jammed_robust
    out["certified_collective_release"] = cert_coll
    out["certified_round0_rattler_release"] = cert_r0
    out["certified_any_full_n_release"] = cert_any
    return out, witness_payload


# ---------------------------------------------------------------------------
# F3: All-S1-active-edges bounded-a ([-2, 2]) second-order LP & exact ladder
# ---------------------------------------------------------------------------

def run_f3_second_order_audit(
    pts: np.ndarray,
    tol: float = 1e-9,
    a_bound: float = 2.0,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """
    Spec §4.2 & §4.3 (`F3`):
      - Stage 1 -> `S_1`; Stage 2 -> `E+_raw`, `E+_robust`.
      - Stage 3 SVD on `E(S_1) \ E+_robust` (which equals ALL active edges of `S_1`
        whenever `E+_robust` is empty).
      - Second-order primal LP with 3-DOF gauge, ALL `S_1` active edges enforced,
        and `|a_i| <= a_bound` (`[-2, 2]`).
      - Single fixed L1 rattler-lift LP on `w_best` (if `kappa* > 1e-7`).
      - Full brute-force exact-integer quadratic-arc ladder `t in {10^-2 .. 10^-7}`.
    """
    n = pts.shape[0]
    ora0 = exact_fraction_oracle(pts, brute_force=True)
    D_exact = ora0["D_ratio_exact"]
    graph = build_active_graph(pts, tol)
    s1 = run_stage1_v4(graph)
    if s1["status"] != "ok":
        return {"status": "stage1_failed"}, {}
    subfw = extract_subframework(graph, s1["S1"])
    s2 = run_stage2_raw_and_robust(subfw, box_B=10.0, tau_sigma=1e-6, robust_min=ROBUST_SLACK_MIN)
    if s2["status"] != "ok" or s2["robust_status"] != "ok":
        return {"status": "stage2_failed", "stage2": {k: v for k, v in s2.items() if k not in ("E_plus_raw", "E_plus_robust")}}, {}
    s3 = run_stage3_svd(pts, subfw, s2["E_plus_robust"])

    s1_verts = subfw["s1"]
    loc_of = subfw["loc_of"]
    edges = subfw["edges"]
    k = len(s1_verts)
    B_flex = s3["B_flex"]
    d_eff = s3["d_eff"]

    anchor_orig = select_exact_canonical_anchor(pts, subfw, s2["E_plus_robust"])
    gauge_pair = anchor_orig if anchor_orig is not None else ((s1_verts[0], s1_verts[1]) if k >= 2 else None)

    res_out: Dict[str, Any] = {
        "status": "ok",
        "n": n,
        "D_ratio_exact": D_exact,
        "c_n_ratio_exact": ora0["c_n_ratio_exact"],
        "n_S1": k,
        "n_rattlers": n - k,
        "n_E_plus_raw": s2["n_E_plus_raw"],
        "n_E_plus_robust": s2["n_E_plus_robust"],
        "min_robust_slack": s2["min_robust_slack"],
        "max_dropped_slack": s2["max_dropped_slack"],
        "nullity_bilateral": s3["nullity_bilateral"],
        "d_eff": d_eff,
        "a_bound": a_bound,
        "gauge_pair_orig": list(gauge_pair) if gauge_pair is not None else None,
        "kappa_best": 0.0,
        "q_expected": 0.0,
        "qualifying_pair": None,
        "exact_quadratic_ladder": [],
    }
    payload_out: Dict[str, Any] = {}

    if d_eff == 0 or len(edges) == 0:
        return res_out, payload_out

    # Candidate directions: columns of B_flex + 100 unit draws (and negations if E+_robust non-empty)
    cand_list: List[np.ndarray] = [B_flex[:, j].copy() for j in range(d_eff)]
    if d_eff >= 2:
        rng = np.random.default_rng(MASTER_SEED_QUAD)
        Z = rng.standard_normal((QUAD_N_DRAWS, d_eff))
        Z = Z / np.maximum(np.linalg.norm(Z, axis=1, keepdims=True), 1e-15)
        for row in Z:
            cand_list.append(B_flex @ row)

    # Filter admissible w if E+_robust non-empty
    neg_G_s1 = build_neg_G_sparse(k, edges)
    eplus_rob = s2["E_plus_robust"]
    admissible_w: List[np.ndarray] = []
    for w in cand_list:
        if not eplus_rob:
            admissible_w.append(w)
        else:
            gw_ep = -(neg_G_s1[eplus_rob] @ w)
            if float(np.min(gw_ep)) >= -1e-9:
                admissible_w.append(w)
            elif float(np.max(gw_ep)) <= 1e-9:
                admissible_w.append(-w)

    n_vars = 2 * k + 1
    if gauge_pair is not None:
        a_loc = loc_of[gauge_pair[0]]
        b_loc = loc_of[gauge_pair[1]]
        dp_ab = pts[gauge_pair[1]] - pts[gauge_pair[0]]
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
    bounds_a = [(-a_bound, a_bound)] * (2 * k) + [(0.0, 10.0)]

    # ALL S_1 active edges enforced (`F3`!)
    m_all = len(edges)
    rows = np.empty(5 * m_all, dtype=np.int32)
    cols = np.empty(5 * m_all, dtype=np.int32)
    vals = np.empty(5 * m_all, dtype=float)
    for r_i, e in enumerate(edges):
        li, lj = e["loc_i"], e["loc_j"]
        oi, oj = e["orig_i"], e["orig_j"]
        dp = pts[oi] - pts[oj]
        base = 5 * r_i
        rows[base : base + 5] = r_i
        if e["kind"] == "strut":
            cols[base : base + 5] = [2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1, 2 * k]
            vals[base : base + 5] = [-float(dp[0]), -float(dp[1]), float(dp[0]), float(dp[1]), 1.0]
        else:
            cols[base : base + 5] = [2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1, 2 * k]
            vals[base : base + 5] = [float(dp[0]), float(dp[1]), -float(dp[0]), -float(dp[1]), 1.0]
    A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(m_all, n_vars))

    best_kappa = -1.0
    best_w: Optional[np.ndarray] = None
    best_a: Optional[np.ndarray] = None
    best_lp_method: Optional[str] = None

    for w in admissible_w:
        w_mat = w.reshape((k, 2))
        b_ub = np.empty(m_all, dtype=float)
        for r_i, e in enumerate(edges):
            li, lj = e["loc_i"], e["loc_j"]
            dw = w_mat[li] - w_mat[lj]
            dw_sq = float(dw[0] * dw[0] + dw[1] * dw[1])
            b_ub[r_i] = dw_sq if e["kind"] == "strut" else -dw_sq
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
                best_lp_method = lp["method"]

    res_out["kappa_best"] = max(0.0, best_kappa)
    res_out["best_lp_method"] = best_lp_method
    q_expected = max(0.0, best_kappa) * (1.0 + 1.0 / (D_exact * D_exact))
    res_out["q_expected"] = q_expected

    if best_w is None or best_a is None or best_kappa <= 1e-7:
        return res_out, payload_out

    # Single fixed L1 rattler-lift LP on `best_w`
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
    if n_rat > 0:
        rat_loc = {orig: idx for idx, orig in enumerate(rattlers)}
        full_fw = extract_subframework(graph, list(range(n)))
        inc_edges = [e for e in full_fw["edges"] if (e["orig_i"] in rat_loc or e["orig_j"] in rat_loc)]
        m_inc = len(inc_edges)
        if m_inc > 0:
            g_rows: List[int] = []
            g_cols: List[int] = []
            g_vals: List[float] = []
            b_g = np.empty(m_inc, dtype=float)
            for r_idx, e in enumerate(inc_edges):
                oi, oj = e["orig_i"], e["orig_j"]
                s = e["sign"]
                ux, uy = e["ux"], e["uy"]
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
                res_out["rattler_lift_status"] = lp_lift["outcome"]
            else:
                vr = lp_lift["res"].x[: 2 * n_rat].reshape((n_rat, 2))
                for idx_r, orig in enumerate(rattlers):
                    v_lift[orig] = vr[idx_r]
                res_out["rattler_lift_status"] = "ok"
        else:
            res_out["rattler_lift_status"] = "trivial_no_incident_edges"
    else:
        res_out["rattler_lift_status"] = "no_rattlers"

    if not lift_ok:
        return res_out, payload_out

    payload_out = {
        "w_best_s1": best_w.tolist(),
        "a_best_s1": best_a.tolist(),
        "v_lift": v_lift.tolist(),
        "a_lift": a_lift.tolist(),
        "v_lift_sha256": sha256_vec(v_lift),
        "a_lift_sha256": sha256_vec(a_lift),
    }

    xs0, ys0, Q0 = _exact_int_coords_base(pts)
    min0, max0, _ = exact_min_max_d2_int(pts, xs0, ys0, Q0, brute_force=True)
    rho0_sq = Fraction(max0, min0)

    q_ladder: List[Dict[str, Any]] = []
    for k_exp in QUAD_T_EXPONENTS:
        t_frac = Fraction(1, 10 ** k_exp)
        t_f = float(t_frac)
        pts_t_f = pts + t_f * v_lift + 0.5 * (t_f * t_f) * a_lift
        xst, yst, Qt = _exact_int_coords_quadratic(pts, v_lift, a_lift, k_exp)
        min_t, max_t, _ = exact_min_max_d2_int(pts_t_f, xst, yst, Qt, brute_force=True)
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
        q_ladder.append({
            "t_str": f"1/10^{k_exp}",
            "k_exp": k_exp,
            "strict_rho2_decrease": strict_dec,
            "contact_monotone_robust": cmono["contact_monotone_robust"],
            "n_strut_violations": cmono["n_strut_violations"],
            "n_cable_violations": cmono["n_cable_violations"],
            "rel_delta_rho2": rel_delta,
            "q_normalized_curvature": q_val,
        })

    res_out["exact_quadratic_ladder"] = q_ladder

    # Spec §4.3 qualifying consecutive pair criterion:
    # strict rho^2 decrease at both t_k and t_{k+1}, |rel_delta(t_k)| >= 1e-8,
    # kappa* > 1e-7, and q(t_k), q(t_{k+1}) in [0.5, 2.0] * q_expected.
    qual_pair = None
    for idx_p in range(len(q_ladder) - 1):
        r_hi = q_ladder[idx_p]
        r_lo = q_ladder[idx_p + 1]
        if (
            r_hi["strict_rho2_decrease"]
            and r_lo["strict_rho2_decrease"]
            and abs(r_hi["rel_delta_rho2"]) >= 1e-8
            and (0.5 * q_expected <= r_hi["q_normalized_curvature"] <= 2.0 * q_expected)
            and (0.5 * q_expected <= r_lo["q_normalized_curvature"] <= 2.0 * q_expected)
        ):
            qual_pair = {
                "t_hi_str": r_hi["t_str"],
                "t_lo_str": r_lo["t_str"],
                "abs_rel_delta_t_hi": abs(r_hi["rel_delta_rho2"]),
                "q_hi": r_hi["q_normalized_curvature"],
                "q_lo": r_lo["q_normalized_curvature"],
                "q_expected": q_expected,
            }
            break
    res_out["qualifying_pair"] = qual_pair
    return res_out, payload_out


# ---------------------------------------------------------------------------
# Parallel worker entry points
# ---------------------------------------------------------------------------

def _worker_part_a_run(task: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.time()
    n = int(task["n"])
    seed_spec = task["seed_spec"]
    P_init = generate_seed(n, seed_spec)
    sltp = run_sltp(
        P_init,
        max_iter=SLTP_MAX_ITER,
        band=SLTP_ACTIVE_BAND,
        r0=SLTP_R_INIT,
        r_cap=SLTP_R_INIT,
        r_min=SLTP_R_MIN,
    )
    P_final = sltp["P"]
    ora = exact_fraction_oracle(P_final, brute_force=(n <= 400))
    kkt = certify_kkt_c19(P_final, ora["strictly_unit_separated_exact"], tol=1e-9)
    audit, wit_payload = audit_packing_c19(P_final, tol=1e-9, force_brute_force_at_cert=True)

    # Mandatory brute-force re-verification for EVERY jammed run regardless of n (Spec §2.1)
    if (audit["jammed_robust"] or audit["jammed_raw"]) and not ora["brute_force_verified"]:
        ora = exact_fraction_oracle(P_final, brute_force=True)
        kkt = certify_kkt_c19(P_final, ora["strictly_unit_separated_exact"], tol=1e-9)

    return {
        "n": n,
        "seed_id": int(seed_spec["seed_id"]),
        "seed_label": seed_spec["seed_label"],
        "topology": seed_spec["topology"],
        "elapsed_sec": time.time() - t0,
        "sltp_meta": {
            "ratio_init": sltp["ratio_init"],
            "ratio_final": sltp["ratio_final"],
            "iters_run": sltp["iters_run"],
            "n_accepted": sltp["n_accepted"],
            "n_rejected": sltp["n_rejected"],
            "final_r": sltp["final_r"],
            "stop_reason": sltp["stop_reason"],
        },
        "exact_oracle": ora,
        "kkt": kkt,
        "audit": audit,
        "pts_init": P_init.tolist(),
        "pts_final": P_final.tolist(),
        "witness_payload": wit_payload,
    }


def _worker_part_b1_audit(entry: Dict[str, Any]) -> Dict[str, Any]:
    pts = np.asarray(entry["pts"], dtype=np.float64)
    n = len(pts)
    ora = exact_fraction_oracle(pts, brute_force=(n <= 400 or entry.get("is_winner", False)))
    audit, wit_payload = audit_packing_c19(pts, tol=1e-9, force_brute_force_at_cert=True)
    return {
        "key": entry["key"],
        "group": entry["group"],
        "source_file": entry["source_file"],
        "n": n,
        "seed_label": entry["seed_label"],
        "is_winner": bool(entry.get("is_winner", False)),
        "exact_oracle": ora,
        "audit": audit,
        "witness_payload": wit_payload,
    }


def _run_step_b2_2_single(
    label: str,
    pts_arch: np.ndarray,
    b2_1_res: Dict[str, Any],
    b2_1_payload: Dict[str, Any],
    t_inits: List[float],
    r_init: float,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """
    Spec §4.3 (`C4`, `R1`): Post-collision high-precision SLTP polish + 5-way `[U]` #8 classification.
    """
    n = len(pts_arch)
    v_lift = np.array(b2_1_payload["v_lift"], dtype=np.float64) if "v_lift" in b2_1_payload else np.zeros((n, 2))
    a_lift = np.array(b2_1_payload["a_lift"], dtype=np.float64) if "a_lift" in b2_1_payload else np.zeros((n, 2))

    attempts: List[Dict[str, Any]] = []
    attempt_coords: Dict[str, Any] = {}
    qualifying: List[Tuple[float, float, int, np.ndarray, Dict[str, Any]]] = []

    for idx_t, t_val in enumerate(t_inits):
        if t_val == 0.0:
            P_start = pts_arch.copy()
        else:
            P_start = pts_arch + t_val * v_lift + 0.5 * (t_val * t_val) * a_lift
            P_start = enforce_exact_unit_sep(P_start)

        sltp = run_sltp(
            P_start,
            max_iter=600,
            band=SLTP_ACTIVE_BAND,
            r0=r_init,
            r_cap=r_init,
            r_min=1e-14,
            pred_tol=1e-16,
            r_conv_tol=1e-13,
        )
        P_pol = sltp["P"]
        ora = exact_fraction_oracle(P_pol, brute_force=True)
        kkt = certify_kkt_c19(P_pol, ora["strictly_unit_separated_exact"], tol=1e-9)
        gaps = count_near_active_gaps(P_pol, lo=1e-10, hi=1e-6)
        qual_ok = bool(
            ora["strictly_unit_separated_exact"]
            and (kkt["stress_inf_res"] < 1e-13)
            and (gaps["n_total_gaps_in_band"] == 0)
        )
        rec = {
            "t_init": t_val,
            "sltp_meta": {
                "ratio_init": sltp["ratio_init"],
                "ratio_final": sltp["ratio_final"],
                "iters_run": sltp["iters_run"],
                "final_r": sltp["final_r"],
                "stop_reason": sltp["stop_reason"],
            },
            "exact_oracle": ora,
            "kkt": kkt,
            "near_active_gaps": gaps,
            "qualifies_target": qual_ok,
        }
        attempts.append(rec)
        attempt_coords[f"t_{t_val:g}"] = {
            "pts_init": P_start.tolist(),
            "pts_final": P_pol.tolist(),
        }
        if qual_ok:
            # Maximize exact c_n, tie-break by smallest t_init (`R1`)
            qualifying.append((ora["c_n_ratio_exact"], -t_val, idx_t, P_pol, rec))

    if not qualifying:
        # Still run diagnostic Stage 1/2/3 on highest-c_n strictly separated polished attempt
        sep_attempts = [(i, a) for i, a in enumerate(attempts) if a["exact_oracle"]["strictly_unit_separated_exact"]]
        best_diag = None
        if sep_attempts:
            best_i, best_a = max(sep_attempts, key=lambda ia: (ia[1]["exact_oracle"]["c_n_ratio_exact"], -ia[1]["t_init"]))
            best_t_key = f"t_{best_a['t_init']:g}"
            P_diag = np.array(attempt_coords[best_t_key]["pts_final"], dtype=np.float64)
            aud_d, wit_d = audit_packing_c19(P_diag, tol=1e-9, force_brute_force_at_cert=True)
            f3_d, f3_pay_d = run_f3_second_order_audit(P_diag, tol=1e-9, a_bound=2.0)
            best_diag = {
                "selected_diagnostic_t_init": best_a["t_init"],
                "audit": aud_d,
                "f3_second_order": f3_d,
            }
            attempt_coords["diagnostic_witness"] = {"audit_witness": wit_d, "f3_witness": f3_pay_d}
        return {
            "label": label,
            "n": n,
            "classification": "polish_failed_target",
            "selected_t_init": None,
            "attempts": attempts,
            "post_collision_audit": None,
            "post_collision_f3": None,
            "non_qualifying_diagnostic": best_diag,
        }, attempt_coords

    qualifying.sort(key=lambda tup: (tup[0], tup[1]), reverse=True)
    _, _, _, P_sel, rec_sel = qualifying[0]

    aud, wit_aud = audit_packing_c19(P_sel, tol=1e-9, force_brute_force_at_cert=True)
    f3_res, f3_pay = run_f3_second_order_audit(P_sel, tol=1e-9, a_bound=2.0)
    attempt_coords["selected_witness"] = {"audit_witness": wit_aud, "f3_witness": f3_pay}

    # Exact 5-way mutually exclusive & exhaustive classification (Spec §4.3):
    n_ep_rob = aud.get("stage2", {}).get("n_E_plus_robust", 0)
    nullity_rob = aud.get("stage3_svd_robust", {}).get("nullity_bilateral", 0)
    kap = float(f3_res.get("kappa_best", 0.0))
    q_pair = f3_res.get("qualifying_pair")

    if n_ep_rob > 0:
        cls = "converted_to_first_order_flex"
    elif nullity_rob > 0 and kap > 1e-7 and q_pair is not None:
        cls = "second_order_descent_persists"
    elif (nullity_rob == 0) or (kap <= 1e-7):
        cls = "second_order_rigid_or_jammed"
    else:
        cls = "inconclusive_sub_threshold"

    return {
        "label": label,
        "n": n,
        "classification": cls,
        "selected_t_init": rec_sel["t_init"],
        "selected_c_n_exact": rec_sel["exact_oracle"]["c_n_ratio_exact"],
        "delta_c_n_vs_archived": rec_sel["exact_oracle"]["c_n_ratio_exact"] - b2_1_res["c_n_ratio_exact"],
        "attempts": attempts,
        "post_collision_audit": aud,
        "post_collision_f3": f3_res,
    }, attempt_coords


def run_step_b3_1057_diagnostic(pts: np.ndarray, seed_label: str) -> Dict[str, Any]:
    """Spec §4.4: Rescaled Stage-2 boxes `{1.0, 5.0, 10.0}` x 3 HiGHS methods on `n = 1057`."""
    graph = build_active_graph(pts, tol=1e-9)
    s1 = run_stage1_v4(graph)
    if s1["status"] != "ok":
        return {"seed_label": seed_label, "stage1_status": s1["status"], "matrix": []}

    subfw = extract_subframework(graph, s1["S1"])
    k = len(subfw["s1"])
    edges = subfw["edges"]
    m = len(edges)
    neg_G = build_neg_G_sparse(k, edges)
    S_all = sparse.eye(m, format="csc")
    A_ub = sparse.hstack([neg_G, S_all], format="csc")
    b_ub = np.zeros(m, dtype=float)
    c_obj = np.zeros(2 * k + m, dtype=float)
    c_obj[2 * k :] = -1.0

    matrix: List[Dict[str, Any]] = []
    first_ok_box: Optional[float] = None
    for box_B in [1.0, 5.0, 10.0]:
        bounds = [(-box_B, box_B)] * (2 * k) + [(0.0, 1.0)] * m
        for label, method, opts in [
            ("highs-ds", "highs-ds", {"time_limit": LP_TIME_LIMIT}),
            ("highs-ipm", "highs-ipm", {"time_limit": LP_TIME_LIMIT}),
            ("highs-ds-nopresolve", "highs-ds", {"presolve": False, "time_limit": LP_TIME_LIMIT}),
        ]:
            t0 = time.time()
            try:
                res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method=method, options=opts)
                st = int(res.status)
                succ = bool(res.success and res.x is not None)
                primal_viol = None
                n_pos = None
                obj_val = None
                if succ:
                    if first_ok_box is None:
                        first_ok_box = box_B
                    v_sol = res.x[: 2 * k]
                    sig = res.x[2 * k :]
                    primal_viol = float(np.max(np.maximum(0.0, (A_ub @ res.x) - b_ub)))
                    n_pos = int(np.sum(sig > 1e-6))
                    obj_val = float(np.sum(sig))
                matrix.append({
                    "box_B": box_B,
                    "method": label,
                    "status": st,
                    "success": succ,
                    "message": str(res.message),
                    "elapsed_sec": time.time() - t0,
                    "sum_sigma": obj_val,
                    "n_sigma_gt_1e6": n_pos,
                    "max_primal_viol": primal_viol,
                })
            except Exception as exc:
                matrix.append({
                    "box_B": box_B,
                    "method": label,
                    "status": None,
                    "success": False,
                    "message": repr(exc),
                    "elapsed_sec": time.time() - t0,
                })

    resolved_audit = None
    if first_ok_box is not None:
        s2_res = run_stage2_raw_and_robust(subfw, box_B=first_ok_box, tau_sigma=1e-6, robust_min=ROBUST_SLACK_MIN)
        resolved_audit = {
            "box_B": first_ok_box,
            "stage2": {k2: v2 for k2, v2 in s2_res.items() if k2 not in ("E_plus_raw", "E_plus_robust")},
        }
        if s2_res["status"] == "ok" and s2_res["robust_status"] == "ok" and s2_res["n_E_plus_robust"] > 0:
            wit = extract_full_n_lifted_witness(pts, graph, subfw, s2_res["E_plus_robust"])
            cert = certify_linear_witness_exact(pts, graph, wit.get("v_full"), force_brute_force_at_cert=True)
            resolved_audit["collective_cert"] = cert
    r0_cert, _ = certify_round0_rattler_exact(pts, graph, s1, force_brute_force_at_cert=True)

    return {
        "seed_label": seed_label,
        "n": len(pts),
        "n_S1": k,
        "n_stage1_rattlers": s1["n_stage1_rattlers"],
        "n_round0_rattlers": s1["n_round0_rattlers"],
        "round0_rattler_cert": r0_cert,
        "any_box_resolved": first_ok_box is not None,
        "first_ok_box": first_ok_box,
        "matrix": matrix,
        "resolved_stage2": resolved_audit,
    }


# ---------------------------------------------------------------------------
# Gate A & Gate C evaluation (Spec §3.2, §5)
# ---------------------------------------------------------------------------

def evaluate_gate_a(
    part_a_runs: List[Dict[str, Any]],
    a2_baselines: Dict[int, float],
) -> Dict[str, Any]:
    by_n: Dict[int, List[Dict[str, Any]]] = {n: [] for n in N_CONFIRM}
    for r in part_a_runs:
        by_n[r["n"]].append(r)

    per_n: Dict[int, Dict[str, Any]] = {}
    for n in N_CONFIRM:
        runs = by_n[n]
        kkt_runs = [r for r in runs if r["kkt"]["kkt_certified"]]
        no_t1_kkt = [r for r in kkt_runs if r["topology"] != "T1"]
        winner = max(kkt_runs, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"]) if kkt_runs else None
        winner_no_t1 = max(no_t1_kkt, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"]) if no_t1_kkt else None

        by_topo: Dict[str, Optional[float]] = {}
        for t in ("T1", "T2", "T3", "T4"):
            tr = [r for r in kkt_runs if r["topology"] == t]
            by_topo[t] = max(r["exact_oracle"]["c_n_ratio_exact"] for r in tr) if tr else None

        per_n[n] = {
            "n": n,
            "c_n_A2": a2_baselines[n],
            "n_runs": len(runs),
            "n_kkt_certified": len(kkt_runs),
            "n_unknown_runs": len(runs) - len(kkt_runs),
            "c_max": winner["exact_oracle"]["c_n_ratio_exact"] if winner else None,
            "winner_seed_id": winner["seed_id"] if winner else None,
            "winner_seed_label": winner["seed_label"] if winner else None,
            "winner_topology": winner["topology"] if winner else None,
            "c_max_no_T1": winner_no_t1["exact_oracle"]["c_n_ratio_exact"] if winner_no_t1 else None,
            "winner_no_T1_label": winner_no_t1["seed_label"] if winner_no_t1 else None,
            "c_max_by_topology": by_topo,
        }

    all_have_kkt = all(per_n[n]["c_max"] is not None for n in N_CONFIRM)
    if not all_have_kkt:
        return {
            "outcome": "Gate A-Inconclusive",
            "epistemic_label": "[E]",
            "reason": "At least one N_confirm integer had zero kkt_certified runs",
            "per_n": {str(k): v for k, v in per_n.items()},
        }

    c_bar_cliff_hi = (per_n[517]["c_max"] + per_n[704]["c_max"] + per_n[928]["c_max"]) / 3.0
    c_bar_hi = (per_n[690]["c_max"] + per_n[704]["c_max"] + per_n[913]["c_max"] + per_n[928]["c_max"]) / 4.0
    pair_diffs = [per_n[pk]["c_max"] - per_n[cl]["c_max"] for pk, cl in N_CONFIRM_PAIRS]
    delta_c_pair = sum(pair_diffs) / len(pair_diffs)

    a2_diffs = [a2_baselines[pk] - a2_baselines[cl] for pk, cl in N_CONFIRM_PAIRS]
    delta_c_A2 = sum(a2_diffs) / len(a2_diffs)
    ratio_to_A2 = delta_c_pair / delta_c_A2 if delta_c_A2 != 0.0 else None

    if all(per_n[n]["c_max_no_T1"] is not None for n in N_CONFIRM):
        no_t1_diffs = [per_n[pk]["c_max_no_T1"] - per_n[cl]["c_max_no_T1"] for pk, cl in N_CONFIRM_PAIRS]
        delta_c_pair_no_T1 = sum(no_t1_diffs) / len(no_t1_diffs)
    else:
        no_t1_diffs = None
        delta_c_pair_no_T1 = None

    # Exact ordered decision rules (Spec §3.2)
    if c_bar_cliff_hi >= 0.28:
        outcome = "Gate A-H2-CliffBreak"
    elif delta_c_pair >= 0.06:
        outcome = "Gate A-ShellPersist"
    elif abs(delta_c_pair) < 0.04 and c_bar_hi < 0.32:
        outcome = "Gate A-H3"
    else:
        outcome = "Gate A-Inconclusive"

    return {
        "outcome": outcome,
        "epistemic_label": "[E]",
        "c_bar_cliff_hi": c_bar_cliff_hi,
        "c_bar_hi": c_bar_hi,
        "delta_c_pair": delta_c_pair,
        "pair_diffs": [
            {"peak": pk, "cliff": cl, "delta_c": d, "delta_c_A2": d_a2}
            for (pk, cl), d, d_a2 in zip(N_CONFIRM_PAIRS, pair_diffs, a2_diffs)
        ],
        "sensitivity_C1": {
            "delta_c_pair_no_T1": delta_c_pair_no_T1,
            "no_T1_pair_diffs": no_t1_diffs,
            "delta_c_A2": delta_c_A2,
            "ratio_delta_c_pair_to_A2": ratio_to_A2,
        },
        "per_n": {str(k): v for k, v in per_n.items()},
    }


def evaluate_gate_c(part_a_runs: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Spec §5 Gate C evaluated strictly on `N_confirm` 160 equal-budget runs using `jammed_robust`."""
    by_n: Dict[int, List[Dict[str, Any]]] = {n: [] for n in N_CONFIRM}
    for r in part_a_runs:
        by_n[r["n"]].append(r)

    winners: Dict[int, Optional[Dict[str, Any]]] = {}
    for n in N_CONFIRM:
        kkt_runs = [r for r in by_n[n] if r["kkt"]["kkt_certified"]]
        winners[n] = max(kkt_runs, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"]) if kkt_runs else None

    all_have_kkt = all(winners[n] is not None for n in N_CONFIRM)
    jammed_rob_runs = [r for r in part_a_runs if r["audit"]["jammed_robust"]]
    jammed_raw_runs = [r for r in part_a_runs if r["audit"]["jammed_raw"]]

    h1_alerts: List[Dict[str, Any]] = []
    jammed_rob_table: List[Dict[str, Any]] = []
    min_penalty_rob: Optional[float] = None

    for r in jammed_rob_runs:
        n = r["n"]
        w = winners[n]
        c_max = w["exact_oracle"]["c_n_ratio_exact"] if w else None
        c_jam = r["exact_oracle"]["c_n_ratio_exact"]
        penalty = (c_max - c_jam) if c_max is not None else None
        row = {
            "n": n,
            "seed_id": r["seed_id"],
            "seed_label": r["seed_label"],
            "kkt_certified": r["kkt"]["kkt_certified"],
            "c_jam": c_jam,
            "c_max": c_max,
            "penalty": penalty,
            "jammed_raw": r["audit"]["jammed_raw"],
        }
        jammed_rob_table.append(row)
        if penalty is not None:
            if min_penalty_rob is None or penalty < min_penalty_rob:
                min_penalty_rob = penalty
        if r["kkt"]["kkt_certified"] and c_max is not None and c_jam >= c_max - 1e-5:
            h1_alerts.append(row)

    winner_certs: List[Dict[str, Any]] = []
    n_coll_w = 0
    n_r0_w = 0
    n_any_w = 0
    for n in N_CONFIRM:
        w = winners[n]
        if w is None:
            continue
        aud = w["audit"]
        if aud["certified_collective_release"]:
            n_coll_w += 1
        if aud["certified_round0_rattler_release"]:
            n_r0_w += 1
        if aud["certified_any_full_n_release"]:
            n_any_w += 1
        winner_certs.append({
            "n": n,
            "seed_label": w["seed_label"],
            "c_max": w["exact_oracle"]["c_n_ratio_exact"],
            "n_rattlers": aud["stage1"]["n_stage1_rattlers"],
            "n_round0_rattlers": aud["stage1"]["n_round0_rattlers"],
            "n_E_plus_raw": aud.get("stage2", {}).get("n_E_plus_raw"),
            "n_E_plus_robust": aud.get("stage2", {}).get("n_E_plus_robust"),
            "nullity_robust": aud.get("stage3_svd_robust", {}).get("nullity_bilateral"),
            "certified_collective_release": aud["certified_collective_release"],
            "certified_round0_rattler_release": aud["certified_round0_rattler_release"],
            "certified_any_full_n_release": aud["certified_any_full_n_release"],
        })

    if len(h1_alerts) >= 1:
        outcome = "Gate C-H1-Alert"
    elif (
        all_have_kkt
        and (n_any_w == len(N_CONFIRM))
        and all((row["penalty"] is not None and row["penalty"] >= 0.08) for row in jammed_rob_table)
    ):
        outcome = "Gate C-H4-Penalty"
    else:
        outcome = "Gate C-Inconclusive"

    return {
        "outcome": outcome,
        "epistemic_label": "[E]",
        "n_confirm_runs_total": len(part_a_runs),
        "n_jammed_robust": len(jammed_rob_runs),
        "n_jammed_raw": len(jammed_raw_runs),
        "n_h1_alerts": len(h1_alerts),
        "min_penalty_among_jammed_robust": min_penalty_rob,
        "n_winners_total": len(winner_certs),
        "n_collective_certified_winners": n_coll_w,
        "n_round0_certified_winners": n_r0_w,
        "n_any_release_certified_winners": n_any_w,
        "h1_alerts": h1_alerts,
        "jammed_robust_runs": jammed_rob_table,
        "winner_release_accounting": winner_certs,
    }


# ---------------------------------------------------------------------------
# Smoke test strictly on tiny exposed toy n = 19 (ZERO N_confirm exposure!)
# ---------------------------------------------------------------------------

def run_smoke_test() -> None:
    print("[C19 Smoke Test] Running strictly on toy n=19 (ZERO N_confirm touch)...", flush=True)
    n_toy = 19
    for s in SEED_TABLE:
        P0 = generate_seed(n_toy, s)
        assert P0.shape == (n_toy, 2), (s["seed_label"], P0.shape)
        iu, ju = pair_indices(n_toy)
        _, md, mx, _ = pairwise_d2_and_ratio(P0, iu, ju)
        assert md >= 1.0 - 1e-12, (s["seed_label"], md)
        print(f"  seed {s['seed_id']:2d} ({s['seed_label']:20s}): min_d={md:.6f} max_d={mx:.6f}", flush=True)

    # Test full pipeline on 2 toy seeds (0 and 4)
    for sid in (0, 4, 8, 12):
        res = _worker_part_a_run({"n": n_toy, "seed_spec": SEED_TABLE[sid]})
        print(
            f"  pipeline seed {sid:2d}: c_n={res['exact_oracle']['c_n_ratio_exact']:.5f} "
            f"kkt={res['kkt']['kkt_certified']} jam_rob={res['audit']['jammed_robust']} "
            f"cert_any={res['audit']['certified_any_full_n_release']}",
            flush=True,
        )
    print("[C19 Smoke Test] PASSED cleanly!", flush=True)


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def load_json(name: str) -> Any:
    return json.loads((RESULTS_DIR / name).read_text())


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke-test", action="store_true", help="Run tiny n=19 smoke test ONLY (never touches N_confirm)")
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_test()
        return

    t_start = time.time()
    print(f"[C19] Starting Cycle 19 Empirical Audit ({SPEC_ID}, workers={MAX_WORKERS})", flush=True)

    archive_payload: Dict[str, Any] = {
        "spec_id": SPEC_ID,
        "part_a_confirm": {},
        "part_b_step_b1_witnesses": {},
        "part_b_step_b2": {},
        "part_c_exposed": {},
    }

    # =========================================================================
    # PART A (and Primary Stratum of Part C): Unexposed N_confirm (10 x 16 = 160 runs)
    # =========================================================================
    print(f"[C19 Part A] Computing exact A2 baselines and running 160 N_confirm tasks...", flush=True)
    t_a = time.time()
    a2_baselines: Dict[int, float] = {}
    for n_val in N_CONFIRM:
        P_a2 = generate_seed(n_val, SEED_TABLE[0])
        ora_a2 = exact_fraction_oracle(P_a2, brute_force=True)
        a2_baselines[n_val] = ora_a2["c_n_ratio_exact"]

    part_a_tasks: List[Dict[str, Any]] = [
        {"n": n_val, "seed_spec": s} for n_val in N_CONFIRM for s in SEED_TABLE
    ]
    assert len(part_a_tasks) == 160

    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        part_a_raw = list(pool.map(_worker_part_a_run, part_a_tasks))

    # Mandatory brute-force all-pairs verification on EVERY per-n winner regardless of n (Spec §2.1)
    by_n_tmp: Dict[int, List[Dict[str, Any]]] = {n: [] for n in N_CONFIRM}
    for r in part_a_raw:
        by_n_tmp[r["n"]].append(r)
    for n_val, rlist in by_n_tmp.items():
        kkt_r = [r for r in rlist if r["kkt"]["kkt_certified"]]
        if kkt_r:
            w = max(kkt_r, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"])
            if not w["exact_oracle"]["brute_force_verified"]:
                P_w = np.array(w["pts_final"], dtype=np.float64)
                w["exact_oracle"] = exact_fraction_oracle(P_w, brute_force=True)
                w["kkt"] = certify_kkt_c19(P_w, w["exact_oracle"]["strictly_unit_separated_exact"], tol=1e-9)

    part_a_runs_slim: List[Dict[str, Any]] = []
    for r in part_a_raw:
        run_key = f"n{r['n']}_s{r['seed_id']:02d}_{r['seed_label']}"
        archive_payload["part_a_confirm"][run_key] = {
            "n": r["n"],
            "seed_id": r["seed_id"],
            "seed_label": r["seed_label"],
            "pts_init": r["pts_init"],
            "pts_final": r["pts_final"],
            "witness_payload": r["witness_payload"],
        }
        part_a_runs_slim.append({
            k: v for k, v in r.items() if k not in ("pts_init", "pts_final", "witness_payload")
        })

    gate_a = evaluate_gate_a(part_a_runs_slim, a2_baselines)
    gate_c = evaluate_gate_c(part_a_runs_slim)
    print(
        f"[C19 Part A] Complete in {time.time() - t_a:.1f}s | Gate A={gate_a['outcome']} | "
        f"Gate C={gate_c['outcome']} (jammed_robust={gate_c['n_jammed_robust']}, jammed_raw={gate_c['n_jammed_raw']})",
        flush=True,
    )

    # =========================================================================
    # PART B: Replication (B1, B2.1) + Unobserved [U]#8 Closure (B2.2) + 1057 (B3)
    # =========================================================================
    print("[C19 Part B] Loading committed Cycles 15-18 archives...", flush=True)
    t_b = time.time()
    c15 = load_json("cycle15_sltp_pilot.json")
    c16 = load_json("cycle16_h5_scaling.json")
    c18 = load_json("cycle18_h5_h4_audit.json")
    p506 = load_json("cycle18_c16_506_kick2_polished.json")

    b1_entries: List[Dict[str, Any]] = []
    # 71 Tier-A KKT runs
    tier_a_raw: List[Dict[str, Any]] = []
    for idx, r in enumerate(c15["runs"]):
        if bool(r["kkt"]["kkt_certified"]) and bool(r["exact_oracle"]["strictly_unit_separated"]):
            tier_a_raw.append({
                "key": f"c15_idx{idx}_n{r['n']}_{r['seed_label']}",
                "group": "tier_a",
                "source_file": "cycle15_sltp_pilot.json",
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "pts": r["pts"],
            })
    for idx, r in enumerate(c16["runs"]):
        if bool(r["kkt"]["kkt_certified"]) and bool(r["exact_oracle"]["strictly_unit_separated"]):
            tier_a_raw.append({
                "key": f"c16_idx{idx}_n{r['n']}_{r['seed_label']}",
                "group": "tier_a",
                "source_file": "cycle16_h5_scaling.json",
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "pts": r["pts"],
            })
    assert len(tier_a_raw) == 71, f"Expected 71 Tier-A runs, got {len(tier_a_raw)}"

    ta_winners: Dict[Tuple[str, int], Dict[str, Any]] = {}
    for e in tier_a_raw:
        k_fn = (e["source_file"], e["n"])
        if k_fn not in ta_winners or e["c_n"] > ta_winners[k_fn]["c_n"]:
            ta_winners[k_fn] = e
    for e in tier_a_raw:
        e["is_winner"] = ta_winners[(e["source_file"], e["n"])] is e
        b1_entries.append(e)

    # Archived polished 506 kick_2
    b1_entries.append({
        "key": "c18_506_kick2_polished",
        "group": "polished_506",
        "source_file": "cycle18_c16_506_kick2_polished.json",
        "n": int(p506["n"]),
        "seed_label": "kick_2_polished",
        "is_winner": True,
        "pts": p506["coords"],
    })

    # All 18 Part-3B winners from cycle18_h5_h4_audit.json
    p3b_by_n: Dict[int, List[Dict[str, Any]]] = {}
    for r in c18["part3b_h4"]["runs"]:
        p3b_by_n.setdefault(int(r["n"]), []).append(r)
    assert len(p3b_by_n) == 18
    for n_val in sorted(p3b_by_n.keys()):
        elig = [
            r for r in p3b_by_n[n_val]
            if (not r["is_control"])
            and r["exact_oracle"]["strictly_unit_separated"]
            and r["kkt"]["kkt_certified"]
        ]
        w = max(elig, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"])
        b1_entries.append({
            "key": f"c18_part3b_winner_n{n_val}_{w['seed_label']}",
            "group": "part3b_winner",
            "source_file": "cycle18_h5_h4_audit.json",
            "n": n_val,
            "seed_label": w["seed_label"],
            "is_winner": True,
            "pts": w["pts"],
        })

    print(f"[C19 Part B1] Re-auditing {len(b1_entries)} archived runs (71 Tier-A + 506 + 18 Part-3B)...", flush=True)
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        b1_raw = list(pool.map(_worker_part_b1_audit, b1_entries))

    b1_rows: List[Dict[str, Any]] = []
    for r in b1_raw:
        if r["witness_payload"]:
            archive_payload["part_b_step_b1_witnesses"][r["key"]] = r["witness_payload"]
        b1_rows.append({k: v for k, v in r.items() if k != "witness_payload"})

    def _b1_group_summary(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
        return {
            "n_total": len(rows),
            "n_stage2_ok": sum(1 for r in rows if r["audit"].get("stage2", {}).get("status") == "ok"),
            "n_E_plus_raw_pos": sum(1 for r in rows if r["audit"].get("stage2", {}).get("n_E_plus_raw", 0) > 0),
            "n_E_plus_robust_pos": sum(1 for r in rows if r["audit"].get("stage2", {}).get("n_E_plus_robust", 0) > 0),
            "n_jammed_raw": sum(1 for r in rows if r["audit"]["jammed_raw"]),
            "n_jammed_robust": sum(1 for r in rows if r["audit"]["jammed_robust"]),
            "n_certified_collective": sum(1 for r in rows if r["audit"]["certified_collective_release"]),
            "n_certified_round0": sum(1 for r in rows if r["audit"]["certified_round0_rattler_release"]),
            "n_certified_any": sum(1 for r in rows if r["audit"]["certified_any_full_n_release"]),
        }

    b1_summary = {
        "epistemic_label": "[V] pre_documented_replication",
        "tier_a_all_71": _b1_group_summary([r for r in b1_rows if r["group"] == "tier_a"]),
        "tier_a_winners_9": _b1_group_summary([r for r in b1_rows if r["group"] == "tier_a" and r["is_winner"]]),
        "polished_506": _b1_group_summary([r for r in b1_rows if r["group"] == "polished_506"]),
        "part3b_winners_18": _b1_group_summary([r for r in b1_rows if r["group"] == "part3b_winner"]),
        "part3b_non91_winners_17": _b1_group_summary([r for r in b1_rows if r["group"] == "part3b_winner" and r["n"] != 91]),
    }

    # Step B2.1 & B2.2: C15 n=217 a2_reul3_1 and C16 n=697 a2_disk_02
    print("[C19 Part B2] Running Step B2.1 (replication) & Step B2.2 (unobserved [U]#8 closure)...", flush=True)
    pts_217 = np.array(
        next(r["pts"] for r in c15["runs"] if int(r["n"]) == 217 and r["seed_label"] == "a2_reul3_1"),
        dtype=np.float64,
    )
    pts_697 = np.array(
        next(r["pts"] for r in c16["runs"] if int(r["n"]) == 697 and r["seed_label"] == "a2_disk_02"),
        dtype=np.float64,
    )

    b2_1_217, b2_1_217_pay = run_f3_second_order_audit(pts_217, tol=1e-9, a_bound=2.0)
    b2_1_697, b2_1_697_pay = run_f3_second_order_audit(pts_697, tol=1e-9, a_bound=2.0)
    b2_2_217, b2_2_217_coords = _run_step_b2_2_single(
        "C15_n217_a2_reul3_1", pts_217, b2_1_217, b2_1_217_pay, [1e-3, 2e-3, 5e-3], r_init=1e-3
    )
    b2_2_697, b2_2_697_coords = _run_step_b2_2_single(
        "C16_n697_a2_disk_02", pts_697, b2_1_697, b2_1_697_pay, [0.0, 1e-5], r_init=1e-4
    )
    archive_payload["part_b_step_b2"] = {
        "b2_1_217_witness": b2_1_217_pay,
        "b2_1_697_witness": b2_1_697_pay,
        "b2_2_217_coords": b2_2_217_coords,
        "b2_2_697_coords": b2_2_697_coords,
    }
    print(
        f"[C19 Part B2] 217 cls={b2_2_217['classification']} | 697 cls={b2_2_697['classification']}",
        flush=True,
    )

    # Step B3: n = 1057 status-4 box rescaling diagnostic
    print("[C19 Part B3] Running Step B3 (n=1057 status-4 rescaled box diagnostic)...", flush=True)
    pts_1057_06 = np.array(
        next(r["pts"] for r in c16["runs"] if int(r["n"]) == 1057 and r["seed_label"] == "a2_disk_06"),
        dtype=np.float64,
    )
    pts_1057_15 = np.array(
        next(r["pts"] for r in c16["runs"] if int(r["n"]) == 1057 and r["seed_label"] == "a2_reul3_15"),
        dtype=np.float64,
    )
    b3_06 = run_step_b3_1057_diagnostic(pts_1057_06, "a2_disk_06")
    b3_15 = run_step_b3_1057_diagnostic(pts_1057_15, "a2_reul3_15")
    print(
        f"[C19 Part B] Complete in {time.time() - t_b:.1f}s | 1057 resolved: "
        f"disk_06={b3_06['any_box_resolved']}, reul3_15={b3_15['any_box_resolved']}",
        flush=True,
    )

    # =========================================================================
    # PART C Separate Exposed Descriptive Stratum (8 runs on [103, 127, 169, 217])
    # =========================================================================
    print(f"[C19 Part C Exposed] Running 8 separate descriptive origin runs on {PART_C_EXPOSED_NS}...", flush=True)
    t_ce = time.time()
    exposed_tasks = [
        {"n": n_val, "seed_spec": SEED_TABLE[sid]}
        for n_val in PART_C_EXPOSED_NS
        for sid in (0, 3)
    ]
    assert len(exposed_tasks) == 8
    with ProcessPoolExecutor(max_workers=min(8, MAX_WORKERS)) as pool:
        exposed_raw = list(pool.map(_worker_part_a_run, exposed_tasks))

    exposed_runs_slim: List[Dict[str, Any]] = []
    for r in exposed_raw:
        rk = f"exp_n{r['n']}_s{r['seed_id']:02d}_{r['seed_label']}"
        archive_payload["part_c_exposed"][rk] = {
            "n": r["n"],
            "seed_id": r["seed_id"],
            "seed_label": r["seed_label"],
            "pts_init": r["pts_init"],
            "pts_final": r["pts_final"],
            "witness_payload": r["witness_payload"],
        }
        exposed_runs_slim.append({
            k: v for k, v in r.items() if k not in ("pts_init", "pts_final", "witness_payload")
        })
    print(f"[C19 Part C Exposed] Complete in {time.time() - t_ce:.1f}s", flush=True)

    # Write gzipped coordinates & witnesses archive first so its SHA-256 is recorded in main JSON (`C9`)
    OUT_ARCHIVE_GZ.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(OUT_ARCHIVE_GZ, "wt", encoding="utf-8") as gz_f:
        json.dump(archive_payload, gz_f)
    archive_sha = sha256_file(OUT_ARCHIVE_GZ)

    main_payload: Dict[str, Any] = {
        "metadata": {
            "spec_id": SPEC_ID,
            "spec_path": str(SPEC_PATH.relative_to(ROOT)),
            "spec_sha256": sha256_file(SPEC_PATH),
            "script_path": str(pathlib.Path(__file__).resolve().relative_to(ROOT)),
            "script_sha256": sha256_file(pathlib.Path(__file__).resolve()),
            "archive_path": str(OUT_ARCHIVE_GZ.relative_to(ROOT)),
            "archive_sha256": archive_sha,
            "confirm_peeks": 1,
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "elapsed_total_sec": time.time() - t_start,
            "max_workers": MAX_WORKERS,
            "python_version": sys.version,
        },
        "part_a_peak_cliff": {
            "N_confirm_pairs": N_CONFIRM_PAIRS,
            "a2_baselines_exact": {str(k): v for k, v in a2_baselines.items()},
            "gate_a_verdict": gate_a,
            "runs": part_a_runs_slim,
        },
        "part_b_replication_and_u8": {
            "step_b1_replication": {
                "summary": b1_summary,
                "rows": b1_rows,
            },
            "step_b2_1_replication": {
                "epistemic_label": "[V] pre_documented_replication",
                "C15_n217_a2_reul3_1": b2_1_217,
                "C16_n697_a2_disk_02": b2_1_697,
            },
            "step_b2_2_u8_closure": {
                "epistemic_label": "[V]/[E] unobserved_confirmatory_local_minimum_audit",
                "C15_n217_a2_reul3_1": b2_2_217,
                "C16_n697_a2_disk_02": b2_2_697,
            },
            "step_b3_1057_status4_diagnostic": {
                "epistemic_label": "[E] unobserved_diagnostic",
                "C16_n1057_a2_disk_06": b3_06,
                "C16_n1057_a2_reul3_15": b3_15,
            },
        },
        "part_c_jamming": {
            "primary_gate_c_verdict": gate_c,
            "separate_exposed_descriptive_stratum": {
                "epistemic_label": "[E] disclosed_exposed_not_pooled_in_gate_c",
                "ns": PART_C_EXPOSED_NS,
                "runs": exposed_runs_slim,
            },
        },
    }

    OUT_JSON.write_text(json.dumps(main_payload, indent=2))
    print(
        f"\n[C19] Saved {OUT_JSON} ({OUT_JSON.stat().st_size / 1e6:.2f} MB) + "
        f"{OUT_ARCHIVE_GZ} ({OUT_ARCHIVE_GZ.stat().st_size / 1e6:.2f} MB, sha256={archive_sha[:12]}...) "
        f"in {time.time() - t_start:.1f}s",
        flush=True,
    )
    print(f"[C19] Gate A: {gate_a['outcome']} | c_cliff_hi={gate_a.get('c_bar_cliff_hi')} | delta_pair={gate_a.get('delta_c_pair')}", flush=True)
    print(f"[C19] Gate C: {gate_c['outcome']} | jam_rob={gate_c['n_jammed_robust']} | jam_raw={gate_c['n_jammed_raw']}", flush=True)
    print(f"[C19] Step B2.2 [U]#8: 217={b2_2_217['classification']} | 697={b2_2_697['classification']}", flush=True)


if __name__ == "__main__":
    main()
