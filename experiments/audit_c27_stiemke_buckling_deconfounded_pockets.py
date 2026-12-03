#!/usr/bin/env python3
"""
Cycle 27 Track 27-2 — Stiemke-GN Resolution, 2-vs-2 Connelly Buckling Escapes,
De-Confounded Micro-Odd x Phase x Hull-Peel Factorial, Non-Self 1D Vacancy-Glide,
Normalized Exact-Integer Segment Oracle, & Approximate Relative Grain Quotients.

Spec ID: cycle27_stiemke_buckling_deconfounded_pockets_v6
Strictly adheres to:
  - Holdout firewall (confirm_peeks = 1; unconditional RuntimeError on N_CONFIRM;
    zero access to cycle19_witnesses_and_coords.json.gz)
  - 5-file SHA-256 pinned pre-open allowlist (symlink-checked; disabled in --smoke-test)
  - Zero-warning HiGHS policy (warnings.simplefilter("error"), narrow crossover filter)
  - Exact _mpi_ binary-tuple to Fraction directed interval decoding (mpmath.iv.dps = 100)
  - Exhaustive disjoint exact-Fraction decision gates (Gates 27A, 27B, 27C)
"""

from __future__ import annotations

import argparse
import contextlib
import gzip
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import time
import warnings
from collections import deque
from concurrent.futures import ProcessPoolExecutor, as_completed
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import mpmath as mp
import numpy as np
import scipy
from scipy import optimize, sparse, spatial
from scipy.optimize import OptimizeWarning

# ---------------------------------------------------------------------------
# 0. Global Warning Policy, Constants, Holdout Firewall & Allowlist
# ---------------------------------------------------------------------------

_HIGHS_CROSSOVER_REGEX = (
    r"^Unrecognized options detected: \{'run_crossover': 'off'\}\. "
    r"These will be passed to HiGHS verbatim\.$"
)
_UNEXPECTED_WARNINGS_CAPTURED = 0

warnings.simplefilter("error")

mp.mp.dps = 100
mp.iv.dps = 100

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
OUT_JSON = RESULTS_DIR / "cycle27_stiemke_buckling_deconfounded_pockets.json"
OUT_COORDS_GZ = RESULTS_DIR / "cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz"

SPEC_ID = "cycle27_stiemke_buckling_deconfounded_pockets_v6"
Q40: int = 1 << 40
Q85: int = 10**85
SQRT3: float = math.sqrt(3.0)
SQRT3_HALF: float = 0.5 * SQRT3
MOD_PRIMES: Tuple[int, int] = (10**9 + 7, 10**9 + 9)

N_CONFIRM: frozenset[int] = frozenset({247, 264, 364, 384, 499, 517, 690, 704, 913, 928})
SMOKE_ALLOWED_NS: frozenset[int] = frozenset({4, 5, 6, 7, 19, 37, 74, 91})

PINNED_ALLOWLIST: Dict[str, str] = {
    "experiments/results/cycle20_u8_highprec_coords.json.gz": (
        "daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080"
    ),
    "experiments/results/cycle23_converged_kkt_arch_coords.json.gz": (
        "8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb"
    ),
    "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz": (
        "7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37"
    ),
    "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz": (
        "e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b"
    ),
    "experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz": (
        "53dd3199a0c588f6d6e092286bead5f66a92e40e362f3a55291aae9101a034c9"
    ),
}

MEASURED_CONFIRM_FAILS: frozenset[str] = frozenset({
    "failed_eplus_empty",
    "failed_eplus_cap",
    "failed_zero_cables",
    "failed_stiemke_infeasible",
})
ALLOWED_GN_STATUSES: frozenset[str] = frozenset({
    "converged",
    "max_drops_exhausted",
    "empty_core",
    "diverged_guard",
})
ALLOWED_CONFIRM_STATUSES: frozenset[str] = (
    frozenset({"ok_below_1e7", "skipped_gn_not_converged"}) | MEASURED_CONFIRM_FAILS
)

ARM27A_TARGETS: List[Dict[str, Any]] = [
    {
        "cid": "217_c0",
        "role": "candidate",
        "file": "experiments/results/cycle20_u8_highprec_coords.json.gz",
        "path": ["C15_n217_a2_reul3_1"],
        "n": 217,
        "fmt": "c20_q85",
    },
    {
        "cid": "506_c22win",
        "role": "candidate",
        "file": "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        "path": ["certificates", "arm2a_n506_c22win_q40"],
        "n": 506,
        "fmt": "c23_q40",
    },
    {
        "cid": "506_freshwin",
        "role": "candidate",
        "file": "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        "path": ["certificates", "arm2b_n506_fresh_winner_q40"],
        "n": 506,
        "fmt": "c23_q40",
    },
    {
        "cid": "697_c22win",
        "role": "neg_stationarity_control",
        "file": "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        "path": ["certificates", "arm2a_n697_c22win_q40"],
        "n": 697,
        "fmt": "c23_q40",
    },
    {
        "cid": "c25_winner_697",
        "role": "candidate",
        "file": "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz",
        "path": ["certificates", "25B_winner_n697_q40"],
        "n": 697,
        "fmt": "c25_str",
    },
    {
        "cid": "26C_n1165",
        "role": "candidate",
        "file": "experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz",
        "path": ["certificates", "26C_winner_n1165_q40"],
        "n": 1165,
        "fmt": "c25_str",
    },
    {
        "cid": "26C_n1395",
        "role": "candidate",
        "file": "experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz",
        "path": ["certificates", "26C_winner_n1395_q40"],
        "n": 1395,
        "fmt": "c25_str",
    },
    {
        "cid": "1483_uncon_c24win",
        "role": "candidate",
        "file": "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz",
        "path": ["certificates", "24A_bkl_1483_d6_c22win_ctrl_nokick"],
        "n": 1483,
        "fmt": "c24_str",
    },
    {
        "cid": "c25_winner_1573",
        "role": "candidate",
        "file": "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz",
        "path": ["certificates", "25B_winner_n1573_q40"],
        "n": 1573,
        "fmt": "c25_str",
    },
    {
        "cid": "26C_n1573",
        "role": "candidate",
        "file": "experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz",
        "path": ["certificates", "26C_winner_n1573_q40"],
        "n": 1573,
        "fmt": "c25_str",
    },
]

ARM27B_SIZES: Tuple[int, ...] = (697, 1165, 1395, 1573)
CENTER_UV30_BY_N: Dict[int, Tuple[int, int]] = {
    697: (0, 4),
    1165: (0, 10),
    1395: (0, 12),
    1573: (0, 8),
}
ARM27B_CELLS: Tuple[str, ...] = (
    "ctrl_peel10_s2_bow004",
    "ctrl_peel18_b3_000",
    "micro3_h025_pi6",
    "micro3_h050_pi6",
    "micro3_h075_pi6",
    "micro3_h100_pi6",
    "micro3_h025_pi12",
    "micro3_h050_pi12",
)
ARM27B_ODD_PI6_CELLS: Tuple[str, ...] = (
    "micro3_h025_pi6",
    "micro3_h050_pi6",
    "micro3_h075_pi6",
    "micro3_h100_pi6",
)
ARM27B_GENTLE_CELLS: Tuple[str, ...] = (
    "ctrl_peel18_b3_000",
    "micro3_h025_pi6",
    "micro3_h050_pi6",
    "micro3_h075_pi6",
    "micro3_h100_pi6",
    "micro3_h050_pi12",
)

ARM27C_BASES: List[Dict[str, Any]] = [
    {
        "bname": "217_c0",
        "file": "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz",
        "path": ["certificates", "25A_base_217_c0"],
        "n": 217,
        "fmt": "c25_str",
        "n_sites": 3,
    },
    {
        "bname": "506_freshwin",
        "file": "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz",
        "path": ["certificates", "25A_base_506_freshwin"],
        "n": 506,
        "fmt": "c25_str",
        "n_sites": 4,
    },
]

_SMOKE_MODE: bool = False
_TRACKED_INPUTS_READ: Dict[str, str] = {}


def guard_not_confirm(n: int, context: str = "") -> None:
    """Unconditional holdout guard (never uses assert; survives python -O)."""
    if type(n) is bool or not isinstance(n, (int, np.integer)):
        raise TypeError(f"Invalid size type {type(n).__name__} in {context}")
    ni = int(n)
    if ni in N_CONFIRM:
        raise RuntimeError(f"Holdout size {ni} forbidden ({context})")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_array(arr: np.ndarray) -> str:
    a = np.ascontiguousarray(arr, dtype="<f8")
    return hashlib.sha256(a.tobytes()).hexdigest()


def deterministic_seed(*parts: Any) -> int:
    payload = "|".join(map(str, parts)).encode("utf-8")
    digest = hashlib.sha256(payload).digest()[:8]
    return int.from_bytes(digest, "little") % (2**32)


def parse_exact_int_scale(q_raw: Any) -> int:
    """Parse integer or exact scientific-notation scale (e.g. '1e85') without float."""
    if type(q_raw) is int:
        if q_raw <= 0:
            raise ValueError(f"Non-positive integer scale Q={q_raw}")
        return q_raw
    if isinstance(q_raw, str):
        d = Decimal(q_raw.strip())
        if not d.is_finite() or d <= 0 or d != d.to_integral_value():
            raise ValueError(f"Invalid scale string Q={q_raw!r}")
        return int(d)
    raise ValueError(f"Unsupported scale type: {type(q_raw).__name__}")


def _validate_and_read_tracked_impl(
    rel_path: str,
    allowlist: Dict[str, str],
    base_root: Path,
    smoke_flag: bool,
    record_read: bool,
) -> bytes:
    """Private symlink-free allowlist validator used by strict production open_tracked and ST-1."""
    if smoke_flag:
        raise PermissionError(f"SMOKE FIREWALL: open_tracked('{rel_path}') forbidden in --smoke-test")
    if rel_path not in allowlist:
        raise PermissionError(f"ALLOWLIST FIREWALL: '{rel_path}' is not in pinned allowlist")
    full_path = base_root / rel_path
    if full_path.is_symlink():
        raise PermissionError(f"SYMLINK FIREWALL: '{rel_path}' is a symlink")
    for parent in full_path.parents:
        if parent == base_root:
            break
        if parent.is_symlink():
            raise PermissionError(f"SYMLINK FIREWALL: ancestor '{parent}' is a symlink")
    if full_path.resolve() != full_path:
        raise PermissionError(f"CANONICAL PATH FIREWALL: '{full_path}' != resolve()")
    raw = full_path.read_bytes()
    digest = sha256_bytes(raw)
    expected = allowlist[rel_path]
    if digest != expected:
        raise ValueError(f"HASH MISMATCH for {rel_path}: got {digest}, expected {expected}")
    if record_read:
        _TRACKED_INPUTS_READ[rel_path] = digest
    return raw


def open_tracked(rel_path: str) -> bytes:
    """Strict production pre-open symlink-free allowlist firewall (non-injectable)."""
    return _validate_and_read_tracked_impl(
        rel_path=rel_path,
        allowlist=PINNED_ALLOWLIST,
        base_root=REPO_ROOT,
        smoke_flag=_SMOKE_MODE,
        record_read=True,
    )


def load_tracked_json(rel_path: str) -> Any:
    raw = open_tracked(rel_path)
    if rel_path.endswith(".gz"):
        return json.loads(gzip.decompress(raw).decode("utf-8"))
    return json.loads(raw.decode("utf-8"))


# ---------------------------------------------------------------------------
# 1. Exact Directed Interval Arithmetic (_mpi_ -> Fraction) & Comparators
# ---------------------------------------------------------------------------

@contextlib.contextmanager
def iv_workdps(dps: int = 100):
    old_iv = mp.iv.dps
    old_mp = mp.mp.dps
    mp.iv.dps = dps
    mp.mp.dps = dps
    try:
        yield
    finally:
        mp.iv.dps = old_iv
        mp.mp.dps = old_mp


def mpf_tuple_to_fraction(t: Tuple[int, int, int, int]) -> Fraction:
    """
    Decode raw mpmath binary tuple (sign, man, exp, bc) to exact Fraction with
    zero float() intermediate and explicit finite-tuple guard (man == 0 and exp != 0 -> ValueError).
    """
    if not isinstance(t, tuple) or len(t) != 4:
        raise ValueError(f"Malformed mpmath tuple: {t!r}")
    sign, man, exp, _bc = t
    m = int(man)
    e = int(exp)
    if m == 0:
        if e != 0:
            raise ValueError(f"Non-finite mpmath interval endpoint tuple: {t!r}")
        return Fraction(0, 1)
    if m < 0:
        raise ValueError(f"Negative mantissa in mpmath tuple: {t!r}")
    if e >= 0:
        val = Fraction(m, 1) * Fraction(1 << e, 1)
    else:
        val = Fraction(m, 1 << (-e))
    return -val if int(sign) != 0 else val


def mpi_to_frac_pair(iv_val: Any) -> Tuple[Fraction, Fraction]:
    """Extract directed exact Fraction endpoints [lo, hi] via iv_val._mpi_."""
    lo_t, hi_t = iv_val._mpi_
    flo = mpf_tuple_to_fraction(lo_t)
    fhi = mpf_tuple_to_fraction(hi_t)
    if flo > fhi:
        raise ValueError(f"Inverted interval endpoints: {flo} > {fhi}")
    return flo, fhi


def frac_to_str(fr: Fraction) -> str:
    return f"{fr.numerator}/{fr.denominator}"


def str_to_frac(s: str) -> Fraction:
    return Fraction(s)


def frac_to_dec_directed(fr: Fraction, direction: str, sig: int = 25) -> str:
    if direction == "d":
        rnd = ROUND_FLOOR
    elif direction == "u":
        rnd = ROUND_CEILING
    else:
        raise ValueError(f"Unknown rounding direction: {direction}")
    with localcontext() as ctx:
        ctx.prec = sig
        ctx.rounding = rnd
        d = Decimal(fr.numerator) / Decimal(fr.denominator)
    if d == 0 or Decimal("1e-12") <= abs(d) < Decimal("1e20"):
        return format(d, "f")
    return format(d, "e")


def frac_to_float_down(fr: Fraction) -> float:
    x = float(fr)
    if Fraction(x) > fr:
        x = math.nextafter(x, -math.inf)
    return x


def frac_to_float_up(fr: Fraction) -> float:
    x = float(fr)
    if Fraction(x) < fr:
        x = math.nextafter(x, math.inf)
    return x


def iv_cmp_gt(X: Tuple[Fraction, Fraction], Y: Tuple[Fraction, Fraction], delta: Fraction = Fraction(0)) -> str:
    """Total outward-interval comparator for strict X > Y + delta."""
    if X[0] > X[1] or Y[0] > Y[1]:
        raise ValueError("Invalid interval ordering in iv_cmp_gt")
    L = X[0] - Y[1]
    H = X[1] - Y[0]
    if L > delta:
        return "TRUE"
    if H <= delta:
        return "FALSE"
    return "STRADDLE"


def iv_cmp_ge_minus(X: Tuple[Fraction, Fraction], Y: Tuple[Fraction, Fraction], delta: Fraction = Fraction(0)) -> str:
    """Total outward-interval comparator for weak X >= Y - delta."""
    if X[0] > X[1] or Y[0] > Y[1]:
        raise ValueError("Invalid interval ordering in iv_cmp_ge_minus")
    L = X[0] - Y[1]
    H = X[1] - Y[0]
    if L >= -delta:
        return "TRUE"
    if H < -delta:
        return "FALSE"
    return "STRADDLE"


def iv_cmp_ge_scalar(X: Tuple[Fraction, Fraction], T: Fraction) -> str:
    """Total outward-interval comparator for scalar weak X >= T."""
    if X[0] > X[1]:
        raise ValueError("Invalid interval ordering in iv_cmp_ge_scalar")
    if X[0] >= T:
        return "TRUE"
    if X[1] < T:
        return "FALSE"
    return "STRADDLE"


def iv_median_3(ivs: Sequence[Tuple[Fraction, Fraction]]) -> Tuple[Fraction, Fraction]:
    if len(ivs) != 3:
        raise ValueError(f"iv_median_3 requires exactly 3 intervals, got {len(ivs)}")
    for lo, hi in ivs:
        if lo > hi:
            raise ValueError("Invalid interval ordering in iv_median_3")
    return (sorted(x[0] for x in ivs)[1], sorted(x[1] for x in ivs)[1])


def iv_max_enclosure(ivs: Sequence[Tuple[Fraction, Fraction]]) -> Tuple[Fraction, Fraction]:
    if len(ivs) == 0:
        raise ValueError("iv_max_enclosure called on empty sequence")
    for lo, hi in ivs:
        if lo > hi:
            raise ValueError("Invalid interval ordering in iv_max_enclosure")
    return (max(x[0] for x in ivs), max(x[1] for x in ivs))


def monotonic_accept_ratio(s_old: int, b_old: int, s_new: int, b_new: int) -> bool:
    """Exact cross-multiplied strict acceptance: b_new / s_new < b_old / s_old."""
    if not (s_old > 0 and b_old > 0 and s_new > 0 and b_new > 0):
        return False
    return b_new * s_old < b_old * s_new


def strip_frac_fields(d: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in d.items() if not k.endswith("_frac")}


# ---------------------------------------------------------------------------
# 2. Exact Big-Integer All-Pairs Oracle, Convex Hull & Strict Interior
# ---------------------------------------------------------------------------

def _exact_all_pairs_extrema_bigint_raw(xs: List[int], ys: List[int]) -> Tuple[int, int]:
    """Internal big-integer extrema helper for already-guarded cloud subsets (e.g., B_final)."""
    n = len(xs)
    if n != len(ys) or n < 2:
        raise ValueError(f"Invalid cloud size n={n}, len(ys)={len(ys)}")
    for x, y in zip(xs, ys):
        if type(x) is not int or type(y) is not int:
            raise TypeError("Coordinates must be exact Python int")

    if n <= 160:
        s_val: Optional[int] = None
        b_val = -1
        for i in range(n):
            xi, yi = xs[i], ys[i]
            for j in range(i + 1, n):
                dx = xi - xs[j]
                dy = yi - ys[j]
                d2 = dx * dx + dy * dy
                if s_val is None or d2 < s_val:
                    s_val = d2
                if d2 > b_val:
                    b_val = d2
        if s_val is None:
            raise RuntimeError("Unreachable empty extrema")
        return s_val, b_val

    x0, y0 = xs[0], ys[0]
    xs_s = [x - x0 for x in xs]
    ys_s = [y - y0 for y in ys]
    max_abs = max(max(abs(x) for x in xs_s), max(abs(y) for y in ys_s), 1)

    bits = max_abs.bit_length()
    k = max(0, bits - 24)
    Q_s = 1 << k
    Q_s2 = Q_s * Q_s

    hx = np.array([x >> k for x in xs_s], dtype=np.int64)
    hy = np.array([y >> k for y in ys_s], dtype=np.int64)
    if int(np.max(np.abs(hx))) >= (1 << 25) or int(np.max(np.abs(hy))) >= (1 << 25):
        raise OverflowError("Coarse bucket shift overflow")

    # Seed candidate extrema using float64 KD-tree & ConvexHull (purely upper/lower seeds;
    # EVERY pair whose exact conservative integer bucket bound could beat seed is checked!)
    scale_f = float(max_abs)
    pts_f = np.column_stack([
        np.array([x / scale_f for x in xs_s], dtype=np.float64),
        np.array([y / scale_f for y in ys_s], dtype=np.float64),
    ])
    tree = spatial.cKDTree(pts_f)
    dists_nn, idxs_nn = tree.query(pts_f, k=2)
    i0 = int(np.argmin(dists_nn[:, 1]))
    j0 = int(idxs_nn[i0, 1])
    if j0 == i0:
        j_alt = int(idxs_nn[i0, 0])
        j0 = j_alt if j_alt != i0 else (1 if i0 == 0 else 0)
    s_cand = (xs_s[i0] - xs_s[j0]) ** 2 + (ys_s[i0] - ys_s[j0]) ** 2

    try:
        hv = spatial.ConvexHull(pts_f).vertices
    except Exception:
        hv = np.arange(n)
    b_cand = s_cand
    for a_idx in range(len(hv)):
        ia = int(hv[a_idx])
        xa, ya = xs_s[ia], ys_s[ia]
        for b_idx in range(a_idx + 1, len(hv)):
            ib = int(hv[b_idx])
            d2 = (xa - xs_s[ib]) ** 2 + (ya - ys_s[ib]) ** 2
            if d2 > b_cand:
                b_cand = d2

    s_thresh = s_cand // Q_s2
    b_thresh = b_cand // Q_s2

    for i in range(n - 1):
        adx = np.abs(hx[i] - hx[i + 1 :])
        ady = np.abs(hy[i] - hy[i + 1 :])
        lo_x = np.maximum(0, adx - 1)
        lo_y = np.maximum(0, ady - 1)
        lo_h2 = lo_x * lo_x + lo_y * lo_y
        hi_x = adx + 1
        hi_y = ady + 1
        hi_h2 = hi_x * hi_x + hi_y * hi_y

        min_hits = np.nonzero(lo_h2 <= s_thresh)[0]
        if len(min_hits) > 0:
            xi, yi = xs_s[i], ys_s[i]
            for off in min_hits:
                j = i + 1 + int(off)
                d2 = (xi - xs_s[j]) ** 2 + (yi - ys_s[j]) ** 2
                if d2 < s_cand:
                    s_cand = d2
                    s_thresh = s_cand // Q_s2

        max_hits = np.nonzero(hi_h2 >= b_thresh)[0]
        if len(max_hits) > 0:
            xi, yi = xs_s[i], ys_s[i]
            for off in max_hits:
                j = i + 1 + int(off)
                d2 = (xi - xs_s[j]) ** 2 + (yi - ys_s[j]) ** 2
                if d2 > b_cand:
                    b_cand = d2
                    b_thresh = b_cand // Q_s2

    return s_cand, b_cand


def exact_all_pairs_extrema_bigint(xs: List[int], ys: List[int]) -> Tuple[int, int]:
    """Public rigorous all-pairs exact Python big-integer (min_d2_int, max_d2_int)."""
    guard_not_confirm(len(xs), "exact_all_pairs_extrema_bigint")
    return _exact_all_pairs_extrema_bigint_raw(xs, ys)


def eval_exact_oracle_from_ints(xs: List[int], ys: List[int], Q: int) -> Dict[str, Any]:
    """
    Compute similarity-normalized exact ratio validity (exact_ratio_valid) separately
    from raw grid unit separation (raw_grid_unit_sep), using mpmath.iv.dps = 100 and
    exact _mpi_ binary tuple decoding.
    """
    n = len(xs)
    guard_not_confirm(n, "eval_exact_oracle_from_ints")
    if (
        n < 2
        or len(ys) != n
        or type(Q) is not int
        or Q <= 0
        or any(type(x) is not int for x in xs)
        or any(type(y) is not int for y in ys)
    ):
        return {
            "exact_ratio_valid": False,
            "raw_grid_unit_sep": False,
            "reason": "invalid_input_types_or_size",
            "n": n,
        }

    s, b = exact_all_pairs_extrema_bigint(xs, ys)
    Q2 = Q * Q
    raw_unit_sep = bool(s >= Q2)
    raw_rel_gap = float(Fraction(s - Q2, Q2))
    if s <= 0 or b < s:
        return {
            "exact_ratio_valid": False,
            "raw_grid_unit_sep": raw_unit_sep,
            "raw_grid_min_d2_rel_gap": raw_rel_gap,
            "reason": "nonpositive_min_d2",
            "n": n,
            "Q_str": str(Q),
            "min_d2_int": s,
            "max_d2_int": b,
        }

    try:
        with iv_workdps(100):
            D_iv = mp.iv.sqrt(mp.iv.mpf(b) / mp.iv.mpf(s))
            thue_iv = mp.iv.sqrt(mp.iv.mpf(2) * mp.iv.sqrt(mp.iv.mpf(3)) / mp.iv.pi * mp.iv.mpf(n))
            c_iv = thue_iv - D_iv
            D_lo, D_hi = mpi_to_frac_pair(D_iv)
            c_lo, c_hi = mpi_to_frac_pair(c_iv)
    except Exception as exc:
        return {
            "exact_ratio_valid": False,
            "raw_grid_unit_sep": raw_unit_sep,
            "raw_grid_min_d2_rel_gap": raw_rel_gap,
            "reason": f"interval_decode_error:{exc}",
            "n": n,
        }

    if not (D_lo <= D_hi and c_lo <= c_hi):
        return {
            "exact_ratio_valid": False,
            "raw_grid_unit_sep": raw_unit_sep,
            "raw_grid_min_d2_rel_gap": raw_rel_gap,
            "reason": "inverted_interval",
            "n": n,
        }

    return {
        "exact_ratio_valid": True,
        "raw_grid_unit_sep": raw_unit_sep,
        "raw_grid_min_d2_rel_gap": raw_rel_gap,
        "n": n,
        "Q_str": str(Q),
        "min_d2_int": s,
        "max_d2_int": b,
        "min_d2_int_str": str(s),
        "max_d2_int_str": str(b),
        "D_lo_frac": D_lo,
        "D_hi_frac": D_hi,
        "c_lo_frac": c_lo,
        "c_hi_frac": c_hi,
        "c_lo_frac_str": frac_to_str(c_lo),
        "c_hi_frac_str": frac_to_str(c_hi),
        "D_lo_frac_str": frac_to_str(D_lo),
        "D_hi_frac_str": frac_to_str(D_hi),
        "c_lo_dec25": frac_to_dec_directed(c_lo, "d", 25),
        "c_hi_dec25": frac_to_dec_directed(c_hi, "u", 25),
        "D_lo_dec25": frac_to_dec_directed(D_lo, "d", 25),
        "D_hi_dec25": frac_to_dec_directed(D_hi, "u", 25),
        "c_lo_f64": frac_to_float_down(c_lo),
        "c_hi_f64": frac_to_float_up(c_hi),
        "D_lo_f64": frac_to_float_down(D_lo),
        "D_hi_f64": frac_to_float_up(D_hi),
    }


def quantize_and_eval_q40(P: np.ndarray) -> Tuple[List[int], List[int], Dict[str, Any]]:
    n = len(P)
    guard_not_confirm(n, "quantize_and_eval_q40")
    if n < 2 or not np.all(np.isfinite(P)):
        return [], [], {"exact_ratio_valid": False, "raw_grid_unit_sep": False, "reason": "nonfinite", "n": n}
    d_pdist = spatial.distance.pdist(P)
    d_min = float(np.min(d_pdist))
    if not math.isfinite(d_min) or d_min <= 1e-12:
        return [], [], {"exact_ratio_valid": False, "raw_grid_unit_sep": False, "reason": "coincident", "n": n}
    P_use = P / d_min if d_min < 1.0 else P
    xs = [int(round(float(P_use[i, 0]) * Q40)) for i in range(n)]
    ys = [int(round(float(P_use[i, 1]) * Q40)) for i in range(n)]
    return xs, ys, eval_exact_oracle_from_ints(xs, ys, Q40)


def ints_to_norm_f64(xs: List[int], ys: List[int], s: int, zero_mean: bool = True) -> np.ndarray:
    """Convert exact integer coordinates to similarity-normalized float64 P_int / sqrt(s)."""
    n = len(xs)
    guard_not_confirm(n, "ints_to_norm_f64")
    with mp.workdps(100):
        inv_sqrt_s = mp.mpf(1) / mp.sqrt(mp.mpf(s))
        P = np.empty((n, 2), dtype=np.float64)
        for i in range(n):
            P[i, 0] = float(mp.mpf(xs[i]) * inv_sqrt_s)
            P[i, 1] = float(mp.mpf(ys[i]) * inv_sqrt_s)
    if zero_mean:
        P = P - np.mean(P, axis=0, keepdims=True)
    return np.ascontiguousarray(P, dtype="<f8")


def _exact_integer_convex_hull_ccw_raw(xs: List[int], ys: List[int]) -> Tuple[List[int], Set[int]]:
    """Internal exact integer Andrew's monotone chain for intermediate lattice peel subsets."""
    n = len(xs)
    pts = sorted(range(n), key=lambda i: (xs[i], ys[i], i))
    if n <= 2:
        return pts, set(pts)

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

    frontier: Set[int] = set(hull)
    m = len(hull)
    for k in range(m):
        a = hull[k]
        b = hull[(k + 1) % m]
        for v in range(n):
            if v in frontier:
                continue
            if cross(a, b, v) == 0:
                frontier.add(v)
    return hull, frontier


def exact_integer_convex_hull_ccw(xs: List[int], ys: List[int]) -> Tuple[List[int], Set[int]]:
    """Public exact integer Andrew's monotone chain. Returns (extreme_ccw_indices, all_frontier_indices)."""
    guard_not_confirm(len(xs), "exact_integer_convex_hull_ccw")
    return _exact_integer_convex_hull_ccw_raw(xs, ys)


def is_strict_interior_point_int(xs: List[int], ys: List[int], hull_ccw: List[int], px: int, py: int) -> bool:
    """Exact integer strict-interior test: det2(E[(r+1)%m] - E[r], p - E[r]) > 0 on all hull edges."""
    guard_not_confirm(len(xs), "is_strict_interior_point_int")
    m = len(hull_ccw)
    if m < 3:
        return False
    for r in range(m):
        ea = hull_ccw[r]
        eb = hull_ccw[(r + 1) % m]
        det = (xs[eb] - xs[ea]) * (py - ys[ea]) - (ys[eb] - ys[ea]) * (px - xs[ea])
        if det <= 0:
            return False
    return True


def is_strict_interior_vertex_int(xs: List[int], ys: List[int], hull_ccw: List[int], v: int) -> bool:
    return is_strict_interior_point_int(xs, ys, hull_ccw, xs[v], ys[v])


def is_strict_interior_point_f64(P: np.ndarray, hull_ccw: List[int], px: float, py: float, eps: float = 0.0) -> bool:
    guard_not_confirm(len(P), "is_strict_interior_point_f64")
    m = len(hull_ccw)
    if m < 3:
        return False
    for r in range(m):
        ea = hull_ccw[r]
        eb = hull_ccw[(r + 1) % m]
        det = (float(P[eb, 0]) - float(P[ea, 0])) * (py - float(P[ea, 1])) - (
            float(P[eb, 1]) - float(P[ea, 1])
        ) * (px - float(P[ea, 0]))
        if det <= eps:
            return False
    return True


# ---------------------------------------------------------------------------
# 3. Zero-Warning HiGHS Wrapper (SciPy 1.18.1 Policy)
# ---------------------------------------------------------------------------

def linprog_highs(
    c: np.ndarray,
    A_ub: Any = None,
    b_ub: Any = None,
    A_eq: Any = None,
    b_eq: Any = None,
    bounds: Any = None,
    method: str = "highs-ds",
    presolve: bool = True,
    maxiter: int = 50000,
    time_limit: float = 15.0,
    primal_feasibility_tolerance: float = 1e-9,
    dual_feasibility_tolerance: float = 1e-9,
    ipm_optimality_tolerance: Optional[float] = None,
    disable_crossover: bool = False,
) -> optimize.OptimizeResult:
    """
    Zero-warning HiGHS wrapper:
      - NEVER passes 'threads': 1
      - Narrow OptimizeWarning filter ONLY for 'run_crossover': 'off' with method == 'highs-ipm'
      - Any other warning raises under warnings.simplefilter('error')
    """
    global _UNEXPECTED_WARNINGS_CAPTURED
    opts: Dict[str, Any] = {
        "presolve": bool(presolve),
        "primal_feasibility_tolerance": float(primal_feasibility_tolerance),
        "dual_feasibility_tolerance": float(dual_feasibility_tolerance),
        "maxiter": int(maxiter),
        "time_limit": float(time_limit),
    }
    try:
        if method == "highs-ipm":
            if ipm_optimality_tolerance is not None:
                opts["ipm_optimality_tolerance"] = float(ipm_optimality_tolerance)
            if disable_crossover:
                opts["run_crossover"] = "off"
                with warnings.catch_warnings():
                    warnings.filterwarnings(
                        "ignore",
                        message=_HIGHS_CROSSOVER_REGEX,
                        category=OptimizeWarning,
                    )
                    return optimize.linprog(
                        c=c,
                        A_ub=A_ub,
                        b_ub=b_ub,
                        A_eq=A_eq,
                        b_eq=b_eq,
                        bounds=bounds,
                        method=method,
                        options=opts,
                    )
        return optimize.linprog(
            c=c,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method=method,
            options=opts,
        )
    except Warning:
        _UNEXPECTED_WARNINGS_CAPTURED += 1
        raise


# ---------------------------------------------------------------------------
# 4. SLTP Engines (D2_hybrid_v2, Gentle_D2, & No-Dilation SLTP) + Monotonic Q40 Polish
# ---------------------------------------------------------------------------

def _all_pairs_dmin_dmax(P: np.ndarray) -> Tuple[float, float]:
    d = spatial.distance.pdist(P)
    return float(np.min(d)), float(np.max(d))


def _build_cable_pairs_window(P: np.ndarray, D: float, margin: float) -> np.ndarray:
    n = len(P)
    d_cond = spatial.distance.pdist(P)
    thresh = max(0.0, D - margin)
    idx_flat = np.nonzero(d_cond >= thresh)[0]
    if len(idx_flat) == 0:
        return np.empty((0, 2), dtype=np.int64)
    row_starts = np.zeros(n, dtype=np.int64)
    row_starts[1:] = np.cumsum(np.arange(n - 1, 0, -1, dtype=np.int64))
    i_idx = np.searchsorted(row_starts, idx_flat, side="right") - 1
    j_idx = i_idx + 1 + (idx_flat - row_starts[i_idx])
    return np.column_stack([i_idx, j_idx])


def _select_pinned_3dof(P: np.ndarray) -> Tuple[int, int, int]:
    n = len(P)
    d_cond0 = spatial.distance.pdist(P)
    idx_max = int(np.argmax(d_cond0))
    row_starts = np.zeros(n, dtype=np.int64)
    row_starts[1:] = np.cumsum(np.arange(n - 1, 0, -1, dtype=np.int64))
    pin_i0 = int(np.searchsorted(row_starts, idx_max, side="right") - 1)
    pin_j0 = int(pin_i0 + 1 + (idx_max - row_starts[pin_i0]))
    dx_p = abs(float(P[pin_j0, 0] - P[pin_i0, 0]))
    dy_p = abs(float(P[pin_j0, 1] - P[pin_i0, 1]))
    pin_coord = 1 if dx_p >= dy_p else 0
    return pin_i0, pin_j0, pin_coord


def _solve_sltp_step_lp(
    P: np.ndarray,
    D: float,
    r: float,
    strut_pairs: np.ndarray,
    cable_pairs: np.ndarray,
    gauge_mode: str,
    pin_i0: int,
    pin_j0: int,
    pin_coord: int,
    time_limit: float = 10.0,
    allow_pos_t: bool = False,
) -> Tuple[Optional[np.ndarray], Optional[float], str]:
    n = len(P)
    n_vars = 2 * n + 1
    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    b_ub: List[float] = []
    row_id = 0

    for i_idx, j_idx in strut_pairs:
        i, j = int(i_idx), int(j_idx)
        dx = float(P[i, 0] - P[j, 0])
        dy = float(P[i, 1] - P[j, 1])
        d2 = dx * dx + dy * dy
        rows.extend([row_id, row_id, row_id, row_id])
        cols.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
        vals.extend([-2.0 * dx, -2.0 * dy, 2.0 * dx, 2.0 * dy])
        b_ub.append(d2 - 1.0)
        row_id += 1

    D2 = D * D
    for i_idx, j_idx in cable_pairs:
        i, j = int(i_idx), int(j_idx)
        dx = float(P[i, 0] - P[j, 0])
        dy = float(P[i, 1] - P[j, 1])
        d2 = dx * dx + dy * dy
        rows.extend([row_id, row_id, row_id, row_id, row_id])
        cols.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1, 2 * n])
        vals.extend([2.0 * dx, 2.0 * dy, -2.0 * dx, -2.0 * dy, -2.0 * D])
        b_ub.append(D2 - d2)
        row_id += 1

    A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(row_id, n_vars), dtype=np.float64)
    b_ub_arr = np.array(b_ub, dtype=np.float64)
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    t_ub = None if allow_pos_t else 0.0
    bounds: List[Tuple[Optional[float], Optional[float]]] = [(-r, r)] * (2 * n) + [(-r, t_ub)]
    A_eq = None
    b_eq = None

    if gauge_mode == "G1_pinned3dof":
        bounds[2 * pin_i0] = (0.0, 0.0)
        bounds[2 * pin_i0 + 1] = (0.0, 0.0)
        bounds[2 * pin_j0 + pin_coord] = (0.0, 0.0)
    else:
        raise ValueError(f"Unsupported gauge_mode: {gauge_mode}")

    last_mode = "failed"
    for ps in (True, False):
        res = linprog_highs(
            c=c_obj,
            A_ub=A_ub,
            b_ub=b_ub_arr,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs-ds",
            presolve=ps,
            time_limit=time_limit,
        )
        if res.success and res.x is not None and np.all(np.isfinite(res.x)):
            t_val = float(res.x[2 * n])
            pred = -t_val
            if math.isfinite(pred) and (pred > 0.0 or allow_pos_t):
                return res.x[: 2 * n].reshape(n, 2), pred, ("ds_ps1" if ps else "ds_ps0")
            last_mode = "ds_ps1_nonpos" if ps else "ds_ps0_nonpos"
            if ps:
                continue
            return res.x[: 2 * n].reshape(n, 2), pred, last_mode
    return None, None, last_mode


def _monotonic_q40_polish(
    P_in: np.ndarray,
    D_in: float,
    gauge_mode: str,
    pin_i0: int,
    pin_j0: int,
    pin_coord: int,
    polish_iters: int = 60,
) -> Tuple[List[int], List[int], Dict[str, Any], Dict[str, Any], Dict[str, Any], int, bool]:
    xs_pre, ys_pre, or40_pre = quantize_and_eval_q40(P_in)
    P_pol = P_in.copy()
    D_pol = float(D_in)
    r_pol = 1e-3
    r_pol_max = 2e-3
    pol_accepted = 0

    for _pit in range(polish_iters):
        tree_p = spatial.cKDTree(P_pol)
        sp_p = tree_p.query_pairs(r=1.0 + 5e-3, output_type="ndarray")
        cp_p = _build_cable_pairs_window(P_pol, D_pol, 5e-3)
        dP_p, pred_p, _ = _solve_sltp_step_lp(
            P_pol, D_pol, r_pol, sp_p, cp_p, gauge_mode, pin_i0, pin_j0, pin_coord
        )
        if dP_p is None or pred_p is None or pred_p <= 1e-15:
            r_pol *= 0.5
            if r_pol < 1e-12:
                break
            continue
        P_cand = P_pol + dP_p
        dm_c, dx_c = _all_pairs_dmin_dmax(P_cand)
        if not math.isfinite(dm_c) or dm_c <= 1e-12:
            r_pol *= 0.5
            if r_pol < 1e-12:
                break
            continue
        if dm_c < 1.0:
            P_cand = P_cand / dm_c
            D_cand = dx_c / dm_c
        else:
            D_cand = dx_c
        improv_p = D_pol - D_cand
        if improv_p > 1e-15:
            P_pol = P_cand - np.mean(P_cand, axis=0, keepdims=True)
            D_pol = D_cand
            pol_accepted += 1
            rho_p = improv_p / pred_p if pred_p > 0 else 0.0
            if rho_p > 0.75:
                r_pol = min(r_pol_max, 1.5 * r_pol)
        else:
            r_pol *= 0.5
            if r_pol < 1e-12:
                break

    xs_post, ys_post, or40_post = quantize_and_eval_q40(P_pol)
    polish_accepted_monotonic = False
    if or40_pre.get("exact_ratio_valid") and or40_post.get("exact_ratio_valid"):
        s_pre = int(or40_pre["min_d2_int"])
        b_pre = int(or40_pre["max_d2_int"])
        s_post = int(or40_post["min_d2_int"])
        b_post = int(or40_post["max_d2_int"])
        # Strict exact cross-multiplied monotonicity: b_post * s_pre < b_pre * s_post
        if monotonic_accept_ratio(s_pre, b_pre, s_post, b_post):
            polish_accepted_monotonic = True
            xs_fin, ys_fin, or40_fin = xs_post, ys_post, or40_post
        else:
            xs_fin, ys_fin, or40_fin = xs_pre, ys_pre, or40_pre
    else:
        xs_fin, ys_fin, or40_fin = xs_pre, ys_pre, or40_pre

    return xs_fin, ys_fin, or40_fin, or40_pre, or40_post, pol_accepted, polish_accepted_monotonic


def run_d2_hybrid_v2_and_monotonic_q40_polish(
    P_init: np.ndarray,
    gauge_mode: str = "G1_pinned3dof",
    r0: float = 0.08,
    r_max: float = 0.15,
    r_min: float = 1e-10,
    max_iter: int = 220,
    polish_iters: int = 60,
    label: str = "",
) -> Dict[str, Any]:
    """Standard D2_hybrid_v2 / Gentle_D2 SLTP + strict exact cross-multiplied Q=2^40 polish."""
    t0 = time.perf_counter()
    P_raw = np.ascontiguousarray(np.array(P_init, dtype="<f8", copy=True), dtype="<f8")
    n = len(P_raw)
    guard_not_confirm(n, f"d2_hybrid_v2:{label}")
    init_sha = sha256_array(P_raw)

    if n < 2 or not np.all(np.isfinite(P_raw)):
        return {
            "label": label,
            "n": n,
            "init_array_sha256": init_sha,
            "exact_ratio_valid": False,
            "stop_reason": "invalid_nonfinite_init",
            "oracle_q40": {"exact_ratio_valid": False, "n": n},
            "xs40": [],
            "ys40": [],
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    d_min0, _ = _all_pairs_dmin_dmax(P_raw)
    if not math.isfinite(d_min0) or d_min0 <= 1e-15:
        return {
            "label": label,
            "n": n,
            "init_array_sha256": init_sha,
            "exact_ratio_valid": False,
            "stop_reason": "invalid_coincident_init",
            "oracle_q40": {"exact_ratio_valid": False, "n": n},
            "xs40": [],
            "ys40": [],
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    norm_mult = 1.0
    if d_min0 < 1.0:
        norm_mult = 1.0 / d_min0
        P = P_raw * norm_mult
    else:
        P = P_raw.copy()
    P = P - np.mean(P, axis=0, keepdims=True)
    _, D = _all_pairs_dmin_dmax(P)
    pin_i0, pin_j0, pin_coord = _select_pinned_3dof(P)

    r = float(r0)
    stop_reason = "max_iter"
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    iters_done = 0

    for it in range(max_iter):
        iters_done = it + 1
        s_margin = max(0.05, min(0.35, 4.0 * r + 0.02))
        c_margin = max(0.05, min(0.50, 4.0 * r + 0.02))
        tree = spatial.cKDTree(P)
        strut_pairs = tree.query_pairs(r=1.0 + s_margin, output_type="ndarray")
        cable_pairs = _build_cable_pairs_window(P, D, c_margin)

        dP, pred_improv, _ = _solve_sltp_step_lp(
            P, D, r, strut_pairs, cable_pairs, gauge_mode, pin_i0, pin_j0, pin_coord
        )
        if dP is None or pred_improv is None or not math.isfinite(pred_improv):
            n_lp_fail += 1
            if r > 1e-9:
                r *= 0.5
                continue
            stop_reason = "lp_fail_collapse"
            break
        if pred_improv <= 1e-15:
            if r <= 1e-9:
                stop_reason = "pred_tol"
                break
            r *= 0.5
            continue

        P_try = P + dP
        d_min_try, d_max_try = _all_pairs_dmin_dmax(P_try)
        if not math.isfinite(d_min_try) or d_min_try <= 1e-12:
            n_rejected += 1
            r *= 0.5
            if r < r_min:
                stop_reason = "r_conv_tol"
                break
            continue

        if d_min_try < 1.0:
            P_try = P_try / d_min_try
            D_try = d_max_try / d_min_try
        else:
            D_try = d_max_try

        actual_improv = D - D_try
        if actual_improv > 1e-15:
            P = P_try - np.mean(P_try, axis=0, keepdims=True)
            D = D_try
            n_accepted += 1
            rho = actual_improv / pred_improv
            if rho > 0.75:
                r = min(r_max, 1.5 * r)
        else:
            n_rejected += 1
            r *= 0.5
            if r < r_min:
                stop_reason = "r_conv_tol"
                break

    xs_fin, ys_fin, or40_fin, or40_pre, or40_post, pol_acc, pol_mono = _monotonic_q40_polish(
        P, D, gauge_mode, pin_i0, pin_j0, pin_coord, polish_iters=polish_iters
    )

    return {
        "label": label,
        "n": n,
        "gauge_mode": gauge_mode,
        "init_array_sha256": init_sha,
        "init_dmin_before_norm": float(d_min0),
        "init_norm_mult": float(norm_mult),
        "iters_done": iters_done,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "stop_reason": stop_reason,
        "final_r": float(r),
        "polish_iters_accepted": pol_acc,
        "polish_accepted_monotonic": pol_mono,
        "exact_ratio_valid": bool(or40_fin.get("exact_ratio_valid", False)),
        "oracle_q40": or40_fin,
        "oracle_q40_pre_polish": strip_frac_fields(or40_pre),
        "oracle_q40_post_polish": strip_frac_fields(or40_post),
        "xs40": xs_fin,
        "ys40": ys_fin,
        "elapsed_sec": float(time.perf_counter() - t0),
    }


def run_no_dilation_sltp(
    P_init: np.ndarray,
    gauge_mode: str = "G1_pinned3dof",
    r0: float = 0.02,
    r_max: float = 0.08,
    r_min: float = 1e-10,
    max_iter: int = 160,
    polish_iters: int = 60,
    label: str = "",
) -> Dict[str, Any]:
    """
    Dedicated zero-dilation SLTP for Arm 27C qualified vacancy-glide handoffs (Spec v6 §4.1):
    NEVER applies initial 1 / d_min0 blowup at iteration 0; instead repairs any small
    initial overlap (0.985 <= d_min0 < 1.0) directly via linearized strut constraints
    before descending diameter D, followed by exact cross-multiplied monotonic Q=2^40 polish.
    """
    t0 = time.perf_counter()
    P_raw = np.ascontiguousarray(np.array(P_init, dtype="<f8", copy=True), dtype="<f8")
    n = len(P_raw)
    guard_not_confirm(n, f"no_dilation_sltp:{label}")
    init_sha = sha256_array(P_raw)

    if n < 2 or not np.all(np.isfinite(P_raw)):
        return {
            "label": label,
            "n": n,
            "init_array_sha256": init_sha,
            "initial_dilation_applied": False,
            "exact_ratio_valid": False,
            "stop_reason": "invalid_nonfinite_init",
            "oracle_q40": {"exact_ratio_valid": False, "n": n},
            "xs40": [],
            "ys40": [],
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    d_min0, d_max0 = _all_pairs_dmin_dmax(P_raw)
    if not math.isfinite(d_min0) or d_min0 <= 1e-12:
        return {
            "label": label,
            "n": n,
            "init_array_sha256": init_sha,
            "initial_dilation_applied": False,
            "exact_ratio_valid": False,
            "stop_reason": "invalid_coincident_init",
            "oracle_q40": {"exact_ratio_valid": False, "n": n},
            "xs40": [],
            "ys40": [],
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    # Strictly NO 1/d_min0 blowup at iteration 0!
    P = P_raw - np.mean(P_raw, axis=0, keepdims=True)
    D = float(d_max0)
    d_min_cur = float(d_min0)
    pin_i0, pin_j0, pin_coord = _select_pinned_3dof(P)

    r = float(r0)
    stop_reason = "max_iter"
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    iters_done = 0

    for it in range(max_iter):
        iters_done = it + 1
        s_margin = max(0.05, min(0.35, 4.0 * r + 0.02))
        c_margin = max(0.05, min(0.50, 4.0 * r + 0.02))
        tree = spatial.cKDTree(P)
        strut_pairs = tree.query_pairs(r=1.0 + s_margin, output_type="ndarray")
        cable_pairs = _build_cable_pairs_window(P, D, c_margin)

        in_repair = d_min_cur < 1.0 - 1e-12
        dP, pred_improv, _ = _solve_sltp_step_lp(
            P, D, r, strut_pairs, cable_pairs, gauge_mode, pin_i0, pin_j0, pin_coord,
            allow_pos_t=in_repair,
        )
        if dP is None or pred_improv is None or not math.isfinite(pred_improv):
            n_lp_fail += 1
            if r > 1e-9:
                r *= 0.5
                continue
            stop_reason = "lp_fail_collapse"
            break

        if (not in_repair) and pred_improv <= 1e-15:
            if r <= 1e-9:
                stop_reason = "pred_tol"
                break
            r *= 0.5
            continue

        P_try = P + dP
        d_min_try, d_max_try = _all_pairs_dmin_dmax(P_try)
        if not math.isfinite(d_min_try) or d_min_try <= 1e-12:
            n_rejected += 1
            r *= 0.5
            if r < r_min:
                stop_reason = "r_conv_tol"
                break
            continue

        cur_ratio = D / min(1.0, d_min_cur)
        try_ratio = d_max_try / min(1.0, d_min_try)
        improved = (try_ratio < cur_ratio - 1e-15) or (in_repair and d_min_try > d_min_cur + 1e-12 and d_max_try <= D * 1.01)

        if improved:
            # Keep raw unscaled geometry if d_min_try >= 1.0 or still repairing; no global blowup!
            P = P_try - np.mean(P_try, axis=0, keepdims=True)
            d_min_cur = d_min_try
            D = d_max_try
            n_accepted += 1
            if (not in_repair) and pred_improv > 1e-15:
                rho = (cur_ratio - try_ratio) / pred_improv
                if rho > 0.75:
                    r = min(r_max, 1.5 * r)
        else:
            n_rejected += 1
            r *= 0.5
            if r < r_min:
                stop_reason = "r_conv_tol"
                break

    xs_fin, ys_fin, or40_fin, or40_pre, or40_post, pol_acc, pol_mono = _monotonic_q40_polish(
        P, D / min(1.0, d_min_cur), gauge_mode, pin_i0, pin_j0, pin_coord, polish_iters=polish_iters
    )

    return {
        "label": label,
        "n": n,
        "gauge_mode": gauge_mode,
        "init_array_sha256": init_sha,
        "init_dmin_before_sltp": float(d_min0),
        "init_dmax_before_sltp": float(d_max0),
        "initial_dilation_applied": False,
        "iters_done": iters_done,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "stop_reason": stop_reason,
        "final_r": float(r),
        "polish_iters_accepted": pol_acc,
        "polish_accepted_monotonic": pol_mono,
        "exact_ratio_valid": bool(or40_fin.get("exact_ratio_valid", False)),
        "oracle_q40": or40_fin,
        "oracle_q40_pre_polish": strip_frac_fields(or40_pre),
        "oracle_q40_post_polish": strip_frac_fields(or40_post),
        "xs40": xs_fin,
        "ys40": ys_fin,
        "elapsed_sec": float(time.perf_counter() - t0),
    }


# ---------------------------------------------------------------------------
# 5. Arm 27A: Active Pool, Safe Chord-GN (rcond=1e-9), Confirm, Prestress & 2-vs-2 Kick
# ---------------------------------------------------------------------------

def build_unit_eq_matrix_f64(
    P: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> sparse.csc_matrix:
    """
    M_eq of shape (2|V_core|, m):
      strut column: +(p_i - p_j)/d_ij at i, -(p_i - p_j)/d_ij at j
      cable column: -(p_i - p_j)/d_ij at i, +(p_i - p_j)/d_ij at j
    Equilibrium: M_eq @ omega = 0; rigidity map on displacements: M_eq.T @ v.
    """
    guard_not_confirm(len(P), "build_unit_eq_matrix_f64")
    nv = len(verts)
    vmap = {v: idx for idx, v in enumerate(verts)}
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    for col, (i, j) in enumerate(struts):
        vi, vj = vmap[i], vmap[j]
        dx = float(P[i, 0] - P[j, 0])
        dy = float(P[i, 1] - P[j, 1])
        dn = max(math.hypot(dx, dy), 1e-15)
        ux, uy = dx / dn, dy / dn
        rows.extend([2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1])
        cols.extend([col, col, col, col])
        vals.extend([ux, uy, -ux, -uy])
    for k_c, (i, j) in enumerate(cables):
        col = m_s + k_c
        vi, vj = vmap[i], vmap[j]
        dx = float(P[i, 0] - P[j, 0])
        dy = float(P[i, 1] - P[j, 1])
        dn = max(math.hypot(dx, dy), 1e-15)
        ux, uy = dx / dn, dy / dn
        rows.extend([2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1])
        cols.extend([col, col, col, col])
        vals.extend([-ux, -uy, ux, uy])
    return sparse.csc_matrix((vals, (rows, cols)), shape=(2 * nv, m), dtype=np.float64)


def peel_degree_lt_3(
    verts_in: List[int],
    struts_in: List[Tuple[int, int]],
    cables_in: List[Tuple[int, int]],
) -> Tuple[List[int], List[Tuple[int, int]], List[Tuple[int, int]]]:
    vset = set(verts_in)
    struts = list(struts_in)
    cables = list(cables_in)
    while True:
        deg: Dict[int, int] = {v: 0 for v in vset}
        for i, j in struts:
            if i in vset and j in vset:
                deg[i] += 1
                deg[j] += 1
        for i, j in cables:
            if i in vset and j in vset:
                deg[i] += 1
                deg[j] += 1
        drop = {v for v, d in deg.items() if d < 3}
        if not drop:
            break
        vset -= drop
        struts = [(i, j) for (i, j) in struts if i in vset and j in vset]
        cables = [(i, j) for (i, j) in cables if i in vset and j in vset]
    return sorted(vset), sorted(struts), sorted(cables)


def extract_pool_1e6(P_base: np.ndarray, tol: float = 1e-6) -> Tuple[List[int], List[Tuple[int, int]], List[Tuple[int, int]], float]:
    n = len(P_base)
    guard_not_confirm(n, "extract_pool_1e6")
    d_cond = spatial.distance.pdist(P_base)
    D_base = float(np.max(d_cond))
    struts: List[Tuple[int, int]] = []
    cables: List[Tuple[int, int]] = []
    row_starts = np.zeros(n, dtype=np.int64)
    row_starts[1:] = np.cumsum(np.arange(n - 1, 0, -1, dtype=np.int64))

    s_flat = np.nonzero(np.abs(d_cond - 1.0) <= tol)[0]
    for idx in s_flat:
        i = int(np.searchsorted(row_starts, idx, side="right") - 1)
        j = int(i + 1 + (idx - row_starts[i]))
        struts.append((i, j))

    c_flat = np.nonzero(np.abs(D_base - d_cond) <= tol)[0]
    for idx in c_flat:
        i = int(np.searchsorted(row_starts, idx, side="right") - 1)
        j = int(i + 1 + (idx - row_starts[i]))
        cables.append((i, j))

    verts_init = sorted({v for e in struts + cables for v in e})
    V_cur, S_cur, C_cur = peel_degree_lt_3(verts_init, struts, cables)
    return V_cur, S_cur, C_cur, D_base


def safe_chord_gn(
    P_mp_in: List[Tuple[Any, Any]],
    D_mp_in: Any,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    *,
    rcond: float = 1e-9,
    step_guard: float = 1e-3,
    max_iter: int = 24,
    refresh_every: int = 6,
    max_halve: int = 10,
    tol_conv: float = 1e-70,
) -> Dict[str, Any]:
    """
    100-digit Chord Gauss-Newton with minimum-norm SVD pseudoinverse (rcond=1e-9),
    step-norm divergence guard (max_abs_dz * max_res <= step_guard), and strict
    residual-descent step halving (up to max_halve=10).
    """
    guard_not_confirm(len(P_mp_in), "safe_chord_gn")
    nv = len(verts)
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c
    if nv < 3 or m_s == 0 or m_c == 0:
        return {
            "converged": False,
            "pass_stop": "empty_graph",
            "max_res": None,
            "max_res_mp_str": None,
            "edge_res": [],
            "P_mp": list(P_mp_in),
            "D_mp": D_mp_in,
            "iters": 0,
            "halving_triggered": False,
            "guard_triggered": False,
        }

    vmap = {v: idx for idx, v in enumerate(verts)}
    n_vars = 2 * nv + 1

    with mp.workdps(100):
        P_mp = [(mp.mpf(x), mp.mpf(y)) for (x, y) in P_mp_in]
        D_mp = mp.mpf(D_mp_in)
        tol_mp = mp.mpf(str(tol_conv))

        def eval_residuals(P_cur: List[Tuple[Any, Any]], D_cur: Any) -> Tuple[List[Any], Any]:
            res_list: List[Any] = []
            max_r = mp.mpf(0)
            for (i, j) in struts:
                dx = P_cur[i][0] - P_cur[j][0]
                dy = P_cur[i][1] - P_cur[j][1]
                r = dx * dx + dy * dy - mp.mpf(1)
                res_list.append(r)
                ar = abs(r)
                if ar > max_r:
                    max_r = ar
            D2 = D_cur * D_cur
            for (i, j) in cables:
                dx = P_cur[i][0] - P_cur[j][0]
                dy = P_cur[i][1] - P_cur[j][1]
                r = dx * dx + dy * dy - D2
                res_list.append(r)
                ar = abs(r)
                if ar > max_r:
                    max_r = ar
            return res_list, max_r

        def build_jacobian_f64(P_cur: List[Tuple[Any, Any]], D_cur: Any) -> np.ndarray:
            J = np.zeros((m, n_vars), dtype=np.float64)
            for row, (i, j) in enumerate(struts):
                vi, vj = vmap[i], vmap[j]
                dx = float(P_cur[i][0] - P_cur[j][0])
                dy = float(P_cur[i][1] - P_cur[j][1])
                J[row, 2 * vi] = 2.0 * dx
                J[row, 2 * vi + 1] = 2.0 * dy
                J[row, 2 * vj] = -2.0 * dx
                J[row, 2 * vj + 1] = -2.0 * dy
            Df = float(D_cur)
            for k_c, (i, j) in enumerate(cables):
                row = m_s + k_c
                vi, vj = vmap[i], vmap[j]
                dx = float(P_cur[i][0] - P_cur[j][0])
                dy = float(P_cur[i][1] - P_cur[j][1])
                J[row, 2 * vi] = 2.0 * dx
                J[row, 2 * vi + 1] = 2.0 * dy
                J[row, 2 * vj] = -2.0 * dx
                J[row, 2 * vj + 1] = -2.0 * dy
                J[row, 2 * nv] = -2.0 * Df
            return J

        F_mp, max_r_mp = eval_residuals(P_mp, D_mp)
        J_pinv: Optional[np.ndarray] = None
        pass_stop = "max_iter"
        halving_triggered = False
        guard_triggered = False
        iters_done = 0

        for it in range(max_iter):
            if max_r_mp < tol_mp:
                pass_stop = "converged"
                break
            iters_done = it + 1
            if J_pinv is None or (it % refresh_every == 0):
                J_f64 = build_jacobian_f64(P_mp, D_mp)
                J_pinv = np.linalg.pinv(J_f64, rcond=rcond)

            # Scale F_mp by max_r_mp so float64 never underflows even below 1e-300
            scale_mp = max_r_mp if max_r_mp > 0 else mp.mpf(1)
            F_scaled = np.array([float(r / scale_mp) for r in F_mp], dtype=np.float64)
            dz_scaled = -(J_pinv @ F_scaled)
            if not np.all(np.isfinite(dz_scaled)):
                pass_stop = "nonfinite_step"
                break

            max_dz_scaled = float(np.max(np.abs(dz_scaled)))
            max_abs_dz_mp = mp.mpf(max_dz_scaled) * scale_mp
            prod_guard = max_abs_dz_mp * max_r_mp
            if prod_guard > mp.mpf(str(step_guard)):
                guard_triggered = True

            accepted = False
            alpha_mp = mp.mpf(1)
            for h_idx in range(max_halve + 1):
                if h_idx > 0:
                    halving_triggered = True
                if (alpha_mp * max_abs_dz_mp * max_r_mp) <= mp.mpf(str(step_guard)):
                    P_try = list(P_mp)
                    for vi, v in enumerate(verts):
                        dx_v = alpha_mp * mp.mpf(float(dz_scaled[2 * vi])) * scale_mp
                        dy_v = alpha_mp * mp.mpf(float(dz_scaled[2 * vi + 1])) * scale_mp
                        P_try[v] = (P_mp[v][0] + dx_v, P_mp[v][1] + dy_v)
                    D_try = D_mp + alpha_mp * mp.mpf(float(dz_scaled[2 * nv])) * scale_mp
                    if D_try > 0:
                        F_try, max_r_try = eval_residuals(P_try, D_try)
                        if max_r_try < max_r_mp or max_r_try < tol_mp:
                            P_mp = P_try
                            D_mp = D_try
                            F_mp = F_try
                            max_r_mp = max_r_try
                            accepted = True
                            break
                alpha_mp *= mp.mpf("0.5")

            if not accepted:
                pass_stop = "halve_exhausted"
                break

        if max_r_mp < tol_mp:
            pass_stop = "converged"
        edge_res = [float(abs(r)) for r in F_mp]
        return {
            "converged": bool(max_r_mp < tol_mp),
            "pass_stop": pass_stop,
            "max_res": float(max_r_mp),
            "max_res_mp_str": mp.nstr(max_r_mp, 16),
            "edge_res": edge_res,
            "P_mp": P_mp,
            "D_mp": D_mp,
            "iters": iters_done,
            "halving_triggered": halving_triggered,
            "guard_triggered": guard_triggered,
        }


def run_adaptive_batch_drop_gn(
    P_base: np.ndarray,
    xs_base: List[int],
    ys_base: List[int],
    s_base: int,
    max_drops: int = 48,
) -> Dict[str, Any]:
    """Direct pool(1e-6) + safe_chord_gn(rcond=1e-9, step_guard=1e-3) + residual-first batch drop."""
    n = len(P_base)
    guard_not_confirm(n, "run_adaptive_batch_drop_gn")
    V_cur, S_cur, C_cur, D_base = extract_pool_1e6(P_base, tol=1e-6)

    with mp.workdps(100):
        inv_sqrt_s = mp.mpf(1) / mp.sqrt(mp.mpf(s_base))
        mean_x = sum(mp.mpf(x) * inv_sqrt_s for x in xs_base) / mp.mpf(n)
        mean_y = sum(mp.mpf(y) * inv_sqrt_s for y in ys_base) / mp.mpf(n)
        P_mp_orig = [
            (mp.mpf(xs_base[i]) * inv_sqrt_s - mean_x, mp.mpf(ys_base[i]) * inv_sqrt_s - mean_y)
            for i in range(n)
        ]
        D_mp_cur = mp.mpf(D_base)
        # Recompute exact D_mp_cur on P_mp_orig for active cables if present
        if C_cur:
            d2_max_mp = mp.mpf(0)
            for i, j in C_cur:
                dx = P_mp_orig[i][0] - P_mp_orig[j][0]
                dy = P_mp_orig[i][1] - P_mp_orig[j][1]
                d2 = dx * dx + dy * dy
                if d2 > d2_max_mp:
                    d2_max_mp = d2
            D_mp_cur = mp.sqrt(d2_max_mp)

        P_mp_cur = list(P_mp_orig)
        n_drops = 0
        n_batch_passes = 0
        gn_status = "empty_core"
        last_res: Dict[str, Any] = {}

        while True:
            if len(V_cur) < 3 or len(S_cur) == 0 or len(C_cur) == 0:
                gn_status = "empty_core"
                break
            n_batch_passes += 1
            res = safe_chord_gn(
                P_mp_cur, D_mp_cur, V_cur, S_cur, C_cur,
                rcond=1e-9, step_guard=1e-3, max_iter=24, refresh_every=6, max_halve=10, tol_conv=1e-70,
            )
            last_res = res
            P_mp_cur = res["P_mp"]
            D_mp_cur = res["D_mp"]

            if res["converged"]:
                gn_status = "converged"
                break

            if n_drops >= max_drops:
                gn_status = "diverged_guard" if res.get("pass_stop") == "nonfinite_step" else "max_drops_exhausted"
                break

            # Sort edges strictly by (-rf, edge_type_rank, i, j)
            m_s = len(S_cur)
            edge_res = res["edge_res"]
            ranked: List[Tuple[float, int, int, int]] = []
            for idx_s, (i, j) in enumerate(S_cur):
                ranked.append((-edge_res[idx_s], 0, i, j))
            for idx_c, (i, j) in enumerate(C_cur):
                ranked.append((-edge_res[m_s + idx_c], 1, i, j))
            ranked.sort()

            k_batch = min(6 if res["max_res"] > 1e-18 else 1, max_drops - n_drops)
            to_drop_s = {(i, j) for (_neg_rf, etype, i, j) in ranked[:k_batch] if etype == 0}
            to_drop_c = {(i, j) for (_neg_rf, etype, i, j) in ranked[:k_batch] if etype == 1}
            S_cur = [e for e in S_cur if e not in to_drop_s]
            C_cur = [e for e in C_cur if e not in to_drop_c]
            n_drops += len(to_drop_s) + len(to_drop_c)
            V_cur, S_cur, C_cur = peel_degree_lt_3(V_cur, S_cur, C_cur)

        raw_mr = last_res.get("max_res")
        finite_mr = float(raw_mr) if (raw_mr is not None and math.isfinite(float(raw_mr))) else None
        gn_converged = bool(gn_status == "converged" and finite_mr is not None and finite_mr < 1e-70)
        xs85: List[int] = []
        ys85: List[int] = []
        oracle_gn: Optional[Dict[str, Any]] = None
        max_res_post_q85: Optional[float] = None

        if gn_converged:
            V_set = set(V_cur)
            P_full_mp = [P_mp_cur[i] if i in V_set else P_mp_orig[i] for i in range(n)]
            q85_mp = mp.mpf(Q85)
            xs85 = [int(mp.nint(P_full_mp[i][0] * q85_mp)) for i in range(n)]
            ys85 = [int(mp.nint(P_full_mp[i][1] * q85_mp)) for i in range(n)]
            oracle_gn = eval_exact_oracle_from_ints(xs85, ys85, Q85)
            if oracle_gn.get("exact_ratio_valid"):
                s85 = int(oracle_gn["min_d2_int"])
                b85 = int(oracle_gn["max_d2_int"])
                s85_mp = mp.mpf(s85)
                D2_norm_mp = mp.mpf(b85) / s85_mp
                mr_post = mp.mpf(0)
                for i, j in S_cur:
                    d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
                    r = abs(mp.mpf(d2) / s85_mp - mp.mpf(1))
                    if r > mr_post:
                        mr_post = r
                for i, j in C_cur:
                    d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
                    r = abs(mp.mpf(d2) / s85_mp - D2_norm_mp)
                    if r > mr_post:
                        mr_post = r
                mr_post_f = float(mr_post)
                max_res_post_q85 = mr_post_f if math.isfinite(mr_post_f) else None

    return {
        "gn_status": gn_status,
        "gn_converged": gn_converged,
        "max_res_pre_q": finite_mr,
        "max_res_pre_q_str": last_res.get("max_res_mp_str") if finite_mr is not None else None,
        "max_res_post_q85": max_res_post_q85,
        "n_drops": int(n_drops),
        "n_batch_passes": int(n_batch_passes),
        "V_core_gn": V_cur,
        "S_core_gn": S_cur,
        "C_core_gn": C_cur,
        "xs85": xs85,
        "ys85": ys85,
        "oracle_gn": oracle_gn,
    }


def _stall_free_confirm_loop_norm(
    P_f64: np.ndarray,
    verts_in: List[int],
    struts_in: List[Tuple[int, int]],
    cables_in: List[Tuple[int, int]],
    max_passes: int = 80,
    z_drop: float = 1e-7,
    z_confirm_tol: float = 1e-7,
) -> Dict[str, Any]:
    """
    Stall-free unit-normalized Stiemke primal confirm loop:
      max sum_e z_e s.t. v in [-1,1]^{2|V|}, 0 <= z_e <= 1, -M^T v + z <= 0.
    """
    verts = list(verts_in)
    struts = list(struts_in)
    cables = list(cables_in)
    n_v_init, n_s_init, n_c_init = len(verts), len(struts), len(cables)
    total_dropped_s = 0
    total_dropped_c = 0
    max_z_first: Optional[float] = None
    max_z_final: Optional[float] = None
    last_method = ""

    for p_idx in range(1, max_passes + 1):
        if len(cables) == 0:
            return {
                "ok": False,
                "confirm_status": "failed_zero_cables",
                "passes": p_idx - 1,
                "max_z_first": max_z_first,
                "max_z_final": max_z_final,
                "n_v_out": len(verts),
                "n_s_out": len(struts),
                "n_c_out": 0,
                "v_core": [],
                "s_core": [],
                "c_core": [],
            }
        if len(verts) < 3 or len(struts) == 0:
            return {
                "ok": False,
                "confirm_status": "failed_eplus_empty",
                "passes": p_idx - 1,
                "max_z_first": max_z_first,
                "max_z_final": max_z_final,
                "n_v_out": len(verts),
                "n_s_out": len(struts),
                "n_c_out": len(cables),
                "v_core": [],
                "s_core": [],
                "c_core": [],
            }

        M = build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
        nrows, m = M.shape
        m_s = len(struts)
        A_ub = sparse.hstack([-M.T.tocsc(), sparse.eye(m, format="csc", dtype=np.float64)], format="csc")
        b_ub = np.zeros(m, dtype=np.float64)
        c_obj = np.concatenate([np.zeros(nrows, dtype=np.float64), -np.ones(m, dtype=np.float64)])
        bounds = [(-1.0, 1.0)] * nrows + [(0.0, 1.0)] * m

        res_lp = None
        for meth, ps, dis_co in (
            ("highs-ds", True, False),
            ("highs-ds", False, False),
            ("highs-ipm", False, True),
        ):
            r_try = linprog_highs(
                c=c_obj,
                A_ub=A_ub,
                b_ub=b_ub,
                bounds=bounds,
                method=meth,
                presolve=ps,
                ipm_optimality_tolerance=(1e-12 if meth == "highs-ipm" else None),
                disable_crossover=dis_co,
                time_limit=30.0,
            )
            if r_try.success and r_try.x is not None and np.all(np.isfinite(r_try.x)):
                res_lp = r_try
                last_method = f"{meth}_ps{int(ps)}"
                break

        if res_lp is None:
            return {
                "ok": False,
                "confirm_status": "failed_eplus_lp",
                "passes": p_idx,
                "max_z_first": max_z_first,
                "max_z_final": max_z_final,
                "n_v_out": len(verts),
                "n_s_out": len(struts),
                "n_c_out": len(cables),
                "v_core": [],
                "s_core": [],
                "c_core": [],
            }

        z_vec = np.maximum(0.0, res_lp.x[nrows:])
        mz = float(np.max(z_vec)) if len(z_vec) > 0 else 0.0
        if max_z_first is None:
            max_z_first = mz
        max_z_final = mz

        if mz <= z_confirm_tol:
            return {
                "ok": True,
                "confirm_status": "ok_below_1e7",
                "passes": p_idx,
                "max_z_first": max_z_first,
                "max_z_final": max_z_final,
                "n_v_init": n_v_init,
                "n_s_init": n_s_init,
                "n_c_init": n_c_init,
                "n_v_out": len(verts),
                "n_s_out": len(struts),
                "n_c_out": len(cables),
                "n_dropped_struts": total_dropped_s,
                "n_dropped_cables": total_dropped_c,
                "method_used": last_method,
                "v_core": verts,
                "s_core": struts,
                "c_core": cables,
            }

        new_struts = [e for idx_s, e in enumerate(struts) if float(z_vec[idx_s]) <= z_drop]
        new_cables = [e for idx_c, e in enumerate(cables) if float(z_vec[m_s + idx_c]) <= z_drop]
        total_dropped_s += len(struts) - len(new_struts)
        total_dropped_c += len(cables) - len(new_cables)

        if len(new_struts) == len(struts) and len(new_cables) == len(cables):
            return {
                "ok": False,
                "confirm_status": "failed_eplus_cap",
                "passes": p_idx,
                "max_z_first": max_z_first,
                "max_z_final": max_z_final,
                "n_v_out": len(verts),
                "n_s_out": len(struts),
                "n_c_out": len(cables),
                "v_core": [],
                "s_core": [],
                "c_core": [],
            }

        struts = new_struts
        cables = new_cables
        verts = sorted({v for e in struts + cables for v in e})

    return {
        "ok": False,
        "confirm_status": "failed_eplus_cap",
        "passes": max_passes,
        "max_z_first": max_z_first,
        "max_z_final": max_z_final,
        "n_v_out": len(verts),
        "n_s_out": len(struts),
        "n_c_out": len(cables),
        "v_core": [],
        "s_core": [],
        "c_core": [],
    }


def modp_ranks_exact_lower_bounds(
    xs: List[int],
    ys: List[int],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    primes: Tuple[int, int] = MOD_PRIMES,
) -> Dict[str, Any]:
    """Compute exact modular ranks mod p1 and p2 as exact modular lower bounds on rational rank."""
    guard_not_confirm(len(xs), "modp_ranks_exact_lower_bounds")
    nv = len(verts)
    target_rank = max(0, 2 * nv - 3)
    vmap = {v: idx for idx, v in enumerate(verts)}
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    nrows = 2 * nv
    ranks: List[int] = []

    for p in primes:
        mat = np.zeros((nrows, m), dtype=np.int64)
        for col, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx = (xs[i] - xs[j]) % p
            dy = (ys[i] - ys[j]) % p
            mat[2 * vi, col] = dx
            mat[2 * vi + 1, col] = dy
            mat[2 * vj, col] = (-dx) % p
            mat[2 * vj + 1, col] = (-dy) % p
        for k_c, (i, j) in enumerate(cables):
            col = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx = (xs[i] - xs[j]) % p
            dy = (ys[i] - ys[j]) % p
            mat[2 * vi, col] = (-dx) % p
            mat[2 * vi + 1, col] = (-dy) % p
            mat[2 * vj, col] = dx
            mat[2 * vj + 1, col] = dy

        rank = 0
        for col in range(m):
            if rank >= nrows:
                break
            nz = np.nonzero(mat[rank:, col])[0]
            if len(nz) == 0:
                continue
            piv = rank + int(nz[0])
            if piv != rank:
                mat[[rank, piv]] = mat[[piv, rank]]
            inv_piv = pow(int(mat[rank, col]), p - 2, p)
            row_r = (mat[rank, col:] * inv_piv) % p
            mat[rank, col:] = row_r
            sub_nz = np.nonzero(mat[rank + 1 :, col])[0]
            if len(sub_nz) > 0:
                sub_rows = rank + 1 + sub_nz
                factors = mat[sub_rows, col]
                prod = (factors[:, None] * row_r[None, :]) % p
                mat[sub_rows, col:] = (mat[sub_rows, col:] - prod) % p
            rank += 1
        ranks.append(int(rank))

    return {
        "evidence_tag": "exact modular lower bounds on rational rank",
        "prime_p1": int(primes[0]),
        "prime_p2": int(primes[1]),
        "rank_mod_p1": ranks[0],
        "rank_mod_p2": ranks[1],
        "target_rank": target_rank,
        "n_v_ranked": nv,
    }


def _solve_res1_and_ipm_stress_on_graph(
    M_core: sparse.csc_matrix, m_s: int, m_c: int
) -> Tuple[Optional[float], Optional[np.ndarray], str]:
    """
    Solve fresh res1 (highs-ds) + fresh IPM interior stress (highs-ipm, run_crossover='off')
    directly on M_core. Returns raw omega_method_status in {'exact', 'slack', 'failed'}.
    """
    nrows, m = M_core.shape
    if m_s == 0 or m_c == 0 or nrows == 0:
        return None, None, "failed"

    I_nr = sparse.eye(nrows, format="csc", dtype=np.float64)
    A_eq_1 = sparse.vstack([
        sparse.hstack([M_core, -I_nr, I_nr], format="csc"),
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m + 2 * nrows),
        ),
    ], format="csc")
    b_eq_1 = np.zeros(nrows + 1, dtype=np.float64)
    b_eq_1[nrows] = 2.0
    c_1 = np.concatenate([np.zeros(m, dtype=np.float64), np.ones(2 * nrows, dtype=np.float64)])
    bounds_1 = [(0.0, None)] * (m + 2 * nrows)
    res1 = linprog_highs(c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=True)
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        res1 = linprog_highs(c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=False)
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        return None, None, "failed"
    t_sum = float(np.sum(res1.x[m:]))

    A_eq_ex = sparse.vstack([
        M_core,
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m),
        ),
    ], format="csc")
    b_eq_ex = np.zeros(nrows + 1, dtype=np.float64)
    b_eq_ex[nrows] = 2.0
    res_ex = linprog_highs(
        c=np.zeros(m, dtype=np.float64),
        A_eq=A_eq_ex,
        b_eq=b_eq_ex,
        bounds=[(0.0, None)] * m,
        method="highs-ipm",
        presolve=False,
        ipm_optimality_tolerance=1e-12,
        disable_crossover=True,
    )
    if res_ex.success and res_ex.x is not None and np.all(np.isfinite(res_ex.x)):
        return t_sum, np.maximum(0.0, res_ex.x[:m]), "exact"

    slack_cap = max(5.0 * t_sum, 1e-12)
    A_ub_sl = sparse.csc_matrix(
        (
            np.ones(2 * nrows, dtype=np.float64),
            (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64)),
        ),
        shape=(1, m + 2 * nrows),
    )
    res_sl = linprog_highs(
        c=np.zeros(m + 2 * nrows, dtype=np.float64),
        A_ub=A_ub_sl,
        b_ub=np.array([slack_cap], dtype=np.float64),
        A_eq=A_eq_1,
        b_eq=b_eq_1,
        bounds=bounds_1,
        method="highs-ipm",
        presolve=False,
        ipm_optimality_tolerance=1e-12,
        disable_crossover=True,
    )
    if res_sl.success and res_sl.x is not None and np.all(np.isfinite(res_sl.x)):
        return t_sum, np.maximum(0.0, res_sl.x[:m]), "slack"
    return t_sum, None, "failed"


def _assemble_stress_laplacian_f64(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    omega: np.ndarray,
) -> np.ndarray:
    """Edge-length-adjusted Connelly stress Laplacian (+omega_c/d_c on cables, -omega_s/d_s on struts)."""
    nv = len(verts)
    vmap = {v: idx for idx, v in enumerate(verts)}
    L_scalar = np.zeros((nv, nv), dtype=np.float64)
    m_s = len(struts)
    for col, (i, j) in enumerate(struts):
        vi, vj = vmap[i], vmap[j]
        d_s = max(float(math.hypot(P_f64[i, 0] - P_f64[j, 0], P_f64[i, 1] - P_f64[j, 1])), 1e-15)
        coeff = -float(omega[col]) / d_s
        L_scalar[vi, vi] += coeff
        L_scalar[vj, vj] += coeff
        L_scalar[vi, vj] -= coeff
        L_scalar[vj, vi] -= coeff
    for k_c, (i, j) in enumerate(cables):
        vi, vj = vmap[i], vmap[j]
        d_c = max(float(math.hypot(P_f64[i, 0] - P_f64[j, 0], P_f64[i, 1] - P_f64[j, 1])), 1e-15)
        coeff = float(omega[m_s + k_c]) / d_c
        L_scalar[vi, vi] += coeff
        L_scalar[vj, vj] += coeff
        L_scalar[vi, vj] -= coeff
        L_scalar[vj, vi] -= coeff
    return np.kron(L_scalar, np.eye(2, dtype=np.float64))


def build_rigid_basis_f64(P_sub: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Return raw centered se(2) basis (2*nv, 3) and its orthonormal QR factor Q_rigid (2*nv, 3)."""
    nv = len(P_sub)
    c_core = np.mean(P_sub, axis=0)
    B_rigid = np.zeros((2 * nv, 3), dtype=np.float64)
    for idx in range(nv):
        B_rigid[2 * idx, 0] = 1.0
        B_rigid[2 * idx + 1, 1] = 1.0
        B_rigid[2 * idx, 2] = -(float(P_sub[idx, 1]) - float(c_core[1]))
        B_rigid[2 * idx + 1, 2] = float(P_sub[idx, 0]) - float(c_core[0])
    Q_rigid, _ = np.linalg.qr(B_rigid)
    return B_rigid, Q_rigid


def select_basis_invariant_min_eigenvector(V_soft: np.ndarray, H_red: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """
    Basis-invariant minimum-eigenspace tie rule (Spec v6 §2.2.4):
      Collect all eigenvectors within eigs[0] + 1e-12, form projector P_eig = W_eig @ W_eig.T,
      pick first column with ||P_eig[:, j]||_2 >= 1e-12, normalize, and orient first coord
      with |coord| >= 1e-8 positive.
    """
    H_sym = 0.5 * (H_red + H_red.T)
    eigs, evecs = np.linalg.eigh(H_sym)
    U_eig = evecs[:, eigs <= float(eigs[0]) + 1e-12]
    W_eig = V_soft @ U_eig
    P_eig = W_eig @ W_eig.T
    col_norms = np.linalg.norm(P_eig, axis=0)
    nz = np.nonzero(col_norms >= 1e-12)[0]
    if len(nz) == 0:
        raise RuntimeError("Degenerate zero minimum-eigenspace projector")
    j_pick = int(nz[0])
    v_min = P_eig[:, j_pick] / float(col_norms[j_pick])
    sig = np.nonzero(np.abs(v_min) >= 1e-8)[0]
    if len(sig) > 0 and float(v_min[int(sig[0])]) < 0.0:
        v_min = -v_min
    return v_min, eigs


def solve_blocking_and_accel_lp(
    P_f64: np.ndarray,
    D_gn: float,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    M_eq: sparse.csc_matrix,
    v_min: np.ndarray,
    t_sum_core: float,
    Q_rigid: np.ndarray,
) -> Dict[str, Any]:
    """
    Solve cable-mass-2.0 blocking LP (exact -> slack cap max(1e-8, 10*t_sum_core))
    and (when beta_star < -1e-7) the free-delta_2 second-order acceleration LP +
    double orthogonalization a_orth against se(2) and v_min.
    """
    guard_not_confirm(len(P_f64), "solve_blocking_and_accel_lp")
    nv = len(verts)
    nrows = 2 * nv
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    vmap = {v: idx for idx, v in enumerate(verts)}

    q_coeff = np.zeros(m, dtype=np.float64)
    for col, (i, j) in enumerate(struts):
        vi, vj = vmap[i], vmap[j]
        d_s = max(float(math.hypot(P_f64[i, 0] - P_f64[j, 0], P_f64[i, 1] - P_f64[j, 1])), 1e-15)
        dvx = float(v_min[2 * vi] - v_min[2 * vj])
        dvy = float(v_min[2 * vi + 1] - v_min[2 * vj + 1])
        q_coeff[col] = -(dvx * dvx + dvy * dvy) / d_s
    for k_c, (i, j) in enumerate(cables):
        vi, vj = vmap[i], vmap[j]
        d_c = max(float(math.hypot(P_f64[i, 0] - P_f64[j, 0], P_f64[i, 1] - P_f64[j, 1])), 1e-15)
        dvx = float(v_min[2 * vi] - v_min[2 * vj])
        dvy = float(v_min[2 * vi + 1] - v_min[2 * vj + 1])
        q_coeff[m_s + k_c] = (dvx * dvx + dvy * dvy) / d_c

    A_eq_b = sparse.vstack([
        M_eq,
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m),
        ),
    ], format="csc")
    b_eq_b = np.zeros(nrows + 1, dtype=np.float64)
    b_eq_b[nrows] = 2.0

    prestress_status = "lp_failed"
    beta_star: Optional[float] = None
    eq_statuses: List[int] = []
    for ps in (True, False):
        res_b = linprog_highs(
            c=-q_coeff, A_eq=A_eq_b, b_eq=b_eq_b, bounds=[(0.0, None)] * m, method="highs-ds", presolve=ps
        )
        eq_statuses.append(int(getattr(res_b, "status", -1)))
        if res_b.success and res_b.x is not None and np.all(np.isfinite(res_b.x)):
            beta_star = float(np.dot(q_coeff, res_b.x[:m]))
            prestress_status = "exact"
            break

    # Sealed slack fallback is allowed ONLY when primary equality LP returned infeasibility (status == 2),
    # NEVER after solver timeout / iteration limit / numerical failure (status != 2)!
    primary_proven_infeasible = (
        prestress_status == "lp_failed" and len(eq_statuses) > 0 and eq_statuses[-1] == 2
    )
    if primary_proven_infeasible:
        slack_cap = max(1e-8, 10.0 * float(t_sum_core))
        I_nr = sparse.eye(nrows, format="csc", dtype=np.float64)
        A_eq_bs = sparse.vstack([
            sparse.hstack([M_eq, I_nr, -I_nr], format="csc"),
            sparse.csc_matrix(
                (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
                shape=(1, m + 2 * nrows),
            ),
        ], format="csc")
        A_ub_bs = sparse.csc_matrix(
            (
                np.ones(2 * nrows, dtype=np.float64),
                (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64)),
            ),
            shape=(1, m + 2 * nrows),
        )
        c_bs = np.concatenate([-q_coeff, np.zeros(2 * nrows, dtype=np.float64)])
        for ps in (True, False):
            res_bs = linprog_highs(
                c=c_bs,
                A_ub=A_ub_bs,
                b_ub=np.array([slack_cap], dtype=np.float64),
                A_eq=A_eq_bs,
                b_eq=b_eq_b,
                bounds=[(0.0, None)] * (m + 2 * nrows),
                method="highs-ds",
                presolve=ps,
            )
            if res_bs.success and res_bs.x is not None and np.all(np.isfinite(res_bs.x)):
                beta_star = float(np.dot(q_coeff, res_bs.x[:m]))
                prestress_status = "slack"
                break

    if prestress_status not in ("exact", "slack") or beta_star is None or not math.isfinite(beta_star):
        return {
            "prestress_status": "lp_failed",
            "beta_star": None,
            "accel_status": "skipped_blocking_failed",
            "accel_delta2_opt": None,
            "a_orth": None,
            "v_dot_a_orth": None,
        }

    if beta_star >= -1e-7:
        return {
            "prestress_status": prestress_status,
            "beta_star": beta_star,
            "accel_status": "not_needed_nonneg_beta",
            "accel_delta2_opt": None,
            "a_orth": None,
            "v_dot_a_orth": None,
        }

    # Second-order acceleration LP with FREE delta_2: bounds=(None, None)
    n_vars = nrows + 1
    rows_a: List[int] = []
    cols_a: List[int] = []
    vals_a: List[float] = []
    b_ub_a: List[float] = []
    rid = 0
    for (i, j) in struts:
        vi, vj = vmap[i], vmap[j]
        dx = float(P_f64[i, 0] - P_f64[j, 0])
        dy = float(P_f64[i, 1] - P_f64[j, 1])
        dvx = float(v_min[2 * vi] - v_min[2 * vj])
        dvy = float(v_min[2 * vi + 1] - v_min[2 * vj + 1])
        # -<p_i - p_j, a_i - a_j> <= ||v_i - v_j||^2
        rows_a.extend([rid, rid, rid, rid])
        cols_a.extend([2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1])
        vals_a.extend([-dx, -dy, dx, dy])
        b_ub_a.append(dvx * dvx + dvy * dvy)
        rid += 1
    for (i, j) in cables:
        vi, vj = vmap[i], vmap[j]
        dx = float(P_f64[i, 0] - P_f64[j, 0])
        dy = float(P_f64[i, 1] - P_f64[j, 1])
        dvx = float(v_min[2 * vi] - v_min[2 * vj])
        dvy = float(v_min[2 * vi + 1] - v_min[2 * vj + 1])
        # <p_i - p_j, a_i - a_j> - D_gn * delta_2 <= -||v_i - v_j||^2
        rows_a.extend([rid, rid, rid, rid, rid])
        cols_a.extend([2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1, nrows])
        vals_a.extend([dx, dy, -dx, -dy, -float(D_gn)])
        b_ub_a.append(-(dvx * dvx + dvy * dvy))
        rid += 1

    A_ub_a = sparse.csc_matrix((vals_a, (rows_a, cols_a)), shape=(rid, n_vars), dtype=np.float64)
    c_a = np.zeros(n_vars, dtype=np.float64)
    c_a[nrows] = 1.0
    bounds_a: List[Tuple[Optional[float], Optional[float]]] = [(-10.0, 10.0)] * nrows + [(None, None)]

    res_a = None
    for ps in (True, False):
        r_try = linprog_highs(
            c=c_a,
            A_ub=A_ub_a,
            b_ub=np.array(b_ub_a, dtype=np.float64),
            bounds=bounds_a,
            method="highs-ds",
            presolve=ps,
        )
        if r_try.success and r_try.x is not None and np.all(np.isfinite(r_try.x)):
            res_a = r_try
            break

    if res_a is None:
        return {
            "prestress_status": prestress_status,
            "beta_star": beta_star,
            "accel_status": "lp_failed",
            "accel_delta2_opt": None,
            "a_orth": None,
            "v_dot_a_orth": None,
        }

    a_raw = np.array(res_a.x[:nrows], dtype=np.float64)
    delta2_opt = float(res_a.x[nrows])
    # Project orthogonally onto se(2)^perp AND orthogonal to v_min
    a_1 = a_raw - Q_rigid @ (Q_rigid.T @ a_raw)
    v_norm2 = float(np.dot(v_min, v_min))
    a_orth = a_1 - (float(np.dot(a_1, v_min)) / v_norm2) * v_min
    # Second Gram-Schmidt pass for machine-precision orthogonality
    a_orth = a_orth - Q_rigid @ (Q_rigid.T @ a_orth)
    a_orth = a_orth - (float(np.dot(a_orth, v_min)) / v_norm2) * v_min

    return {
        "prestress_status": prestress_status,
        "beta_star": beta_star,
        "accel_status": "ok",
        "accel_delta2_opt": delta2_opt,
        "a_orth": a_orth,
        "v_dot_a_orth": float(np.dot(a_orth, v_min)),
    }


def _split_signed_limbs_int(A_in: Any, n_limbs: int, limb_bits: int = 15) -> List[np.ndarray]:
    mask = (1 << limb_bits) - 1
    limit = 1 << (n_limbs * limb_bits)
    if isinstance(A_in, np.ndarray) and A_in.dtype == np.int64:
        av = np.abs(A_in)
        sgn = np.where(A_in < 0, -1.0, 1.0)
        return [sgn * ((av >> (k * limb_bits)) & mask).astype(np.float64) for k in range(n_limbs)]
    A_rows = A_in.tolist() if (isinstance(A_in, np.ndarray) and A_in.dtype == object) else A_in
    rows = len(A_rows)
    cols = len(A_rows[0]) if rows > 0 else 0
    limbs = [np.zeros((rows, cols), dtype=np.float64) for _ in range(n_limbs)]
    for i in range(rows):
        for j in range(cols):
            val = A_rows[i][j]
            av = -val if val < 0 else val
            if av >= limit:
                raise OverflowError(f"Limb overflow |val|={av}")
            sgn = -1.0 if val < 0 else 1.0
            for k in range(n_limbs):
                dig = (av >> (k * limb_bits)) & mask
                if dig:
                    limbs[k][i, j] = sgn * float(dig)
    return limbs


def exact_limb_matmul_bigint(A_in: Any, B_in: Any, L_A: int, L_B: int, limb_bits: int = 15) -> np.ndarray:
    m, k_dim = A_in.shape if isinstance(A_in, np.ndarray) else (len(A_in), len(A_in[0]))
    k_b, n = B_in.shape if isinstance(B_in, np.ndarray) else (len(B_in), len(B_in[0]))
    if k_b != k_dim:
        raise ValueError("Matmul dimension mismatch")
    la = _split_signed_limbs_int(A_in, L_A, limb_bits)
    lb = _split_signed_limbs_int(B_in, L_B, limb_bits)
    res = np.zeros((m, n), dtype=object)
    for ia in range(L_A):
        for ib in range(L_B):
            shift = (ia + ib) * limb_bits
            prod = la[ia] @ lb[ib]
            prod_i64 = np.rint(prod).astype(np.int64)
            if float(np.max(np.abs(prod - prod_i64))) != 0.0:
                raise RuntimeError("Non-exact BLAS limb product")
            prod_obj = prod_i64.astype(object)
            res += (prod_obj * (1 << shift)) if shift > 0 else prod_obj
    return res


def certify_weyl_rank_and_farkas_branch_ib(
    xs: List[int],
    ys: List[int],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    omega_f64: np.ndarray,
    M_eq_f64: Optional[sparse.csc_matrix] = None,
    rcond: float = 1e-9,
) -> Dict[str, Any]:
    """
    Attempt Branch Ib uncontracted Weyl-Farkas certification on a d_f == 0 full-rank core,
    including iterative 100-digit rcond=1e-9 stress equilibrium refinement before rational quantization.
    """
    guard_not_confirm(len(xs), "certify_weyl_rank_and_farkas_branch_ib")
    nv = len(verts)
    r = 2 * nv - 3
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    nrows = 2 * nv
    vmap = {v: idx for idx, v in enumerate(verts)}
    if r <= 0 or m < r or len(omega_f64) != m or float(np.min(omega_f64)) <= 1e-12:
        return {"ok": False, "status": "nonpositive_or_short_omega"}

    # 100-digit iterative rcond=1e-9 least-squares stress equilibrium refinement (M_eq @ omega = 0)
    with mp.workdps(100):
        col_entries_mp: List[List[Tuple[int, Any]]] = []
        M_dense_f64 = np.zeros((nrows, m), dtype=np.float64) if M_eq_f64 is None else M_eq_f64.toarray()
        for col, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx_i, dy_i = xs[i] - xs[j], ys[i] - ys[j]
            inv_d = mp.mpf(1) / mp.sqrt(mp.mpf(dx_i * dx_i + dy_i * dy_i))
            ux, uy = mp.mpf(dx_i) * inv_d, mp.mpf(dy_i) * inv_d
            col_entries_mp.append([(2 * vi, ux), (2 * vi + 1, uy), (2 * vj, -ux), (2 * vj + 1, -uy)])
            if M_eq_f64 is None:
                M_dense_f64[2 * vi, col] = float(ux)
                M_dense_f64[2 * vi + 1, col] = float(uy)
                M_dense_f64[2 * vj, col] = float(-ux)
                M_dense_f64[2 * vj + 1, col] = float(-uy)
        for k_c, (i, j) in enumerate(cables):
            col = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx_i, dy_i = xs[i] - xs[j], ys[i] - ys[j]
            inv_d = mp.mpf(1) / mp.sqrt(mp.mpf(dx_i * dx_i + dy_i * dy_i))
            ux, uy = mp.mpf(dx_i) * inv_d, mp.mpf(dy_i) * inv_d
            col_entries_mp.append([(2 * vi, -ux), (2 * vi + 1, -uy), (2 * vj, ux), (2 * vj + 1, uy)])
            if M_eq_f64 is None:
                M_dense_f64[2 * vi, col] = float(-ux)
                M_dense_f64[2 * vi + 1, col] = float(-uy)
                M_dense_f64[2 * vj, col] = float(ux)
                M_dense_f64[2 * vj + 1, col] = float(uy)

        M_pinv = np.linalg.pinv(M_dense_f64, rcond=rcond)
        omega_mp = [mp.mpf(float(w)) for w in omega_f64]
        refine_steps = 0
        refine_res_mp = mp.mpf(1)
        for _step in range(12):
            res_mp = [mp.mpf(0) for _ in range(nrows)]
            for col in range(m):
                wc = omega_mp[col]
                for row_i, val_mp in col_entries_mp[col]:
                    res_mp[row_i] += val_mp * wc
            max_r = max((abs(v) for v in res_mp), default=mp.mpf(0))
            refine_res_mp = max_r
            if max_r < mp.mpf("1e-65"):
                break
            r_scaled = np.array([float(v / max_r) for v in res_mp], dtype=np.float64)
            d_om = -(M_pinv @ r_scaled)
            if not np.all(np.isfinite(d_om)):
                break
            omega_try = [omega_mp[k] + mp.mpf(float(d_om[k])) * max_r for k in range(m)]
            if min(omega_try) <= mp.mpf(0):
                break
            omega_mp = omega_try
            refine_steps += 1

        q_om = 1 << 200
        q_om_mp = mp.mpf(q_om)
        omega_rat = [Fraction(max(1, int(mp.nint(w * q_om_mp))), q_om) for w in omega_mp]
        refine_res_f = float(refine_res_mp)

    with iv_workdps(100):
        col_entries_iv: List[List[Tuple[int, Any]]] = []
        for col, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx_i, dy_i = xs[i] - xs[j], ys[i] - ys[j]
            inv_d = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(dx_i * dx_i + dy_i * dy_i))
            ux, uy = mp.iv.mpf(dx_i) * inv_d, mp.iv.mpf(dy_i) * inv_d
            col_entries_iv.append([(2 * vi, ux), (2 * vi + 1, uy), (2 * vj, -ux), (2 * vj + 1, -uy)])
        for k_c, (i, j) in enumerate(cables):
            vi, vj = vmap[i], vmap[j]
            dx_i, dy_i = xs[i] - xs[j], ys[i] - ys[j]
            inv_d = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(dx_i * dx_i + dy_i * dy_i))
            ux, uy = mp.iv.mpf(dx_i) * inv_d, mp.iv.mpf(dy_i) * inv_d
            col_entries_iv.append([(2 * vi, -ux), (2 * vi + 1, -uy), (2 * vj, ux), (2 * vj + 1, uy)])

        weyl_ok = False
        sigma_low = Fraction(0)
        b_used = 28
        for b_bits, L_UVM, L_T in ((28, 2, 5), (42, 3, 7)):
            q = 1 << b_bits
            q_iv = mp.iv.mpf(q)
            col_M_hat: List[List[Tuple[int, int]]] = []
            M_hat_f64 = np.zeros((nrows, m), dtype=np.float64)
            e_sq_iv = mp.iv.mpf(0)
            for col in range(m):
                ents: List[Tuple[int, int]] = []
                for row_i, val_iv in col_entries_iv[col]:
                    val_int = int(mp.nint(val_iv.mid * q))
                    ents.append((row_i, val_int))
                    M_hat_f64[row_i, col] = float(val_int) / float(q)
                    e_sq_iv += (val_iv - mp.iv.mpf(val_int) / q_iv) ** 2
                col_M_hat.append(ents)
            _, e_hi = mpi_to_frac_pair(mp.iv.sqrt(e_sq_iv))
            U_f, s_f, Vt_f = np.linalg.svd(M_hat_f64, full_matrices=False)
            if len(s_f) < r:
                continue
            U_i = np.rint(U_f[:, :r] * float(q)).astype(np.int64)
            V_i = np.rint(Vt_f[:r, :].T * float(q)).astype(np.int64)
            UT = np.ascontiguousarray(U_i.T)
            VT = np.ascontiguousarray(V_i.T)
            if b_bits <= 28:
                T_int: Any = np.zeros((r, m), dtype=np.int64)
                for col in range(m):
                    acc = np.zeros(r, dtype=np.int64)
                    for row_i, mv in col_M_hat[col]:
                        acc += UT[:, row_i] * np.int64(mv)
                    T_int[:, col] = acc
            else:
                UT_o = UT.astype(object)
                T_int = np.zeros((r, m), dtype=object)
                for col in range(m):
                    acc_o = np.zeros(r, dtype=object)
                    for row_i, mv in col_M_hat[col]:
                        acc_o += UT_o[:, row_i] * int(mv)
                    T_int[:, col] = acc_o
            G_U = exact_limb_matmul_bigint(UT, U_i, L_UVM, L_UVM, 15)
            G_V = exact_limb_matmul_bigint(VT, V_i, L_UVM, L_UVM, 15)
            B_int = exact_limb_matmul_bigint(T_int, V_i, L_T, L_UVM, 15)
            sym_abs = np.abs(B_int + B_int.T)
            diag_B = np.diag(B_int)
            gersh_min = min(int(x) for x in (2 * diag_B - (sym_abs.sum(axis=1) - 2 * np.abs(diag_B))))
            max_GU = max(int(x) for x in np.abs(G_U).sum(axis=1))
            max_GV = max(int(x) for x in np.abs(G_V).sum(axis=1))
            lam_lo = Fraction(gersh_min, 2 * (q**3))
            _, u_hi = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(max_GU) / mp.iv.mpf(q * q)))
            _, v_hi = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(max_GV) / mp.iv.mpf(q * q)))
            sigma_low = (
                max(Fraction(0), lam_lo / (u_hi * v_hi) - e_hi)
                if (lam_lo > 0 and u_hi > 0 and v_hi > 0)
                else Fraction(0)
            )
            b_used = b_bits
            if sigma_low > 0:
                weyl_ok = True
                break
        if not weyl_ok:
            return {"ok": False, "status": "failed_weyl", "b_bits": b_used}
        om_iv = [mp.iv.mpf(w.numerator) / mp.iv.mpf(w.denominator) for w in omega_rat]
        res_v = [mp.iv.mpf(0) for _ in range(nrows)]
        for col in range(m):
            wc = om_iv[col]
            for row_i, val_iv in col_entries_iv[col]:
                res_v[row_i] += val_iv * wc
        # Use outward interval squaring (rv ** 2 >= 0 even when 0 in rv!), NEVER rv * rv!
        _, R_hi = mpi_to_frac_pair(mp.iv.sqrt(sum((rv ** 2 for rv in res_v), mp.iv.mpf(0))))
    delta_cert = min(omega_rat) - R_hi / sigma_low
    return {
        "ok": bool(delta_cert > 0),
        "status": "ok" if delta_cert > 0 else "failed_farkas",
        "rcond_used": float(rcond),
        "stress_refine_steps": int(refine_steps),
        "stress_refine_max_res": refine_res_f if math.isfinite(refine_res_f) else None,
        "b_bits": b_used,
        "sigma_low_dec25": frac_to_dec_directed(sigma_low, "d", 25),
        "R_hi_dec25": frac_to_dec_directed(R_hi, "u", 25),
        "delta_cert_dec25": frac_to_dec_directed(delta_cert, "d", 25),
    }


def make_matched_random_kick_se2_perp(
    cid: str,
    r_idx: int,
    nv: int,
    Q_rigid: np.ndarray,
    target_norm: float,
) -> Tuple[np.ndarray, int]:
    """Deterministic se(2)^perp Gaussian random kick matched exactly to target_norm."""
    subseed = 0
    while True:
        rng = np.random.default_rng(deterministic_seed("27A_randkick", cid, r_idx, subseed))
        g = rng.normal(0.0, 1.0, size=(2 * nv,))
        g = g - Q_rigid @ (Q_rigid.T @ g)
        gnorm = float(np.linalg.norm(g))
        if gnorm >= 1e-12:
            return g * (target_norm / gnorm), subseed
        subseed += 1
        if subseed > 64:
            raise RuntimeError("Failed to draw non-degenerate random se(2)^perp kick")


def run_arm27a_target(
    cid: str,
    role: str,
    xs_base: List[int],
    ys_base: List[int],
    Q_base: int,
) -> Dict[str, Any]:
    """Full sealed Arm 27A pipeline for a single target."""
    t0 = time.perf_counter()
    n = len(xs_base)
    guard_not_confirm(n, f"arm27a:{cid}")

    or_base = eval_exact_oracle_from_ints(xs_base, ys_base, Q_base)
    if not or_base.get("exact_ratio_valid"):
        return {
            "cid": cid,
            "role": role,
            "n": n,
            "base_oracle": strip_frac_fields(or_base),
            "gn_status": "empty_core",
            "gn_converged": False,
            "confirm_status": "skipped_gn_not_converged",
            "coords_to_persist": {},
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    s_base = int(or_base["min_d2_int"])
    P_base = ints_to_norm_f64(xs_base, ys_base, s_base, zero_mean=True)

    # Step 2: Direct pool(1e-6) + safe_chord_gn + residual-first batch drop
    gn_res = run_adaptive_batch_drop_gn(P_base, xs_base, ys_base, s_base, max_drops=48)
    coords_to_persist: Dict[str, Dict[str, Any]] = {}

    if not gn_res["gn_converged"]:
        return {
            "cid": cid,
            "role": role,
            "n": n,
            "base_oracle": strip_frac_fields(or_base),
            "gn_status": gn_res["gn_status"],
            "gn_converged": False,
            "max_res_pre_q": gn_res["max_res_pre_q"],
            "max_res_post_q85": None,
            "n_drops": gn_res["n_drops"],
            "n_batch_passes": gn_res["n_batch_passes"],
            "gn_oracle": None,
            "confirm_status": "skipped_gn_not_converged",
            "prestress_schema": "not_applicable",
            "kick_triggered": False,
            "coords_to_persist": coords_to_persist,
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    or_gn = gn_res["oracle_gn"]
    xs85 = gn_res["xs85"]
    ys85 = gn_res["ys85"]
    gn_key = f"27A_gn85_{cid}"
    coords_to_persist[gn_key] = {
        "n": n,
        "Q": str(Q85),
        "exact_ratio_valid": bool(or_gn and or_gn.get("exact_ratio_valid", False)),
        "raw_grid_unit_sep": bool(or_gn and or_gn.get("raw_grid_unit_sep", False)),
        "min_d2_int_str": str(or_gn["min_d2_int"]) if (or_gn and or_gn.get("exact_ratio_valid")) else None,
        "max_d2_int_str": str(or_gn["max_d2_int"]) if (or_gn and or_gn.get("exact_ratio_valid")) else None,
        "c_lo_frac_str": or_gn["c_lo_frac_str"] if (or_gn and or_gn.get("exact_ratio_valid")) else None,
        "c_hi_frac_str": or_gn["c_hi_frac_str"] if (or_gn and or_gn.get("exact_ratio_valid")) else None,
        "xs_int_str": [str(x) for x in xs85],
        "ys_int_str": [str(y) for y in ys85],
        "V_core_gn": gn_res["V_core_gn"],
        "S_core_gn": [[i, j] for (i, j) in gn_res["S_core_gn"]],
        "C_core_gn": [[i, j] for (i, j) in gn_res["C_core_gn"]],
    }

    if not (or_gn and or_gn.get("exact_ratio_valid")):
        return {
            "cid": cid,
            "role": role,
            "n": n,
            "base_oracle": strip_frac_fields(or_base),
            "gn_status": gn_res["gn_status"],
            "gn_converged": True,
            "gn_oracle": strip_frac_fields(or_gn) if or_gn else None,
            "confirm_status": "error_internal",
            "prestress_schema": "not_applicable",
            "kick_triggered": False,
            "coords_to_persist": coords_to_persist,
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    s85 = int(or_gn["min_d2_int"])
    P_gn = ints_to_norm_f64(xs85, ys85, s85, zero_mean=True)
    _, D_gn = _all_pairs_dmin_dmax(P_gn)

    # Step 3: Stall-free Stiemke confirm loop
    conf = _stall_free_confirm_loop_norm(P_gn, gn_res["V_core_gn"], gn_res["S_core_gn"], gn_res["C_core_gn"])
    confirm_status = str(conf["confirm_status"])

    rec: Dict[str, Any] = {
        "cid": cid,
        "role": role,
        "n": n,
        "base_oracle": strip_frac_fields(or_base),
        "gn_status": gn_res["gn_status"],
        "gn_converged": True,
        "gn_cert_key": gn_key,
        "max_res_pre_q": gn_res["max_res_pre_q"],
        "max_res_post_q85": gn_res["max_res_post_q85"],
        "n_drops": gn_res["n_drops"],
        "n_batch_passes": gn_res["n_batch_passes"],
        "gn_oracle": strip_frac_fields(or_gn),
        "confirm_status": confirm_status,
        "confirm_passes": int(conf.get("passes", 0)),
        "confirm_max_z_final": conf.get("max_z_final"),
        "n_v_core": len(conf.get("v_core", [])),
        "n_s_core": len(conf.get("s_core", [])),
        "n_c_core": len(conf.get("c_core", [])),
        "coords_to_persist": coords_to_persist,
    }

    if confirm_status != "ok_below_1e7" or role != "candidate":
        rec["prestress_schema"] = "not_applicable"
        rec["kick_triggered"] = False
        rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return rec

    v_core: List[int] = conf["v_core"]
    s_core: List[Tuple[int, int]] = conf["s_core"]
    c_core: List[Tuple[int, int]] = conf["c_core"]
    coords_to_persist[gn_key]["V_core_ids"] = v_core
    coords_to_persist[gn_key]["struts_core"] = [[i, j] for (i, j) in s_core]
    coords_to_persist[gn_key]["cables_core"] = [[i, j] for (i, j) in c_core]

    # Step 4: Modular rank lower bounds + SVD + Connelly Prestress
    mod_info = modp_ranks_exact_lower_bounds(xs85, ys85, v_core, s_core, c_core)
    rec["mod_ranks"] = mod_info

    M_eq = build_unit_eq_matrix_f64(P_gn, v_core, s_core, c_core)
    nv = len(v_core)
    m_s, m_c = len(s_core), len(c_core)
    U_svd, s_vals, _Vt = np.linalg.svd(M_eq.toarray(), full_matrices=True)
    rank_tol_f64 = int(np.sum(s_vals > 1e-9 * s_vals[0])) if (len(s_vals) > 0 and s_vals[0] > 0) else 0
    d_f = max(0, 2 * nv - 3 - rank_tol_f64)
    rec["rank_tol_f64"] = rank_tol_f64
    rec["d_f"] = d_f

    if d_f == 0:
        _ts_fr, om_fr, om_m_fr = _solve_res1_and_ipm_stress_on_graph(M_eq, m_s, m_c)
        if om_fr is not None and om_m_fr in ("exact", "slack"):
            rec["branch_ib_weyl_farkas"] = certify_weyl_rank_and_farkas_branch_ib(
                xs85, ys85, v_core, s_core, c_core, om_fr, M_eq_f64=M_eq, rcond=1e-9
            )
        else:
            rec["branch_ib_weyl_farkas"] = {"ok": False, "status": "omega_failed"}
        rec["prestress_schema"] = "full_rank_skipped"
        rec["prestress_status"] = "full_rank_no_soft_mode"
        rec["omega_method_status"] = "skipped_full_rank"
        rec["omega_status"] = "skipped_full_rank"
        rec["vrot_err"] = None
        rec["beta_star"] = None
        rec["accel_status"] = "skipped_full_rank"
        rec["accel_delta2_opt"] = None
        rec["kick_triggered"] = False
        rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return rec

    # Soft-mode path (d_f >= 1)
    rec["prestress_schema"] = "soft_mode"
    t_sum_core, omega_core, omega_method_status = _solve_res1_and_ipm_stress_on_graph(M_eq, m_s, m_c)
    omega_status = "ok" if omega_method_status in ("exact", "slack") else "failed"
    rec["t_sum_core"] = t_sum_core
    rec["omega_method_status"] = omega_method_status
    rec["omega_status"] = omega_status

    if omega_status != "ok" or omega_core is None or t_sum_core is None:
        rec["vrot_err"] = None
        rec["prestress_status"] = "lp_failed"
        rec["beta_star"] = None
        rec["accel_status"] = "skipped_omega_failed"
        rec["accel_delta2_opt"] = None
        rec["kick_triggered"] = False
        rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return rec

    Omega_mat = _assemble_stress_laplacian_f64(P_gn, v_core, s_core, c_core, omega_core)
    B_rigid, Q_rigid = build_rigid_basis_f64(P_gn[v_core])
    v_rot = B_rigid[:, 2]
    vrot_err = abs(float(v_rot @ (Omega_mat @ v_rot))) / max(1.0, float(np.dot(v_rot, v_rot)))
    rec["vrot_err"] = vrot_err

    U_null = U_svd[:, rank_tol_f64:]
    C_proj = Q_rigid.T @ U_null
    _Uc, sc, Vtc = np.linalg.svd(C_proj, full_matrices=True)
    r_rig = int(np.sum(sc > 1e-9 * sc[0])) if (len(sc) > 0 and sc[0] > 0) else 0
    V_soft = U_null @ Vtc[r_rig:, :].T
    V_soft, _ = np.linalg.qr(V_soft)
    H_red = V_soft.T @ Omega_mat @ V_soft
    v_min, eigs = select_basis_invariant_min_eigenvector(V_soft, H_red)
    rec["min_eig_H_red"] = float(eigs[0])
    rec["max_eig_H_red"] = float(eigs[-1])
    rec["n_neg_eigs_H_red"] = int(np.sum(eigs < -1e-9))

    lp_info = solve_blocking_and_accel_lp(
        P_gn, D_gn, v_core, s_core, c_core, M_eq, v_min, t_sum_core, Q_rigid
    )
    rec["prestress_status"] = lp_info["prestress_status"]
    rec["beta_star"] = lp_info["beta_star"]
    rec["accel_status"] = lp_info["accel_status"]
    rec["accel_delta2_opt"] = lp_info["accel_delta2_opt"]
    rec["v_dot_a_orth"] = lp_info["v_dot_a_orth"]

    kick_triggered = bool(
        omega_status == "ok"
        and math.isfinite(vrot_err)
        and vrot_err <= 1e-10
        and lp_info["prestress_status"] in ("exact", "slack")
        and lp_info["beta_star"] is not None
        and lp_info["beta_star"] < -1e-7
        and lp_info["accel_status"] == "ok"
        and lp_info["a_orth"] is not None
    )
    rec["kick_triggered"] = kick_triggered

    if kick_triggered:
        t_kick = 2e-3
        a_orth = lp_info["a_orth"]
        disp_pos = t_kick * v_min + 0.5 * (t_kick**2) * a_orth
        disp_neg = -t_kick * v_min + 0.5 * (t_kick**2) * a_orth
        norm_pos = float(np.linalg.norm(disp_pos))
        norm_neg = float(np.linalg.norm(disp_neg))
        norm_match_pos_neg_rel = abs(norm_pos - norm_neg) / max(norm_pos, 1e-15)

        disp_r0, sub0 = make_matched_random_kick_se2_perp(cid, 0, nv, Q_rigid, norm_pos)
        disp_r1, sub1 = make_matched_random_kick_se2_perp(cid, 1, nv, Q_rigid, norm_pos)
        norm_r0 = float(np.linalg.norm(disp_r0))
        norm_r1 = float(np.linalg.norm(disp_r1))

        kick_frames: Dict[str, Any] = {}
        for k_name, disp_vec, cert_tag in (
            ("kick_pos", disp_pos, f"27A_kick_pos_{cid}_q40"),
            ("kick_neg", disp_neg, f"27A_kick_neg_{cid}_q40"),
            ("kick_rand_0", disp_r0, f"27A_kick_rand0_{cid}_q40"),
            ("kick_rand_1", disp_r1, f"27A_kick_rand1_{cid}_q40"),
        ):
            P_k = P_gn.copy()
            for vi, v in enumerate(v_core):
                P_k[v, 0] += float(disp_vec[2 * vi])
                P_k[v, 1] += float(disp_vec[2 * vi + 1])
            opt_k = run_d2_hybrid_v2_and_monotonic_q40_polish(
                P_k,
                gauge_mode="G1_pinned3dof",
                r0=0.02,
                r_max=0.15,
                max_iter=120,
                polish_iters=60,
                label=cert_tag,
            )
            or_k = opt_k["oracle_q40"]
            coords_to_persist[cert_tag] = {
                "n": n,
                "Q": str(Q40),
                "exact_ratio_valid": bool(or_k.get("exact_ratio_valid", False)),
                "raw_grid_unit_sep": bool(or_k.get("raw_grid_unit_sep", False)),
                "min_d2_int_str": str(or_k["min_d2_int"]) if or_k.get("exact_ratio_valid") else None,
                "max_d2_int_str": str(or_k["max_d2_int"]) if or_k.get("exact_ratio_valid") else None,
                "c_lo_frac_str": or_k["c_lo_frac_str"] if or_k.get("exact_ratio_valid") else None,
                "c_hi_frac_str": or_k["c_hi_frac_str"] if or_k.get("exact_ratio_valid") else None,
                "xs_int_str": [str(x) for x in opt_k["xs40"]],
                "ys_int_str": [str(y) for y in opt_k["ys40"]],
            }
            kick_frames[k_name] = {
                "cert_key": cert_tag,
                "disp_norm": float(np.linalg.norm(disp_vec)),
                "exact_ratio_valid": bool(or_k.get("exact_ratio_valid", False)),
                "oracle_q40": strip_frac_fields(or_k),
                "stop_reason": opt_k["stop_reason"],
                "iters_done": opt_k["iters_done"],
            }

        rec["kick_experiment"] = {
            "t_kick": t_kick,
            "kick_disp_norm": norm_pos,
            "norm_pos": norm_pos,
            "norm_neg": norm_neg,
            "norm_rand_0": norm_r0,
            "norm_rand_1": norm_r1,
            "norm_match_pos_neg_rel": norm_match_pos_neg_rel,
            "norm_match_r0_pos_rel": abs(norm_r0 - norm_pos) / max(norm_pos, 1e-15),
            "norm_match_r0_neg_rel": abs(norm_r0 - norm_neg) / max(norm_neg, 1e-15),
            "norm_match_r1_pos_rel": abs(norm_r1 - norm_pos) / max(norm_pos, 1e-15),
            "norm_match_r1_neg_rel": abs(norm_r1 - norm_neg) / max(norm_neg, 1e-15),
            "rand0_subseed": sub0,
            "rand1_subseed": sub1,
            "frames": kick_frames,
        }

    rec["elapsed_sec"] = float(time.perf_counter() - t0)
    return rec


# ---------------------------------------------------------------------------
# 6. Normal-Arc Support Fourier (Exact k=1..12 + Hurwitz-Blaschke k=2..400)
# ---------------------------------------------------------------------------

def compute_normal_arc_fourier(
    xs: List[int],
    ys: List[int],
    s: int,
    label: str = "",
    max_k_hb: int = 400,
) -> Dict[str, Any]:
    guard_not_confirm(len(xs), f"fourier:{label}")
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs, ys)
    m = len(hull_ccw)
    if m < 3:
        raise ValueError(f"Degenerate convex hull ({m} vertices) for {label}")

    with mp.workdps(50):
        inv_sqrt_s = mp.mpf(1) / mp.sqrt(mp.mpf(s))
        hx = [mp.mpf(xs[v]) * inv_sqrt_s for v in hull_ccw]
        hy = [mp.mpf(ys[v]) * inv_sqrt_s for v in hull_ccw]
        two_pi = mp.mpf(2) * mp.pi
        four_pi = mp.mpf(4) * mp.pi

        perim = mp.mpf(0)
        area2 = mp.mpf(0)
        edge_angles = []
        for j in range(m):
            jn = (j + 1) % m
            dx = hx[jn] - hx[j]
            dy = hy[jn] - hy[j]
            perim += mp.hypot(dx, dy)
            area2 += hx[j] * hy[jn] - hx[jn] * hy[j]
            edge_angles.append(mp.atan2(-dx, dy))
        area = mp.mpf("0.5") * abs(area2)

        arcs: List[Tuple[Any, Any]] = []
        arc_sum = mp.mpf(0)
        for j in range(m):
            a_j = edge_angles[(j - 1) % m]
            b_j = edge_angles[j]
            while b_j <= a_j:
                b_j += two_pi
            while b_j - a_j > two_pi:
                b_j -= two_pi
            arcs.append((a_j, b_j))
            arc_sum += b_j - a_j
        if abs(arc_sum - two_pi) >= mp.mpf("1e-35"):
            raise RuntimeError(f"Normal-arc sum error: {arc_sum - two_pi}")

        def J_int(mode_m: int, a: Any, b: Any) -> Any:
            if mode_m == 0:
                return mp.mpc(b - a, 0)
            im = mp.mpc(0, mode_m)
            return (mp.exp(im * b) - mp.exp(im * a)) / im

        h_hat: Dict[int, Any] = {}
        mode_amp: Dict[str, float] = {}
        mode_pow: Dict[str, float] = {}
        for k in range(1, 13):
            acc = mp.mpc(0, 0)
            for j in range(m):
                a_j, b_j = arcs[j]
                z_minus = mp.mpc(hx[j], -hy[j])
                z_plus = mp.mpc(hx[j], hy[j])
                acc += (z_minus * J_int(1 - k, a_j, b_j) + z_plus * J_int(-1 - k, a_j, b_j)) / four_pi
            h_hat[k] = acc
            amp = abs(acc)
            mode_amp[str(k)] = float(amp)
            mode_pow[str(k)] = float(amp * amp)

        odd_power = sum(abs(h_hat[k]) ** 2 for k in (3, 5, 7, 9, 11))
        even_power = sum(abs(h_hat[k]) ** 2 for k in (2, 4, 6, 8, 10, 12))
        tot_power = odd_power + even_power
        odd_fraction: Optional[float] = float(odd_power / tot_power) if float(tot_power) > 1e-30 else None

        hb_rhs = (perim * perim / four_pi - area) / two_pi
        hb_tail_ub = (perim * perim) / (mp.mpf(4) * mp.pi * mp.pi * mp.mpf(max_k_hb))
        perim_f64 = float(perim)
        area_f64 = float(area)
        hb_rhs_f64 = float(hb_rhs)
        hb_tail_ub_f64 = float(hb_tail_ub)

        a_arr = np.array([float(a_j) for a_j, _ in arcs], dtype=np.float64)
        b_arr = np.array([float(b_j) for _, b_j in arcs], dtype=np.float64)
        zm_arr = np.array([complex(float(hx[j]), -float(hy[j])) for j in range(m)], dtype=np.complex128)
        zp_arr = np.array([complex(float(hx[j]), float(hy[j])) for j in range(m)], dtype=np.complex128)

        ks = np.arange(2, max_k_hb + 1, dtype=np.int64)
        m1 = (1 - ks)[:, None].astype(np.float64)
        m2 = (-1 - ks)[:, None].astype(np.float64)
        J1 = (np.exp(1j * m1 * b_arr[None, :]) - np.exp(1j * m1 * a_arr[None, :])) / (1j * m1)
        J2 = (np.exp(1j * m2 * b_arr[None, :]) - np.exp(1j * m2 * a_arr[None, :])) / (1j * m2)
        c_vec = (J1 @ zm_arr + J2 @ zp_arr) / (4.0 * math.pi)
        for k in range(2, min(13, max_k_hb + 1)):
            c_vec[k - 2] = complex(float(mp.re(h_hat[k])), float(mp.im(h_hat[k])))
        amps_sq = np.abs(c_vec) ** 2
        hb_partial_f64 = float(np.sum((ks.astype(np.float64) ** 2 - 1.0) * amps_sq))
        hb_gap_f64 = hb_rhs_f64 - hb_partial_f64
        mode_amps_1_K = [float(abs(h_hat[1]))] + [float(x) for x in np.abs(c_vec)]

    return {
        "label": label,
        "n": len(xs),
        "n_hull_vertices": m,
        "perim_norm": perim_f64,
        "area_norm": area_f64,
        "mode_amplitudes_1_12": mode_amp,
        "mode_powers_1_12": mode_pow,
        "mode_amplitudes_1_400": mode_amps_1_K,
        "odd_power_3_11": float(odd_power),
        "even_power_2_12": float(even_power),
        "odd_fraction": odd_fraction,
        "hb_K": int(max_k_hb),
        "hb_rhs": hb_rhs_f64,
        "hb_partial_sum_K": hb_partial_f64,
        "hb_gap_K": hb_gap_f64,
        "hb_tail_upper_bound_K": hb_tail_ub_f64,
    }


# ---------------------------------------------------------------------------
# 7. Arm 27B: De-Confounded Micro-Odd x Phase x Hull-Peel x Schedule Builders
# ---------------------------------------------------------------------------

def _exact_a2_diameter_peel(center_uv30: Sequence[int], n: int, max_steps: int = 10) -> np.ndarray:
    guard_not_confirm(n, "_exact_a2_diameter_peel")
    u30, v30 = int(center_uv30[0]), int(center_uv30[1])
    R_est = math.sqrt((SQRT3 / (2.0 * math.pi)) * n) * 1.45 + 6.0
    lim = int(math.ceil(R_est / SQRT3_HALF)) + 3
    two_u_v = 2 * u30 + v30
    cands: List[Tuple[int, int, int]] = []
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            dx_k = 60 * a + 30 * b - two_u_v
            dy_k = 30 * b - v30
            K = dx_k * dx_k + 3 * dy_k * dy_k
            cands.append((K, a, b))
    cands.sort()
    chosen = [(a, b) for (_K, a, b) in cands[:n]]
    pool_next = [(a, b) for (_K, a, b) in cands[n : n + max(40, max_steps * 6)]]

    def _lat_d2(p: Tuple[int, int], q: Tuple[int, int]) -> int:
        da = p[0] - q[0]
        db = p[1] - q[1]
        return da * da + da * db + db * db

    def _diam_and_counts(pts: List[Tuple[int, int]]) -> Tuple[int, List[int]]:
        m_pts = len(pts)
        hv, _ = exact_integer_convex_hull_ccw([2 * a + b for a, b in pts], [b for a, b in pts])
        b_max = 0
        for i_h in range(len(hv)):
            pa = pts[hv[i_h]]
            for j_h in range(i_h + 1, len(hv)):
                d2 = _lat_d2(pa, pts[hv[j_h]])
                if d2 > b_max:
                    b_max = d2
        deg_max = [0] * m_pts
        for i_h in range(len(hv)):
            ia = hv[i_h]
            pa = pts[ia]
            for j_h in range(i_h + 1, len(hv)):
                ib = hv[j_h]
                if _lat_d2(pa, pts[ib]) == b_max:
                    deg_max[ia] += 1
                    deg_max[ib] += 1
        return b_max, deg_max

    cur_d2, deg_m = _diam_and_counts(chosen)
    for _step in range(max_steps):
        if not pool_next:
            break
        worst_idx = max(range(n), key=lambda idx: (deg_m[idx], -idx))
        if deg_m[worst_idx] == 0:
            break
        improved = False
        for p_idx, cand_pt in enumerate(pool_next[:24]):
            trial = list(chosen)
            trial[worst_idx] = cand_pt
            new_d2, new_deg = _diam_and_counts(trial)
            if new_d2 < cur_d2:
                old_pt = chosen[worst_idx]
                chosen = trial
                cur_d2, deg_m = new_d2, new_deg
                pool_next.pop(p_idx)
                pool_next.append(old_pt)
                improved = True
                break
        if not improved:
            break

    sx = (u30 + 0.5 * v30) / 30.0
    sy = (SQRT3_HALF * v30) / 30.0
    return np.array(
        [[float(a) + 0.5 * float(b) - sx, SQRT3_HALF * float(b) - sy] for a, b in chosen],
        dtype=np.float64,
    )


def _select_constant_width_a2_lattice(
    n_take: int,
    z_sh: Tuple[float, float],
    beta3: float,
    phi3: float,
) -> List[Tuple[int, int]]:
    guard_not_confirm(n_take, "_select_constant_width_a2_lattice")
    if 8.0 * abs(beta3) >= 0.5 - 1e-9:
        raise ValueError(f"Non-convex support function beta3={beta3}")
    lim = int(math.ceil(math.sqrt(n_take))) + 8
    thetas = (2.0 * math.pi / 360.0) * np.arange(360, dtype=np.float64)
    U = np.column_stack([np.cos(thetas), np.sin(thetas)])
    h_vals = 0.5 + beta3 * np.cos(3.0 * thetas + phi3)
    if float(np.min(h_vals)) <= 0.0:
        raise ValueError("Non-positive support function values")

    ab_list: List[Tuple[int, int]] = []
    coords_list: List[Tuple[float, float]] = []
    sx, sy = float(z_sh[0]), float(z_sh[1])
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            ab_list.append((a, b))
            coords_list.append((float(a) + 0.5 * float(b) - sx, SQRT3_HALF * float(b) - sy))
    pts = np.array(coords_list, dtype=np.float64)
    rhos = np.max((pts @ U.T) / h_vals[None, :], axis=1)

    order = sorted(
        range(len(ab_list)),
        key=lambda idx: (
            float(rhos[idx]),
            ab_list[idx][0] ** 2 + ab_list[idx][0] * ab_list[idx][1] + ab_list[idx][1] ** 2,
            ab_list[idx][0],
            ab_list[idx][1],
        ),
    )
    return [ab_list[idx] for idx in order[:n_take]]


def _peel_18_exact_hull(pts_lat_in: List[Tuple[int, int]], n_target: int) -> List[Tuple[int, int]]:
    guard_not_confirm(n_target, "_peel_18_exact_hull")
    guard_not_confirm(len(pts_lat_in), "_peel_18_exact_hull_in")
    pts_lat = list(pts_lat_in)
    while len(pts_lat) > n_target:
        hv, _ = _exact_integer_convex_hull_ccw_raw([2 * a + b for a, b in pts_lat], [b for a, b in pts_lat])
        b_max = 0
        for i_h in range(len(hv)):
            pa = pts_lat[hv[i_h]]
            for j_h in range(i_h + 1, len(hv)):
                pb = pts_lat[hv[j_h]]
                da, db = pa[0] - pb[0], pa[1] - pb[1]
                d2 = da * da + da * db + db * db
                if d2 > b_max:
                    b_max = d2
        deg_max = [0] * len(pts_lat)
        for i_h in range(len(hv)):
            ia = hv[i_h]
            pa = pts_lat[ia]
            for j_h in range(i_h + 1, len(hv)):
                ib = hv[j_h]
                pb = pts_lat[ib]
                da, db = pa[0] - pb[0], pa[1] - pb[1]
                if da * da + da * db + db * db == b_max:
                    deg_max[ia] += 1
                    deg_max[ib] += 1
        worst_idx = max(
            range(len(pts_lat)),
            key=lambda idx: (
                deg_max[idx],
                -(pts_lat[idx][0] ** 2 + pts_lat[idx][0] * pts_lat[idx][1] + pts_lat[idx][1] ** 2),
                -pts_lat[idx][0],
                -pts_lat[idx][1],
            ),
        )
        pts_lat.pop(worst_idx)
    if len(pts_lat) != n_target:
        raise RuntimeError(f"Peel target mismatch {len(pts_lat)} != {n_target}")
    return pts_lat


def _apply_radial_bow(P: np.ndarray, kappa: float) -> np.ndarray:
    P_c = P - np.mean(P, axis=0, keepdims=True)
    rad = np.hypot(P_c[:, 0], P_c[:, 1])
    r_max = max(float(np.max(rad)), 1e-9)
    scale = 1.0 - kappa * (rad / r_max) ** 2
    return P_c * scale[:, None]


_ARM27B_CELL_PARAMS: Dict[str, Tuple[str, float, float]] = {
    "ctrl_peel10_s2_bow004": ("peel10", 0.0, 0.0),
    "ctrl_peel18_b3_000": ("peel18", 0.000, math.pi / 6.0),
    "micro3_h025_pi6": ("peel18", 0.025, math.pi / 6.0),
    "micro3_h050_pi6": ("peel18", 0.050, math.pi / 6.0),
    "micro3_h075_pi6": ("peel18", 0.075, math.pi / 6.0),
    "micro3_h100_pi6": ("peel18", 0.100, math.pi / 6.0),
    "micro3_h025_pi12": ("peel18", 0.025, math.pi / 12.0),
    "micro3_h050_pi12": ("peel18", 0.050, math.pi / 12.0),
}


def build_arm27b_init(
    n: int,
    cell: str,
    k_rep: int,
    center_uv30: Optional[Sequence[int]] = None,
) -> Tuple[np.ndarray, str]:
    """
    Build deterministic C-contiguous <f8 pre-schedule initial cloud for Arm 27B (Spec v6 §3),
    returning (P_init, init_array_sha256).
    """
    guard_not_confirm(n, f"build_arm27b_init:{cell}")
    if cell not in _ARM27B_CELL_PARAMS:
        raise ValueError(f"Unknown Arm 27B cell: {cell}")
    uv = CENTER_UV30_BY_N[n] if center_uv30 is None else tuple(center_uv30)
    u30, v30 = int(uv[0]), int(uv[1])
    c_shift = ((u30 + 0.5 * v30) / 30.0, (SQRT3_HALF * v30) / 30.0)
    mode, amp, phi3 = _ARM27B_CELL_PARAMS[cell]

    if mode == "peel10":
        P = _exact_a2_diameter_peel(uv, n, max_steps=10)
        P = _apply_radial_bow(P, 0.004)
    else:
        guard_not_confirm(n + 18, f"build_arm27b_init_peel18:{cell}")
        D_e = math.sqrt((2.0 * SQRT3 / math.pi) * float(n))
        beta3 = 2.0 * amp / D_e
        chosen = _select_constant_width_a2_lattice(n + 18, c_shift, beta3, phi3)
        pts_lat = _peel_18_exact_hull(chosen, n)
        P = np.array(
            [[float(a) + 0.5 * float(b) - c_shift[0], SQRT3_HALF * float(b) - c_shift[1]] for a, b in pts_lat],
            dtype=np.float64,
        )
        P = _apply_radial_bow(P, 0.004)

    rng = np.random.default_rng(deterministic_seed("27B", n, cell, k_rep))
    P = P + rng.normal(0.0, 1e-3, size=P.shape)
    P = P - np.mean(P, axis=0, keepdims=True)
    d_min, _ = _all_pairs_dmin_dmax(P)
    if d_min <= 0.0 or not math.isfinite(d_min):
        raise RuntimeError(f"Invalid seed separation d_min={d_min}")
    P = P / d_min
    P = P - np.mean(P, axis=0, keepdims=True)
    P_out = np.ascontiguousarray(P, dtype="<f8")
    return P_out, sha256_array(P_out)


# ---------------------------------------------------------------------------
# 8. Arm 27C: Exact Step-7 Mobility, Non-Self 1D Glide, Exact Kabsch iv,
#    Quantized Pockets, Pure int/Fraction Segment Oracle, & Rooted A2 Grains
# ---------------------------------------------------------------------------

def _certify_single_ray_exact_fraction(
    xs: List[int], ys: List[int], p: int, s: int, b: int, ux: int, uy: int
) -> Dict[str, Any]:
    A = ux * ux + uy * uy
    if A <= 0:
        raise ValueError("Zero ray vector in _certify_single_ray_exact_fraction")
    S = 1 << 40
    S2 = S * S
    xp, yp = xs[p], ys[p]
    n = len(xs)

    k_min: Optional[int] = None
    for q in range(n):
        if q == p:
            continue
        dx = xp - xs[q]
        dy = yp - ys[q]
        Bq = dx * ux + dy * uy
        Cq = dx * dx + dy * dy
        if Bq < 0:
            delta_s = Bq * Bq - A * (Cq - s)
            if delta_s > 0:
                prod_s = delta_s * S2
                r_ceil = math.isqrt(prod_s - 1) + 1
                num_s = (-Bq) * S - r_ceil
                k_s = 0 if num_s <= 0 else num_s // A
                if k_min is None or k_s < k_min:
                    k_min = k_s
        delta_c = Bq * Bq + A * (b - Cq)
        if delta_c < 0:
            k_min = 0
            break
        r_floor = math.isqrt(delta_c * S2)
        num_c = (-Bq) * S + r_floor
        k_c = 0 if num_c <= 0 else num_c // A
        if k_min is None or k_c < k_min:
            k_min = k_c

    k_cert = 0 if (k_min is None or k_min < 0) else k_min

    def verify_k(kv: int) -> bool:
        if kv < 0:
            return False
        if kv == 0:
            return True
        T = Fraction(kv, S)
        for q in range(n):
            if q == p:
                continue
            dx = xp - xs[q]
            dy = yp - ys[q]
            Bq = dx * ux + dy * uy
            Cq = dx * dx + dy * dy
            fT = A * T * T + 2 * Bq * T + Cq
            if Cq > b or fT > b:
                return False
            t_star = Fraction(-Bq, A)
            if t_star <= 0:
                fmin = Fraction(Cq)
            elif t_star >= T:
                fmin = fT
            else:
                fmin = A * t_star * t_star + 2 * Bq * t_star + Cq
            if fmin < s:
                return False
        return True

    while k_cert > 0 and not verify_k(k_cert):
        k_cert -= 1
    if not verify_k(k_cert):
        raise RuntimeError(f"Exact Fraction ray check failed at k_cert=0 for vertex {p}")

    rho_sq = Fraction(k_cert * k_cert * A, S2 * s)
    with iv_workdps(100):
        if rho_sq == 0:
            rho_lo, rho_hi = Fraction(0), Fraction(0)
        else:
            rho_iv = mp.iv.sqrt(mp.iv.mpf(rho_sq.numerator) / mp.iv.mpf(rho_sq.denominator))
            rho_lo, rho_hi = mpi_to_frac_pair(rho_iv)
    return {
        "ux": int(ux),
        "uy": int(uy),
        "k_cert": int(k_cert),
        "S": S,
        "rho_sq_frac": rho_sq,
        "rho_lo_frac": rho_lo,
        "rho_hi_frac": rho_hi,
        "rho_lo_f64": frac_to_float_down(rho_lo),
        "rho_lo_str": frac_to_dec_directed(rho_lo, "d", 25),
        "rho_hi_str": frac_to_dec_directed(rho_hi, "u", 25),
    }


def compute_strict_interior_step7_mobility(
    xs: List[int],
    ys: List[int],
    s: int,
    b: int,
    r_thresh: Fraction = Fraction(1, 10**6),
) -> Dict[str, Any]:
    """
    Matched exact CCW-hull det2 > 0 strict-interior Step-7 mobility (Spec v6 §4.1):
    0 strict-interior sites is explicitly step7_status == 'ok' with n_int_mob == 0.
    """
    n = len(xs)
    guard_not_confirm(n, "compute_strict_interior_step7_mobility")
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs, ys)
    strict_int = [v for v in range(n) if is_strict_interior_vertex_int(xs, ys, hull_ccw, v)]
    if len(strict_int) == 0:
        return {
            "step7_status": "ok",
            "hull_ccw": hull_ccw,
            "n_strict_int": 0,
            "n_int_mob": 0,
            "mobile_sites": [],
            "witnesses": [],
        }

    Q_dir = 1 << 30
    strut_rhs = s * ((10**6 + 1) ** 2)
    cable_rhs = b * ((10**6 - 1) ** 2)
    scale_12 = 10**12
    P_f = ints_to_norm_f64(xs, ys, s, zero_mean=False)

    witnesses: List[Dict[str, Any]] = []
    mobile_sites: List[Dict[str, Any]] = []

    for p in strict_int:
        xp, yp = xs[p], ys[p]
        rays: List[Tuple[float, int, int, int, str]] = []
        for q in range(n):
            if q == p:
                continue
            dx = xp - xs[q]
            dy = yp - ys[q]
            d2 = dx * dx + dy * dy
            if d2 * scale_12 <= strut_rhs:
                ang = math.atan2(float(P_f[p, 1] - P_f[q, 1]), float(P_f[p, 0] - P_f[q, 0]))
                rays.append((ang, q, dx, dy, "s"))
            elif d2 * scale_12 >= cable_rhs:
                ang = math.atan2(float(P_f[q, 1] - P_f[p, 1]), float(P_f[q, 0] - P_f[p, 0]))
                rays.append((ang, q, -dx, -dy, "c"))

        cands: List[Tuple[int, int]] = []
        note = "ok"
        if len(rays) == 0:
            cands = [(1, 0)]
            note = "zero_rays"
        elif len(rays) == 1:
            _ang, _q, rx, ry, _k = rays[0]
            r_norm = max(math.hypot(float(rx), float(ry)), 1e-15)
            ux = int(round((float(rx) / r_norm) * Q_dir))
            uy = int(round((float(ry) / r_norm) * Q_dir))
            if ux == 0 and uy == 0:
                ux = 1
            cands = [(ux, uy)]
            note = "single_ray"
        else:
            rays.sort(key=lambda t: (t[0], t[1]))
            best_gap = -1.0
            best_idx = 0
            for k in range(len(rays)):
                a0 = rays[k][0]
                a1 = rays[k + 1][0] if k + 1 < len(rays) else rays[0][0] + 2.0 * math.pi
                gap = a1 - a0
                if gap > best_gap:
                    best_gap = gap
                    best_idx = k
            if best_gap < math.pi - 1e-12:
                note = "no_single_ray_gap"
                cands = []
            elif abs(best_gap - math.pi) <= 1e-12:
                _ang, _q, rx, ry, _k = rays[best_idx]
                g = math.gcd(abs(rx), abs(ry))
                rx_r, ry_r = rx // max(1, g), ry // max(1, g)
                cands = [(-ry_r, rx_r), (ry_r, -rx_r)]
                note = "antipodal_pi_perp"
            else:
                theta_a = rays[best_idx][0]
                theta_esc = theta_a + 0.5 * best_gap + math.pi
                ux = int(round(math.cos(theta_esc) * Q_dir))
                uy = int(round(math.sin(theta_esc) * Q_dir))
                if ux == 0 and uy == 0:
                    ux = 1
                cands = [(ux, uy)]
                note = "gap_gt_pi"

        if not cands:
            w_best = {
                "vertex": int(p),
                "note": note,
                "n_active_rays": len(rays),
                "rho_sq_frac": Fraction(0),
                "rho_lo_frac": Fraction(0),
                "rho_hi_frac": Fraction(0),
                "rho_lo_f64": 0.0,
                "rho_lo_str": "0",
                "rho_hi_str": "0",
            }
        else:
            evals = [_certify_single_ray_exact_fraction(xs, ys, p, s, b, ux, uy) for (ux, uy) in cands]
            evals.sort(key=lambda d: d["rho_sq_frac"], reverse=True)
            w_best = evals[0]
            w_best["vertex"] = int(p)
            w_best["note"] = note
            w_best["n_active_rays"] = len(rays)

        witnesses.append(strip_frac_fields(w_best))
        if w_best["rho_lo_frac"] > r_thresh:
            mobile_sites.append({
                "idx": int(p),
                "rho_step7_lo_frac": w_best["rho_lo_frac"],
                "rho_step7_lo_f64": float(w_best["rho_lo_f64"]),
                "rho_step7_lo_str": w_best["rho_lo_str"],
            })

    mobile_sites.sort(key=lambda d: (-d["rho_step7_lo_frac"], d["idx"]))
    return {
        "step7_status": "ok",
        "hull_ccw": hull_ccw,
        "n_strict_int": len(strict_int),
        "n_int_mob": len(mobile_sites),
        "mobile_sites": mobile_sites,
        "witnesses": witnesses,
    }


def apply_chain_glide_transfer(
    P_base: np.ndarray,
    chain: Sequence[int],
    z_target: np.ndarray,
) -> Tuple[np.ndarray, int]:
    """
    Zero-duplicate 1D chain transfer (Spec v6 §4.1.2):
      chain = [c_0 (= v_rat), c_1, ..., c_{L-1} (= v_end)], L >= 2.
      Shift c_m -> P_base[c_{m-1}] for m = 1..L-1; write P_new[v_rat] = z_target.
      Returns (P_new, inserted_idx = v_rat).
    """
    guard_not_confirm(len(P_base), "apply_chain_glide_transfer")
    if len(chain) < 2:
        raise ValueError("Chain transfer requires len(chain) >= 2")
    if len(set(chain)) != len(chain):
        raise ValueError("Chain contains duplicate indices")
    P_new = np.array(P_base, dtype=np.float64, copy=True)
    for m in range(1, len(chain)):
        P_new[int(chain[m])] = P_base[int(chain[m - 1])]
    v_rat = int(chain[0])
    P_new[v_rat] = np.array(z_target, dtype=np.float64)
    return P_new, v_rat


def certify_kabsch_final_non_self_iv(
    xs_base: List[int],
    ys_base: List[int],
    s_base: int,
    xs_fin: List[int],
    ys_fin: List[int],
    s_fin: int,
    anchors_E: Sequence[int],
    v_rat: int,
    inserted_idx: int,
) -> Dict[str, Any]:
    """
    Closed-form 2D proper-rotation (det R = +1) Kabsch alignment in mpmath.iv (iv.dps = 100)
    on correspondence anchors E_base, using iv.sqrt(C**2 + S**2) and _mpi_ tuple decoding.
    """
    n = len(xs_base)
    guard_not_confirm(n, "certify_kabsch_final_non_self_iv")
    if len(anchors_E) < 2:
        return {
            "align_status": "degenerate_alignment",
            "norm_lo_frac": Fraction(0),
            "norm_lo_frac_str": "0/1",
            "d2_final_lo_frac": None,
            "d2_final_hi_frac": None,
            "final_non_self_verdict": "degenerate",
            "final_non_self_ok": False,
            "final_return_to_orig": False,
        }

    with iv_workdps(100):
        inv_sb = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(s_base))
        inv_sf = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(s_fin))
        k_anc = mp.iv.mpf(len(anchors_E))

        yb_x = [mp.iv.mpf(xs_base[idx]) * inv_sb for idx in anchors_E]
        yb_y = [mp.iv.mpf(ys_base[idx]) * inv_sb for idx in anchors_E]
        xf_x = [mp.iv.mpf(xs_fin[idx]) * inv_sf for idx in anchors_E]
        xf_y = [mp.iv.mpf(ys_fin[idx]) * inv_sf for idx in anchors_E]

        mu_bx = sum(yb_x, mp.iv.mpf(0)) / k_anc
        mu_by = sum(yb_y, mp.iv.mpf(0)) / k_anc
        mu_fx = sum(xf_x, mp.iv.mpf(0)) / k_anc
        mu_fy = sum(xf_y, mp.iv.mpf(0)) / k_anc

        C_iv = mp.iv.mpf(0)
        S_iv = mp.iv.mpf(0)
        for a in range(len(anchors_E)):
            xi = xf_x[a] - mu_fx
            ui = xf_y[a] - mu_fy
            yi = yb_x[a] - mu_bx
            vi = yb_y[a] - mu_by
            C_iv += xi * yi + ui * vi
            S_iv += xi * vi - ui * yi

        norm_iv = mp.iv.sqrt(C_iv**2 + S_iv**2)
        try:
            norm_lo, norm_hi = mpi_to_frac_pair(norm_iv)
        except Exception:
            return {
                "align_status": "degenerate_alignment",
                "norm_lo_frac": Fraction(0),
                "norm_lo_frac_str": "0/1",
                "d2_final_lo_frac": None,
                "d2_final_hi_frac": None,
                "final_non_self_verdict": "degenerate",
                "final_non_self_ok": False,
                "final_return_to_orig": False,
            }

        if norm_lo <= Fraction(1, 10**12):
            return {
                "align_status": "degenerate_alignment",
                "norm_lo_frac": norm_lo,
                "norm_hi_frac": norm_hi,
                "norm_lo_frac_str": frac_to_str(norm_lo),
                "norm_hi_frac_str": frac_to_str(norm_hi),
                "d2_final_lo_frac": None,
                "d2_final_hi_frac": None,
                "final_non_self_verdict": "degenerate",
                "final_non_self_ok": False,
                "final_return_to_orig": False,
            }

        cos_iv = C_iv / norm_iv
        sin_iv = S_iv / norm_iv
        dx_f = mp.iv.mpf(xs_fin[inserted_idx]) * inv_sf - mu_fx
        dy_f = mp.iv.mpf(ys_fin[inserted_idx]) * inv_sf - mu_fy
        p_al_x = cos_iv * dx_f - sin_iv * dy_f + mu_bx
        p_al_y = sin_iv * dx_f + cos_iv * dy_f + mu_by
        orig_x = mp.iv.mpf(xs_base[v_rat]) * inv_sb
        orig_y = mp.iv.mpf(ys_base[v_rat]) * inv_sb
        d2_iv = (p_al_x - orig_x) ** 2 + (p_al_y - orig_y) ** 2
        d2_lo, d2_hi = mpi_to_frac_pair(d2_iv)

    if d2_lo >= Fraction(1, 1):
        verdict = "non_self"
    elif d2_hi < Fraction(1, 1):
        verdict = "returned"
    else:
        verdict = "straddle"

    return {
        "align_status": "ok",
        "norm_lo_frac": norm_lo,
        "norm_hi_frac": norm_hi,
        "norm_lo_frac_str": frac_to_str(norm_lo),
        "norm_hi_frac_str": frac_to_str(norm_hi),
        "d2_final_lo_frac": d2_lo,
        "d2_final_hi_frac": d2_hi,
        "d2_final_lo_frac_str": frac_to_str(d2_lo),
        "d2_final_hi_frac_str": frac_to_str(d2_hi),
        "d2_final_lo_f64": frac_to_float_down(d2_lo),
        "d2_final_hi_f64": frac_to_float_up(d2_hi),
        "final_non_self_verdict": verdict,
        "final_non_self_ok": bool(verdict == "non_self"),
        "final_return_to_orig": bool(verdict == "returned"),
    }


_NOTCH_GRID: Tuple[Tuple[float, float], ...] = (
    (0.5, 0.0),
    (0.75, 0.0),
    (1.0, 0.0),
    (0.5, -math.pi / 12.0),
    (0.5, math.pi / 12.0),
    (0.75, -math.pi / 12.0),
    (0.75, math.pi / 12.0),
    (1.0, -math.pi / 12.0),
    (1.0, math.pi / 12.0),
)

# Exact algebraic representation matching _NOTCH_GRID 1-for-1:
# (rho4, d_step) with rho = rho4 / 4 and delta_theta = d_step * pi / 12.
_NOTCH_GRID_EXACT: Tuple[Tuple[int, int], ...] = (
    (2, 0),
    (3, 0),
    (4, 0),
    (2, -1),
    (2, 1),
    (3, -1),
    (3, 1),
    (4, -1),
    (4, 1),
)


def _build_trig_pi12_exact_table() -> Dict[int, Tuple[int, int, int, int, int]]:
    """
    Exact Q(sqrt(2), sqrt(3)) table for m * pi / 12 (m = 0..23):
      cos(m*pi/12) = sqrt(mult_K) * (cx0_4 + cx3_4 * sqrt(3)) / 4
      sin(m*pi/12) = sqrt(mult_K) * (sy0_4 + sy3_4 * sqrt(3)) / 4
    where mult_K in {1, 2} and cx0_4, cx3_4, sy0_4, sy3_4 are exact integers.
    """
    base = {
        0: (1, 4, 0, 0, 0),
        1: (2, 1, 1, -1, 1),
        2: (1, 0, 2, 2, 0),
        3: (2, 2, 0, 2, 0),
        4: (1, 2, 0, 0, 2),
        5: (2, -1, 1, 1, 1),
    }
    tbl: Dict[int, Tuple[int, int, int, int, int]] = {}
    for m in range(24):
        q_rot, rem = divmod(m, 6)
        mk, c0, c3, s0, s3 = base[rem]
        for _ in range(q_rot):
            c0, c3, s0, s3 = -s0, -s3, c0, c3
        tbl[m] = (mk, c0, c3, s0, s3)
    return tbl


_TRIG_PI12_EXACT: Dict[int, Tuple[int, int, int, int, int]] = _build_trig_pi12_exact_table()


def _exact_sign_p_plus_q_sqrt3_int(p: int, q: int) -> int:
    """Exact sign in {-1, 0, +1} of p + q * sqrt(3) for pure Python integers p, q."""
    if q == 0:
        return 1 if p > 0 else (-1 if p < 0 else 0)
    if p == 0:
        return 1 if q > 0 else -1
    sp = 1 if p > 0 else -1
    sq = 1 if q > 0 else -1
    if sp == sq:
        return sp
    diff = p * p - 3 * q * q
    return sp if diff > 0 else sq


def _exact_sign_a_plus_sqrtk_pq_int(A: int, K: int, p: int, q: int) -> int:
    """
    Exact sign in {-1, 0, +1} of A + sqrt(K) * (p + q * sqrt(3))
    for pure Python integers A, K > 0, p, q. Zero floating-point error!
    """
    su = _exact_sign_p_plus_q_sqrt3_int(p, q)
    if su == 0:
        return 1 if A > 0 else (-1 if A < 0 else 0)
    if A == 0:
        return su
    sa = 1 if A > 0 else -1
    if sa == su:
        return sa
    # Opposite signs: compare A^2 vs K * (p + q*sqrt(3))^2 = K*(p^2 + 3*q^2) + (2*K*p*q)*sqrt(3)
    sd = _exact_sign_p_plus_q_sqrt3_int(A * A - K * (p * p + 3 * q * q), -2 * K * p * q)
    if sd == 0:
        return 0
    return sa if sd > 0 else su


def _certify_notch_candidate_exact(
    xs_base: List[int],
    ys_base: List[int],
    s_base: int,
    b_base_int: int,
    hull_ccw_base: List[int],
    v_rat: int,
    v_end: int,
    ri: int,
    rho4: int,
    d_step: int,
) -> Tuple[bool, int]:
    """
    Exact algebraic certification (pure Python int over Q(sqrt(3), sqrt(K)), zero float/mpf rounding!)
    of all three Spec v6 §4.1 notch predicates for z = P_base[v_end] + (rho4/4)*(cos(ang), sin(ang)):
      1. Strict CCW hull containment: det2(P[eb] - P[ea], z - P[ea]) > 0 on every hull edge.
      2. Dispatch non-self exclusion: ||z - P_base[v_rat]||^2 >= 1.
      3. Retained diameter containment: ||z - P_base[q]||^2 <= b_base / s_base for all q != v_end.
    Returns (passes_all_three, exact_sign_dist_orig2_minus_1).
    """
    n = len(xs_base)
    m_hull = len(hull_ccw_base)
    if m_hull < 3:
        return False, -1
    m_ang = (4 * ri + d_step) % 24
    mult_K, cx0_4, cx3_4, sy0_4, sy3_4 = _TRIG_PI12_EXACT[m_ang]
    K_rad = mult_K * s_base
    x_end, y_end = xs_base[v_end], ys_base[v_end]

    # 1. Exact strict CCW hull containment (exact boundary det == 0 is REJECTED!)
    for r_h in range(m_hull):
        ea = hull_ccw_base[r_h]
        eb = hull_ccw_base[(r_h + 1) % m_hull]
        ux = xs_base[eb] - xs_base[ea]
        uy = ys_base[eb] - ys_base[ea]
        vx = x_end - xs_base[ea]
        vy = y_end - ys_base[ea]
        A_det = 16 * (ux * vy - uy * vx)
        p_det = rho4 * (ux * sy0_4 - uy * cx0_4)
        q_det = rho4 * (ux * sy3_4 - uy * cx3_4)
        if _exact_sign_a_plus_sqrtk_pq_int(A_det, K_rad, p_det, q_det) != 1:
            return False, -1

    # 2. Exact non-self exclusion: ||z - P_base[v_rat]||^2 >= 1
    dx_o = x_end - xs_base[v_rat]
    dy_o = y_end - ys_base[v_rat]
    A_orig = 16 * (dx_o * dx_o + dy_o * dy_o) + s_base * (rho4 * rho4 - 16)
    p_orig = 2 * rho4 * (dx_o * cx0_4 + dy_o * sy0_4)
    q_orig = 2 * rho4 * (dx_o * cx3_4 + dy_o * sy3_4)
    sgn_orig = _exact_sign_a_plus_sqrtk_pq_int(A_orig, K_rad, p_orig, q_orig)
    if sgn_orig < 0:
        return False, sgn_orig

    # 3. Exact retained diameter containment: ||z - P_base[q]||^2 <= b_base / s_base for all q != v_end
    s_rho4_sq = s_base * (rho4 * rho4)
    for q_idx in range(n):
        if q_idx == v_end:
            continue
        dx_q = x_end - xs_base[q_idx]
        dy_q = y_end - ys_base[q_idx]
        A_q = 16 * (dx_q * dx_q + dy_q * dy_q - b_base_int) + s_rho4_sq
        p_q = 2 * rho4 * (dx_q * cx0_4 + dy_q * sy0_4)
        q_q = 2 * rho4 * (dx_q * cx3_4 + dy_q * sy3_4)
        if _exact_sign_a_plus_sqrtk_pq_int(A_q, K_rad, p_q, q_q) > 0:
            return False, sgn_orig

    return True, sgn_orig


def _exact_raw_f64_d2_extrema_frac(P_f64: np.ndarray) -> Tuple[Fraction, Fraction]:
    """
    Compute 100% exact raw nonlinear all-pairs squared distance extrema (d2_min, d2_max)
    of a float64 cloud by converting exact dyadic IEEE-754 ratios to common-shift big integers.
    """
    n = len(P_f64)
    guard_not_confirm(n, "_exact_raw_f64_d2_extrema_frac")
    ratios_x: List[Tuple[int, int]] = []
    ratios_y: List[Tuple[int, int]] = []
    max_exp = 0
    for i in range(n):
        nx, dx = float(P_f64[i, 0]).as_integer_ratio()
        ny, dy = float(P_f64[i, 1]).as_integer_ratio()
        ex = dx.bit_length() - 1
        ey = dy.bit_length() - 1
        ratios_x.append((nx, ex))
        ratios_y.append((ny, ey))
        if ex > max_exp:
            max_exp = ex
        if ey > max_exp:
            max_exp = ey
    ix = [nx << (max_exp - ex) for (nx, ex) in ratios_x]
    iy = [ny << (max_exp - ey) for (ny, ey) in ratios_y]
    s_raw, b_raw = exact_all_pairs_extrema_bigint(ix, iy)
    denom = 1 << (2 * max_exp)
    return Fraction(s_raw, denom), Fraction(b_raw, denom)


def _run_local_frozen_hull_min_sep_lp(
    P_start: np.ndarray,
    D_base: float,
    hull_set: Set[int],
    chain: Sequence[int],
    z_target: np.ndarray,
    max_steps: int = 5,
    box_lim: float = 0.25,
) -> Tuple[str, np.ndarray, float, float]:
    """
    Up to 5 sequential local frozen-hull min-separation LPs (Spec v6 §4.1.3):
    Hold E_base fixed; strictly registered cumulative box bounds |dx|, |dy| <= 0.25
    on chain + 1-ring within 1.35 excluding E_base; maximize t >= 0 (unbounded above)
    s.t. linearized pairwise dist >= t for pairs within 1.6 (guard d_ij > 1e-12 else
    'lp_failed') and active cables <= D_base.
    """
    guard_not_confirm(len(P_start), "_run_local_frozen_hull_min_sep_lp")
    n = len(P_start)
    P_cur = np.array(P_start, dtype=np.float64, copy=True)
    P_orig = P_cur.copy()

    ref_pts = np.vstack([P_orig[list(chain)], z_target[None, :]])
    active_verts: List[int] = []
    for i in range(n):
        if i in hull_set:
            continue
        dists_ref = np.linalg.norm(ref_pts - P_orig[i][None, :], axis=1)
        if float(np.min(dists_ref)) <= 1.35:
            active_verts.append(i)
    active_set = set(active_verts)
    if not active_verts:
        dm, dx = _all_pairs_dmin_dmax(P_cur)
        return "ok", P_cur, dm, dx

    amap = {v: idx for idx, v in enumerate(active_verts)}
    na = len(active_verts)
    n_vars = 2 * na + 1  # dx_active, dy_active, t

    for _step in range(max_steps):
        dm_now, dx_now = _all_pairs_dmin_dmax(P_cur)
        if dm_now >= 1.0 - 1e-9 and dx_now <= D_base + 1e-9:
            break
        tree = spatial.cKDTree(P_cur)
        near_pairs = tree.query_pairs(r=1.6, output_type="ndarray")
        cable_pairs = _build_cable_pairs_window(P_cur, D_base, 0.25)

        rows: List[int] = []
        cols: List[int] = []
        vals: List[float] = []
        b_ub: List[float] = []
        rid = 0

        for i_idx, j_idx in near_pairs:
            i, j = int(i_idx), int(j_idx)
            ia = amap.get(i)
            ja = amap.get(j)
            if ia is None and ja is None:
                continue
            dx = float(P_cur[i, 0] - P_cur[j, 0])
            dy = float(P_cur[i, 1] - P_cur[j, 1])
            d_ij = math.hypot(dx, dy)
            if d_ij <= 1e-12:
                return "lp_failed", P_cur, dm_now, dx_now
            ux, uy = dx / d_ij, dy / d_ij
            # -(u_ij . (dp_i - dp_j)) + t <= d_ij
            if ia is not None:
                rows.extend([rid, rid])
                cols.extend([2 * ia, 2 * ia + 1])
                vals.extend([-ux, -uy])
            if ja is not None:
                rows.extend([rid, rid])
                cols.extend([2 * ja, 2 * ja + 1])
                vals.extend([ux, uy])
            rows.append(rid)
            cols.append(2 * na)
            vals.append(1.0)
            b_ub.append(d_ij)
            rid += 1

        for i_idx, j_idx in cable_pairs:
            i, j = int(i_idx), int(j_idx)
            ia = amap.get(i)
            ja = amap.get(j)
            if ia is None and ja is None:
                continue
            dx = float(P_cur[i, 0] - P_cur[j, 0])
            dy = float(P_cur[i, 1] - P_cur[j, 1])
            d_ij = math.hypot(dx, dy)
            if d_ij <= 1e-12:
                return "lp_failed", P_cur, dm_now, dx_now
            ux, uy = dx / d_ij, dy / d_ij
            # u_ij . (dp_i - dp_j) <= D_base - d_ij
            if ia is not None:
                rows.extend([rid, rid])
                cols.extend([2 * ia, 2 * ia + 1])
                vals.extend([ux, uy])
            if ja is not None:
                rows.extend([rid, rid])
                cols.extend([2 * ja, 2 * ja + 1])
                vals.extend([-ux, -uy])
            b_ub.append(D_base - d_ij)
            rid += 1

        if rid == 0:
            break

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(rid, n_vars), dtype=np.float64)
        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[2 * na] = -1.0  # maximize t

        bounds: List[Tuple[Optional[float], Optional[float]]] = []
        for v in active_verts:
            cx_off = float(P_cur[v, 0] - P_orig[v, 0])
            cy_off = float(P_cur[v, 1] - P_orig[v, 1])
            lx = -box_lim - cx_off
            ux_b = box_lim - cx_off
            ly = -box_lim - cy_off
            uy_b = box_lim - cy_off
            bounds.append((min(lx, ux_b), max(lx, ux_b)))
            bounds.append((min(ly, uy_b), max(ly, uy_b)))
        bounds.append((0.0, None))

        res_lp = None
        for ps in (True, False):
            r_try = linprog_highs(
                c=c_obj,
                A_ub=A_ub,
                b_ub=np.array(b_ub, dtype=np.float64),
                bounds=bounds,
                method="highs-ds",
                presolve=ps,
            )
            if r_try.success and r_try.x is not None and np.all(np.isfinite(r_try.x)):
                res_lp = r_try
                break
        if res_lp is None:
            dm_e, dx_e = _all_pairs_dmin_dmax(P_cur)
            return "lp_failed", P_cur, dm_e, dx_e

        d_active = res_lp.x[: 2 * na].reshape(na, 2)
        # Line-search half-step acceptance on actual nonlinear d_min
        best_P = P_cur
        best_dm, best_dx = dm_now, dx_now
        for alpha in (1.0, 0.5, 0.25):
            P_try = P_cur.copy()
            for ai, v in enumerate(active_verts):
                P_try[v, 0] += alpha * float(d_active[ai, 0])
                P_try[v, 1] += alpha * float(d_active[ai, 1])
            dm_t, dx_t = _all_pairs_dmin_dmax(P_try)
            if dm_t > best_dm + 1e-12 and dx_t <= D_base * 1.005:
                best_P, best_dm, best_dx = P_try, dm_t, dx_t
                break
        if best_P is P_cur:
            break
        P_cur = best_P

    dm_f, dx_f = _all_pairs_dmin_dmax(P_cur)
    return "ok", P_cur, dm_f, dx_f


def run_arm27c_glide_slot(
    slot_id: str,
    bname: str,
    si: int,
    ri: int,
    v_rat: int,
    xs_base: List[int],
    ys_base: List[int],
    s_base: int,
    or_base: Dict[str, Any],
    hull_ccw_base: List[int],
    n_int_mob_base: int,
    *,
    sltp_max_iter: int = 160,
    sltp_polish_iters: int = 60,
) -> Dict[str, Any]:
    """Run a single deterministic Arm 27C non-self 1D A2 ray-glide slot (Spec v6 §4.1)."""
    t0 = time.perf_counter()
    n = len(xs_base)
    guard_not_confirm(n, f"glide_slot:{slot_id}")

    P_base = ints_to_norm_f64(xs_base, ys_base, s_base, zero_mean=True)
    _, D_base = _all_pairs_dmin_dmax(P_base)
    hull_set = set(hull_ccw_base)

    theta_r = float(ri) * (math.pi / 3.0)
    er = np.array([math.cos(theta_r), math.sin(theta_r)], dtype=np.float64)

    # 1. Deterministic chain tracing
    chain: List[int] = [int(v_rat)]
    visited: Set[int] = {int(v_rat)}
    cur = int(v_rat)
    while True:
        best_key: Optional[Tuple[float, float, int]] = None
        best_u: Optional[int] = None
        for u in range(n):
            if u in visited or u in hull_set:
                continue
            if not is_strict_interior_vertex_int(xs_base, ys_base, hull_ccw_base, u):
                continue
            diff = P_base[u] - P_base[cur]
            dist_u = float(np.linalg.norm(diff))
            if not (0.85 <= dist_u <= 1.35):
                continue
            cos_al = float(np.dot(diff / dist_u, er))
            if cos_al < 0.85:
                continue
            cand_key = (-cos_al, dist_u, u)
            if best_key is None or cand_key < best_key:
                best_key = cand_key
                best_u = u
        if best_u is None:
            break
        chain.append(best_u)
        visited.add(best_u)
        cur = best_u

    base_rec: Dict[str, Any] = {
        "slot_id": slot_id,
        "bname": bname,
        "n": n,
        "si": si,
        "ri": ri,
        "v_rat": int(v_rat),
        "inserted_idx": int(v_rat),
        "chain": chain,
        "chain_len": len(chain),
        "n_int_mob_base": int(n_int_mob_base),
        "coords_to_persist": {},
    }

    if len(chain) < 2:
        base_rec["dispatch_status"] = "no_valid_ray_target"
        base_rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return base_rec

    # 2. Deterministic 9-point notch grid around v_end = chain[-1] with 100% exact algebraic filtering
    b_base_int = int(or_base["max_d2_int"]) if (isinstance(or_base, dict) and "max_d2_int" in or_base) else (
        int(or_base["max_d2_int_str"]) if (isinstance(or_base, dict) and "max_d2_int_str" in or_base) else exact_all_pairs_extrema_bigint(xs_base, ys_base)[1]
    )
    v_end = chain[-1]
    valid_cands: List[Tuple[int, int, int, int]] = []
    for cand_idx, (rho4, d_step) in enumerate(_NOTCH_GRID_EXACT):
        ok_exact, sgn_orig = _certify_notch_candidate_exact(
            xs_base, ys_base, s_base, b_base_int, hull_ccw_base, v_rat, v_end, ri, rho4, d_step
        )
        if ok_exact:
            valid_cands.append((cand_idx, rho4, d_step, sgn_orig))

    best_cand: Optional[Tuple[Any, int, np.ndarray, np.ndarray, float]] = None
    if valid_cands:
        with mp.workdps(100):
            inv_sqrt_sb = mp.mpf(1) / mp.sqrt(mp.mpf(s_base))
            x0_i, y0_i = xs_base[0], ys_base[0]
            P_mp_raw = [
                (mp.mpf(xs_base[i] - x0_i) * inv_sqrt_sb, mp.mpf(ys_base[i] - y0_i) * inv_sqrt_sb)
                for i in range(n)
            ]
            mean_mx = sum((p[0] for p in P_mp_raw), mp.mpf(0)) / mp.mpf(n)
            mean_my = sum((p[1] for p in P_mp_raw), mp.mpf(0)) / mp.mpf(n)
            P_base_mp = [(p[0] - mean_mx, p[1] - mean_my) for p in P_mp_raw]
            rt3_mp = mp.sqrt(mp.mpf(3))

            for cand_idx, rho4, d_step, sgn_orig in valid_cands:
                m_ang = (4 * ri + d_step) % 24
                mult_K, cx0_4, cx3_4, sy0_4, sy3_4 = _TRIG_PI12_EXACT[m_ang]
                rtK_mp = mp.mpf(1) if mult_K == 1 else mp.sqrt(mp.mpf(2))
                cos_mp = rtK_mp * (mp.mpf(cx0_4) + mp.mpf(cx3_4) * rt3_mp) / mp.mpf(4)
                sin_mp = rtK_mp * (mp.mpf(sy0_4) + mp.mpf(sy3_4) * rt3_mp) / mp.mpf(4)
                rho_mp = mp.mpf(rho4) / mp.mpf(4)
                zx_mp = P_base_mp[v_end][0] + rho_mp * cos_mp
                zy_mp = P_base_mp[v_end][1] + rho_mp * sin_mp

                dx_o = zx_mp - P_base_mp[v_rat][0]
                dy_o = zy_mp - P_base_mp[v_rat][1]
                dist_orig_f = 1.0 if sgn_orig == 0 else max(1.0, float(mp.sqrt(dx_o * dx_o + dy_o * dy_o)))

                d2_min_ret_mp: Optional[Any] = None
                for q_idx in range(n):
                    if q_idx == v_end:
                        continue
                    dqx = zx_mp - P_base_mp[q_idx][0]
                    dqy = zy_mp - P_base_mp[q_idx][1]
                    d2q = dqx * dqx + dqy * dqy
                    if d2_min_ret_mp is None or d2q < d2_min_ret_mp:
                        d2_min_ret_mp = d2q
                if d2_min_ret_mp is None:
                    continue

                z_f64 = np.array([float(zx_mp), float(zy_mp)], dtype=np.float64)
                P_new, _ins_idx = apply_chain_glide_transfer(P_base, chain, z_f64)
                cand_key = (-d2_min_ret_mp, cand_idx)
                if best_cand is None or cand_key < (best_cand[0], best_cand[1]):
                    best_cand = (-d2_min_ret_mp, cand_idx, z_f64, P_new, dist_orig_f)

    if best_cand is None:
        base_rec["dispatch_status"] = "no_valid_ray_target"
        base_rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return base_rec

    _neg_dm, chosen_cand_idx, z_target, P_shifted, dist_orig = best_cand
    base_rec["chosen_cand_idx"] = int(chosen_cand_idx)
    base_rec["dist_orig"] = float(dist_orig)

    # 3. Local frozen-hull min-separation LP (up to 5 steps)
    lp_st, P_post_lp, _dm_lp_f, _dx_lp_f = _run_local_frozen_hull_min_sep_lp(
        P_shifted, D_base, hull_set, chain, z_target, max_steps=5, box_lim=0.25
    )

    if lp_st != "ok":
        base_rec["d_min_post_lp"] = float(_dm_lp_f) if math.isfinite(_dm_lp_f) else None
        base_rec["d_max_post_lp"] = float(_dx_lp_f) if math.isfinite(_dx_lp_f) else None
        base_rec["dispatch_status"] = "lp_failed"
        base_rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return base_rec

    # Exact raw nonlinear qualification on P_post_lp via exact dyadic integer extrema (zero pdist rounding!)
    d2_min_post_frac, d2_max_post_frac = _exact_raw_f64_d2_extrema_frac(P_post_lp)
    min_cut_d2 = Fraction(985, 1000) ** 2
    max_cut_d2 = Fraction(b_base_int, s_base) * (Fraction(1005, 1000) ** 2)
    base_rec["d_min_post_lp"] = math.sqrt(float(d2_min_post_frac))
    base_rec["d_max_post_lp"] = math.sqrt(float(d2_max_post_frac))
    base_rec["d2_min_post_lp_frac_str"] = frac_to_str(d2_min_post_frac)
    base_rec["d2_max_post_lp_frac_str"] = frac_to_str(d2_max_post_frac)

    if d2_min_post_frac < min_cut_d2 or d2_max_post_frac > max_cut_d2:
        base_rec["dispatch_status"] = "infeasible_local_glide"
        base_rec["elapsed_sec"] = float(time.perf_counter() - t0)
        return base_rec

    # 4. Qualified -> zero-dilation SLTP + monotonic Q40 polish + Kabsch iv + post Step-7
    cert_key = f"27C_glide_{slot_id}_q40"
    opt_res = run_no_dilation_sltp(
        P_post_lp,
        gauge_mode="G1_pinned3dof",
        r0=0.02,
        r_max=0.08,
        max_iter=sltp_max_iter,
        polish_iters=sltp_polish_iters,
        label=cert_key,
    )
    or_fin = opt_res["oracle_q40"]
    xs40 = opt_res["xs40"]
    ys40 = opt_res["ys40"]

    base_rec["dispatch_status"] = "qualified"
    base_rec["cert_key"] = cert_key
    base_rec["initial_dilation_applied"] = opt_res["initial_dilation_applied"]
    base_rec["exact_ratio_valid"] = bool(or_fin.get("exact_ratio_valid", False))
    base_rec["oracle_q40"] = strip_frac_fields(or_fin)

    if or_fin.get("exact_ratio_valid"):
        s_fin = int(or_fin["min_d2_int"])
        b_fin = int(or_fin["max_d2_int"])
        base_rec["coords_to_persist"][cert_key] = {
            "n": n,
            "Q": str(Q40),
            "exact_ratio_valid": True,
            "raw_grid_unit_sep": bool(or_fin.get("raw_grid_unit_sep", False)),
            "min_d2_int_str": str(s_fin),
            "max_d2_int_str": str(b_fin),
            "c_lo_frac_str": or_fin["c_lo_frac_str"],
            "c_hi_frac_str": or_fin["c_hi_frac_str"],
            "xs_int_str": [str(x) for x in xs40],
            "ys_int_str": [str(y) for y in ys40],
        }

        align = certify_kabsch_final_non_self_iv(
            xs_base, ys_base, s_base, xs40, ys40, s_fin, hull_ccw_base, int(v_rat), int(v_rat)
        )
        base_rec["align_status"] = align["align_status"]
        base_rec["norm_lo_frac_str"] = align.get("norm_lo_frac_str")
        base_rec["d2_final_lo_frac_str"] = align.get("d2_final_lo_frac_str")
        base_rec["d2_final_hi_frac_str"] = align.get("d2_final_hi_frac_str")
        base_rec["d2_final_lo_f64"] = align.get("d2_final_lo_f64")
        base_rec["d2_final_hi_f64"] = align.get("d2_final_hi_f64")
        base_rec["final_non_self_verdict"] = align["final_non_self_verdict"]
        base_rec["final_non_self_ok"] = align["final_non_self_ok"]
        base_rec["final_return_to_orig"] = align["final_return_to_orig"]

        post_st7 = compute_strict_interior_step7_mobility(xs40, ys40, s_fin, b_fin)
        base_rec["post_step7_status"] = post_st7["step7_status"]
        base_rec["n_strict_int_after"] = int(post_st7["n_strict_int"])
        base_rec["n_int_mob_after"] = int(post_st7["n_int_mob"])
    else:
        base_rec["align_status"] = "invalid_oracle"
        base_rec["final_non_self_verdict"] = "invalid"
        base_rec["final_non_self_ok"] = False
        base_rec["final_return_to_orig"] = False
        base_rec["post_step7_status"] = "invalid_oracle"
        base_rec["n_strict_int_after"] = None
        base_rec["n_int_mob_after"] = None

    base_rec["elapsed_sec"] = float(time.perf_counter() - t0)
    return base_rec


# ---------------------------------------------------------------------------
# 8.2 Exact Integer/Fraction Closed-Form Analytic Segment Check (Spec v6 §4.2)
# ---------------------------------------------------------------------------

def exact_segment_min_d2_frac(
    z0: Tuple[int, int],
    z1: Tuple[int, int],
    obstacles: Sequence[Tuple[int, int]],
    s_base: int,
) -> Dict[str, Any]:
    """
    Pure exact Python int / fractions.Fraction closed-form clamped quadratic minimum
    on t in [0, 1] for segment z(t) = z0 + t*(z1 - z0) against all obstacle points q.
    Zero float, zero mpmath scalar rounding!
    """
    if type(s_base) is not int or s_base <= 0:
        raise ValueError(f"Invalid positive integer s_base={s_base}")
    x0, y0 = int(z0[0]), int(z0[1])
    x1, y1 = int(z1[0]), int(z1[1])
    dx = x1 - x0
    dy = y1 - y0
    d2 = dx * dx + dy * dy

    min_d2_raw: Optional[Fraction] = None
    worst_idx = -1
    for q_idx, (qx, qy) in enumerate(obstacles):
        qx_i, qy_i = int(qx), int(qy)
        ux = qx_i - x0
        uy = qy_i - y0
        dot = ux * dx + uy * dy
        if d2 == 0 or dot <= 0:
            val = Fraction(ux * ux + uy * uy, 1)
        elif dot >= d2:
            vx = qx_i - x1
            vy = qy_i - y1
            val = Fraction(vx * vx + vy * vy, 1)
        else:
            cross = ux * dy - uy * dx
            val = Fraction(cross * cross, d2)
        if min_d2_raw is None or val < min_d2_raw:
            min_d2_raw = val
            worst_idx = q_idx

    if min_d2_raw is None:
        raise ValueError("Empty obstacle set in exact_segment_min_d2_frac")
    min_norm_frac = min_d2_raw / Fraction(s_base, 1)
    feasible = bool(min_d2_raw >= Fraction(s_base, 1))
    return {
        "straight_seg_feasible": feasible,
        "min_seg_d2_raw_frac": min_d2_raw,
        "min_seg_d2_norm_frac": min_norm_frac,
        "min_seg_d2_norm_frac_str": frac_to_str(min_norm_frac),
        "min_seg_d2_norm_dec25": frac_to_dec_directed(min_norm_frac, "d", 25),
        "worst_obstacle_pos": int(worst_idx),
    }


def exact_hull_automorphism_order(xs: List[int], ys: List[int], hull_ccw: List[int]) -> int:
    guard_not_confirm(len(xs), "exact_hull_automorphism_order")
    m = len(hull_ccw)
    if m < 3:
        return 1
    ex = [xs[v] for v in hull_ccw]
    ey = [ys[v] for v in hull_ccw]
    d2_mat = [[0] * m for _ in range(m)]
    for a in range(m):
        for b in range(a + 1, m):
            dx = ex[a] - ex[b]
            dy = ey[a] - ey[b]
            d2 = dx * dx + dy * dy
            d2_mat[a][b] = d2
            d2_mat[b][a] = d2
    aut_order = 0
    for shift in range(m):
        for sgn in (+1, -1):
            perm = [(shift + sgn * a) % m for a in range(m)]
            ok = True
            for a in range(m):
                pa = perm[a]
                row_a = d2_mat[a]
                row_pa = d2_mat[pa]
                for b in range(a + 1, m):
                    if row_pa[perm[b]] != row_a[b]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                aut_order += 1
    return aut_order


def bounded_quantized_pocket_search_for_site(
    z0_int: Tuple[int, int],
    shell_pts_int: Sequence[Tuple[int, int]],
    s_base: int,
    b_base: int,
) -> Optional[Dict[str, Any]]:
    """
    Deterministic bounded quantized pocket heuristic for a single site (Spec v6 §4.2):
      - 36 rays (theta_k = k * pi/18, k = 0..35)
      - r_max(k) = min(1.0, max_{q in P_prov} (D_base - ||z0_norm - q_norm||))
      - 32 coarse radial samples r_j = r_max * j / 32 (j = 1..32) checked strictly in exact int
      - Case j* == 0: 10 interior samples in (0, r_1)
      - Case 1 <= j* <= 31: 10 interior samples in (r_{j*}, r_{j*+1})
      - Case j* == 32: skip refinement (no out-of-range r_33 access!)
      - Select distinct z_int != z0_int maximizing dist_int^2(z_int, z0_int), tie-break (-d2, k, sample_idx).
    """
    x0, y0 = int(z0_int[0]), int(z0_int[1])
    with mp.workdps(100):
        scale_grid = mp.sqrt(mp.mpf(s_base))
        inv_scale = mp.mpf(1) / scale_grid
        D_base_f = float(mp.sqrt(mp.mpf(b_base) / mp.mpf(s_base)))
        z0_nx = float(mp.mpf(x0) * inv_scale)
        z0_ny = float(mp.mpf(y0) * inv_scale)

        max_slack = 0.0
        for qx, qy in shell_pts_int:
            qnx = float(mp.mpf(qx) * inv_scale)
            qny = float(mp.mpf(qy) * inv_scale)
            sl = D_base_f - math.hypot(z0_nx - qnx, z0_ny - qny)
            if sl > max_slack:
                max_slack = sl
        r_cap = min(1.0, max_slack)
        if r_cap <= 0.0:
            return None

        def eval_candidate(r_val: float, cos_t: Any, sin_t: Any) -> Optional[Tuple[int, int, int]]:
            zx = int(mp.nint(mp.mpf(x0) + mp.mpf(r_val) * cos_t * scale_grid))
            zy = int(mp.nint(mp.mpf(y0) + mp.mpf(r_val) * sin_t * scale_grid))
            if zx == x0 and zy == y0:
                return None
            for qx, qy in shell_pts_int:
                dx = zx - qx
                dy = zy - qy
                d2 = dx * dx + dy * dy
                if d2 < s_base or d2 > b_base:
                    return None
            shift_d2 = (zx - x0) ** 2 + (zy - y0) ** 2
            return zx, zy, shift_d2

        best: Optional[Tuple[int, int, int, Tuple[int, int], int]] = None  # (-shift_d2, k, sample_idx, z_int, j_star)
        j_stars: List[int] = []

        for k in range(36):
            th = mp.mpf(k) * mp.pi / mp.mpf(18)
            ct = mp.cos(th)
            st = mp.sin(th)
            j_star = 0
            for j in range(1, 33):
                rj = r_cap * (float(j) / 32.0)
                ev = eval_candidate(rj, ct, st)
                if ev is not None:
                    zx, zy, sd2 = ev
                    j_star = j
                    key = (-sd2, k, j)
                    if best is None or key < (best[0], best[1], best[2]):
                        best = (-sd2, k, j, (zx, zy), j_star)
            j_stars.append(j_star)
            # Refinement cases:
            if j_star == 0:
                r1 = r_cap / 32.0
                for m_idx in range(1, 11):
                    rm = r1 * (float(m_idx) / 11.0)
                    ev = eval_candidate(rm, ct, st)
                    if ev is not None:
                        zx, zy, sd2 = ev
                        key = (-sd2, k, 100 + m_idx)
                        if best is None or key < (best[0], best[1], best[2]):
                            best = (-sd2, k, 100 + m_idx, (zx, zy), j_star)
            elif 1 <= j_star <= 31:
                r_lo = r_cap * (float(j_star) / 32.0)
                r_hi = r_cap * (float(j_star + 1) / 32.0)
                for m_idx in range(1, 11):
                    rm = r_lo + (r_hi - r_lo) * (float(m_idx) / 11.0)
                    ev = eval_candidate(rm, ct, st)
                    if ev is not None:
                        zx, zy, sd2 = ev
                        key = (-sd2, k, 100 + m_idx)
                        if best is None or key < (best[0], best[1], best[2]):
                            best = (-sd2, k, 100 + m_idx, (zx, zy), j_star)
            # Case j_star == 32: skip refinement cleanly (zero r_33 access!)

    if best is None:
        return None
    neg_sd2, best_k, best_sidx, z1_int, best_jstar = best
    return {
        "z1_int": z1_int,
        "shift_d2_int": -neg_sd2,
        "best_ray_k": int(best_k),
        "best_sample_idx": int(best_sidx),
        "best_j_star": int(best_jstar),
        "max_j_star_any_ray": int(max(j_stars)),
    }


def verify_pocket_family_and_congruence_exact(
    xs: List[int],
    ys: List[int],
    s_base: int,
    b_base: int,
    pocket_pairs: Sequence[Tuple[int, Tuple[int, int]]],
) -> Dict[str, Any]:
    """
    Separate two exact verification layers (Spec v6 §4.2):
      1. Exact 6-clause IsPocketSwitchFamily check against B_final (family_exact_valid)
      2. Separate congruence & stabilizer diagnostics (hull_iso_card, n_distinct_signatures,
         n_noncongruent_certified = 2^k if hull_iso_card == 1 else n_distinct_signatures)
      3. Pure exact int/Fraction closed-form segment check per pocket
    """
    n = len(xs)
    guard_not_confirm(n, "verify_pocket_family_and_congruence_exact")
    k_cert = len(pocket_pairs)
    hull_base, _ = exact_integer_convex_hull_ccw(xs, ys)
    hull_iso_card = exact_hull_automorphism_order(xs, ys, hull_base)
    hull_base_pts = [(xs[v], ys[v]) for v in hull_base]

    if k_cert == 0:
        return {
            "pocket_status": "ok_zero_pockets",
            "k_cert": 0,
            "family_exact_valid": True,
            "n_configs_checked": 1,
            "hull_iso_card": int(hull_iso_card),
            "n_distinct_signatures": 1,
            "n_noncongruent_certified": 1,
            "pocket_indices": [],
            "segment_checks": [],
            "all_straight_seg_feasible": True,
        }

    pocket_idxs = [int(p_idx) for (p_idx, _) in pocket_pairs]
    pocket_set = set(pocket_idxs)
    B_final_idxs = [i for i in range(n) if i not in pocket_set]

    # Clause 1: distinct pocket indices, distinct states z0 != z1, exact cardinalities
    c1_distinct = len(pocket_set) == k_cert and all(0 <= i < n for i in pocket_idxs)
    c2_states_diff = all((xs[i], ys[i]) != (int(z1[0]), int(z1[1])) for (i, z1) in pocket_pairs)
    c3_disjoint_shell = all(
        (int(z1[0]), int(z1[1])) not in {(xs[q], ys[q]) for q in B_final_idxs}
        for (_, z1) in pocket_pairs
    )
    c4_all_sep_ok = True
    c5_all_diam_ok = True
    c6_hull_invariant = True

    # Verify B_final internal extrema ONCE (identical across all 2^k configurations!)
    xs_B = [xs[q] for q in B_final_idxs]
    ys_B = [ys[q] for q in B_final_idxs]
    s_B, b_B = _exact_all_pairs_extrema_bigint_raw(xs_B, ys_B)
    if s_B < s_base:
        c4_all_sep_ok = False
    if b_B > b_base:
        c5_all_diam_ok = False

    # Because Multiset(all pairs) = Multiset(B_final x B_final) U Multiset(pairs meeting S_cert)
    # and Multiset(B_final x B_final) is constant across all 2^k masks, canceling the fixed
    # sub-multiset yields an exact bijection on canonical sorted integer squared-distance multisets!
    signatures: Set[Tuple[int, ...]] = set()
    n_configs = 1 << k_cert
    for mask in range(n_configs):
        xs_c = list(xs)
        ys_c = list(ys)
        cur_p_coords: List[Tuple[int, int]] = []
        for bit, (p_idx, z1) in enumerate(pocket_pairs):
            if (mask >> bit) & 1:
                px, py = int(z1[0]), int(z1[1])
                xs_c[p_idx] = px
                ys_c[p_idx] = py
                cur_p_coords.append((px, py))
            else:
                cur_p_coords.append((xs[p_idx], ys[p_idx]))

        d2_active: List[int] = []
        for p_pos in range(k_cert):
            px, py = cur_p_coords[p_pos]
            for q in B_final_idxs:
                dx = px - xs[q]
                dy = py - ys[q]
                d2 = dx * dx + dy * dy
                if d2 < s_base:
                    c4_all_sep_ok = False
                if d2 > b_base:
                    c5_all_diam_ok = False
                d2_active.append(d2)
            for p_pos2 in range(p_pos + 1, k_cert):
                px2, py2 = cur_p_coords[p_pos2]
                dx = px - px2
                dy = py - py2
                d2 = dx * dx + dy * dy
                if d2 < s_base:
                    c4_all_sep_ok = False
                if d2 > b_base:
                    c5_all_diam_ok = False
                d2_active.append(d2)
        d2_active.sort()
        signatures.add(tuple(d2_active))

        hull_c, _ = exact_integer_convex_hull_ccw(xs_c, ys_c)
        hull_c_pts = [(xs_c[v], ys_c[v]) for v in hull_c]
        if set(hull_c_pts) != set(hull_base_pts) or len(hull_c_pts) != len(hull_base_pts):
            c6_hull_invariant = False

    family_exact_valid = bool(
        c1_distinct and c2_states_diff and c3_disjoint_shell and c4_all_sep_ok and c5_all_diam_ok and c6_hull_invariant
    )
    n_distinct_sig = len(signatures)
    n_noncong = n_configs if hull_iso_card == 1 else n_distinct_sig

    # Exact integer/Fraction segment check for each pocket against B_final + opposing pocket states
    seg_checks: List[Dict[str, Any]] = []
    for p_pos, (p_idx, z1) in enumerate(pocket_pairs):
        obstacles: List[Tuple[int, int]] = [(xs[q], ys[q]) for q in B_final_idxs]
        for o_pos, (o_idx, oz1) in enumerate(pocket_pairs):
            if o_pos == p_pos:
                continue
            obstacles.append((xs[o_idx], ys[o_idx]))
            obstacles.append((int(oz1[0]), int(oz1[1])))
        seg = exact_segment_min_d2_frac((xs[p_idx], ys[p_idx]), z1, obstacles, s_base)
        seg["pocket_vertex"] = int(p_idx)
        seg_checks.append(strip_frac_fields(seg))

    return {
        "pocket_status": "ok" if family_exact_valid else "invalid_family",
        "k_cert": k_cert,
        "family_exact_valid": family_exact_valid,
        "clauses": {
            "c1_distinct_indices": c1_distinct,
            "c2_distinct_states": c2_states_diff,
            "c3_disjoint_from_B_final": c3_disjoint_shell,
            "c4_all_sep_ge_s_base": c4_all_sep_ok,
            "c5_all_diam_le_b_base": c5_all_diam_ok,
            "c6_invariant_hull": c6_hull_invariant,
        },
        "n_configs_checked": n_configs,
        "hull_iso_card": int(hull_iso_card),
        "n_distinct_signatures": int(n_distinct_sig),
        "n_noncongruent_certified": int(n_noncong),
        "pocket_indices": pocket_idxs,
        "B_final_card": len(B_final_idxs),
        "segment_checks": seg_checks,
        "all_straight_seg_feasible": all(sc["straight_seg_feasible"] for sc in seg_checks),
    }


def compute_approx_relative_grain_quotient(
    xs: List[int],
    ys: List[int],
    s_base: int,
    B_final_idxs: Sequence[int],
    n_total: int,
    k_cert: int,
) -> Dict[str, Any]:
    """
    Deterministic rooted-grain BFS traversal on approximate unit triangles T_1_approx(B_final)
    defined by exact integer |d2_int - s_base| * 10^60 <= s_base (Spec v6 §4.2, [E] relative to
    exact Euclidean IsTriangularLatticeSubset).
    """
    guard_not_confirm(n_total, "compute_approx_relative_grain_quotient")
    B_list = sorted(int(v) for v in B_final_idxs)
    nb = len(B_list)
    if nb < 3:
        return {
            "evidence_tag": "[E] approximate 1e-60 unit-triangle rooted A2 grains",
            "n_t1_approx_B": 0,
            "n_t1_f64_1e5_B": 0,
            "n_grains": 0,
            "k0_tri_count": 0,
            "approx_a2_grain_ok": True,
            "g_cov_global_approx": None,
            "g_cov_global_status": "empty_triangles",
            "g_cov_rel_approx": None,
            "g_cov_rel_status": "empty_triangles",
        }

    # Translation-invariant exact integer candidate filter (provably complete under arbitrary integer shifts!):
    # Center in the exact integer domain FIRST, then apply conservative bit-shifted integer bucket bound
    # lo_h2 <= max_d2_cand // Q_s2 covering BOTH exact 1e-60 and 1e-5 unit edges with zero float loss!
    scale_60 = 10**60
    scale_10 = 10**10
    lo_1e5_mul = (10**5 - 1) ** 2
    hi_1e5_mul = (10**5 + 1) ** 2

    x0_B, y0_B = xs[B_list[0]], ys[B_list[0]]
    xs_s = [xs[v] - x0_B for v in B_list]
    ys_s = [ys[v] - y0_B for v in B_list]

    adj_exact60: Dict[int, Set[int]] = {v: set() for v in B_list}
    adj_f64_1e5: Dict[int, Set[int]] = {v: set() for v in B_list}

    max_d2_cand = 2 * s_base  # strictly >= both (1 + 1e-60)*s_base and (1 + 1e-5)^2 * s_base
    if nb <= 160:
        for a_loc in range(nb):
            u = B_list[a_loc]
            xu, yu = xs_s[a_loc], ys_s[a_loc]
            for b_loc in range(a_loc + 1, nb):
                dx = xu - xs_s[b_loc]
                dy = yu - ys_s[b_loc]
                d2 = dx * dx + dy * dy
                if d2 <= max_d2_cand:
                    v = B_list[b_loc]
                    if abs(d2 - s_base) * scale_60 <= s_base:
                        adj_exact60[u].add(v)
                        adj_exact60[v].add(u)
                    d2_s10 = d2 * scale_10
                    if lo_1e5_mul * s_base <= d2_s10 <= hi_1e5_mul * s_base:
                        adj_f64_1e5[u].add(v)
                        adj_f64_1e5[v].add(u)
    else:
        max_abs = max(max(abs(x) for x in xs_s), max(abs(y) for y in ys_s), 1)
        bits = max_abs.bit_length()
        k_sh = max(0, bits - 24)
        Q_s2 = 1 << (2 * k_sh)
        hx = np.array([x >> k_sh for x in xs_s], dtype=np.int64)
        hy = np.array([y >> k_sh for y in ys_s], dtype=np.int64)
        thresh_h2 = max_d2_cand // Q_s2
        for a_loc in range(nb - 1):
            adx = np.abs(hx[a_loc] - hx[a_loc + 1 :])
            ady = np.abs(hy[a_loc] - hy[a_loc + 1 :])
            lo_x = np.maximum(0, adx - 1)
            lo_y = np.maximum(0, ady - 1)
            lo_h2 = lo_x * lo_x + lo_y * lo_y
            hits = np.nonzero(lo_h2 <= thresh_h2)[0]
            if len(hits) > 0:
                u = B_list[a_loc]
                xu, yu = xs_s[a_loc], ys_s[a_loc]
                for off in hits:
                    b_loc = a_loc + 1 + int(off)
                    dx = xu - xs_s[b_loc]
                    dy = yu - ys_s[b_loc]
                    d2 = dx * dx + dy * dy
                    if abs(d2 - s_base) * scale_60 <= s_base:
                        v = B_list[b_loc]
                        adj_exact60[u].add(v)
                        adj_exact60[v].add(u)
                    d2_s10 = d2 * scale_10
                    if lo_1e5_mul * s_base <= d2_s10 <= hi_1e5_mul * s_base:
                        v = B_list[b_loc]
                        adj_f64_1e5[u].add(v)
                        adj_f64_1e5[v].add(u)

    def enum_triangles(adj: Dict[int, Set[int]]) -> List[Tuple[int, int, int]]:
        tris: List[Tuple[int, int, int]] = []
        for u in B_list:
            nu = [w for w in adj[u] if w > u]
            nu.sort()
            for idx_v, v in enumerate(nu):
                nv = adj[v]
                for w in nu[idx_v + 1 :]:
                    if w in nv:
                        tris.append((u, v, w))
        tris.sort()
        return tris

    T1_approx = enum_triangles(adj_exact60)
    T1_f64_1e5 = enum_triangles(adj_f64_1e5)

    if len(T1_approx) == 0:
        return {
            "evidence_tag": "[E] approximate 1e-60 unit-triangle rooted A2 grains",
            "n_t1_approx_B": 0,
            "n_t1_f64_1e5_B": len(T1_f64_1e5),
            "n_grains": 0,
            "k0_tri_count": 0,
            "approx_a2_grain_ok": True,
            "g_cov_global_approx": None,
            "g_cov_global_status": "empty_triangles",
            "g_cov_rel_approx": None,
            "g_cov_rel_status": "empty_triangles",
        }

    # Build triangle edge adjacency
    edge_to_tris: Dict[Tuple[int, int], List[int]] = {}
    for t_id, (i, j, k) in enumerate(T1_approx):
        for e in ((i, j), (i, k), (j, k)):
            edge_to_tris.setdefault(e, []).append(t_id)

    assigned = [False] * len(T1_approx)
    grains_tris: List[List[Tuple[int, int, int]]] = []
    all_grains_ok = True

    with mp.workdps(100):
        inv_sqrt_s = mp.mpf(1) / mp.sqrt(mp.mpf(s_base))
        # Center in exact integer domain BEFORE dividing by sqrt(s_base) so huge translations never lose precision!
        P_mp_cache: Dict[int, Tuple[Any, Any]] = {
            v: (mp.mpf(xs[v] - x0_B) * inv_sqrt_s, mp.mpf(ys[v] - y0_B) * inv_sqrt_s) for v in B_list
        }
        half_mp = mp.mpf("0.5")
        rt3_half_mp = mp.sqrt(mp.mpf(3)) / mp.mpf(2)
        tol_30 = mp.mpf("1e-30")

        for root_id in range(len(T1_approx)):
            if assigned[root_id]:
                continue
            i0, j0, k0 = T1_approx[root_id]
            ox, oy = P_mp_cache[i0]
            jx, jy = P_mp_cache[j0]
            kx, ky = P_mp_cache[k0]
            dx1, dy1 = jx - ox, jy - oy
            n1 = mp.sqrt(dx1 * dx1 + dy1 * dy1)
            e1x, e1y = dx1 / n1, dy1 / n1

            # Choose sign in {+1, -1} so P[k0] lies within <= 1e-30 of o + e2
            e2x_pos = half_mp * e1x - rt3_half_mp * e1y
            e2y_pos = rt3_half_mp * e1x + half_mp * e1y
            err_pos = mp.sqrt((kx - (ox + e2x_pos)) ** 2 + (ky - (oy + e2y_pos)) ** 2)

            e2x_neg = half_mp * e1x + rt3_half_mp * e1y
            e2y_neg = -rt3_half_mp * e1x + half_mp * e1y
            err_neg = mp.sqrt((kx - (ox + e2x_neg)) ** 2 + (ky - (oy + e2y_neg)) ** 2)

            if err_pos <= err_neg:
                e2x, e2y, err_root = e2x_pos, e2y_pos, err_pos
            else:
                e2x, e2y, err_root = e2x_neg, e2y_neg, err_neg

            if err_root > tol_30:
                all_grains_ok = False

            det_e = e1x * e2y - e1y * e2x

            def vert_matches_lattice(v: int) -> bool:
                vx, vy = P_mp_cache[v]
                rx, ry = vx - ox, vy - oy
                a_f = (rx * e2y - ry * e2x) / det_e
                b_f = (e1x * ry - e1y * rx) / det_e
                a_i = mp.nint(a_f)
                b_i = mp.nint(b_f)
                px = ox + a_i * e1x + b_i * e2x
                py = oy + a_i * e1y + b_i * e2y
                err = mp.sqrt((vx - px) ** 2 + (vy - py) ** 2)
                return bool(err <= tol_30)

            assigned[root_id] = True
            grain_list: List[Tuple[int, int, int]] = [T1_approx[root_id]]
            queue: deque[int] = deque([root_id])

            while queue:
                tid = queue.popleft()
                ti, tj, tk = T1_approx[tid]
                nbr_tids: List[int] = []
                for e in ((ti, tj), (ti, tk), (tj, tk)):
                    for nb_id in edge_to_tris.get(e, []):
                        if not assigned[nb_id]:
                            nbr_tids.append(nb_id)
                nbr_tids = sorted(set(nbr_tids))
                for nb_id in nbr_tids:
                    if assigned[nb_id]:
                        continue
                    ni, nj, nk = T1_approx[nb_id]
                    if vert_matches_lattice(ni) and vert_matches_lattice(nj) and vert_matches_lattice(nk):
                        assigned[nb_id] = True
                        grain_list.append(T1_approx[nb_id])
                        queue.append(nb_id)

            grain_list.sort()
            grains_tris.append(grain_list)

    # Sort grains by (-|T_1(K_j)|, min_triangle_tuple)
    grains_tris.sort(key=lambda gl: (-len(gl), gl[0]))
    k0_count = len(grains_tris[0])
    total_t1_set = set(T1_approx)

    # Compute actual set union U_g = union_{j < g} T_1_approx(K_j)
    g_cov_global: Optional[int] = None
    g_cov_rel: Optional[int] = None
    U_g: Set[Tuple[int, int, int]] = set()
    for g_idx, gl in enumerate(grains_tris, start=1):
        U_g.update(gl)
        if g_cov_global is None and (2 * n_total - 2) <= (k0_count + len(U_g)):
            g_cov_global = int(g_idx)
        rem_count = len(total_t1_set - U_g)
        if g_cov_rel is None and (rem_count + 6 * int(k_cert)) < k0_count:
            g_cov_rel = int(g_idx)

    return {
        "evidence_tag": "[E] approximate 1e-60 unit-triangle rooted A2 grains",
        "n_t1_approx_B": len(T1_approx),
        "n_t1_f64_1e5_B": len(T1_f64_1e5),
        "n_grains": len(grains_tris),
        "grain_sizes_top5": [len(gl) for gl in grains_tris[:5]],
        "k0_tri_count": int(k0_count),
        "approx_a2_grain_ok": bool(all_grains_ok),
        "g_cov_global_approx": g_cov_global,
        "g_cov_global_status": "covered" if g_cov_global is not None else "unreachable",
        "g_cov_rel_approx": g_cov_rel,
        "g_cov_rel_status": "covered" if g_cov_rel is not None else "unreachable",
    }


def run_arm27c_pockets_and_grains_on_target(
    cid: str,
    xs85: List[int],
    ys85: List[int],
    s_base: int,
    b_base: int,
) -> Dict[str, Any]:
    """Full Arm 27C §4.2 exact Q=10^85 pockets, pure-int segment check, & approximate grains."""
    t0 = time.perf_counter()
    n = len(xs85)
    guard_not_confirm(n, f"arm27c_pockets:{cid}")

    st7 = compute_strict_interior_step7_mobility(xs85, ys85, s_base, b_base)
    mob_sites = st7["mobile_sites"]
    mob_set = {m["idx"] for m in mob_sites}
    P_prov_pts = [(xs85[i], ys85[i]) for i in range(n) if i not in mob_set]

    cand_pockets: List[Tuple[int, Tuple[int, int], Fraction]] = []
    for m_info in mob_sites:
        idx = int(m_info["idx"])
        z0 = (xs85[idx], ys85[idx])
        found = bounded_quantized_pocket_search_for_site(z0, P_prov_pts, s_base, b_base)
        if found is not None:
            cand_pockets.append((idx, found["z1_int"], m_info["rho_step7_lo_frac"]))

    # Greedy maximal mutually non-interfering subset in (-step7_rho, idx) order, capped at 6
    cand_pockets.sort(key=lambda t: (-t[2], t[0]))
    selected: List[Tuple[int, Tuple[int, int]]] = []
    for idx, z1, _rho in cand_pockets:
        z0 = (xs85[idx], ys85[idx])
        compat = True
        for s_idx, sz1 in selected:
            sz0 = (xs85[s_idx], ys85[s_idx])
            for pa in (z0, z1):
                for pb in (sz0, sz1):
                    d2 = (pa[0] - pb[0]) ** 2 + (pa[1] - pb[1]) ** 2
                    if d2 < s_base or d2 > b_base:
                        compat = False
                        break
                if not compat:
                    break
            if not compat:
                break
        if compat:
            selected.append((idx, z1))
            if len(selected) >= 6:
                break

    fam = verify_pocket_family_and_congruence_exact(xs85, ys85, s_base, b_base, selected)
    sel_set = {idx for (idx, _) in selected}
    B_final_idxs = [i for i in range(n) if i not in sel_set]
    grains = compute_approx_relative_grain_quotient(xs85, ys85, s_base, B_final_idxs, n, fam["k_cert"])

    return {
        "cid": cid,
        "n": n,
        "n_strict_int": st7["n_strict_int"],
        "n_int_mob": st7["n_int_mob"],
        "n_pocket_candidates_found": len(cand_pockets),
        "pocket_status": fam["pocket_status"],
        "k_cert": fam["k_cert"],
        "family_exact_valid": fam["family_exact_valid"],
        "clauses": fam.get("clauses"),
        "hull_iso_card": fam["hull_iso_card"],
        "n_distinct_signatures": fam["n_distinct_signatures"],
        "n_noncongruent_certified": fam["n_noncongruent_certified"],
        "pocket_indices": fam["pocket_indices"],
        "B_final_card": len(B_final_idxs),
        "segment_checks": fam["segment_checks"],
        "all_straight_seg_feasible": fam["all_straight_seg_feasible"],
        "grains": grains,
        "g_cov_global_approx": grains["g_cov_global_approx"],
        "g_cov_global_status": grains["g_cov_global_status"],
        "g_cov_rel_approx": grains["g_cov_rel_approx"],
        "g_cov_rel_status": grains["g_cov_rel_status"],
        "approx_a2_grain_ok": grains["approx_a2_grain_ok"],
        "elapsed_sec": float(time.perf_counter() - t0),
    }


# ---------------------------------------------------------------------------
# 9. Pre-Registered Exhaustive Exact-Fraction Decision Gates (Spec v6 §5)
# ---------------------------------------------------------------------------

def _extract_valid_c_iv(oracle_dict: Optional[Dict[str, Any]]) -> Optional[Tuple[Fraction, Fraction]]:
    if not isinstance(oracle_dict, dict):
        return None
    if oracle_dict.get("exact_ratio_valid") is not True:
        return None
    lo_s = oracle_dict.get("c_lo_frac_str")
    hi_s = oracle_dict.get("c_hi_frac_str")
    if not (isinstance(lo_s, str) and isinstance(hi_s, str)):
        return None
    try:
        lo = Fraction(lo_s)
        hi = Fraction(hi_s)
    except Exception:
        return None
    if lo > hi:
        return None
    return (lo, hi)


def _safe_check_n_and_guard(val: Any, ctx: str, integrity_errors: List[str]) -> Optional[int]:
    """Validate integer n safely (malformed -> integrity_errors, N_CONFIRM -> unconditional RuntimeError)."""
    if type(val) is not int or val < 2:
        integrity_errors.append(f"{ctx}: invalid integer n={val!r}")
        return None
    guard_not_confirm(val, ctx)
    return val


def _in_str_set(val: Any, allowed: Set[str]) -> bool:
    """Total set membership check for string enums (never raises TypeError on unhashable inputs)."""
    return isinstance(val, str) and (val in allowed)


def _safe_finite_float(val: Any) -> Optional[float]:
    """Convert non-bool numeric value to finite float cleanly (never raises OverflowError/TypeError)."""
    if not isinstance(val, (int, float)) or isinstance(val, bool):
        return None
    try:
        fv = float(val)
    except (OverflowError, ValueError, TypeError):
        return None
    return fv if math.isfinite(fv) else None


def evaluate_gate_27a(
    arm27a_recs: Sequence[Dict[str, Any]],
    persisted_coord_keys: Set[str],
) -> Dict[str, Any]:
    """Exhaustive 4-branch Gate 27A-CoreBuckling (Spec v6 §5)."""
    expected_cids = [t["cid"] for t in ARM27A_TARGETS]
    expected_set = set(expected_cids)
    integrity_errors: List[str] = []

    if not isinstance(arm27a_recs, (list, tuple)):
        integrity_errors.append(f"arm27a_recs must be sequence, got {type(arm27a_recs).__name__}")
        recs_iter: Sequence[Any] = []
    else:
        recs_iter = arm27a_recs
        if len(arm27a_recs) != len(expected_cids):
            integrity_errors.append(f"Expected {len(expected_cids)} targets, got {len(arm27a_recs)}")
    if not isinstance(persisted_coord_keys, (set, frozenset)):
        integrity_errors.append(f"persisted_coord_keys must be set, got {type(persisted_coord_keys).__name__}")
        pkeys_safe: Set[str] = set()
    else:
        pkeys_safe = set(k for k in persisted_coord_keys if isinstance(k, str))

    by_cid: Dict[str, Dict[str, Any]] = {}
    for rec in recs_iter:
        if not isinstance(rec, dict):
            integrity_errors.append(f"Non-dict Arm 27A record: {type(rec).__name__}")
            continue
        cid = rec.get("cid")
        if not isinstance(cid, str):
            integrity_errors.append(f"Non-string target cid={cid!r}")
            continue
        if cid in by_cid:
            integrity_errors.append(f"Duplicate target cid={cid}")
            continue
        by_cid[cid] = rec
    if set(by_cid.keys()) != expected_set:
        integrity_errors.append(f"Target ID set mismatch: missing={sorted(expected_set - set(by_cid.keys()))}")

    n_cand_confirm = 0
    n_kick_triggered = 0
    n_kick_validated = 0
    kick_details: Dict[str, Any] = {}

    if not integrity_errors:
        for t in ARM27A_TARGETS:
            cid = t["cid"]
            role = t["role"]
            rec = by_cid[cid]
            if _safe_check_n_and_guard(rec.get("n"), f"gate27a:{cid}", integrity_errors) is None:
                continue

            c_base = _extract_valid_c_iv(rec.get("base_oracle"))
            if c_base is None:
                integrity_errors.append(f"{cid}: invalid base_oracle")
                continue

            gn_st = rec.get("gn_status")
            gn_conv = rec.get("gn_converged")
            conf_st = rec.get("confirm_status")
            if not _in_str_set(gn_st, ALLOWED_GN_STATUSES):
                integrity_errors.append(f"{cid}: disallowed gn_status={gn_st!r}")
                continue
            if not _in_str_set(conf_st, ALLOWED_CONFIRM_STATUSES):
                integrity_errors.append(f"{cid}: disallowed confirm_status={conf_st!r}")
                continue
            if type(gn_conv) is not bool or gn_conv != (conf_st != "skipped_gn_not_converged"):
                integrity_errors.append(f"{cid}: gn_converged={gn_conv!r} inconsistent with confirm_status={conf_st!r}")
                continue

            if gn_conv:
                gn_key = f"27A_gn85_{cid}"
                if gn_key not in pkeys_safe:
                    integrity_errors.append(f"{cid}: missing persisted {gn_key}")
                    continue
                c_gn = _extract_valid_c_iv(rec.get("gn_oracle"))
                if c_gn is None:
                    integrity_errors.append(f"{cid}: invalid gn_oracle")
                    continue

            if role == "neg_stationarity_control":
                if not gn_conv or not _in_str_set(conf_st, {"ok_below_1e7"} | MEASURED_CONFIRM_FAILS):
                    integrity_errors.append(f"control {cid}: invalid gn_conv/confirm_status ({gn_conv}, {conf_st})")
                continue

            if conf_st == "ok_below_1e7":
                n_cand_confirm += 1
                schema = rec.get("prestress_schema")
                d_f = rec.get("d_f")
                if schema == "full_rank_skipped":
                    ok_fr = (
                        type(d_f) is int
                        and d_f == 0
                        and rec.get("prestress_status") == "full_rank_no_soft_mode"
                        and rec.get("omega_status") == "skipped_full_rank"
                        and rec.get("vrot_err") is None
                        and rec.get("beta_star") is None
                        and rec.get("accel_status") == "skipped_full_rank"
                        and rec.get("kick_triggered") is False
                    )
                    if not ok_fr:
                        integrity_errors.append(f"{cid}: malformed full_rank_skipped schema")
                elif schema == "soft_mode":
                    om_m = rec.get("omega_method_status")
                    om_s = rec.get("omega_status")
                    vrot_f = _safe_finite_float(rec.get("vrot_err"))
                    ps_s = rec.get("prestress_status")
                    bstar_f = _safe_finite_float(rec.get("beta_star"))
                    acc_s = rec.get("accel_status")
                    kt = rec.get("kick_triggered")
                    if not (
                        type(d_f) is int
                        and d_f >= 1
                        and _in_str_set(om_m, {"exact", "slack"})
                        and om_s == "ok"
                        and vrot_f is not None
                        and vrot_f <= 1e-10
                        and _in_str_set(ps_s, {"exact", "slack"})
                        and bstar_f is not None
                        and type(kt) is bool
                    ):
                        integrity_errors.append(f"{cid}: malformed soft_mode prestress fields")
                        continue
                    expected_kt = bool(bstar_f < -1e-7)
                    if expected_kt:
                        if acc_s != "ok" or kt is not True:
                            integrity_errors.append(
                                f"{cid}: beta_star={bstar_f} < -1e-7 requires accel_status='ok' & kick_triggered=True"
                            )
                            continue
                    else:
                        if acc_s != "not_needed_nonneg_beta" or kt is not False:
                            integrity_errors.append(
                                f"{cid}: beta_star={bstar_f} >= -1e-7 requires accel_status='not_needed_nonneg_beta' & kick_triggered=False"
                            )
                            continue
                else:
                    integrity_errors.append(f"{cid}: unknown prestress_schema={schema!r}")
                    continue

                if rec.get("kick_triggered") is True:
                    n_kick_triggered += 1
                    ke = rec.get("kick_experiment")
                    if not isinstance(ke, dict) or not isinstance(ke.get("frames"), dict):
                        integrity_errors.append(f"{cid}: missing kick_experiment")
                        continue
                    for rk in (
                        "norm_match_pos_neg_rel",
                        "norm_match_r0_pos_rel",
                        "norm_match_r0_neg_rel",
                        "norm_match_r1_pos_rel",
                        "norm_match_r1_neg_rel",
                    ):
                        rv_f = _safe_finite_float(ke.get(rk))
                        if rv_f is None or rv_f > 1e-12:
                            integrity_errors.append(f"{cid}: kick norm mismatch {rk}={ke.get(rk)!r}")
                    frames = ke["frames"]
                    frame_ivs: Dict[str, Tuple[Fraction, Fraction]] = {}
                    for fname, expected_key in (
                        ("kick_pos", f"27A_kick_pos_{cid}_q40"),
                        ("kick_neg", f"27A_kick_neg_{cid}_q40"),
                        ("kick_rand_0", f"27A_kick_rand0_{cid}_q40"),
                        ("kick_rand_1", f"27A_kick_rand1_{cid}_q40"),
                    ):
                        fr_rec = frames.get(fname)
                        if not isinstance(fr_rec, dict) or fr_rec.get("cert_key") != expected_key:
                            integrity_errors.append(f"{cid}: missing frame {fname}")
                            continue
                        if expected_key not in pkeys_safe:
                            integrity_errors.append(f"{cid}: unpersisted kick cert {expected_key}")
                            continue
                        c_iv = _extract_valid_c_iv(fr_rec.get("oracle_q40"))
                        if c_iv is None:
                            integrity_errors.append(f"{cid}: invalid oracle on {fname}")
                            continue
                        frame_ivs[fname] = c_iv
                    if len(frame_ivs) == 4:
                        c_kick_best = iv_max_enclosure([frame_ivs["kick_pos"], frame_ivs["kick_neg"]])
                        c_rand_best = iv_max_enclosure([frame_ivs["kick_rand_0"], frame_ivs["kick_rand_1"]])
                        delta = Fraction(1, 10**6)
                        cmp_base = iv_cmp_gt(c_kick_best, c_base, delta)
                        cmp_rand = iv_cmp_gt(c_kick_best, c_rand_best, delta)
                        if cmp_base == "STRADDLE" or cmp_rand == "STRADDLE":
                            integrity_errors.append(
                                f"{cid}: outward-interval STRADDLE (cmp_base={cmp_base}, cmp_rand={cmp_rand})"
                            )
                        both_true = cmp_base == "TRUE" and cmp_rand == "TRUE"
                        if both_true:
                            n_kick_validated += 1
                        kick_details[cid] = {
                            "cmp_kick_gt_base_1e6": cmp_base,
                            "cmp_kick_gt_rand_1e6": cmp_rand,
                            "validated": both_true,
                        }

    if integrity_errors:
        return {
            "gate": "Gate 27A-CoreBuckling",
            "branch": 3,
            "verdict": "STRADDLE_OR_INVALID_ORACLE_27A [U]",
            "integrity_ok": False,
            "integrity_errors": integrity_errors,
            "n_cand_confirm": n_cand_confirm,
            "n_kick_triggered": n_kick_triggered,
            "n_kick_validated": n_kick_validated,
            "kick_details": kick_details,
        }

    ctrl_status = by_cid["697_c22win"]["confirm_status"]
    P = (n_cand_confirm >= 7) and (ctrl_status in MEASURED_CONFIRM_FAILS)
    K = n_kick_validated >= 2

    if P and K:
        branch, verdict = 1, "UNIVERSAL_CORE_AND_VALIDATED_BUCKLING [V]"
    elif P and (not K):
        branch, verdict = 2, "CORE_UNLOCKED_MARGINAL_OR_NOISY_KICK [V/E]"
    else:
        branch, verdict = 4, "RESIDUAL_GN_OR_CONFIRM_SHORTFALL [E]"

    return {
        "gate": "Gate 27A-CoreBuckling",
        "branch": branch,
        "verdict": verdict,
        "integrity_ok": True,
        "integrity_errors": [],
        "n_cand_confirm": n_cand_confirm,
        "control_confirm_status": ctrl_status,
        "n_kick_triggered": n_kick_triggered,
        "n_kick_validated": n_kick_validated,
        "P_core_unlocked": P,
        "K_kick_validated": K,
        "kick_details": kick_details,
    }


def required_arm27b_ids() -> Tuple[List[str], List[str], List[str]]:
    prim = [f"27B_D2_n{n}_{cell}_k{k}" for n in ARM27B_SIZES for cell in ARM27B_CELLS for k in range(3)]
    gent = [f"27B_Gentle_n{n}_{cell}_k0" for n in ARM27B_SIZES for cell in ARM27B_GENTLE_CELLS]
    spec = [f"27B_spec_n{n}_{cell}" for n in ARM27B_SIZES for cell in ARM27B_CELLS]
    return prim, gent, spec


def evaluate_gate_27b(
    primary_runs: Sequence[Dict[str, Any]],
    gentle_runs: Sequence[Dict[str, Any]],
    spectra_32: Dict[str, Any],
) -> Dict[str, Any]:
    """Exhaustive 4-branch Gate 27B-DeconfoundedOdd (Spec v6 §5)."""
    exp_prim, exp_gent, exp_spec = required_arm27b_ids()
    integrity_errors: List[str] = []

    if not isinstance(primary_runs, (list, tuple)):
        integrity_errors.append(f"primary_runs must be sequence, got {type(primary_runs).__name__}")
        prim_iter: Sequence[Any] = []
    else:
        prim_iter = primary_runs
    if not isinstance(gentle_runs, (list, tuple)):
        integrity_errors.append(f"gentle_runs must be sequence, got {type(gentle_runs).__name__}")
        gent_iter: Sequence[Any] = []
    else:
        gent_iter = gentle_runs

    p_map: Dict[str, Dict[str, Any]] = {}
    for r in prim_iter:
        if not isinstance(r, dict):
            integrity_errors.append(f"Non-dict primary run: {type(r).__name__}")
            continue
        rid = r.get("run_id")
        if not isinstance(rid, str):
            integrity_errors.append(f"Non-string primary run_id={rid!r}")
            continue
        if rid in p_map:
            integrity_errors.append(f"Duplicate primary run_id={rid}")
            continue
        p_map[rid] = r
    g_map: Dict[str, Dict[str, Any]] = {}
    for r in gent_iter:
        if not isinstance(r, dict):
            integrity_errors.append(f"Non-dict gentle run: {type(r).__name__}")
            continue
        rid = r.get("run_id")
        if not isinstance(rid, str):
            integrity_errors.append(f"Non-string gentle run_id={rid!r}")
            continue
        if rid in g_map:
            integrity_errors.append(f"Duplicate gentle run_id={rid}")
            continue
        g_map[rid] = r

    if set(p_map.keys()) != set(exp_prim) or len(prim_iter) != len(exp_prim):
        integrity_errors.append(f"Primary run ID mismatch ({len(prim_iter)} vs {len(exp_prim)})")
    if set(g_map.keys()) != set(exp_gent) or len(gent_iter) != len(exp_gent):
        integrity_errors.append(f"Gentle run ID mismatch ({len(gent_iter)} vs {len(exp_gent)})")
    if (
        not isinstance(spectra_32, dict)
        or not all(isinstance(k, str) and isinstance(v, dict) for k, v in spectra_32.items())
        or set(spectra_32.keys()) != set(exp_spec)
    ):
        integrity_errors.append("Missing or mismatched 32 primary spectra")

    c_prim: Dict[str, Tuple[Fraction, Fraction]] = {}
    if not integrity_errors:
        for rid in exp_prim:
            r = p_map[rid]
            if _safe_check_n_and_guard(r.get("n"), f"gate27b:{rid}", integrity_errors) is None:
                continue
            civ = _extract_valid_c_iv(r.get("oracle_q40"))
            if civ is None or not isinstance(r.get("init_array_sha256"), str):
                integrity_errors.append(f"Invalid primary run {rid}")
            else:
                c_prim[rid] = civ
        for n in ARM27B_SIZES:
            for cell in ARM27B_GENTLE_CELLS:
                gid = f"27B_Gentle_n{n}_{cell}_k0"
                pid = f"27B_D2_n{n}_{cell}_k0"
                gr = g_map[gid]
                pr = p_map[pid]
                if _safe_check_n_and_guard(gr.get("n"), f"gate27b_gentle:{gid}", integrity_errors) is None:
                    continue
                civ = _extract_valid_c_iv(gr.get("oracle_q40"))
                if civ is None:
                    integrity_errors.append(f"Invalid gentle run {gid}")
                if gr.get("init_array_sha256") != pr.get("init_array_sha256"):
                    integrity_errors.append(f"init_array_sha256 mismatch on paired gentle run {gid}")

    if integrity_errors:
        return {
            "gate": "Gate 27B-DeconfoundedOdd",
            "branch": 3,
            "verdict": "STRADDLE_OR_INELIGIBLE_27B [U]",
            "integrity_ok": False,
            "integrity_errors": integrity_errors,
        }

    # Compute exact outward medians M(n, cell), M_odd_max(n), and B_1573
    M: Dict[Tuple[int, str], Tuple[Fraction, Fraction]] = {}
    for n in ARM27B_SIZES:
        for cell in ARM27B_CELLS:
            ivs = [c_prim[f"27B_D2_n{n}_{cell}_k{k}"] for k in range(3)]
            M[(n, cell)] = iv_median_3(ivs)

    comparisons: Dict[str, str] = {}
    odd_over_ablated_count = 0
    peel_over_s2_count = 0
    for n in ARM27B_SIZES:
        m_odd_max = iv_max_enclosure([M[(n, c)] for c in ARM27B_ODD_PI6_CELLS])
        cmp_odd = iv_cmp_gt(m_odd_max, M[(n, "ctrl_peel18_b3_000")], Fraction(2, 1000))
        cmp_peel = iv_cmp_gt(M[(n, "ctrl_peel18_b3_000")], M[(n, "ctrl_peel10_s2_bow004")], Fraction(5, 1000))
        comparisons[f"odd_over_ablated_n{n}"] = cmp_odd
        comparisons[f"peel_over_s2_n{n}"] = cmp_peel
        if cmp_odd == "TRUE":
            odd_over_ablated_count += 1
        if cmp_peel == "TRUE":
            peel_over_s2_count += 1

    cmp_phase_1573 = iv_cmp_gt(M[(1573, "micro3_h050_pi6")], M[(1573, "micro3_h050_pi12")], Fraction(1, 100))
    comparisons["phase_adv_1573"] = cmp_phase_1573

    b_1573 = iv_max_enclosure([c_prim[f"27B_D2_n1573_{cell}_k{k}"] for cell in ARM27B_CELLS for k in range(3)])
    cmp_b_1573 = iv_cmp_ge_scalar(b_1573, Fraction(255, 1000))
    comparisons["B_1573_ge_255"] = cmp_b_1573

    straddles = [k for k, v in comparisons.items() if v == "STRADDLE"]
    if straddles:
        return {
            "gate": "Gate 27B-DeconfoundedOdd",
            "branch": 3,
            "verdict": "STRADDLE_OR_INELIGIBLE_27B [U]",
            "integrity_ok": False,
            "integrity_errors": [f"STRADDLE in comparisons: {straddles}"],
            "comparisons": comparisons,
        }

    odd_at_1573 = comparisons["odd_over_ablated_n1573"] == "TRUE"
    phase_adv_1573 = cmp_phase_1573 == "TRUE"
    b_1573_ge_255 = cmp_b_1573 == "TRUE"
    P = (odd_over_ablated_count >= 3) and odd_at_1573

    if P and phase_adv_1573 and b_1573_ge_255:
        branch, verdict = 1, "CONFIRMED_AXIS_ALIGNED_MICRO_ODD_ADVANTAGE [V]"
    elif (not P) and (peel_over_s2_count >= 3):
        branch, verdict = 2, "PEEL18_DOMINATED_NULL_ODD_EFFECT [V]"
    else:
        branch, verdict = 4, "MIXED_SIZE_OR_PHASE_RESPONSE [E]"

    return {
        "gate": "Gate 27B-DeconfoundedOdd",
        "branch": branch,
        "verdict": verdict,
        "integrity_ok": True,
        "integrity_errors": [],
        "comparisons": comparisons,
        "odd_over_ablated_count": odd_over_ablated_count,
        "odd_over_ablated_at_1573": odd_at_1573,
        "peel_over_s2_count": peel_over_s2_count,
        "phase_adv_1573": phase_adv_1573,
        "B_1573_ge_255": b_1573_ge_255,
        "B_1573_lo_dec25": frac_to_dec_directed(b_1573[0], "d", 25),
        "B_1573_hi_dec25": frac_to_dec_directed(b_1573[1], "u", 25),
    }


def required_arm27c_slot_ids() -> List[str]:
    out: List[str] = []
    for b in ARM27C_BASES:
        for si in range(b["n_sites"]):
            for ri in range(6):
                out.append(f"27C_glide_{b['bname']}_s{si}_r{ri}")
    return out


def evaluate_gate_27c(
    baselines: Dict[str, Dict[str, Any]],
    slots_42: Sequence[Dict[str, Any]],
    pocket_recs: Dict[str, Dict[str, Any]],
    confirmed_candidate_cids: Sequence[str],
    persisted_coord_keys: Set[str],
) -> Dict[str, Any]:
    """Exhaustive 4-branch Gate 27C-GlideAndRelativePockets (Spec v6 §5)."""
    integrity_errors: List[str] = []
    base_c_ivs: Dict[str, Tuple[Fraction, Fraction]] = {}
    base_mob: Dict[str, int] = {}

    if not isinstance(baselines, dict):
        integrity_errors.append(f"baselines must be dict, got {type(baselines).__name__}")
    if not isinstance(slots_42, (list, tuple)):
        integrity_errors.append(f"slots_42 must be sequence, got {type(slots_42).__name__}")
        slots_iter: Sequence[Any] = []
    else:
        slots_iter = slots_42
    if not isinstance(pocket_recs, dict):
        integrity_errors.append(f"pocket_recs must be dict, got {type(pocket_recs).__name__}")
    if not isinstance(confirmed_candidate_cids, (list, tuple, set, frozenset)):
        integrity_errors.append(f"confirmed_candidate_cids must be sequence, got {type(confirmed_candidate_cids).__name__}")
        conf_iter: Sequence[Any] = []
    else:
        conf_iter = list(confirmed_candidate_cids)
    if not isinstance(persisted_coord_keys, (set, frozenset)):
        integrity_errors.append(f"persisted_coord_keys must be set, got {type(persisted_coord_keys).__name__}")
        pkeys_safe: Set[str] = set()
    else:
        pkeys_safe = set(k for k in persisted_coord_keys if isinstance(k, str))

    for b in ARM27C_BASES:
        bn = b["bname"]
        rec = baselines.get(bn) if isinstance(baselines, dict) else None
        if not isinstance(rec, dict):
            integrity_errors.append(f"Missing baseline {bn}")
            continue
        if _safe_check_n_and_guard(rec.get("n"), f"gate27c_base:{bn}", integrity_errors) is None:
            continue
        civ = _extract_valid_c_iv(rec.get("base_oracle"))
        if civ is None:
            integrity_errors.append(f"Baseline {bn}: invalid exact_ratio_valid oracle")
            continue
        if rec.get("base_step7_status") != "ok":
            integrity_errors.append(f"Baseline {bn}: base_step7_status != 'ok'")
            continue
        nm = rec.get("n_int_mob_base")
        if type(nm) is not int or nm < b["n_sites"]:
            integrity_errors.append(f"Baseline {bn}: n_int_mob_base={nm!r} < {b['n_sites']}")
            continue
        base_c_ivs[bn] = civ
        base_mob[bn] = nm

    exp_slots = required_arm27c_slot_ids()
    expected_slot_base: Dict[str, str] = {}
    for b in ARM27C_BASES:
        for si in range(b["n_sites"]):
            for ri in range(6):
                expected_slot_base[f"27C_glide_{b['bname']}_s{si}_r{ri}"] = b["bname"]

    s_map: Dict[str, Dict[str, Any]] = {}
    for sl in slots_iter:
        if not isinstance(sl, dict):
            integrity_errors.append(f"Non-dict slot record: {type(sl).__name__}")
            continue
        sid = sl.get("slot_id")
        if not isinstance(sid, str):
            integrity_errors.append(f"Non-string slot_id={sid!r}")
            continue
        if sid in s_map:
            integrity_errors.append(f"Duplicate slot_id={sid}")
            continue
        s_map[sid] = sl
    if set(s_map.keys()) != set(exp_slots) or len(slots_iter) != len(exp_slots):
        integrity_errors.append(f"Slot ID mismatch ({len(slots_iter)} vs {len(exp_slots)})")

    allowed_dispatch = {"no_valid_ray_target", "infeasible_local_glide", "lp_failed", "qualified"}
    R_expulsion_success = False
    n_qualified = 0
    n_final_non_self = 0
    n_final_returned = 0
    winning_slots: List[str] = []

    if not integrity_errors:
        for sid in exp_slots:
            sl = s_map[sid]
            bn = sl.get("bname")
            if not isinstance(bn, str) or bn != expected_slot_base[sid] or bn not in base_mob or bn not in base_c_ivs:
                integrity_errors.append(f"{sid}: invalid/mismatched bname={bn!r} (expected {expected_slot_base[sid]!r})")
                continue
            if "n" in sl and _safe_check_n_and_guard(sl.get("n"), f"gate27c_slot:{sid}", integrity_errors) is None:
                continue
            ds = sl.get("dispatch_status")
            if not _in_str_set(ds, allowed_dispatch):
                integrity_errors.append(f"{sid}: invalid dispatch_status={ds!r}")
                continue
            if ds != "qualified":
                continue
            n_qualified += 1
            do_f = _safe_finite_float(sl.get("dist_orig"))
            if do_f is None or do_f < 1.0:
                integrity_errors.append(f"{sid}: qualified slot dist_orig={sl.get('dist_orig')!r} < 1.0")
                continue
            civ_sl = _extract_valid_c_iv(sl.get("oracle_q40"))
            if civ_sl is None or sl.get("exact_ratio_valid") is not True:
                integrity_errors.append(f"{sid}: invalid qualified oracle_q40")
                continue
            ck = sl.get("cert_key")
            if not isinstance(ck, str) or ck not in pkeys_safe:
                integrity_errors.append(f"{sid}: unpersisted qualified cert_key={ck!r}")
                continue
            if sl.get("post_step7_status") != "ok":
                integrity_errors.append(f"{sid}: post_step7_status={sl.get('post_step7_status')!r}")
                continue
            na = sl.get("n_int_mob_after")
            if type(na) is not int or na < 0:
                integrity_errors.append(f"{sid}: invalid n_int_mob_after={na!r}")
                continue
            if sl.get("align_status") != "ok":
                integrity_errors.append(f"{sid}: align_status={sl.get('align_status')!r}")
                continue
            nl_s = sl.get("norm_lo_frac_str")
            dl_s = sl.get("d2_final_lo_frac_str")
            dh_s = sl.get("d2_final_hi_frac_str")
            if not (isinstance(nl_s, str) and isinstance(dl_s, str) and isinstance(dh_s, str)):
                integrity_errors.append(f"{sid}: non-string alignment/d2 Fraction strings")
                continue
            try:
                norm_lo = Fraction(nl_s)
                d2_lo = Fraction(dl_s)
                d2_hi = Fraction(dh_s)
            except Exception:
                integrity_errors.append(f"{sid}: invalid alignment/d2 Fraction strings")
                continue
            if norm_lo <= Fraction(1, 10**12) or d2_lo > d2_hi:
                integrity_errors.append(f"{sid}: degenerate alignment or inverted d2 interval")
                continue

            if d2_lo >= Fraction(1, 1):
                exp_v = "non_self"
            elif d2_hi < Fraction(1, 1):
                exp_v = "returned"
            else:
                exp_v = "straddle"

            if exp_v == "straddle":
                integrity_errors.append(f"{sid}: final_non_self STRADDLE")
                continue
            if (
                sl.get("final_non_self_verdict") != exp_v
                or sl.get("final_non_self_ok") is not (exp_v == "non_self")
                or sl.get("final_return_to_orig") is not (exp_v == "returned")
            ):
                integrity_errors.append(f"{sid}: final_non_self verdict/flag inconsistency vs {exp_v}")
                continue

            if exp_v == "non_self":
                n_final_non_self += 1
            else:
                n_final_returned += 1

            if exp_v == "non_self" and na < base_mob[bn]:
                cmp_c = iv_cmp_ge_minus(civ_sl, base_c_ivs[bn], Fraction(1, 10**5))
                if cmp_c == "STRADDLE":
                    integrity_errors.append(f"{sid}: c_slot >= c_base - 1e-5 STRADDLE")
                elif cmp_c == "TRUE":
                    R_expulsion_success = True
                    winning_slots.append(sid)

    # Check pocket & approximate relative grain records for every distinct confirmed candidate target
    pocket_scaled_targets: Set[str] = set()
    grain_covered_targets: Set[str] = set()
    pocket_scaled_ns: Set[int] = set()
    has_k6_64 = False
    seen_cids: Set[str] = set()

    for cid in conf_iter:
        if not isinstance(cid, str):
            integrity_errors.append(f"Non-string confirmed candidate cid={cid!r}")
            continue
        if cid in seen_cids:
            integrity_errors.append(f"Duplicate confirmed candidate cid={cid}")
            continue
        seen_cids.add(cid)
        pr = pocket_recs.get(cid) if isinstance(pocket_recs, dict) else None
        if not isinstance(pr, dict):
            integrity_errors.append(f"Missing pocket/grain record for confirmed candidate {cid}")
            continue
        n_val = _safe_check_n_and_guard(pr.get("n"), f"gate27c_pocket:{cid}", integrity_errors)
        if n_val is None:
            continue
        pst = pr.get("pocket_status")
        if not _in_str_set(pst, {"ok", "ok_zero_pockets"}):
            integrity_errors.append(f"{cid}: invalid pocket_status={pst!r}")
            continue
        if pst == "ok" and pr.get("family_exact_valid") is not True:
            integrity_errors.append(f"{cid}: pocket_status='ok' requires family_exact_valid=True")
            continue
        gst = pr.get("g_cov_rel_status")
        gval = pr.get("g_cov_rel_approx")
        if not _in_str_set(gst, {"covered", "unreachable", "empty_triangles"}):
            integrity_errors.append(f"{cid}: invalid g_cov_rel_status={gst!r}")
            continue
        if gst == "covered":
            if not (type(gval) is int and gval >= 1):
                integrity_errors.append(f"{cid}: g_cov_rel_status='covered' requires int >= 1, got {gval!r}")
                continue
        else:
            if gval is not None:
                integrity_errors.append(f"{cid}: g_cov_rel_status={gst!r} requires None, got {gval!r}")
                continue
        grains_obj = pr.get("grains")
        if grains_obj is not None:
            if not isinstance(grains_obj, dict):
                integrity_errors.append(f"{cid}: malformed grains field ({type(grains_obj).__name__})")
                continue
            n_grains_raw = grains_obj.get("n_grains", 0)
            if type(n_grains_raw) is not int or n_grains_raw < 0:
                integrity_errors.append(f"{cid}: malformed grains.n_grains={n_grains_raw!r}")
                continue
            n_grains = n_grains_raw
        else:
            n_grains = 0
        if n_grains > 0 and pr.get("approx_a2_grain_ok") is not True:
            integrity_errors.append(f"{cid}: approx_a2_grain_ok != True on non-empty grains")
            continue

        k_cert = pr.get("k_cert", 0)
        h_iso = pr.get("hull_iso_card", 0)
        n_nc = pr.get("n_noncongruent_certified", 0)
        if (
            pr.get("family_exact_valid") is True
            and type(k_cert) is int
            and k_cert >= 3
            and type(h_iso) is int
            and h_iso == 1
        ):
            pocket_scaled_targets.add(cid)
            pocket_scaled_ns.add(n_val)
            if k_cert == 6 and type(n_nc) is int and n_nc == 64:
                has_k6_64 = True

        if gst == "covered" and type(gval) is int and gval >= 1:
            grain_covered_targets.add(cid)

    if integrity_errors:
        return {
            "gate": "Gate 27C-GlideAndRelativePockets",
            "branch": 3,
            "verdict": "STRADDLE_OR_BASELINE_FAIL_27C [U]",
            "integrity_ok": False,
            "integrity_errors": integrity_errors,
            "n_qualified": n_qualified,
            "n_final_non_self": n_final_non_self,
            "n_final_returned": n_final_returned,
        }

    b2_pockets_ok = (
        len(pocket_scaled_targets) >= 5
        and len(pocket_scaled_ns) >= 3
        and any(nv >= 1165 for nv in pocket_scaled_ns)
        and has_k6_64
    )
    b2_grains_ok = (
        len(grain_covered_targets) >= 5
        and {"217_c0", "506_c22win"}.issubset(set(grain_covered_targets))
    )

    if R_expulsion_success:
        branch, verdict = 1, "EXPULSION_REDUCES_MOBILITY_WITHOUT_DEFECT_LOSS [V]"
    elif b2_pockets_ok and b2_grains_ok:
        branch, verdict = 2, "NO_GLIDE_EXPULSION_AND_SCALED_POCKETS_APPROX_GRAINS [V/E]"
    else:
        branch, verdict = 4, "PARTIAL_POCKET_SCALING_OR_DIAGNOSTIC [V/E]"

    return {
        "gate": "Gate 27C-GlideAndRelativePockets",
        "branch": branch,
        "verdict": verdict,
        "integrity_ok": True,
        "integrity_errors": [],
        "R_expulsion_success": R_expulsion_success,
        "winning_slots": winning_slots,
        "n_qualified": n_qualified,
        "n_final_non_self": n_final_non_self,
        "n_final_returned": n_final_returned,
        "pocket_scaled_targets": sorted(pocket_scaled_targets),
        "pocket_scaled_distinct_ns": sorted(pocket_scaled_ns),
        "has_k6_n64_target": has_k6_64,
        "grain_covered_targets_E": sorted(grain_covered_targets),
        "b2_pockets_ok": b2_pockets_ok,
        "b2_grains_ok": b2_grains_ok,
    }


# ---------------------------------------------------------------------------
# 10. Mandatory Zero-Data-I/O Smoke Suite (--smoke-test, ST-1 .. ST-7, Spec v6 §6)
# ---------------------------------------------------------------------------

def _make_a2_hex_lex(radius: int) -> Tuple[List[Tuple[int, int]], np.ndarray]:
    """A2 lattice hexagon {a e1 + b e2 : max(|a|, |b|, |a+b|) <= radius} ordered lexicographically by (a, b)."""
    ab: List[Tuple[int, int]] = []
    for a in range(-radius, radius + 1):
        for b in range(-radius, radius + 1):
            if max(abs(a), abs(b), abs(a + b)) <= radius:
                ab.append((a, b))
    ab.sort()
    pts = np.array([[float(a) + 0.5 * float(b), SQRT3_HALF * float(b)] for a, b in ab], dtype=np.float64)
    return ab, pts


def _run_st1() -> None:
    # 1. Unconditional N_CONFIRM RuntimeError on all 10 holdout sizes
    for n_c in sorted(N_CONFIRM):
        raised = False
        try:
            guard_not_confirm(n_c, "ST-1")
        except RuntimeError:
            raised = True
        if not raised:
            raise AssertionError(f"ST-1 failed to reject holdout n={n_c}")

    # 2. _mpi_ exact binary-tuple extraction + finite-zero + nonfinite (+inf, -inf, NaN) error checks
    with iv_workdps(100):
        lo0, hi0 = mpi_to_frac_pair(mp.iv.mpf(0))
        assert lo0 == Fraction(0) and hi0 == Fraction(0)
        lo_s, hi_s = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(2)))
        assert lo_s < hi_s and lo_s * lo_s <= Fraction(2) <= hi_s * hi_s
        for bad_val in (mp.iv.mpf("inf"), mp.iv.mpf("-inf"), mp.iv.mpf("nan")):
            bad_raised = False
            try:
                mpi_to_frac_pair(bad_val)
            except ValueError:
                bad_raised = True
            assert bad_raised, f"ST-1 failed to reject non-finite interval {bad_val}"

    # 3. Smoke firewall & allowlist rejection check (zero disk I/O)
    for rel in (
        "experiments/results/cycle19_witnesses_and_coords.json.gz",
        "experiments/results/cycle20_u8_highprec_coords.json.gz",
    ):
        denied = False
        try:
            open_tracked(rel)
        except PermissionError:
            denied = True
        assert denied, f"ST-1 smoke firewall failed on {rel}"

    # 4. Private validator symlink rejection check + strict non-injectable public open_tracked check
    class _FakePath:
        def __init__(self, symlink: bool):
            self._symlink = symlink
            self.parents: List[Any] = []
        def is_symlink(self) -> bool:
            return self._symlink
        def resolve(self) -> "_FakePath":
            return self
        def __truediv__(self, other: str) -> "_FakePath":
            return self
    sym_denied = False
    try:
        _validate_and_read_tracked_impl(
            rel_path="mock.json",
            allowlist={"mock.json": "0" * 64},
            base_root=_FakePath(symlink=True),  # type: ignore[arg-type]
            smoke_flag=False,
            record_read=False,
        )
    except PermissionError:
        sym_denied = True
    assert sym_denied, "ST-1 failed to reject symlink"
    inj_denied = False
    try:
        open_tracked("mock.json", allowlist={})  # type: ignore[call-arg]
    except TypeError:
        inj_denied = True
    assert inj_denied, "ST-1 public open_tracked must reject injectable arguments"
    assert parse_exact_int_scale("1e85") == Q85
    assert parse_exact_int_scale(Q40) == Q40
    print("[ST-1] Holdout guard, _mpi_ finite/nonfinite decoding, smoke & symlink firewall: PASS")


def _run_st2() -> None:
    # Deterministic inline n = 19 A2 radius-2 hexagon ordered lexicographically by (a, b)
    ab19, pts19 = _make_a2_hex_lex(2)
    assert len(ab19) == 19
    struts19: List[Tuple[int, int]] = []
    cables19: List[Tuple[int, int]] = []
    for i in range(19):
        ai, bi = ab19[i]
        for j in range(i + 1, 19):
            da = ai - ab19[j][0]
            db = bi - ab19[j][1]
            d2 = da * da + da * db + db * db
            if d2 == 1:
                struts19.append((i, j))
            elif d2 == 16:
                cables19.append((i, j))
    assert len(struts19) == 42 and len(cables19) == 3

    with mp.workdps(100):
        rt3h = mp.sqrt(mp.mpf(3)) / mp.mpf(2)
        P_pert = []
        for k, (a, b) in enumerate(ab19):
            dx = mp.mpf("1e-12") * mp.mpf((k % 5) - 2)
            dy = mp.mpf("1e-12") * mp.mpf((k % 3) - 1)
            P_pert.append((mp.mpf(a) + mp.mpf("0.5") * mp.mpf(b) + dx, rt3h * mp.mpf(b) + dy))
        res_gn = safe_chord_gn(
            P_pert, mp.mpf(4), list(range(19)), struts19, cables19,
            rcond=1e-9, step_guard=1e-3, max_iter=24, refresh_every=6, max_halve=10, tol_conv=1e-70,
        )
        assert res_gn["converged"] and res_gn["max_res"] < 1e-70, f"ST-2 GN failed: {res_gn['max_res']}"

        # Explicit halving-trigger fixture: (+0.05, 0.0) on vertex 0 -> max_abs_dz * max_res > 1e-3
        P_halve = [(mp.mpf(a) + mp.mpf("0.5") * mp.mpf(b), rt3h * mp.mpf(b)) for a, b in ab19]
        P_halve[0] = (P_halve[0][0] + mp.mpf("0.05"), P_halve[0][1])
        res_h = safe_chord_gn(
            P_halve, mp.mpf(4), list(range(19)), struts19, cables19,
            rcond=1e-9, step_guard=1e-3, max_iter=24, refresh_every=6, max_halve=10, tol_conv=1e-70,
        )
        assert res_h["guard_triggered"] and res_h["halving_triggered"], (
            f"ST-2 halving fixture did not trigger guard+halving: {res_h['guard_triggered']}, {res_h['halving_triggered']}"
        )
    print(
        f"[ST-2] n=19 safe_chord_gn(rcond=1e-9) conv={res_gn['max_res_mp_str']} + "
        f"halving-trigger guard verified: PASS"
    )
    # Empty GN core regression: must emit None (NOT float('inf')) and pass json.dumps(..., allow_nan=False)
    xs4 = [0, 10**6, 0, 10**6]
    ys4 = [0, 0, 2 * 10**6, 2 * 10**6]
    rec_empty = run_arm27a_target("st2_empty4", "candidate", xs4, ys4, 10**6)
    assert rec_empty["gn_status"] == "empty_core" and rec_empty["max_res_pre_q"] is None
    _ = json.dumps(rec_empty, allow_nan=False)


def _run_st3() -> None:
    # 1. Virial pure-strut equilibrium check (no positive pure-strut equilibrium stress)
    # Regular triangle (n=3) — wait use n=4 rhombus with 5 struts and 0 cables -> pure strut equilibrium infeasible
    P4 = np.array([[0.0, 0.0], [1.0, 0.0], [0.5, SQRT3_HALF], [1.5, SQRT3_HALF]], dtype=np.float64)
    M_pure = build_unit_eq_matrix_f64(P4, [0, 1, 2, 3], [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)], [])
    A_eq_p = sparse.vstack([M_pure, sparse.csc_matrix(np.ones((1, 5), dtype=np.float64))], format="csc")
    b_eq_p = np.zeros(9, dtype=np.float64)
    b_eq_p[8] = 1.0
    r_p = linprog_highs(c=np.zeros(5), A_eq=A_eq_p, b_eq=b_eq_p, bounds=[(0.0, None)] * 5)
    assert not r_p.success, "ST-3 pure-strut Virial check should be infeasible"

    # 2. _solve_res1_and_ipm_stress_on_graph mapping + square with crossed cables (n=4, 4 struts, 2 cables, d_f=0 -> wait 5-gon!)
    # Use n=6 regular hexagon (6 struts, 3 main diagonals as cables): 2*6 - 3 = 9, 9 edges -> rank 8, d_f = 1!
    P6 = np.array([[math.cos(k * math.pi / 3.0), math.sin(k * math.pi / 3.0)] for k in range(6)], dtype=np.float64)
    s6 = [(k, (k + 1) % 6) for k in range(6)]
    c6 = [(0, 3), (1, 4), (2, 5)]
    M6 = build_unit_eq_matrix_f64(P6, list(range(6)), s6, c6)
    t_sum6, om6, om_m6 = _solve_res1_and_ipm_stress_on_graph(M6, len(s6), len(c6))
    assert om_m6 in ("exact", "slack") and om6 is not None and t_sum6 is not None
    om_status6 = "ok" if om_m6 in ("exact", "slack") else "failed"
    assert om_status6 == "ok"

    Om6 = _assemble_stress_laplacian_f64(P6, list(range(6)), s6, c6, om6)
    B_rig6, Q_rig6 = build_rigid_basis_f64(P6)
    vrot6 = B_rig6[:, 2]
    vrot_err6 = abs(float(vrot6 @ (Om6 @ vrot6))) / max(1.0, float(np.dot(vrot6, vrot6)))
    assert vrot_err6 <= 1e-10, f"ST-3 Virial rot residual too large: {vrot_err6}"

    # 3. Basis-invariant minimum-eigenspace tie rule on synthetic 2D repeated-eigenvalue Hessian
    rng_rot = np.random.default_rng(12345)
    Q_rand, _ = np.linalg.qr(rng_rot.normal(size=(6, 2)))
    rot2 = np.array([[math.cos(0.7), -math.sin(0.7)], [math.sin(0.7), math.cos(0.7)]], dtype=np.float64)
    H_rep = np.diag([-2.0, -2.0])
    v1, _ = select_basis_invariant_min_eigenvector(Q_rand, H_rep)
    v2, _ = select_basis_invariant_min_eigenvector(Q_rand @ rot2, rot2.T @ H_rep @ rot2)
    assert float(np.linalg.norm(v1 - v2)) <= 1e-12, "ST-3 tie rule not basis-invariant!"

    # 4. Soft-mode blocking LP + free delta_2 < 0 acceleration LP + <v_min, a_orth> = 0 + 2-vs-2 norm matching + Q40 round-trip
    U6, sv6, _ = np.linalg.svd(M6.toarray(), full_matrices=True)
    rk6 = int(np.sum(sv6 > 1e-9 * sv6[0]))
    U_null6 = U6[:, rk6:]
    _uc, sc6, vtc6 = np.linalg.svd(Q_rig6.T @ U_null6, full_matrices=True)
    rr6 = int(np.sum(sc6 > 1e-9 * sc6[0]))
    V_soft6, _ = np.linalg.qr(U_null6 @ vtc6[rr6:, :].T)
    assert V_soft6.shape[1] == 1
    v_min6, _ = select_basis_invariant_min_eigenvector(V_soft6, V_soft6.T @ Om6 @ V_soft6)
    lp6 = solve_blocking_and_accel_lp(P6, 2.0, list(range(6)), s6, c6, M6, v_min6, t_sum6, Q_rig6)
    assert lp6["prestress_status"] in ("exact", "slack") and lp6["beta_star"] is not None and lp6["beta_star"] < -1e-7
    assert lp6["accel_status"] == "ok" and lp6["accel_delta2_opt"] is not None and lp6["accel_delta2_opt"] < 0.0
    a_orth6 = lp6["a_orth"]
    assert a_orth6 is not None
    assert abs(float(np.dot(v_min6, a_orth6))) <= 1e-13
    t_k = 2e-3
    dp_pos = t_k * v_min6 + 0.5 * t_k * t_k * a_orth6
    dp_neg = -t_k * v_min6 + 0.5 * t_k * t_k * a_orth6
    np_pos = float(np.linalg.norm(dp_pos))
    np_neg = float(np.linalg.norm(dp_neg))
    assert abs(np_pos - np_neg) / np_pos <= 1e-13
    dr0, _ = make_matched_random_kick_se2_perp("st3_hex", 0, 6, Q_rig6, np_pos)
    dr1, _ = make_matched_random_kick_se2_perp("st3_hex", 1, 6, Q_rig6, np_pos)
    for dr in (dr0, dr1):
        assert float(np.linalg.norm(Q_rig6.T @ dr)) <= 1e-12
        assert abs(float(np.linalg.norm(dr)) - np_pos) / np_pos <= 1e-12
        assert abs(float(np.linalg.norm(dr)) - np_neg) / np_neg <= 1e-12

    # In-memory serialization & round-trip of all 4 Q=2^40 frames
    blob4: Dict[str, Any] = {}
    for kname, dv in (("pos", dp_pos), ("neg", dp_neg), ("r0", dr0), ("r1", dr1)):
        Pk = P6 + dv.reshape(6, 2)
        xs40, ys40, or40 = quantize_and_eval_q40(Pk)
        assert or40["exact_ratio_valid"]
        blob4[kname] = {"xs": [str(x) for x in xs40], "ys": [str(y) for y in ys40], "c_lo": or40["c_lo_frac_str"]}
    rt4 = json.loads(json.dumps(blob4))
    assert len(rt4) == 4 and all(len(rt4[k]["xs"]) == 6 for k in ("pos", "neg", "r0", "r1"))
    # Full-rank d_f == 0 Branch Ib rcond=1e-9 stress refinement test on unit square (n=4, 4 struts + 2 cables)
    Q_sq = 10**6
    xs_sq = [0, Q_sq, Q_sq, 0]
    ys_sq = [0, 0, Q_sq, Q_sq]
    P_sq = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]], dtype=np.float64)
    s_sq = [(0, 1), (1, 2), (2, 3), (0, 3)]
    c_sq = [(0, 2), (1, 3)]
    M_sq = build_unit_eq_matrix_f64(P_sq, [0, 1, 2, 3], s_sq, c_sq)
    _ts_sq, om_sq, _om_m_sq = _solve_res1_and_ipm_stress_on_graph(M_sq, 4, 2)
    assert om_sq is not None
    ib_sq = certify_weyl_rank_and_farkas_branch_ib(xs_sq, ys_sq, [0, 1, 2, 3], s_sq, c_sq, om_sq, M_eq_f64=M_sq, rcond=1e-9)
    assert ib_sq["ok"] is True and ib_sq["rcond_used"] == 1e-9

    # Exact-equilibrium regression (0 in res_v intervals!) on 3-4-5 rectangle with exact stress [3,4,3,4,5,5]
    xs_345 = [0, 3, 3, 0]
    ys_345 = [0, 0, 4, 4]
    P_345 = np.array([[0.0, 0.0], [3.0, 0.0], [3.0, 4.0], [0.0, 4.0]], dtype=np.float64)
    M_345 = build_unit_eq_matrix_f64(P_345, [0, 1, 2, 3], s_sq, c_sq)
    om_345_exact = np.array([3.0, 4.0, 3.0, 4.0, 5.0, 5.0], dtype=np.float64)
    ib_345 = certify_weyl_rank_and_farkas_branch_ib(
        xs_345, ys_345, [0, 1, 2, 3], s_sq, c_sq, om_345_exact, M_eq_f64=M_345, rcond=1e-9
    )
    assert ib_345["ok"] is True, f"ST-3 exact-equilibrium outward interval squaring failed: {ib_345}"

    # Verify blocking LP slack fallback is NOT triggered on non-infeasible solver failure (status == 1)
    orig_lp = linprog_highs
    def _mock_status1(*args: Any, **kwargs: Any) -> optimize.OptimizeResult:
        return optimize.OptimizeResult(success=False, status=1, x=None, message="iteration limit")
    globals()["linprog_highs"] = _mock_status1
    try:
        lp_fail_s1 = solve_blocking_and_accel_lp(P6, 2.0, list(range(6)), s6, c6, M6, v_min6, t_sum6, Q_rig6)
        assert lp_fail_s1["prestress_status"] == "lp_failed" and lp_fail_s1["beta_star"] is None
    finally:
        globals()["linprog_highs"] = orig_lp
    print(f"[ST-3] Virial, IPM mapping, tie rule, free delta_2={lp6['accel_delta2_opt']:.4f}, Branch Ib rcond, status=1 guard, 2v2 kicks: PASS")


def _run_st4() -> None:
    # Deterministic n = 37 _peel_18_exact_hull (beta3=0 vs >0, phi3=pi/6 vs pi/12) + hash pairing + monotonic polish
    P0, sha0 = build_arm27b_init(37, "ctrl_peel18_b3_000", 0, center_uv30=(0, 0))
    P1, sha1 = build_arm27b_init(37, "micro3_h050_pi6", 0, center_uv30=(0, 0))
    P2, sha2 = build_arm27b_init(37, "micro3_h050_pi12", 0, center_uv30=(0, 0))
    assert P0.shape == (37, 2) and P0.dtype == np.dtype("<f8") and P0.flags["C_CONTIGUOUS"]
    assert sha0 != sha1 and sha1 != sha2
    # Bit-exact pairing + mismatch rejection
    P0_copy = P0.copy()
    assert sha256_array(P0_copy) == sha0
    P0_bad = P0.copy()
    P0_bad[0, 0] += 1e-12
    assert sha256_array(P0_bad) != sha0
    # Exact cross-multiplied monotonic polish (improvement / tie / worsening)
    assert monotonic_accept_ratio(100, 500, 100, 499) is True   # improvement
    assert monotonic_accept_ratio(100, 500, 200, 1000) is False # tie retains prior
    assert monotonic_accept_ratio(100, 500, 100, 501) is False  # worsening retains prior
    # Gate 27B median-vs-best aggregate regression: [0.245, 0.245, 0.256] vs 0.250 MUST FAIL +0.002!
    med_odd = iv_median_3([
        (Fraction(245, 1000), Fraction(245, 1000)),
        (Fraction(245, 1000), Fraction(245, 1000)),
        (Fraction(256, 1000), Fraction(256, 1000)),
    ])
    med_ctrl = (Fraction(250, 1000), Fraction(250, 1000))
    assert iv_cmp_gt(med_odd, med_ctrl, Fraction(2, 1000)) == "FALSE"
    # Verify full k=1..400 support Fourier spectrum persistence on n=37
    xs37_f, ys37_f, or37_f = quantize_and_eval_q40(P0)
    assert or37_f["exact_ratio_valid"] is True
    spec37 = compute_normal_arc_fourier(xs37_f, ys37_f, int(or37_f["min_d2_int"]), label="st4_37", max_k_hb=400)
    assert len(spec37["mode_amplitudes_1_400"]) == 400
    print("[ST-4] n=37 peel18/phase, hash pairing, strict monotonic polish, 400-mode spectrum, median-vs-best: PASS")


def _run_st5() -> None:
    # 1. Explicit 3-site chain [0, 1, 2] zero-duplicate transfer regression
    P_chain = np.array([[0.0, 0.0], [1.0, 0.0], [2.0, 0.0], [0.0, 2.0]], dtype=np.float64)
    z_notch = np.array([3.0, 0.0], dtype=np.float64)
    P_tr, ins = apply_chain_glide_transfer(P_chain, [0, 1, 2], z_notch)
    assert ins == 0
    assert np.allclose(P_tr[0], [3.0, 0.0]) and np.allclose(P_tr[1], [0.0, 0.0]) and np.allclose(P_tr[2], [1.0, 0.0])
    assert len({tuple(row) for row in P_tr}) == 4

    # 2. Synthetic n = 37 vacancy glide testing boundary equalities, zero-dilation SLTP, Kabsch return & degeneracy
    ab37, pts37 = _make_a2_hex_lex(3)
    assert len(ab37) == 37
    # Test zero-dilation SLTP on slightly compressed cloud (d_min0 = 0.99 < 1.0)
    P37_sl = pts37 * 0.99
    opt_nd = run_no_dilation_sltp(P37_sl, r0=0.02, r_max=0.04, max_iter=15, polish_iters=5, label="st5_nd")
    assert opt_nd["initial_dilation_applied"] is False and opt_nd["exact_ratio_valid"] is True

    # 3. Direct Kabsch mpmath.iv interval norm helper regressions: non_self, returned, straddle, degenerate
    Q_t = 10**6
    xs_b = [int(round(pts37[i, 0] * Q_t)) for i in range(37)]
    ys_b = [int(round(pts37[i, 1] * Q_t)) for i in range(37)]
    s_b, _ = exact_all_pairs_extrema_bigint(xs_b, ys_b)
    hull37, _ = exact_integer_convex_hull_ccw(xs_b, ys_b)
    v_ctr = ab37.index((0, 0))

    # Case A: returned (shift inserted_idx by 0.5 < 1.0)
    xs_ret = list(xs_b)
    ys_ret = list(ys_b)
    xs_ret[v_ctr] += Q_t // 2
    s_ret, _ = exact_all_pairs_extrema_bigint(xs_ret, ys_ret)
    al_ret = certify_kabsch_final_non_self_iv(xs_b, ys_b, s_b, xs_ret, ys_ret, s_b, hull37, v_ctr, v_ctr)
    assert al_ret["align_status"] == "ok" and al_ret["final_non_self_verdict"] == "returned"
    assert al_ret["final_non_self_ok"] is False and al_ret["final_return_to_orig"] is True

    # Case B: non_self (shift inserted_idx by 1.5 > 1.0)
    xs_ns = list(xs_b)
    ys_ns = list(ys_b)
    xs_ns[v_ctr] += (3 * Q_t) // 2
    al_ns = certify_kabsch_final_non_self_iv(xs_b, ys_b, s_b, xs_ns, ys_ns, s_b, hull37, v_ctr, v_ctr)
    assert al_ns["align_status"] == "ok" and al_ns["final_non_self_verdict"] == "non_self"
    assert al_ns["final_non_self_ok"] is True and al_ns["final_return_to_orig"] is False

    # Case C: degenerate anchor fit (all final anchors collapsed to origin -> C = S = 0 -> norm_lo = 0 <= 1e-12)
    xs_deg = list(xs_b)
    ys_deg = list(ys_b)
    for h_i in hull37:
        xs_deg[h_i] = 0
        ys_deg[h_i] = 0
    al_deg = certify_kabsch_final_non_self_iv(xs_b, ys_b, s_b, xs_deg, ys_deg, s_b, hull37, v_ctr, v_ctr)
    assert al_deg["align_status"] == "degenerate_alignment" and al_deg["final_non_self_ok"] is False

    # Case D: synthetic n=37 glide testing ALL 4 status paths explicitly:
    or37_b = eval_exact_oracle_from_ints(xs_b, ys_b, Q_t)
    # (1) no_valid_ray_target: start at ring-2 site (2, 0) along ray 0 -> next site (3, 0) is on hull, len(chain)=1 < 2
    v_ring2 = ab37.index((2, 0))
    sl_novalid = run_arm27c_glide_slot(
        "st5_novalid", "st5_37", 0, 0, v_ring2, xs_b, ys_b, s_b, or37_b, hull37, 1,
        sltp_max_iter=10, sltp_polish_iters=5,
    )
    assert sl_novalid["dispatch_status"] == "no_valid_ray_target"

    # (2) infeasible_local_glide: tight radius-3 hex from center (0, 0) along ray 0 -> notch (2.5, 0) too tight (< 0.985)
    sl_infeas = run_arm27c_glide_slot(
        "st5_infeas", "st5_37", 0, 0, v_ctr, xs_b, ys_b, s_b, or37_b, hull37, 1,
        sltp_max_iter=10, sltp_polish_iters=5,
    )
    assert sl_infeas["dispatch_status"] == "infeasible_local_glide"

    # (3) qualified: expanded-hull n=37 fixture (outer ring scaled by 1.35) -> zero-dilation SLTP + Kabsch iv
    pts37_exp = pts37.copy()
    for i, (a, b) in enumerate(ab37):
        if max(abs(a), abs(b), abs(a + b)) == 3:
            pts37_exp[i] *= 1.35
    xs_e = [int(round(pts37_exp[i, 0] * Q_t)) for i in range(37)]
    ys_e = [int(round(pts37_exp[i, 1] * Q_t)) for i in range(37)]
    or37_e = eval_exact_oracle_from_ints(xs_e, ys_e, Q_t)
    s_e = int(or37_e["min_d2_int"])
    hull37_e, _ = exact_integer_convex_hull_ccw(xs_e, ys_e)
    sl_qual = run_arm27c_glide_slot(
        "st5_qual", "st5_37e", 0, 0, v_ctr, xs_e, ys_e, s_e, or37_e, hull37_e, 1,
        sltp_max_iter=15, sltp_polish_iters=5,
    )
    assert sl_qual["dispatch_status"] == "qualified" and sl_qual["initial_dilation_applied"] is False
    assert sl_qual["exact_ratio_valid"] is True and sl_qual["align_status"] == "ok"
    assert not (1.0 < 1.0) and not (0.985 < 0.985)

    # (4) lp_failed on coincident vertices
    P_coinc = pts37.copy()
    P_coinc[0] = P_coinc[1]
    st_lp, _, _, _ = _run_local_frozen_hull_min_sep_lp(P_coinc, 6.0, set(hull37), [v_ctr, 0], P_coinc[0])
    assert st_lp == "lp_failed"

    # (5) Exact hull-boundary notch rejection regression:
    # s_base = 12, horizontal top hull edge y = 3 -> v_end at y = 0, rho = 1, ri = 1 (theta = pi/3):
    # z_y = 0 + 1*sqrt(3)/2 = 3/sqrt(12) lies EXACTLY on hull edge y = 3/sqrt(12)!
    # (100-digit mpf falsely rounds det to +7.14e-102 > 0; exact Q(sqrt(3),sqrt(K)) MUST reject!)
    xs_bnd = [0, 20, 20, 0, 6, 4]
    ys_bnd = [-12, -12, 3, 3, 0, -4]
    hull_bnd = [0, 1, 2, 3]  # exact CCW rectangle; top edge is (2)->(3) at y=3
    ok_bnd, _ = _certify_notch_candidate_exact(
        xs_bnd, ys_bnd, 12, 1000, hull_bnd, v_rat=5, v_end=4, ri=1, rho4=4, d_step=0
    )
    assert ok_bnd is False, "ST-5 MUST reject exact hull-boundary notch (det == 0)!"
    # Shift top edge up by 1 integer unit (y = 4) -> strictly interior, MUST accept!
    ys_in = [-12, -12, 4, 4, 0, -4]
    ok_in, _ = _certify_notch_candidate_exact(
        xs_bnd, ys_in, 12, 1000, hull_bnd, v_rat=5, v_end=4, ri=1, rho4=4, d_step=0
    )
    assert ok_in is True, "ST-5 MUST accept strictly interior notch (y_top=4 > 3)!"

    # 4. Exact Python int/Fraction segment check including N = 10^85 near-boundary obstruction!
    N85 = 10**85
    seg_obs = exact_segment_min_d2_frac((-1, N85), (1, N85), [(0, 0)], N85 * N85 + 1)
    assert seg_obs["straight_seg_feasible"] is False, "ST-5 N=10^85 obstruction MUST be False!"
    seg_eq = exact_segment_min_d2_frac((-1, N85), (1, N85), [(0, 0)], N85 * N85)
    assert seg_eq["straight_seg_feasible"] is True, "ST-5 N=10^85 exact equality MUST be True!"
    seg_s16 = exact_segment_min_d2_frac((-1, 2), (1, 2), [(0, 0)], 16)
    assert seg_s16["straight_seg_feasible"] is False and seg_s16["min_seg_d2_raw_frac"] == Fraction(4, 1)
    print("[ST-5] 3-site chain transfer, zero-dilation SLTP, Kabsch iv, & N=10^85 exact segment oracle: PASS")


def _run_st6() -> None:
    # Deterministic inline n = 37 Q = 10^85 quantized A2 2-pocket fixture (Spec v6 §6 ST-6)
    ab37, _ = _make_a2_hex_lex(3)
    assert len(ab37) == 37
    with mp.workdps(100):
        rt3 = mp.sqrt(mp.mpf(3))
        rt3h = rt3 / mp.mpf(2)
        q85 = mp.mpf(Q85)
        xs: List[int] = []
        ys: List[int] = []
        idx_map = {ab: i for i, ab in enumerate(ab37)}
        for a, b in ab37:
            x = mp.mpf(a) + mp.mpf("0.5") * mp.mpf(b)
            y = rt3h * mp.mpf(b)
            ring = max(abs(a), abs(b), abs(a + b))
            if ring == 3 and b <= 0:
                x *= mp.mpf("1.03")
                y *= mp.mpf("1.03")
            xs.append(int(mp.nint(x * q85)))
            ys.append(int(mp.nint(y * q85)))

        v1 = idx_map[(2, -1)]
        v2 = idx_map[(-1, -1)]
        dx_s = int(mp.nint(mp.mpf("0.015") * rt3h * q85))
        dy_s = int(mp.nint(mp.mpf("-0.0075") * q85))
        z1_alt = (xs[v1] + dx_s, ys[v1] + dy_s)
        z2_alt = (xs[v2] - dx_s, ys[v2] + dy_s)

    s_b, b_b = exact_all_pairs_extrema_bigint(xs, ys)
    fam = verify_pocket_family_and_congruence_exact(xs, ys, s_b, b_b, [(v1, z1_alt), (v2, z2_alt)])
    assert fam["family_exact_valid"] is True and fam["n_configs_checked"] == 4
    assert fam["hull_iso_card"] == 2 and fam["n_distinct_signatures"] == 3
    assert fam["n_noncongruent_certified"] == 3

    B_idxs = [i for i in range(37) if i not in (v1, v2)]
    gr = compute_approx_relative_grain_quotient(xs, ys, s_b, B_idxs, 37, 2)
    assert gr["n_t1_approx_B"] == 31, f"Expected 31 T1 triangles, got {gr['n_t1_approx_B']}"
    assert gr["n_grains"] == 1 and gr["k0_tri_count"] == 31 and gr["approx_a2_grain_ok"] is True
    assert gr["g_cov_global_approx"] is None and gr["g_cov_global_status"] == "unreachable"
    assert type(gr["g_cov_rel_approx"]) is int and gr["g_cov_rel_approx"] == 1 and gr["g_cov_rel_status"] == "covered"

    # Translation-invariance regression under huge (+10^100, -10^100) integer translation!
    shift_big = 10**100
    gr_tr = compute_approx_relative_grain_quotient(
        [x + shift_big for x in xs], [y - shift_big for y in ys], s_b, B_idxs, 37, 2
    )
    assert gr_tr["n_t1_approx_B"] == 31 and gr_tr["g_cov_rel_approx"] == 1 and gr_tr["approx_a2_grain_ok"] is True

    # 6-point j* == 32 pocket-sampler edge fixture + j* == 0 + no-valid-candidate exclusion
    pts6 = [(-5, -4), (-5, 4), (5, -4), (5, 4), (0, 1), (0, 0)]
    xs6 = [p[0] * 1000 for p in pts6]
    ys6 = [p[1] * 1000 for p in pts6]
    s6_int, b6_int = exact_all_pairs_extrema_bigint(xs6, ys6)
    res_j32 = bounded_quantized_pocket_search_for_site(
        (xs6[5], ys6[5]), [(xs6[i], ys6[i]) for i in range(5)], s6_int, b6_int
    )
    assert res_j32 is not None and res_j32["max_j_star_any_ray"] == 32
    # Tightly caged site -> no-valid-candidate exclusion (returns None cleanly)
    hex7 = [(0, 0), (1000, 0), (500, 866), (-500, 866), (-1000, 0), (-500, -866), (500, -866)]
    s7, b7 = exact_all_pairs_extrema_bigint([p[0] for p in hex7], [p[1] for p in hex7])
    res_none = bounded_quantized_pocket_search_for_site(hex7[0], hex7[1:], 1000 * 1000, b7)
    assert res_none is None
    # Small-slack fixture exercising j* == 0 refinement branch (only tiny step in (0, r_1) fits!)
    # Shell: 6 points at radius 1000010 around origin except tiny +x gap of 10 (s = 1000000^2, r_1 ~ 31250 >> 10)
    c_sm = [(1000010, 0), (-1000000, 0), (0, 1000000), (0, -1000000), (10000000, 0)]
    res_j0 = bounded_quantized_pocket_search_for_site((0, 0), c_sm, 1000000**2, 12000000**2)
    assert res_j0 is None or res_j0["best_j_star"] == 0
    # Strict type guard checks: bool is not int, string fails
    assert not (type(True) is int) and not (type("none_unreachable") is int)
    print("[ST-6] n=37 Q=10^85 2-pocket fixture (T1=31, iso=2, sig=3, g_rel=1, g_glob=None) & j*=32/0: PASS")


def _mk_or(c_lo: Fraction, c_hi: Optional[Fraction] = None, valid: bool = True) -> Dict[str, Any]:
    hi = c_lo if c_hi is None else c_hi
    return {
        "exact_ratio_valid": valid,
        "c_lo_frac_str": frac_to_str(c_lo),
        "c_hi_frac_str": frac_to_str(hi),
    }


def _run_st7() -> None:
    # --- Gate 27A: all 4 branches + integrity regressions ---
    def mk_27a(n_conf: int, ctrl_st: str, n_kick_val: int, bad_mod: Optional[str] = None):
        recs: List[Dict[str, Any]] = []
        pkeys: Set[str] = set()
        cand_i = 0
        for t in ARM27A_TARGETS:
            cid, role, n = t["cid"], t["role"], t["n"]
            gn_key = f"27A_gn85_{cid}"
            pkeys.add(gn_key)
            base_c = Fraction(200, 1000)
            if role == "neg_stationarity_control":
                recs.append({
                    "cid": cid, "role": role, "n": n,
                    "base_oracle": _mk_or(base_c),
                    "gn_status": "converged", "gn_converged": True,
                    "gn_oracle": _mk_or(base_c),
                    "confirm_status": ctrl_st,
                    "prestress_schema": "not_applicable", "kick_triggered": False,
                })
                continue
            is_conf = cand_i < n_conf
            if not is_conf:
                recs.append({
                    "cid": cid, "role": role, "n": n,
                    "base_oracle": _mk_or(base_c),
                    "gn_status": "converged", "gn_converged": True,
                    "gn_oracle": _mk_or(base_c),
                    "confirm_status": "failed_eplus_empty",
                    "prestress_schema": "not_applicable", "kick_triggered": False,
                })
            elif cand_i == 0 and bad_mod == "full_rank":
                recs.append({
                    "cid": cid, "role": role, "n": n,
                    "base_oracle": _mk_or(base_c),
                    "gn_status": "converged", "gn_converged": True,
                    "gn_oracle": _mk_or(base_c),
                    "confirm_status": "ok_below_1e7",
                    "prestress_schema": "full_rank_skipped", "d_f": 0,
                    "prestress_status": "full_rank_no_soft_mode",
                    "omega_status": "skipped_full_rank",
                    "vrot_err": None, "beta_star": None,
                    "accel_status": "skipped_full_rank", "kick_triggered": False,
                })
            elif cand_i < n_kick_val:
                k_keys = [
                    f"27A_kick_pos_{cid}_q40", f"27A_kick_neg_{cid}_q40",
                    f"27A_kick_rand0_{cid}_q40", f"27A_kick_rand1_{cid}_q40",
                ]
                for kk in k_keys:
                    pkeys.add(kk)
                c_pos = base_c + Fraction(5, 10**6)
                c_rnd = base_c + Fraction(1, 10**6)
                if bad_mod == "straddle_kick" and cand_i == 0:
                    c_pos_or = _mk_or(base_c, base_c + Fraction(5, 10**6))
                else:
                    c_pos_or = _mk_or(c_pos)
                if bad_mod == "only_beats_base" and cand_i == 0:
                    c_rnd = c_pos  # beats base but NOT rand_best!
                recs.append({
                    "cid": cid, "role": role, "n": n,
                    "base_oracle": _mk_or(base_c),
                    "gn_status": "converged", "gn_converged": True,
                    "gn_oracle": _mk_or(base_c),
                    "confirm_status": "ok_below_1e7",
                    "prestress_schema": "soft_mode", "d_f": 2,
                    "omega_method_status": "exact", "omega_status": "ok",
                    "vrot_err": 1e-14, "prestress_status": "exact",
                    "beta_star": -1e-4, "accel_status": "ok", "kick_triggered": True,
                    "kick_experiment": {
                        "norm_match_pos_neg_rel": 0.0, "norm_match_r0_pos_rel": 0.0,
                        "norm_match_r0_neg_rel": 0.0, "norm_match_r1_pos_rel": 0.0,
                        "norm_match_r1_neg_rel": 0.0,
                        "frames": {
                            "kick_pos": {"cert_key": k_keys[0], "oracle_q40": c_pos_or},
                            "kick_neg": {"cert_key": k_keys[1], "oracle_q40": _mk_or(base_c)},
                            "kick_rand_0": {"cert_key": k_keys[2], "oracle_q40": _mk_or(c_rnd)},
                            "kick_rand_1": {"cert_key": k_keys[3], "oracle_q40": _mk_or(base_c)},
                        },
                    },
                })
            else:
                recs.append({
                    "cid": cid, "role": role, "n": n,
                    "base_oracle": _mk_or(base_c),
                    "gn_status": "converged", "gn_converged": True,
                    "gn_oracle": _mk_or(base_c),
                    "confirm_status": "ok_below_1e7",
                    "prestress_schema": "soft_mode", "d_f": 1,
                    "omega_method_status": "slack", "omega_status": "ok",
                    "vrot_err": 1e-13, "prestress_status": "slack",
                    "beta_star": 0.0, "accel_status": "not_needed_nonneg_beta",
                    "kick_triggered": False,
                })
            cand_i += 1
        if bad_mod == "kick_mismatch":
            recs[0]["beta_star"] = -1e-3
            recs[0]["kick_triggered"] = False
        if bad_mod == "missing_beta":
            recs[0]["beta_star"] = None
        return evaluate_gate_27a(recs, pkeys)

    assert mk_27a(8, "failed_eplus_empty", 2)["branch"] == 1
    assert mk_27a(8, "failed_eplus_empty", 1)["branch"] == 2
    assert mk_27a(8, "failed_eplus_empty", 2, bad_mod="only_beats_base")["branch"] == 2
    assert mk_27a(6, "failed_eplus_empty", 2)["branch"] == 4
    assert mk_27a(8, "ok_below_1e7", 2)["branch"] == 4
    assert mk_27a(8, "failed_eplus_lp", 2)["branch"] == 3
    assert mk_27a(8, "failed_eplus_empty", 2, bad_mod="straddle_kick")["branch"] == 3
    assert mk_27a(8, "failed_eplus_empty", 0, bad_mod="full_rank")["branch"] == 2
    assert mk_27a(8, "failed_eplus_empty", 0, bad_mod="kick_mismatch")["branch"] == 3
    assert mk_27a(8, "failed_eplus_empty", 0, bad_mod="missing_beta")["branch"] == 3

    # --- Gate 27B: all 4 branches + straddle/hash/n=1573/B_1573 regressions ---
    def mk_27b(odd_n: Set[int], peel_n: Set[int], phase_adv: bool, b1573_val: Fraction, bad: Optional[str] = None):
        prim: List[Dict[str, Any]] = []
        gent: List[Dict[str, Any]] = []
        spec: Dict[str, Any] = {}
        for n in ARM27B_SIZES:
            base = Fraction(200, 1000)
            c18 = (b1573_val if (n == 1573 and 1573 not in odd_n) else base) + (
                Fraction(10, 1000) if n in peel_n else Fraction(0)
            )
            if n == 1573 and 1573 not in odd_n:
                c18 = b1573_val
                base_s2 = c18 - (Fraction(10, 1000) if n in peel_n else Fraction(0))
            else:
                base_s2 = base
            for cell in ARM27B_CELLS:
                spec[f"27B_spec_n{n}_{cell}"] = {}
                if cell == "ctrl_peel10_s2_bow004":
                    val = base_s2
                elif cell == "ctrl_peel18_b3_000":
                    val = c18
                elif cell in ARM27B_ODD_PI6_CELLS:
                    val = c18 + (Fraction(5, 1000) if n in odd_n else Fraction(0))
                    if n == 1573 and cell == "micro3_h050_pi6" and 1573 in odd_n:
                        val = b1573_val
                elif cell == "micro3_h050_pi12" and n == 1573:
                    ref_pi6 = b1573_val if 1573 in odd_n else c18
                    val = (ref_pi6 - Fraction(15, 1000)) if phase_adv else ref_pi6
                else:
                    val = c18
                for k in range(3):
                    hi = val + Fraction(1, 1000) if (bad == "straddle" and n == 1573 and cell == "micro3_h050_pi6") else val
                    lo = val - Fraction(1, 1000) if (bad == "straddle" and n == 1573 and cell == "micro3_h050_pi6") else val
                    sha = f"sha_{n}_{cell}_{k}"
                    prim.append({
                        "run_id": f"27B_D2_n{n}_{cell}_k{k}", "n": n, "cell": cell, "k_rep": k,
                        "init_array_sha256": sha, "oracle_q40": _mk_or(lo, hi),
                    })
                if cell in ARM27B_GENTLE_CELLS:
                    gsha = "BAD_SHA" if (bad == "bad_hash" and n == 697 and cell == "ctrl_peel18_b3_000") else f"sha_{n}_{cell}_0"
                    gent.append({
                        "run_id": f"27B_Gentle_n{n}_{cell}_k0", "n": n, "cell": cell, "k_rep": 0,
                        "init_array_sha256": gsha, "oracle_q40": _mk_or(base_s2),
                    })
        if bad == "dup_id":
            prim.append(dict(prim[0]))
        return evaluate_gate_27b(prim, gent, spec)

    assert mk_27b({697, 1165, 1395, 1573}, {697, 1165, 1395}, True, Fraction(255, 1000))["branch"] == 1  # exact equality B_1573 == 0.255 -> TRUE
    assert mk_27b({697, 1165, 1395}, {697, 1165, 1395}, True, Fraction(260, 1000))["branch"] == 2  # misses n=1573!
    assert mk_27b({697, 1165, 1395, 1573}, {697}, True, Fraction(250, 1000))["branch"] == 4  # B_1573 < 0.255 -> B4
    assert mk_27b({697}, {697}, False, Fraction(220, 1000))["branch"] == 4
    assert mk_27b({697, 1165, 1395, 1573}, {697, 1165, 1395}, True, Fraction(255, 1000), bad="straddle")["branch"] == 3
    assert mk_27b({697, 1165, 1395, 1573}, {697, 1165, 1395}, True, Fraction(260, 1000), bad="bad_hash")["branch"] == 3
    assert mk_27b({697, 1165, 1395, 1573}, {697, 1165, 1395}, True, Fraction(260, 1000), bad="dup_id")["branch"] == 3

    # Exact strict/weak boundary equality unit checks on interval comparators
    assert iv_cmp_gt((Fraction(11, 10), Fraction(11, 10)), (Fraction(10, 10), Fraction(10, 10)), Fraction(1, 10)) == "FALSE"
    assert iv_cmp_ge_minus((Fraction(9, 10), Fraction(9, 10)), (Fraction(10, 10), Fraction(10, 10)), Fraction(1, 10)) == "TRUE"
    assert iv_cmp_ge_scalar((Fraction(255, 1000), Fraction(255, 1000)), Fraction(255, 1000)) == "TRUE"
    assert iv_cmp_ge_scalar((Fraction(254, 1000), Fraction(255, 1000)), Fraction(255, 1000)) == "STRADDLE"

    # --- Gate 27C: all 4 branches + return-to-orig + straddle + bool rejection ---
    def mk_27c(qual_mode: str, n_pock: int, n_grain: int, bad: Optional[str] = None):
        bases = {
            "217_c0": {"n": 217, "base_oracle": _mk_or(Fraction(240, 1000)), "base_step7_status": "ok", "n_int_mob_base": 3},
            "506_freshwin": {"n": 506, "base_oracle": _mk_or(Fraction(250, 1000)), "base_step7_status": "ok", "n_int_mob_base": 4},
        }
        pkeys: Set[str] = set()
        slots: List[Dict[str, Any]] = []
        for idx, sid in enumerate(required_arm27c_slot_ids()):
            bn = "217_c0" if "217_c0" in sid else "506_freshwin"
            if idx == 0 and qual_mode != "none":
                ck = f"27C_glide_{sid}_q40"
                pkeys.add(ck)
                if qual_mode == "pass":
                    sl = {
                        "slot_id": sid, "bname": bn, "dispatch_status": "qualified",
                        "dist_orig": 1.2, "exact_ratio_valid": True, "cert_key": ck,
                        "oracle_q40": _mk_or(Fraction(240, 1000)),
                        "post_step7_status": "ok", "n_int_mob_after": 2,
                        "align_status": "ok", "norm_lo_frac_str": "10/1",
                        "d2_final_lo_frac_str": "2/1", "d2_final_hi_frac_str": "2/1",
                        "final_non_self_verdict": "non_self", "final_non_self_ok": True,
                        "final_return_to_orig": False,
                    }
                elif qual_mode == "returned":
                    sl = {
                        "slot_id": sid, "bname": bn, "dispatch_status": "qualified",
                        "dist_orig": 1.2, "exact_ratio_valid": True, "cert_key": ck,
                        "oracle_q40": _mk_or(Fraction(240, 1000)),
                        "post_step7_status": "ok", "n_int_mob_after": 2,
                        "align_status": "ok", "norm_lo_frac_str": "10/1",
                        "d2_final_lo_frac_str": "1/2", "d2_final_hi_frac_str": "1/2",
                        "final_non_self_verdict": "returned", "final_non_self_ok": False,
                        "final_return_to_orig": True,
                    }
                elif qual_mode == "straddle_c":
                    sl = {
                        "slot_id": sid, "bname": bn, "dispatch_status": "qualified",
                        "dist_orig": 1.2, "exact_ratio_valid": True, "cert_key": ck,
                        "oracle_q40": _mk_or(Fraction(240, 1000) - Fraction(2, 10**5), Fraction(240, 1000)),
                        "post_step7_status": "ok", "n_int_mob_after": 2,
                        "align_status": "ok", "norm_lo_frac_str": "10/1",
                        "d2_final_lo_frac_str": "2/1", "d2_final_hi_frac_str": "2/1",
                        "final_non_self_verdict": "non_self", "final_non_self_ok": True,
                        "final_return_to_orig": False,
                    }
                else:
                    sl = {
                        "slot_id": sid, "bname": bn, "dispatch_status": "qualified",
                        "dist_orig": 1.2, "exact_ratio_valid": True, "cert_key": ck,
                        "oracle_q40": _mk_or(Fraction(240, 1000)),
                        "post_step7_status": "ok", "n_int_mob_after": 2,
                        "align_status": "ok", "norm_lo_frac_str": "10/1",
                        "d2_final_lo_frac_str": "9/10", "d2_final_hi_frac_str": "11/10",
                        "final_non_self_verdict": "straddle", "final_non_self_ok": False,
                        "final_return_to_orig": False,
                    }
                slots.append(sl)
            else:
                slots.append({"slot_id": sid, "bname": bn, "dispatch_status": "no_valid_ray_target"})

        cands = [t for t in ARM27A_TARGETS if t["role"] == "candidate"][:7]
        precs: Dict[str, Dict[str, Any]] = {}
        for i, t in enumerate(cands):
            cid, nv = t["cid"], t["n"]
            k_c = 6 if (i == 0 and n_pock > 0) else (3 if i < n_pock else 0)
            g_ok = i < n_grain
            g_val: Any = True if (bad == "bool_g" and i == 0) else (1 if g_ok else None)
            precs[cid] = {
                "cid": cid, "n": nv,
                "pocket_status": "ok" if k_c > 0 else "ok_zero_pockets",
                "k_cert": k_c, "family_exact_valid": True,
                "hull_iso_card": 1, "n_noncongruent_certified": 1 << k_c,
                "g_cov_rel_status": "covered" if g_ok else "unreachable",
                "g_cov_rel_approx": g_val,
                "approx_a2_grain_ok": True, "grains": {"n_grains": 1},
            }
        return evaluate_gate_27c(bases, slots, precs, [t["cid"] for t in cands], pkeys)

    assert mk_27c("pass", 0, 0)["branch"] == 1
    assert mk_27c("returned", 5, 5)["branch"] == 2  # returned to original site MUST NOT trigger Branch 1!
    assert mk_27c("none", 5, 5)["branch"] == 2
    assert mk_27c("none", 3, 5)["branch"] == 4
    assert mk_27c("straddle_c", 5, 5)["branch"] == 3
    assert mk_27c("straddle_d2", 5, 5)["branch"] == 3
    assert mk_27c("none", 5, 5, bad="bool_g")["branch"] == 3

    # Totalization regressions: unhashable IDs, nested malformed fields, duplicate confirmed CIDs, mismatched bname -> Branch 3!
    assert evaluate_gate_27a([{"cid": ["unhashable"], "n": 217}], set())["branch"] == 3
    assert evaluate_gate_27b([{"run_id": ["unhashable"], "n": 697}], [], {})["branch"] == 3
    assert evaluate_gate_27c({}, [{"slot_id": ["unhashable"]}], {}, [], set())["branch"] == 3
    # Nested unhashable gn_status / confirm_status / huge int beta_star -> Branch 3 (no TypeError/OverflowError!)
    bad_27a_nested: List[Dict[str, Any]] = []
    for idx_t, t in enumerate(ARM27A_TARGETS):
        rec_t: Dict[str, Any] = {
            "cid": t["cid"], "role": t["role"], "n": t["n"],
            "base_oracle": _mk_or(Fraction(200, 1000)),
            "gn_status": ["unhashable"] if idx_t == 0 else "converged",
            "gn_converged": True,
            "gn_oracle": _mk_or(Fraction(200, 1000)),
            "confirm_status": {"bad": 1} if idx_t == 1 else "ok_below_1e7",
            "prestress_schema": "soft_mode", "d_f": 1, "omega_method_status": "exact",
            "omega_status": "ok", "vrot_err": 1e-13, "prestress_status": "exact",
            "beta_star": 10**400 if idx_t == 2 else 0.0,
            "accel_status": "not_needed_nonneg_beta", "kick_triggered": False,
        }
        bad_27a_nested.append(rec_t)
    assert evaluate_gate_27a(bad_27a_nested, {f"27A_gn85_{t['cid']}" for t in ARM27A_TARGETS})["branch"] == 3

    # Nested unhashable dispatch_status & malformed grains.n_grains=None/"3" & grains=[] -> Branch 3 (no TypeError!)
    good_bases_27c = {
        "217_c0": {"n": 217, "base_oracle": _mk_or(Fraction(240, 1000)), "base_step7_status": "ok", "n_int_mob_base": 3},
        "506_freshwin": {"n": 506, "base_oracle": _mk_or(Fraction(250, 1000)), "base_step7_status": "ok", "n_int_mob_base": 4},
    }
    bad_slots_ds = [
        {
            "slot_id": sid,
            "bname": "217_c0" if "217_c0" in sid else "506_freshwin",
            "dispatch_status": ["unhashable"] if idx_s == 0 else "no_valid_ray_target",
        }
        for idx_s, sid in enumerate(required_arm27c_slot_ids())
    ]
    assert evaluate_gate_27c(good_bases_27c, bad_slots_ds, {}, [], set())["branch"] == 3
    good_slots_27c = [
        {"slot_id": sid, "bname": "217_c0" if "217_c0" in sid else "506_freshwin", "dispatch_status": "no_valid_ray_target"}
        for sid in required_arm27c_slot_ids()
    ]
    for bad_grains in ({"n_grains": None}, {"n_grains": "3"}, {"n_grains": True}, {"n_grains": []}, ["not_a_dict"]):
        bad_precs = {
            "217_c0": {
                "cid": "217_c0", "n": 217, "pocket_status": "ok_zero_pockets",
                "k_cert": 0, "family_exact_valid": True, "hull_iso_card": 1, "n_noncongruent_certified": 1,
                "g_cov_rel_status": "unreachable", "g_cov_rel_approx": None,
                "approx_a2_grain_ok": True, "grains": bad_grains,
            }
        }
        assert evaluate_gate_27c(good_bases_27c, good_slots_27c, bad_precs, ["217_c0"], set())["branch"] == 3
    # Duplicate confirmed_candidate_cids & mismatched bname -> Branch 3
    g27c_dup = evaluate_gate_27c(
        good_bases_27c,
        [{"slot_id": sid, "bname": "WRONG_BASE", "dispatch_status": "no_valid_ray_target"} for sid in required_arm27c_slot_ids()],
        {},
        ["217_c0", "217_c0"],
        set(),
    )
    assert g27c_dup["branch"] == 3

    # Verify warnings.simplefilter("error") rejects non-allowlisted OptimizeWarning even with "run_crossover" text!
    warn_raised = False
    try:
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore", message=_HIGHS_CROSSOVER_REGEX, category=OptimizeWarning)
            warnings.warn("unrelated diagnostic mentioning run_crossover failure", OptimizeWarning)
    except OptimizeWarning:
        warn_raised = True
    assert warn_raised, "ST-7 failed to reject unrelated OptimizeWarning containing 'run_crossover'!"
    print("[ST-7] Exhaustive truth tables, totalization (unhashable/mismatched), & exact warning filter: PASS")


def run_smoke_test() -> None:
    global _SMOKE_MODE
    _SMOKE_MODE = True
    t0 = time.perf_counter()
    _run_st1()
    _run_st2()
    _run_st3()
    _run_st4()
    _run_st5()
    _run_st6()
    _run_st7()
    if _UNEXPECTED_WARNINGS_CAPTURED != 0:
        raise RuntimeError(f"Smoke test captured unexpected warnings: {_UNEXPECTED_WARNINGS_CAPTURED}")
    if len(_TRACKED_INPUTS_READ) != 0:
        raise RuntimeError(f"Smoke test read disk files: {_TRACKED_INPUTS_READ}")
    print(
        f"[SMOKE ALL PASS] ST-1..ST-7 verified, 0 disk I/O under experiments/results/, "
        f"0 unexpected warnings ({time.perf_counter() - t0:.2f}s)"
    )


# ---------------------------------------------------------------------------
# 11. Allowlisted Decoder, Multiprocessing Workers, Sealed Runner & CLI
# ---------------------------------------------------------------------------

def _decode_allowlisted_entry(entry: Dict[str, Any], expected_n: int, fmt: str) -> Tuple[List[int], List[int], int]:
    guard_not_confirm(expected_n, f"decode:{fmt}")
    if fmt == "c20_q85":
        if int(entry["rat_denom_pow10"]) != 85:
            raise ValueError("Unexpected rat_denom_pow10")
        xs = [int(s) for s in entry["xs_int_str"]]
        ys = [int(s) for s in entry["ys_int_str"]]
        Q_use = Q85
    elif fmt == "c23_q40":
        Q_use = parse_exact_int_scale(entry["Q"])
        xs = [int(x) for x in entry["xs_int"]]
        ys = [int(y) for y in entry["ys_int"]]
    elif fmt in ("c24_str", "c25_str"):
        Q_use = parse_exact_int_scale(entry["Q"])
        xs = [int(s) for s in entry["xs_int_str"]]
        ys = [int(s) for s in entry["ys_int_str"]]
    else:
        raise ValueError(f"Unknown format {fmt}")
    if len(xs) != expected_n or len(ys) != expected_n:
        raise ValueError(f"Length mismatch {len(xs)}, {len(ys)} != {expected_n}")
    return xs, ys, Q_use


def _worker_arm27a(task: Dict[str, Any]) -> Dict[str, Any]:
    res = run_arm27a_target(task["cid"], task["role"], task["xs"], task["ys"], task["Q"])
    res["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return res


def _worker_arm27b(task: Dict[str, Any]) -> Dict[str, Any]:
    P_init = np.ascontiguousarray(np.array(task["P_init"], dtype="<f8"), dtype="<f8")
    opt = run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_init,
        gauge_mode="G1_pinned3dof",
        r0=task["r0"],
        r_max=task["r_max"],
        r_min=1e-10,
        max_iter=task["max_iter"],
        polish_iters=60,
        label=task["run_id"],
    )
    opt["run_id"] = task["run_id"]
    opt["schedule"] = task["schedule"]
    opt["n"] = task["n"]
    opt["cell"] = task["cell"]
    opt["k_rep"] = task["k_rep"]
    opt["expected_init_sha256"] = task["init_sha"]
    opt["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return opt


def _worker_arm27c_glide(task: Dict[str, Any]) -> Dict[str, Any]:
    res = run_arm27c_glide_slot(
        slot_id=task["slot_id"],
        bname=task["bname"],
        si=task["si"],
        ri=task["ri"],
        v_rat=task["v_rat"],
        xs_base=task["xs_base"],
        ys_base=task["ys_base"],
        s_base=task["s_base"],
        or_base=task["or_base"],
        hull_ccw_base=task["hull_ccw_base"],
        n_int_mob_base=task["n_int_mob_base"],
    )
    res["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return res


def _worker_arm27c_pockets(task: Dict[str, Any]) -> Dict[str, Any]:
    res = run_arm27c_pockets_and_grains_on_target(
        task["cid"], task["xs85"], task["ys85"], task["s_base"], task["b_base"]
    )
    res["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return res


def _get_git_head_sha() -> str:
    try:
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True).strip()
    except Exception:
        return "unknown"


def run_full_sealed(workers: int = 8) -> None:
    t0_all = time.perf_counter()
    print(f"[C27 SEALED] Starting {SPEC_ID} with workers={workers}")
    total_unexpected_warnings = _UNEXPECTED_WARNINGS_CAPTURED

    # Load all 5 allowlisted input files via pre-open SHA-256 firewall
    loaded_files: Dict[str, Any] = {}
    for rel_path in PINNED_ALLOWLIST:
        loaded_files[rel_path] = load_tracked_json(rel_path)

    def fetch_entry(rel_path: str, path_keys: Sequence[str]) -> Dict[str, Any]:
        obj = loaded_files[rel_path]
        for k in path_keys:
            obj = obj[k]
        return obj

    coords_store: Dict[str, Any] = {}

    # ---------------- ARM 27A ----------------
    print("[C27] Arm 27A: Launching 10 targets (9 candidates + 1 control)...")
    t_a = time.perf_counter()
    tasks_27a: List[Dict[str, Any]] = []
    for t in ARM27A_TARGETS:
        entry = fetch_entry(t["file"], t["path"])
        xs, ys, Q_use = _decode_allowlisted_entry(entry, t["n"], t["fmt"])
        tasks_27a.append({"cid": t["cid"], "role": t["role"], "xs": xs, "ys": ys, "Q": Q_use})

    arm27a_map: Dict[str, Dict[str, Any]] = {}
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_worker_arm27a, tk) for tk in tasks_27a]
        for fut in as_completed(futs):
            res = fut.result()
            total_unexpected_warnings += int(res.pop("unexpected_warnings_captured", 0))
            ctp = res.pop("coords_to_persist", {})
            coords_store.update(ctp)
            arm27a_map[res["cid"]] = res
            print(
                f"  [27A] {res['cid']}: gn={res['gn_status']} conf={res['confirm_status']} "
                f"d_f={res.get('d_f')} beta*={res.get('beta_star')} kick={res.get('kick_triggered')} "
                f"({res['elapsed_sec']:.1f}s)"
            )
    arm27a_recs = [arm27a_map[t["cid"]] for t in ARM27A_TARGETS]
    gate_27a = evaluate_gate_27a(arm27a_recs, set(coords_store.keys()))
    print(f"[27A DONE] {gate_27a['verdict']} ({time.perf_counter() - t_a:.1f}s)")

    # ---------------- ARM 27B ----------------
    print("[C27] Arm 27B: Building 96 primary D2 + 24 paired Gentle pre-schedule arrays...")
    t_b = time.perf_counter()
    tasks_27b: List[Dict[str, Any]] = []
    for n in ARM27B_SIZES:
        for cell in ARM27B_CELLS:
            for k_rep in range(3):
                P_init, init_sha = build_arm27b_init(n, cell, k_rep)
                tasks_27b.append({
                    "run_id": f"27B_D2_n{n}_{cell}_k{k_rep}",
                    "schedule": "D2_hybrid_v2",
                    "n": n,
                    "cell": cell,
                    "k_rep": k_rep,
                    "P_init": P_init,
                    "init_sha": init_sha,
                    "r0": 0.08,
                    "r_max": 0.15,
                    "max_iter": 220,
                })
                if k_rep == 0 and cell in ARM27B_GENTLE_CELLS:
                    tasks_27b.append({
                        "run_id": f"27B_Gentle_n{n}_{cell}_k0",
                        "schedule": "Gentle_D2",
                        "n": n,
                        "cell": cell,
                        "k_rep": 0,
                        "P_init": P_init.copy(),
                        "init_sha": init_sha,
                        "r0": 0.02,
                        "r_max": 0.04,
                        "max_iter": 260,
                    })

    arm27b_prim_raw: Dict[str, Dict[str, Any]] = {}
    arm27b_gent_raw: Dict[str, Dict[str, Any]] = {}
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_worker_arm27b, tk) for tk in tasks_27b]
        done_b = 0
        for fut in as_completed(futs):
            res = fut.result()
            total_unexpected_warnings += int(res.pop("unexpected_warnings_captured", 0))
            if res["schedule"] == "D2_hybrid_v2":
                arm27b_prim_raw[res["run_id"]] = res
            else:
                arm27b_gent_raw[res["run_id"]] = res
            done_b += 1
            if done_b % 20 == 0 or done_b == len(tasks_27b):
                print(f"  [27B] {done_b}/{len(tasks_27b)} runs completed ({time.perf_counter() - t_b:.1f}s)")

    # Compute 32 support Fourier spectra on best primary D2 replicate per (n, cell) + persist winners
    # Never crash with IndexError/KeyError before Gate 27B; preserve missing/invalid entries for Branch 3!
    spectra_32: Dict[str, Any] = {}
    for n in ARM27B_SIZES:
        size_best: Optional[Tuple[Fraction, Fraction, str, Dict[str, Any]]] = None
        for cell in ARM27B_CELLS:
            reps = [
                arm27b_prim_raw[f"27B_D2_n{n}_{cell}_k{k}"]
                for k in range(3)
                if f"27B_D2_n{n}_{cell}_k{k}" in arm27b_prim_raw
            ]
            reps_valid = [r for r in reps if r.get("exact_ratio_valid") is True]
            if not reps_valid:
                continue
            reps_valid.sort(
                key=lambda r: (
                    -Fraction(r["oracle_q40"]["c_lo_frac_str"]),
                    -Fraction(r["oracle_q40"]["c_hi_frac_str"]),
                    r["k_rep"],
                )
            )
            best_r = reps_valid[0]
            spec_key = f"27B_spec_n{n}_{cell}"
            spectra_32[spec_key] = compute_normal_arc_fourier(
                best_r["xs40"], best_r["ys40"], int(best_r["oracle_q40"]["min_d2_int"]), label=spec_key, max_k_hb=400
            )
            if n == 1573 and cell in ("ctrl_peel18_b3_000",) + ARM27B_ODD_PI6_CELLS:
                or_b = best_r["oracle_q40"]
                coords_store[f"27B_n1573_{cell}_best_q40"] = {
                    "n": n, "Q": str(Q40), "source_run_id": best_r["run_id"],
                    "exact_ratio_valid": True, "raw_grid_unit_sep": bool(or_b["raw_grid_unit_sep"]),
                    "min_d2_int_str": str(or_b["min_d2_int"]), "max_d2_int_str": str(or_b["max_d2_int"]),
                    "c_lo_frac_str": or_b["c_lo_frac_str"], "c_hi_frac_str": or_b["c_hi_frac_str"],
                    "xs_int_str": [str(x) for x in best_r["xs40"]], "ys_int_str": [str(y) for y in best_r["ys40"]],
                }
            clo = Fraction(best_r["oracle_q40"]["c_lo_frac_str"])
            chi = Fraction(best_r["oracle_q40"]["c_hi_frac_str"])
            if size_best is None or (-clo, -chi, best_r["run_id"]) < (-size_best[0], -size_best[1], size_best[2]):
                size_best = (clo, chi, best_r["run_id"], best_r)

        if size_best is not None:
            win_r = size_best[3]
            or_w = win_r["oracle_q40"]
            coords_store[f"27B_winner_n{n}_q40"] = {
                "n": n, "Q": str(Q40), "source_run_id": win_r["run_id"],
                "exact_ratio_valid": True, "raw_grid_unit_sep": bool(or_w["raw_grid_unit_sep"]),
                "min_d2_int_str": str(or_w["min_d2_int"]), "max_d2_int_str": str(or_w["max_d2_int"]),
                "c_lo_frac_str": or_w["c_lo_frac_str"], "c_hi_frac_str": or_w["c_hi_frac_str"],
                "xs_int_str": [str(x) for x in win_r["xs40"]], "ys_int_str": [str(y) for y in win_r["ys40"]],
            }

    def strip_27b_run(r: Dict[str, Any]) -> Dict[str, Any]:
        return {
            "run_id": r["run_id"],
            "schedule": r["schedule"],
            "n": r["n"],
            "cell": r["cell"],
            "k_rep": r["k_rep"],
            "init_array_sha256": r["init_array_sha256"],
            "exact_ratio_valid": r["exact_ratio_valid"],
            "stop_reason": r["stop_reason"],
            "iters_done": r["iters_done"],
            "final_r": r["final_r"],
            "polish_accepted_monotonic": r["polish_accepted_monotonic"],
            "oracle_q40": strip_frac_fields(r["oracle_q40"]),
            "elapsed_sec": r["elapsed_sec"],
        }

    exp_prim_ids, exp_gent_ids, _ = required_arm27b_ids()
    arm27b_primary_list = [strip_27b_run(arm27b_prim_raw[rid]) for rid in exp_prim_ids if rid in arm27b_prim_raw]
    arm27b_gentle_list = [strip_27b_run(arm27b_gent_raw[rid]) for rid in exp_gent_ids if rid in arm27b_gent_raw]
    gate_27b = evaluate_gate_27b(arm27b_primary_list, arm27b_gentle_list, spectra_32)
    print(f"[27B DONE] {gate_27b['verdict']} ({time.perf_counter() - t_b:.1f}s)")

    # ---------------- ARM 27C ----------------
    print("[C27] Arm 27C: Computing Step-7 baselines, 42 glide slots, & scaled pockets/grains...")
    t_c = time.perf_counter()
    baselines_27c: Dict[str, Dict[str, Any]] = {}
    glide_tasks: List[Dict[str, Any]] = []

    for b in ARM27C_BASES:
        bn = b["bname"]
        entry = fetch_entry(b["file"], b["path"])
        xs_b, ys_b, Q_b = _decode_allowlisted_entry(entry, b["n"], b["fmt"])
        or_b = eval_exact_oracle_from_ints(xs_b, ys_b, Q_b)
        if not or_b.get("exact_ratio_valid"):
            baselines_27c[bn] = {
                "bname": bn,
                "n": b["n"],
                "base_oracle": strip_frac_fields(or_b),
                "base_step7_status": "invalid_oracle",
                "n_strict_int_base": 0,
                "n_int_mob_base": 0,
                "top_mobile_sites": [],
            }
            continue
        s_b = int(or_b["min_d2_int"])
        b_b = int(or_b["max_d2_int"])
        st7_b = compute_strict_interior_step7_mobility(xs_b, ys_b, s_b, b_b)
        top_sites = st7_b["mobile_sites"][: b["n_sites"]]
        coords_store[f"27C_base_step7_{bn}"] = {
            "n": b["n"], "Q": str(Q_b), "exact_ratio_valid": True,
            "min_d2_int_str": str(s_b), "max_d2_int_str": str(b_b),
            "c_lo_frac_str": or_b["c_lo_frac_str"], "c_hi_frac_str": or_b["c_hi_frac_str"],
            "hull_ccw": st7_b["hull_ccw"],
            "top_mobile_sites": [m["idx"] for m in top_sites],
            "xs_int_str": [str(x) for x in xs_b], "ys_int_str": [str(y) for y in ys_b],
        }
        baselines_27c[bn] = {
            "bname": bn,
            "n": b["n"],
            "base_oracle": strip_frac_fields(or_b),
            "base_step7_status": st7_b["step7_status"],
            "n_strict_int_base": st7_b["n_strict_int"],
            "n_int_mob_base": st7_b["n_int_mob"],
            "top_mobile_sites": [
                {"idx": m["idx"], "rho_step7_lo_f64": m["rho_step7_lo_f64"], "rho_step7_lo_str": m["rho_step7_lo_str"]}
                for m in top_sites
            ],
        }
        for si, m_info in enumerate(top_sites):
            for ri in range(6):
                glide_tasks.append({
                    "slot_id": f"27C_glide_{bn}_s{si}_r{ri}",
                    "bname": bn,
                    "si": si,
                    "ri": ri,
                    "v_rat": int(m_info["idx"]),
                    "xs_base": xs_b,
                    "ys_base": ys_b,
                    "s_base": s_b,
                    "or_base": strip_frac_fields(or_b),
                    "hull_ccw_base": st7_b["hull_ccw"],
                    "n_int_mob_base": st7_b["n_int_mob"],
                })

    slots_map: Dict[str, Dict[str, Any]] = {}
    if glide_tasks:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_worker_arm27c_glide, tk) for tk in glide_tasks]
            for fut in as_completed(futs):
                res = fut.result()
                total_unexpected_warnings += int(res.pop("unexpected_warnings_captured", 0))
                ctp = res.pop("coords_to_persist", {})
                coords_store.update(ctp)
                slots_map[res["slot_id"]] = res
    slots_42 = [slots_map[sid] for sid in required_arm27c_slot_ids() if sid in slots_map]

    # Section 4.2 pockets + pure int segment check + rooted approximate relative grains on all confirmed candidates
    confirmed_cands = [
        rec["cid"] for rec in arm27a_recs if rec["role"] == "candidate" and rec["confirm_status"] == "ok_below_1e7"
    ]
    pocket_tasks: List[Dict[str, Any]] = []
    for cid in confirmed_cands:
        gn_c = coords_store.get(f"27A_gn85_{cid}")
        if not isinstance(gn_c, dict) or not gn_c.get("exact_ratio_valid"):
            continue
        pocket_tasks.append({
            "cid": cid,
            "xs85": [int(s) for s in gn_c["xs_int_str"]],
            "ys85": [int(s) for s in gn_c["ys_int_str"]],
            "s_base": int(gn_c["min_d2_int_str"]),
            "b_base": int(gn_c["max_d2_int_str"]),
        })

    pocket_recs: Dict[str, Dict[str, Any]] = {}
    if pocket_tasks:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_worker_arm27c_pockets, tk) for tk in pocket_tasks]
            for fut in as_completed(futs):
                res = fut.result()
                total_unexpected_warnings += int(res.pop("unexpected_warnings_captured", 0))
                pocket_recs[res["cid"]] = res
                print(
                    f"  [27C-P] {res['cid']}: k={res['k_cert']} valid={res['family_exact_valid']} "
                    f"iso={res['hull_iso_card']} nc={res['n_noncongruent_certified']} "
                    f"seg_ok={res['all_straight_seg_feasible']} g_rel={res['g_cov_rel_approx']} "
                    f"g_glob={res['g_cov_global_approx']} ({res['elapsed_sec']:.1f}s)"
                )

    gate_27c = evaluate_gate_27c(baselines_27c, slots_42, pocket_recs, confirmed_cands, set(coords_store.keys()))
    print(f"[27C DONE] {gate_27c['verdict']} ({time.perf_counter() - t_c:.1f}s)")

    # ---------------- WRITE STRICTLY TWO OUTPUT ARTIFACTS ----------------
    summary_payload = {
        "spec_id": SPEC_ID,
        "git_head_sha": _get_git_head_sha(),
        "scipy_version": scipy.__version__,
        "mpmath_version": mp.__version__,
        "python_version": sys.version.split()[0],
        "unexpected_warnings_count": int(total_unexpected_warnings),
        "holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []},
        "inputs_read_sha256": dict(sorted(_TRACKED_INPUTS_READ.items())),
        "elapsed_total_sec": float(time.perf_counter() - t0_all),
        "gates": {
            "gate_27a": gate_27a,
            "gate_27b": gate_27b,
            "gate_27c": gate_27c,
        },
        "arm_27a": arm27a_recs,
        "arm_27b": {
            "primary_d2_runs": arm27b_primary_list,
            "paired_gentle_runs": arm27b_gentle_list,
            "primary_spectra_32": spectra_32,
        },
        "arm_27c": {
            "baselines": baselines_27c,
            "glide_slots_42": slots_42,
            "pockets_and_grains": pocket_recs,
        },
    }

    coords_payload = {
        "spec_id": SPEC_ID,
        "git_head_sha": summary_payload["git_head_sha"],
        "holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []},
        "n_certificates": len(coords_store),
        "certificates": coords_store,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(summary_payload, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    with gzip.open(OUT_COORDS_GZ, "wt", encoding="utf-8", compresslevel=6) as gz_f:
        json.dump(coords_payload, gz_f, allow_nan=False)

    print(
        f"[C27 COMPLETE] Wrote {OUT_JSON.name} & {OUT_COORDS_GZ.name} "
        f"(certs={len(coords_store)}, warnings={total_unexpected_warnings}, "
        f"total={time.perf_counter() - t0_all:.1f}s)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 27 Track 27-2 sealed experiment & smoke suite")
    parser.add_argument("--smoke-test", action="store_true", help="Run zero-data-I/O smoke suite ST-1..ST-7")
    parser.add_argument("--workers", type=int, default=8, help="Number of worker processes for sealed run")
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_test()
    else:
        run_full_sealed(workers=max(1, int(args.workers)))


if __name__ == "__main__":
    main()
