#!/usr/bin/env python3
"""
Erdos Problem #103 — Cycle 26 Track 2 Sealed Investigation
Spec ID: cycle26-stiemke-connelly-pockets-v4

100% self-contained script (zero imports from prior audit scripts).
Implements:
  - Strict thread pinning (5 env vars = "1") & global warnings.simplefilter("error")
  - S2-Catch-1 zero-warning HiGHS policy (never passes "threads": 1; passes
    "run_crossover": "off" solely on method == "highs-ipm" with narrow single-message filter)
  - Strict pre-open symlink-free allowlist firewall (7 SHA-256 pinned files) & N_CONFIRM guard
  - Arm 26A: Compound Catch-22-free multi-scale post-GN Stiemke core certification,
    exploratory single-pass unit-pair midpoint contraction [E], and exploratory float64
    reduced Connelly prestress + Tensegrity2 blocking LP [E] (9 targets)
  - Arm 26B: Steelmanned vacancy expulsion (217_c0, 506_freshwin) with matched exact det2 > 0
    strict-interior Step-7 mobility baseline/follow-up, zero-parameter detached-371 test,
    exact big-int IsPocketSwitchFamily + hullIsoCard(E) [V], and exploratory K_3-grain
    telemetry [E] across all 9 targets
  - Arm 26C: Repaired D2_hybrid_v2 SLTP + exact cross-multiplied monotonic Q = 2^40 active-set
    LP polish + 40-run bowed vs micro-odd & G1_orth_se2 factorial (n in {697, 1165, 1395, 1573})
  - Mandatory --smoke-test suite (ST-1..ST-7, 0 disk I/O, warnings.simplefilter("error"))
  - Pre-registered mutually exclusive exact Fraction gates:
    Gate 26A-Core, Gate 26B-PocketsAndQuotient, Gate 26C-CliffAndMicroOdd
"""

from __future__ import annotations

import os

# Pin all 5 thread variables BEFORE importing NumPy/SciPy (Spec v4 §1.1)
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import argparse
import concurrent.futures
import contextlib
import datetime
import gzip
import hashlib
import json
import math
import pathlib
import platform
import subprocess
import sys
import time
import warnings
from collections import deque
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import mpmath as mp
import numpy as np
import scipy
from scipy import optimize, sparse, spatial
from scipy.optimize import OptimizeWarning

# Enforce global warning-as-error policy across both --smoke-test and sealed execution
warnings.simplefilter("error")

# ---------------------------------------------------------------------------
# 1. Constants, Holdout Firewall & Pre-Open SHA-256 Allowlist (Spec v4 §1)
# ---------------------------------------------------------------------------

SPEC_ID = "cycle26-stiemke-connelly-pockets-v4"
REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

N_CONFIRM: Set[int] = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}
SMOKE_ALLOWED_NS: Set[int] = {4, 5, 6, 7, 19, 37, 74, 91}

PINNED_ALLOWLIST: Dict[str, str] = {
    "experiments/results/cycle20_u8_highprec_coords.json.gz":
        "daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080",
    "experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz":
        "e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d",
    "experiments/results/cycle23_converged_kkt_arch_coords.json.gz":
        "8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb",
    "experiments/results/cycle23_converged_kkt_arch.json":
        "b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b",
    "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz":
        "7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37",
    "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz":
        "e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b",
    "experiments/results/cycle25_postgn_chiral_pockets.json":
        "5456a8a657bab93fdc397fe480cbeb2c64739bb753dab80a100acb1a1d94e079",
}

Q40 = 1 << 40
Q85 = 10 ** 85
MOD_PRIMES = [1000000007, 1000000009, 1000000021]

SQRT3 = math.sqrt(3.0)
SQRT3_HALF = SQRT3 / 2.0

T_26A: List[str] = [
    "217_c0",
    "506_c22win",
    "506_freshwin",
    "697_c22win",
    "c25_winner_697",
    "1261_uncon_win",
    "1483_d6_c22win",
    "1483_uncon_c24win",
    "c25_winner_1573",
]

ARM26C_NS: List[int] = [697, 1165, 1395, 1573]
ARM26C_SEEDS_PINNED: List[str] = [
    "s2_unbowed",
    "s5_unbowed",
    "s2_bow_004",
    "s2_bow_007",
    "s5_bow_005",
    "s_micro3_h025_bow",
    "s_micro3_h050_bow",
    "s3_jitter02",
]
ARM26C_PAIRED_ORTH_NS: List[int] = [697, 1573]
ARM26C_PAIRED_ORTH_SEEDS: List[str] = [
    "s2_unbowed",
    "s2_bow_004",
    "s_micro3_h025_bow",
    "s3_jitter02",
]
ARM26C_MICRO_SEEDS: Set[str] = {"s_micro3_h025_bow", "s_micro3_h050_bow"}
ARM26C_BOW_SEEDS: Set[str] = {"s2_unbowed", "s2_bow_004", "s2_bow_007", "s5_unbowed", "s5_bow_005"}

_SMOKE_MODE = False
_TRACKED_INPUTS_READ: Dict[str, str] = {}
_UNEXPECTED_WARNINGS_CAPTURED = 0

_HIGHS_CROSSOVER_REGEX = r"^Unrecognized options detected: \{'run_crossover': 'off'\}\."


def assert_not_n_confirm(n: int, context: str = "") -> None:
    if int(n) in N_CONFIRM:
        raise RuntimeError(f"HOLDOUT VIOLATION: n={n} is in N_CONFIRM ({context})")
    if _SMOKE_MODE and int(n) not in SMOKE_ALLOWED_NS:
        raise RuntimeError(f"SMOKE ISOLATION VIOLATION: n={n} not in {sorted(SMOKE_ALLOWED_NS)} ({context})")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_array(arr: np.ndarray) -> str:
    a = np.ascontiguousarray(arr, dtype=np.float64)
    return hashlib.sha256(a.tobytes()).hexdigest()


def deterministic_seed(arm_id: str, n: int, run_label: str) -> int:
    h = hashlib.sha256(f"c26:{arm_id}:{n}:{run_label}".encode("utf-8")).hexdigest()
    return int(h[:16], 16) % (2**31 - 1)


def open_tracked(rel_path: str) -> bytes:
    """Pre-open symlink-free allowlist firewall with exact SHA-256 verification."""
    if _SMOKE_MODE:
        raise PermissionError(f"SMOKE FIREWALL: open_tracked('{rel_path}') forbidden in --smoke-test")
    if rel_path not in PINNED_ALLOWLIST:
        raise PermissionError(f"ALLOWLIST FIREWALL: '{rel_path}' is not allowlisted")
    full_path = REPO_ROOT / rel_path
    if full_path.is_symlink():
        raise PermissionError(f"SYMLINK FIREWALL: '{rel_path}' is a symlink")
    for parent in full_path.parents:
        if parent == REPO_ROOT:
            break
        if parent.is_symlink():
            raise PermissionError(f"SYMLINK FIREWALL: ancestor '{parent}' is a symlink")
    if full_path.resolve() != full_path:
        raise PermissionError(f"CANONICAL PATH FIREWALL: '{full_path}' != resolve()")
    raw = full_path.read_bytes()
    digest = sha256_bytes(raw)
    expected = PINNED_ALLOWLIST[rel_path]
    if digest != expected:
        raise ValueError(f"HASH MISMATCH for {rel_path}: got {digest}, expected {expected}")
    _TRACKED_INPUTS_READ[rel_path] = digest
    return raw


def load_tracked_json(rel_path: str) -> Any:
    raw = open_tracked(rel_path)
    if rel_path.endswith(".gz"):
        return json.loads(gzip.decompress(raw).decode("utf-8"))
    return json.loads(raw.decode("utf-8"))


# ---------------------------------------------------------------------------
# 2. Exact Directed Interval Arithmetic & Fraction Helpers
# ---------------------------------------------------------------------------

@contextlib.contextmanager
def iv_workdps(dps: int):
    old = mp.iv.dps
    mp.iv.dps = dps
    try:
        yield
    finally:
        mp.iv.dps = old


def mpi_to_frac_pair(iv_val: Any) -> Tuple[Fraction, Fraction]:
    lo_t, hi_t = iv_val._mpi_

    def tup_to_frac(t: Tuple[int, int, int, int]) -> Fraction:
        sign, man, exp, _bc = t
        m = int(man)
        e = int(exp)
        if m == 0:
            return Fraction(0)
        val = Fraction(m) * (Fraction(2) ** e) if e >= 0 else Fraction(m, 1 << (-e))
        return -val if sign else val

    flo = tup_to_frac(lo_t)
    fhi = tup_to_frac(hi_t)
    assert flo <= fhi, f"Invalid interval ordering: {flo} > {fhi}"
    return flo, fhi


def frac_to_dec_directed(fr: Fraction, direction: str, sig: int = 45) -> str:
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
    return format(d, "f") if (d == 0 or Decimal("1e-12") <= abs(d) < Decimal("1e20")) else format(d, "e")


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


def iv_add_const(a: Tuple[Fraction, Fraction], c: Fraction) -> Tuple[Fraction, Fraction]:
    return (a[0] + c, a[1] + c)


def iv_max_enclosure(ivs: Sequence[Tuple[Fraction, Fraction]]) -> Tuple[Fraction, Fraction]:
    assert len(ivs) > 0, "iv_max_enclosure called on empty sequence"
    return (max(x[0] for x in ivs), max(x[1] for x in ivs))


def interval_straddles_const(a: Tuple[Fraction, Fraction], c: Fraction) -> bool:
    return a[0] < c <= a[1]


def interval_straddles_iv(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> bool:
    return a[1] >= b[0] and a[0] < b[1]


def strip_frac_fields(d: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in d.items() if not k.endswith("_frac")}


# ---------------------------------------------------------------------------
# 3. Exact Big-Integer All-Pairs Oracle, Convex Hull & Strict Interior (det2 > 0)
# ---------------------------------------------------------------------------

def exact_all_pairs_extrema_bigint(xs: List[int], ys: List[int]) -> Tuple[int, int]:
    """Rigorous all-pairs exact Python big-integer (min_d2_int, max_d2_int)."""
    n = len(xs)
    assert n == len(ys) and n >= 2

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
        assert s_val is not None
        return s_val, b_val

    # Translation-invariant shift before coarse bucketing & float64 KD-tree seeding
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
    assert int(np.max(np.abs(hx))) < (1 << 25) and int(np.max(np.abs(hy))) < (1 << 25)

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
    assert i0 != j0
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


def eval_exact_oracle_from_ints(xs: List[int], ys: List[int], Q: int) -> Dict[str, Any]:
    n = len(xs)
    assert_not_n_confirm(n, "eval_exact_oracle_from_ints")
    s, b = exact_all_pairs_extrema_bigint(xs, ys)
    if s <= 0 or b < s:
        return {"exact_valid": False, "reason": "nonpositive_min_d2", "n": n}
    with iv_workdps(120):
        D_iv = mp.iv.sqrt(mp.iv.mpf(b) / mp.iv.mpf(s))
        thue_iv = mp.iv.sqrt(mp.iv.mpf(2) * mp.iv.sqrt(mp.iv.mpf(3)) * mp.iv.mpf(n) / mp.iv.pi)
        c_iv = thue_iv - D_iv
        D_lo, D_hi = mpi_to_frac_pair(D_iv)
        c_lo, c_hi = mpi_to_frac_pair(c_iv)
    return {
        "exact_valid": True,
        "n": n,
        "Q": Q,
        "min_d2_int": s,
        "max_d2_int": b,
        "min_d2_int_str": str(s),
        "max_d2_int_str": str(b),
        "D_lo_frac": D_lo,
        "D_hi_frac": D_hi,
        "c_lo_frac": c_lo,
        "c_hi_frac": c_hi,
        "D_lo_str": frac_to_dec_directed(D_lo, "d", 45),
        "D_hi_str": frac_to_dec_directed(D_hi, "u", 45),
        "c_lo_str": frac_to_dec_directed(c_lo, "d", 45),
        "c_hi_str": frac_to_dec_directed(c_hi, "u", 45),
        "c_lo_f64": frac_to_float_down(c_lo),
        "c_hi_f64": frac_to_float_up(c_hi),
        "D_lo_f64": frac_to_float_down(D_lo),
        "D_hi_f64": frac_to_float_up(D_hi),
    }


def quantize_and_eval_q40(P: np.ndarray) -> Tuple[List[int], List[int], Dict[str, Any]]:
    n = len(P)
    assert_not_n_confirm(n, "quantize_and_eval_q40")
    if not np.all(np.isfinite(P)):
        return [], [], {"exact_valid": False, "reason": "nonfinite", "n": n}
    d_pdist = spatial.distance.pdist(P)
    d_min = float(np.min(d_pdist))
    if not math.isfinite(d_min) or d_min <= 1e-12:
        return [], [], {"exact_valid": False, "reason": "invalid_coincident", "n": n}
    P_use = P / d_min if d_min < 1.0 else P
    xs = [int(round(float(P_use[i, 0]) * Q40)) for i in range(n)]
    ys = [int(round(float(P_use[i, 1]) * Q40)) for i in range(n)]
    return xs, ys, eval_exact_oracle_from_ints(xs, ys, Q40)


def exact_active_cable_count_1e7(xs: List[int], ys: List[int], b: int) -> int:
    n = len(xs)
    thresh_num = b * ((10**7 - 1) ** 2)
    scale_14 = 10**14
    max_abs = max(max(abs(x) for x in xs), max(abs(y) for y in ys), 1)
    bits = max_abs.bit_length()
    k = max(0, bits - 24)
    Q_s2 = 1 << (2 * k)
    hx = np.array([x >> k for x in xs], dtype=np.int64)
    hy = np.array([y >> k for y in ys], dtype=np.int64)
    hi_thresh = thresh_num // (Q_s2 * scale_14)
    cnt = 0
    for i in range(n - 1):
        adx = np.abs(hx[i] - hx[i + 1 :])
        ady = np.abs(hy[i] - hy[i + 1 :])
        hi_h2 = (adx + 1) * (adx + 1) + (ady + 1) * (ady + 1)
        hits = np.nonzero(hi_h2 >= hi_thresh)[0]
        if len(hits) > 0:
            xi, yi = xs[i], ys[i]
            for off in hits:
                j = i + 1 + int(off)
                d2 = (xi - xs[j]) ** 2 + (yi - ys[j]) ** 2
                if d2 * scale_14 >= thresh_num:
                    cnt += 1
    return cnt


def ints_to_norm_f64(xs: List[int], ys: List[int], s: int) -> np.ndarray:
    with mp.workdps(50):
        inv_sqrt_s = mp.mpf(1) / mp.sqrt(mp.mpf(s))
        P = np.empty((len(xs), 2), dtype=np.float64)
        for i in range(len(xs)):
            P[i, 0] = float(mp.mpf(xs[i]) * inv_sqrt_s)
            P[i, 1] = float(mp.mpf(ys[i]) * inv_sqrt_s)
    return P


def exact_integer_convex_hull_ccw(xs: List[int], ys: List[int]) -> Tuple[List[int], Set[int]]:
    """Exact integer Andrew's monotone chain. Returns (extreme_ccw_indices, all_frontier_indices)."""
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


def is_strict_interior_point(xs: List[int], ys: List[int], hull_ccw: List[int], px: int, py: int) -> bool:
    """Exact strict-interior test: det2(E[(r+1)%m] - E[r], p - E[r]) > 0 on ALL hull edges."""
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


def is_strict_interior_vertex(xs: List[int], ys: List[int], hull_ccw: List[int], v: int) -> bool:
    return is_strict_interior_point(xs, ys, hull_ccw, xs[v], ys[v])


def is_in_conv_hull_point(xs: List[int], ys: List[int], hull_ccw: List[int], px: int, py: int) -> bool:
    m = len(hull_ccw)
    if m < 3:
        return False
    for r in range(m):
        ea = hull_ccw[r]
        eb = hull_ccw[(r + 1) % m]
        det = (xs[eb] - xs[ea]) * (py - ys[ea]) - (ys[eb] - ys[ea]) * (px - xs[ea])
        if det < 0:
            return False
    return True


# ---------------------------------------------------------------------------
# 4. Zero-Warning HiGHS Wrapper (S2-Catch-1, Spec v4 §1.1)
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
    S2-Catch-1 zero-warning HiGHS wrapper:
      - NEVER passes 'threads': 1
      - Passes 'run_crossover': 'off' SOLELY when method == 'highs-ipm' and disable_crossover is True
      - Narrow single-message OptimizeWarning filter ONLY for that exact option; any other warning is fatal
    """
    opts: Dict[str, Any] = {
        "presolve": bool(presolve),
        "primal_feasibility_tolerance": float(primal_feasibility_tolerance),
        "dual_feasibility_tolerance": float(dual_feasibility_tolerance),
        "maxiter": int(maxiter),
        "time_limit": float(time_limit),
    }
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


# ---------------------------------------------------------------------------
# 5. Repaired D2_hybrid_v2 SLTP + Exact-Monotonic Q = 2^40 Active-Set LP Polish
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
) -> Tuple[Optional[np.ndarray], Optional[float], str]:
    """
    Solve one SLTP step LP (min t_diam s.t. linearized strut >= 1, linearized cable <= D^2 + 2*D*t_diam,
    |dP| <= r, gauge constraint) using highs-ds presolve=True -> presolve=False fallback.
    """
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
        # -2*(dx*(dxi-dxj) + dy*(dyi-dyj)) <= d2 - 1.0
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
        # 2*(dx*(dxi-dxj) + dy*(dyi-dyj)) - 2*D*t <= D^2 - d2
        rows.extend([row_id, row_id, row_id, row_id, row_id])
        cols.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1, 2 * n])
        vals.extend([2.0 * dx, 2.0 * dy, -2.0 * dx, -2.0 * dy, -2.0 * D])
        b_ub.append(D2 - d2)
        row_id += 1

    A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(row_id, n_vars), dtype=np.float64)
    b_ub_arr = np.array(b_ub, dtype=np.float64)
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    bounds: List[Tuple[Optional[float], Optional[float]]] = [(-r, r)] * (2 * n) + [(-r, 0.0)]
    A_eq = None
    b_eq = None

    if gauge_mode == "G1_pinned3dof":
        bounds[2 * pin_i0] = (0.0, 0.0)
        bounds[2 * pin_i0 + 1] = (0.0, 0.0)
        bounds[2 * pin_j0 + pin_coord] = (0.0, 0.0)
    elif gauge_mode == "G1_orth_se2":
        # Exact 3-constraint orthogonal se(2) gauge:
        # sum dPx = 0, sum dPy = 0, sum (x_i dPy_i - y_i dPx_i) = 0
        eq_rows: List[int] = []
        eq_cols: List[int] = []
        eq_vals: List[float] = []
        for i in range(n):
            eq_rows.append(0)
            eq_cols.append(2 * i)
            eq_vals.append(1.0)
            eq_rows.append(1)
            eq_cols.append(2 * i + 1)
            eq_vals.append(1.0)
            eq_rows.append(2)
            eq_cols.append(2 * i)
            eq_vals.append(-float(P[i, 1]))
            eq_rows.append(2)
            eq_cols.append(2 * i + 1)
            eq_vals.append(float(P[i, 0]))
        A_eq = sparse.csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(3, n_vars), dtype=np.float64)
        b_eq = np.zeros(3, dtype=np.float64)
    else:
        raise ValueError(f"Unknown gauge_mode: {gauge_mode}")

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
            if math.isfinite(pred) and pred > 0.0:
                return res.x[: 2 * n].reshape(n, 2), pred, ("ds_ps1" if ps else "ds_ps0")
            last_mode = "ds_ps1_nonpos" if ps else "ds_ps0_nonpos"
            if ps:
                continue
            return res.x[: 2 * n].reshape(n, 2), pred, last_mode
    return None, None, last_mode


def run_d2_hybrid_v2_and_monotonic_q40_polish(
    P_init: np.ndarray,
    gauge_mode: str = "G1_pinned3dof",
    r0: float = 0.08,
    r_max: float = 0.15,
    max_iter: int = 220,
    polish_iters: int = 60,
    compute_fourier: bool = False,
    label: str = "",
) -> Dict[str, Any]:
    """
    Repaired D2_hybrid_v2 SLTP + Exact-Monotonic Q = 2^40 Active-Set LP Polish (Spec v4 §2.3).
    """
    t0 = time.perf_counter()
    P_raw = np.array(P_init, dtype=np.float64, copy=True)
    n = len(P_raw)
    assert_not_n_confirm(n, f"d2_hybrid_v2:{label}")
    init_sha = sha256_array(P_raw)

    if not np.all(np.isfinite(P_raw)):
        return {
            "label": label,
            "n": n,
            "gauge_mode": gauge_mode,
            "init_array_sha256": init_sha,
            "init_dmin_before_norm": 0.0,
            "init_norm_mult": 0.0,
            "iters_done": 0,
            "n_accepted": 0,
            "n_rejected": 0,
            "n_lp_fail": 0,
            "stop_reason": "invalid_nonfinite_init",
            "final_r": float(r0),
            "polish_iters_accepted": 0,
            "polish_accepted_monotonic": False,
            "exact_valid": False,
            "n_active_cables_1e7_final": 0,
            "eligible": False,
            "oracle_q40": {"exact_valid": False, "reason": "nonfinite_init", "n": n},
            "oracle_q40_pre_polish": {"exact_valid": False, "reason": "nonfinite_init", "n": n},
            "oracle_q40_post_polish": {"exact_valid": False, "reason": "nonfinite_init", "n": n},
            "xs40": [],
            "ys40": [],
            "fourier": None,
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    d_min0, _ = _all_pairs_dmin_dmax(P_raw)
    if not math.isfinite(d_min0) or d_min0 <= 1e-15:
        return {
            "label": label,
            "n": n,
            "gauge_mode": gauge_mode,
            "init_array_sha256": init_sha,
            "init_dmin_before_norm": float(d_min0) if math.isfinite(d_min0) else 0.0,
            "init_norm_mult": 0.0,
            "iters_done": 0,
            "n_accepted": 0,
            "n_rejected": 0,
            "n_lp_fail": 0,
            "stop_reason": "invalid_coincident_init",
            "final_r": float(r0),
            "polish_iters_accepted": 0,
            "polish_accepted_monotonic": False,
            "exact_valid": False,
            "n_active_cables_1e7_final": 0,
            "eligible": False,
            "oracle_q40": {"exact_valid": False, "reason": "coincident_init", "n": n},
            "oracle_q40_pre_polish": {"exact_valid": False, "reason": "coincident_init", "n": n},
            "oracle_q40_post_polish": {"exact_valid": False, "reason": "coincident_init", "n": n},
            "xs40": [],
            "ys40": [],
            "fourier": None,
            "elapsed_sec": float(time.perf_counter() - t0),
        }
    norm_mult = 1.0
    if d_min0 < 1.0:
        norm_mult = 1.0 / d_min0
        P = P_raw * norm_mult
    else:
        P = P_raw.copy()
    P = P - np.mean(P, axis=0, keepdims=True)

    # Deterministic 3-DOF pin selection for G1_pinned3dof
    d_cond0 = spatial.distance.pdist(P)
    D = float(np.max(d_cond0))
    idx_max = int(np.argmax(d_cond0))
    row_starts = np.zeros(n, dtype=np.int64)
    row_starts[1:] = np.cumsum(np.arange(n - 1, 0, -1, dtype=np.int64))
    pin_i0 = int(np.searchsorted(row_starts, idx_max, side="right") - 1)
    pin_j0 = int(pin_i0 + 1 + (idx_max - row_starts[pin_i0]))
    dx_p = abs(float(P[pin_j0, 0] - P[pin_i0, 0]))
    dy_p = abs(float(P[pin_j0, 1] - P[pin_i0, 1]))
    pin_coord = 1 if dx_p >= dy_p else 0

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

        dP, pred_improv, _lmode = _solve_sltp_step_lp(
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
            if r < 1e-10:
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
            # Hold r unchanged when 0 < rho <= 0.75 (D2_hybrid_v2)
        else:
            n_rejected += 1
            r *= 0.5
            if r < 1e-10:
                stop_reason = "r_conv_tol"
                break

    final_r = float(r)
    xs_pre, ys_pre, or40_pre = quantize_and_eval_q40(P)

    # Exact-Monotonic Q = 2^40 Active-Set LP Polish (Spec v4 §2.3.1)
    P_pol = P.copy()
    D_pol = float(D)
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
    if or40_pre.get("exact_valid") and or40_post.get("exact_valid"):
        s_pre = int(or40_pre["min_d2_int"])
        b_pre = int(or40_pre["max_d2_int"])
        s_post = int(or40_post["min_d2_int"])
        b_post = int(or40_post["max_d2_int"])
        # Exact cross-multiplied integer monotonicity: b_post / s_post <= b_pre / s_pre
        if b_post * s_pre <= b_pre * s_post:
            polish_accepted_monotonic = True
            xs_fin, ys_fin, or40_fin = xs_post, ys_post, or40_post
        else:
            xs_fin, ys_fin, or40_fin = xs_pre, ys_pre, or40_pre
    else:
        # Fail-closed per Spec v4 §2.3.1: never accept P_cand without valid pre/post integer comparison
        xs_fin, ys_fin, or40_fin = xs_pre, ys_pre, or40_pre

    exact_valid = bool(or40_fin.get("exact_valid", False))
    n_cables_1e7 = (
        exact_active_cable_count_1e7(xs_fin, ys_fin, int(or40_fin["max_d2_int"]))
        if exact_valid
        else 0
    )
    eligible = bool(exact_valid and n_cables_1e7 >= 2 and final_r <= 1e-9)

    fourier_rec: Optional[Dict[str, Any]] = None
    if compute_fourier and exact_valid:
        fourier_rec = compute_normal_arc_fourier(
            xs_fin, ys_fin, int(or40_fin["min_d2_int"]), label=label, max_k_hb=400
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
        "final_r": final_r,
        "polish_iters_accepted": pol_accepted,
        "polish_accepted_monotonic": polish_accepted_monotonic,
        "exact_valid": exact_valid,
        "n_active_cables_1e7_final": n_cables_1e7,
        "eligible": eligible,
        "oracle_q40": or40_fin,
        "oracle_q40_pre_polish": strip_frac_fields(or40_pre),
        "oracle_q40_post_polish": strip_frac_fields(or40_post),
        "xs40": xs_fin,
        "ys40": ys_fin,
        "fourier": fourier_rec,
        "elapsed_sec": float(time.perf_counter() - t0),
    }


# ---------------------------------------------------------------------------
# 6. Equilibrium Matrix, 100-Digit Chord-GN, Exact Mod-p Rank & Weyl-Farkas
# ---------------------------------------------------------------------------

def build_unit_eq_matrix_f64(
    P: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> sparse.csc_matrix:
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


def _select_nondegenerate_gauge(
    P: np.ndarray, verts: List[int], cables: List[Tuple[int, int]]
) -> Tuple[List[int], List[int]]:
    nv = len(verts)
    vmap = {v: idx for idx, v in enumerate(verts)}
    if cables:
        i0, j0 = cables[0]
        vi, vj = vmap[i0], vmap[j0]
    else:
        vi, vj = 0, min(1, nv - 1)
    dx = abs(float(P[verts[vj], 0] - P[verts[vi], 0]))
    dy = abs(float(P[verts[vj], 1] - P[verts[vi], 1]))
    p3 = 2 * vj + (1 if dx >= dy else 0)
    pinned = sorted({2 * vi, 2 * vi + 1, p3})
    pin_set = set(pinned)
    free = [k for k in range(2 * nv) if k not in pin_set]
    return pinned, free


def _chord_gn_polish_100d(
    P_mp_in: List[Tuple[Any, Any]],
    D_mp_in: Any,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_steps: int = 18,
) -> Dict[str, Any]:
    nv = len(verts)
    vmap = {v: idx for idx, v in enumerate(verts)}
    P_f64_0 = np.array([[float(P_mp_in[v][0]), float(P_mp_in[v][1])] for v in range(len(P_mp_in))], dtype=np.float64)
    pinned, free = _select_nondegenerate_gauge(P_f64_0, verts, cables)
    free_map = {lc: idx for idx, lc in enumerate(free)}
    n_free = len(free)
    n_vars = n_free + 1
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c

    def _build_j_pinv(P_ref: np.ndarray) -> np.ndarray:
        J = np.zeros((m, n_vars), dtype=np.float64)
        for row, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx = 2.0 * (P_ref[i, 0] - P_ref[j, 0])
            dy = 2.0 * (P_ref[i, 1] - P_ref[j, 1])
            for lc, val in ((2 * vi, dx), (2 * vi + 1, dy), (2 * vj, -dx), (2 * vj + 1, -dy)):
                if lc in free_map:
                    J[row, free_map[lc]] = val
        for k_c, (i, j) in enumerate(cables):
            row = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx = 2.0 * (P_ref[i, 0] - P_ref[j, 0])
            dy = 2.0 * (P_ref[i, 1] - P_ref[j, 1])
            for lc, val in ((2 * vi, dx), (2 * vi + 1, dy), (2 * vj, -dx), (2 * vj + 1, -dy)):
                if lc in free_map:
                    J[row, free_map[lc]] = val
            J[row, n_free] = -2.0
        return np.linalg.pinv(J, rcond=1e-12)

    J_pinv = _build_j_pinv(P_f64_0)

    with mp.workdps(120):
        P_cur = [(mp.mpf(x), mp.mpf(y)) for x, y in P_mp_in]
        D_cur = mp.mpf(D_mp_in)
        max_res = mp.mpf("inf")
        edge_res: List[Any] = []
        refreshed = False

        for step in range(max_steps):
            F_mp: List[Any] = []
            D2 = D_cur * D_cur
            for i, j in struts:
                dx = P_cur[i][0] - P_cur[j][0]
                dy = P_cur[i][1] - P_cur[j][1]
                F_mp.append(dx * dx + dy * dy - mp.mpf(1))
            for i, j in cables:
                dx = P_cur[i][0] - P_cur[j][0]
                dy = P_cur[i][1] - P_cur[j][1]
                F_mp.append(dx * dx + dy * dy - D2)
            abs_F = [abs(x) for x in F_mp]
            max_res = max(abs_F) if abs_F else mp.mpf(0)
            edge_res = abs_F
            if max_res < mp.mpf("1e-75"):
                return {
                    "converged": True,
                    "P_mp": P_cur,
                    "D_mp": D_cur,
                    "max_res": max_res,
                    "edge_res": edge_res,
                    "steps": step,
                    "pinned": pinned,
                    "free": free,
                }
            if max_res == 0:
                break
            if step == 6 and not refreshed and max_res >= mp.mpf("1e-45"):
                P_ref_6 = np.array([[float(P_cur[v][0]), float(P_cur[v][1])] for v in range(len(P_cur))], dtype=np.float64)
                J_pinv = _build_j_pinv(P_ref_6)
                refreshed = True

            scale = max_res
            f_scaled = np.array([float(x / scale) for x in F_mp], dtype=np.float64)
            dz = J_pinv @ f_scaled
            if not np.all(np.isfinite(dz)):
                break
            coords_local: List[Any] = []
            for v in verts:
                coords_local.append(P_cur[v][0])
                coords_local.append(P_cur[v][1])
            for f_idx, lc in enumerate(free):
                coords_local[lc] = coords_local[lc] - scale * mp.mpf(float(dz[f_idx]))
            for lv, v in enumerate(verts):
                P_cur[v] = (coords_local[2 * lv], coords_local[2 * lv + 1])
            D_cur = D_cur - (scale * mp.mpf(float(dz[n_free]))) / D_cur

        F_mp = []
        D2 = D_cur * D_cur
        for i, j in struts:
            dx = P_cur[i][0] - P_cur[j][0]
            dy = P_cur[i][1] - P_cur[j][1]
            F_mp.append(dx * dx + dy * dy - mp.mpf(1))
        for i, j in cables:
            dx = P_cur[i][0] - P_cur[j][0]
            dy = P_cur[i][1] - P_cur[j][1]
            F_mp.append(dx * dx + dy * dy - D2)
        abs_F = [abs(x) for x in F_mp]
        max_res = max(abs_F) if abs_F else mp.mpf(0)
        return {
            "converged": bool(max_res < mp.mpf("1e-70")),
            "P_mp": P_cur,
            "D_mp": D_cur,
            "max_res": max_res,
            "edge_res": abs_F,
            "steps": max_steps,
            "pinned": pinned,
            "free": free,
        }


def modp_rank_unrounded_m_raw(
    xs: List[int],
    ys: List[int],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    primes: Sequence[int] = MOD_PRIMES,
) -> Dict[str, Any]:
    nv = len(verts)
    target_rank = 2 * nv - 3
    vmap = {v: idx for idx, v in enumerate(verts)}
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    nrows = 2 * nv

    last_rank = -1
    for p in primes:
        mat = np.zeros((nrows, m), dtype=np.int64)
        for col, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx = (xs[i] - xs[j]) % p
            dy = (ys[i] - ys[j]) % p
            ndx = (-dx) % p
            ndy = (-dy) % p
            mat[2 * vi, col] = dx
            mat[2 * vi + 1, col] = dy
            mat[2 * vj, col] = ndx
            mat[2 * vj + 1, col] = ndy
        for k_c, (i, j) in enumerate(cables):
            col = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx = (xs[i] - xs[j]) % p
            dy = (ys[i] - ys[j]) % p
            ndx = (-dx) % p
            ndy = (-dy) % p
            mat[2 * vi, col] = ndx
            mat[2 * vi + 1, col] = ndy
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

        last_rank = rank
        if rank == target_rank:
            return {
                "ok": True,
                "prime": int(p),
                "rank_mod_p": int(rank),
                "target_rank": int(target_rank),
                "n_v_ranked": int(nv),
            }

    return {
        "ok": False,
        "prime": int(primes[-1]),
        "rank_mod_p": int(last_rank),
        "target_rank": int(target_rank),
        "n_v_ranked": int(nv),
    }


def _split_signed_limbs_int(A_in: Any, n_limbs: int, limb_bits: int = 15) -> List[np.ndarray]:
    mask = (1 << limb_bits) - 1
    limit = 1 << (n_limbs * limb_bits)

    if isinstance(A_in, np.ndarray) and A_in.dtype == np.int64:
        if A_in.size > 0:
            max_av = int(np.max(np.abs(A_in)))
            assert max_av < limit, f"Limb overflow: |val|={max_av} >= 2^{n_limbs * limb_bits}"
        av = np.abs(A_in)
        sgn = np.where(A_in < 0, -1.0, 1.0)
        limbs: List[np.ndarray] = []
        for k in range(n_limbs):
            dig = (av >> (k * limb_bits)) & mask
            limbs.append(sgn * dig.astype(np.float64))
        return limbs

    if isinstance(A_in, np.ndarray) and A_in.dtype == object:
        rows, cols = A_in.shape
        A_rows = A_in.tolist()
    else:
        A_rows = A_in
        rows = len(A_rows)
        cols = len(A_rows[0]) if rows > 0 else 0

    limbs = [np.zeros((rows, cols), dtype=np.float64) for _ in range(n_limbs)]
    for i in range(rows):
        row = A_rows[i]
        for j in range(cols):
            val = row[j]
            assert type(val) is int, f"Expected exact Python int, got {type(val)}"
            av = -val if val < 0 else val
            assert av < limit, f"Limb overflow: |val|={av} >= 2^{n_limbs * limb_bits}"
            sgn = -1.0 if val < 0 else 1.0
            for k in range(n_limbs):
                dig = (av >> (k * limb_bits)) & mask
                if dig:
                    limbs[k][i, j] = sgn * float(dig)
    return limbs


def exact_limb_matmul_bigint(
    A_in: Any, B_in: Any, L_A: int, L_B: int, limb_bits: int = 15
) -> np.ndarray:
    m, k_dim = A_in.shape if isinstance(A_in, np.ndarray) else (len(A_in), len(A_in[0]))
    k_b, n = B_in.shape if isinstance(B_in, np.ndarray) else (len(B_in), len(B_in[0]))
    assert k_b == k_dim
    max_digit = (1 << limb_bits) - 1
    assert k_dim * max_digit * max_digit < (1 << 52), f"BLAS exactness guard failed for k={k_dim}"

    la = _split_signed_limbs_int(A_in, L_A, limb_bits)
    lb = _split_signed_limbs_int(B_in, L_B, limb_bits)
    res = np.zeros((m, n), dtype=object)
    for ia in range(L_A):
        for ib in range(L_B):
            shift = (ia + ib) * limb_bits
            prod = la[ia] @ lb[ib]
            prod_i64 = np.rint(prod).astype(np.int64)
            assert float(np.max(np.abs(prod - prod_i64))) == 0.0, "Non-exact BLAS limb product!"
            prod_obj = prod_i64.astype(object)
            if shift > 0:
                res += prod_obj * (1 << shift)
            else:
                res += prod_obj
    if m > 0 and n > 0:
        assert type(res[0, 0]) is int
    return res


def certify_weyl_rank_and_farkas(
    xs: List[int],
    ys: List[int],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    omega_rat: List[Fraction],
) -> Dict[str, Any]:
    nv = len(verts)
    r = 2 * nv - 3
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    nrows = 2 * nv
    vmap = {v: idx for idx, v in enumerate(verts)}
    assert len(omega_rat) == m and all(w > 0 for w in omega_rat)

    with iv_workdps(120):
        col_entries_iv: List[List[Tuple[int, Any]]] = []
        for col, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx_int = xs[i] - xs[j]
            dy_int = ys[i] - ys[j]
            d2_int = dx_int * dx_int + dy_int * dy_int
            inv_d = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(d2_int))
            ux_iv = mp.iv.mpf(dx_int) * inv_d
            uy_iv = mp.iv.mpf(dy_int) * inv_d
            col_entries_iv.append([(2 * vi, ux_iv), (2 * vi + 1, uy_iv), (2 * vj, -ux_iv), (2 * vj + 1, -uy_iv)])
        for k_c, (i, j) in enumerate(cables):
            vi, vj = vmap[i], vmap[j]
            dx_int = xs[i] - xs[j]
            dy_int = ys[i] - ys[j]
            d2_int = dx_int * dx_int + dy_int * dy_int
            inv_d = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(d2_int))
            ux_iv = mp.iv.mpf(dx_int) * inv_d
            uy_iv = mp.iv.mpf(dy_int) * inv_d
            col_entries_iv.append([(2 * vi, -ux_iv), (2 * vi + 1, -uy_iv), (2 * vj, ux_iv), (2 * vj + 1, uy_iv)])

        weyl_res: Optional[Dict[str, Any]] = None
        for b_bits, L_UVM, L_T in ((28, 2, 5), (42, 3, 7)):
            q = 1 << b_bits
            q_iv = mp.iv.mpf(q)
            col_M_hat: List[List[Tuple[int, int]]] = []
            M_hat_f64 = np.zeros((nrows, m), dtype=np.float64)
            e_sq_iv = mp.iv.mpf(0)
            for col in range(m):
                ents_hat: List[Tuple[int, int]] = []
                for row_i, val_iv in col_entries_iv[col]:
                    val_int = int(mp.nint(val_iv.mid * q))
                    ents_hat.append((row_i, val_int))
                    M_hat_f64[row_i, col] = float(val_int) / float(q)
                    diff_iv = val_iv - mp.iv.mpf(val_int) / q_iv
                    e_sq_iv += diff_iv ** 2
                col_M_hat.append(ents_hat)
            _, e_hi_frac = mpi_to_frac_pair(mp.iv.sqrt(e_sq_iv))

            U_f64, s_f64, Vt_f64 = np.linalg.svd(M_hat_f64, full_matrices=False)
            if len(s_f64) < r:
                continue
            U_hat_i64 = np.rint(U_f64[:, :r] * float(q)).astype(np.int64)
            V_hat_i64 = np.rint(Vt_f64[:r, :].T * float(q)).astype(np.int64)
            assert int(np.max(np.abs(U_hat_i64))) < (1 << (L_UVM * 15))
            assert int(np.max(np.abs(V_hat_i64))) < (1 << (L_UVM * 15))
            U_hat_T_i64 = np.ascontiguousarray(U_hat_i64.T)
            V_hat_T_i64 = np.ascontiguousarray(V_hat_i64.T)

            if b_bits <= 28:
                T_int: Any = np.zeros((r, m), dtype=np.int64)
                for col in range(m):
                    acc_col = np.zeros(r, dtype=np.int64)
                    for row_i, mv in col_M_hat[col]:
                        acc_col += U_hat_T_i64[:, row_i] * np.int64(mv)
                    T_int[:, col] = acc_col
                assert int(np.max(np.abs(T_int))) < (1 << (L_T * 15))
            else:
                U_hat_T_obj = U_hat_T_i64.astype(object)
                T_int = np.zeros((r, m), dtype=object)
                for col in range(m):
                    acc_col_obj = np.zeros(r, dtype=object)
                    for row_i, mv in col_M_hat[col]:
                        acc_col_obj += U_hat_T_obj[:, row_i] * int(mv)
                    T_int[:, col] = acc_col_obj

            G_U = exact_limb_matmul_bigint(U_hat_T_i64, U_hat_i64, L_UVM, L_UVM, limb_bits=15)
            G_V = exact_limb_matmul_bigint(V_hat_T_i64, V_hat_i64, L_UVM, L_UVM, limb_bits=15)
            B_int = exact_limb_matmul_bigint(T_int, V_hat_i64, L_T, L_UVM, limb_bits=15)

            sym_abs = np.abs(B_int + B_int.T)
            row_sums_B = sym_abs.sum(axis=1)
            diag_B = np.diag(B_int)
            gersh_vec = 2 * diag_B - (row_sums_B - 2 * np.abs(diag_B))
            gersh_min_int = min(int(x) for x in gersh_vec)

            max_row_GU = max(int(x) for x in np.abs(G_U).sum(axis=1))
            max_row_GV = max(int(x) for x in np.abs(G_V).sum(axis=1))

            lam_lo_frac = Fraction(gersh_min_int, 2 * (q ** 3))
            _, u_hi_frac = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(max_row_GU) / mp.iv.mpf(q * q)))
            _, v_hi_frac = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(max_row_GV) / mp.iv.mpf(q * q)))

            if lam_lo_frac > 0:
                sigma_low_frac = max(Fraction(0), lam_lo_frac / (u_hi_frac * v_hi_frac) - e_hi_frac)
            else:
                sigma_low_frac = Fraction(0)

            weyl_res = {
                "b_bits": b_bits,
                "limb_bits": 15,
                "L_UVM": L_UVM,
                "L_T": L_T,
                "float_s_r": float(s_f64[r - 1]),
                "lam_lo_frac": lam_lo_frac,
                "u_hi_frac": u_hi_frac,
                "v_hi_frac": v_hi_frac,
                "e_hi_frac": e_hi_frac,
                "sigma_low_frac": sigma_low_frac,
                "sigma_low_str": frac_to_dec_directed(sigma_low_frac, "d", 40),
            }
            if sigma_low_frac > 0:
                break

        if weyl_res is None or weyl_res["sigma_low_frac"] <= 0:
            return {"ok": False, "status": "failed_weyl", "weyl": weyl_res}

        omega_iv = [mp.iv.mpf(w.numerator) / mp.iv.mpf(w.denominator) for w in omega_rat]
        res_vec = [mp.iv.mpf(0) for _ in range(nrows)]
        for col in range(m):
            wc = omega_iv[col]
            for row_i, val_iv in col_entries_iv[col]:
                res_vec[row_i] += val_iv * wc
        r_sq_iv = mp.iv.mpf(0)
        for rv in res_vec:
            r_sq_iv += rv ** 2
        _, R_hi_frac = mpi_to_frac_pair(mp.iv.sqrt(r_sq_iv))

    min_omega_frac = min(omega_rat)
    sigma_low_frac = weyl_res["sigma_low_frac"]
    delta_cert_frac = min_omega_frac - R_hi_frac / sigma_low_frac
    ok_farkas = delta_cert_frac > 0
    return {
        "ok": bool(ok_farkas),
        "status": "ok" if ok_farkas else "failed_farkas",
        "b_bits": weyl_res["b_bits"],
        "limb_bits": weyl_res["limb_bits"],
        "L_UVM": weyl_res["L_UVM"],
        "L_T": weyl_res["L_T"],
        "float_s_r": weyl_res["float_s_r"],
        "sigma_low_frac": sigma_low_frac,
        "sigma_low_str": weyl_res["sigma_low_str"],
        "min_omega_str": frac_to_dec_directed(min_omega_frac, "d", 40),
        "R_hi_frac": R_hi_frac,
        "R_hi_str": frac_to_dec_directed(R_hi_frac, "u", 40),
        "delta_cert_frac": delta_cert_frac,
        "delta_cert_str": frac_to_dec_directed(delta_cert_frac, "d", 40),
    }


def _certify_single_ray_exact_fraction(
    xs: List[int], ys: List[int], p: int, s: int, b: int, ux: int, uy: int
) -> Dict[str, Any]:
    A = ux * ux + uy * uy
    assert A > 0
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
        T = Fraction(kv, S)
        if kv == 0:
            return True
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
    assert verify_k(k_cert), f"Exact Fraction check failed at k_cert=0 for p={p}"

    rho_sq = Fraction(k_cert * k_cert * A, S2 * s)
    with iv_workdps(120):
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
        "rho_lo_str": frac_to_dec_directed(rho_lo, "d", 30),
        "rho_hi_str": frac_to_dec_directed(rho_hi, "u", 30),
    }


def step7_certify_rho_indiv(
    xs: List[int], ys: List[int], s: int, b: int, R_stress: List[int]
) -> Dict[str, Any]:
    if len(R_stress) == 0:
        return {
            "step7_status": "skipped_empty_R",
            "n_outside_core": 0,
            "n_certified_mobile": 0,
            "max_rho_lo_frac": Fraction(0),
            "max_rho_hi_frac": Fraction(0),
            "max_rho_lo_str": "0",
            "max_rho_hi_str": "0",
            "witnesses": [],
        }

    n = len(xs)
    Q_dir = 1 << 30
    strut_rhs = s * ((10**6 + 1) ** 2)
    cable_rhs = b * ((10**6 - 1) ** 2)
    scale_12 = 10**12

    P_f = ints_to_norm_f64(xs, ys, s)
    witnesses: List[Dict[str, Any]] = []
    max_rho_lo = Fraction(0)
    max_rho_hi = Fraction(0)
    n_mobile = 0

    for p in R_stress:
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
            r_norm = math.hypot(float(rx), float(ry))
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
                "ux": 0,
                "uy": 0,
                "k_cert": 0,
                "S": 1 << 40,
                "rho_sq_frac": Fraction(0),
                "rho_lo_frac": Fraction(0),
                "rho_hi_frac": Fraction(0),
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

        if w_best["rho_lo_frac"] > 0:
            n_mobile += 1
        if w_best["rho_lo_frac"] > max_rho_lo:
            max_rho_lo = w_best["rho_lo_frac"]
            max_rho_hi = w_best["rho_hi_frac"]
        witnesses.append(strip_frac_fields(w_best))

    return {
        "step7_status": "ok",
        "n_outside_core": len(R_stress),
        "n_certified_mobile": n_mobile,
        "max_rho_lo_frac": max_rho_lo,
        "max_rho_hi_frac": max_rho_hi,
        "max_rho_lo_str": frac_to_dec_directed(max_rho_lo, "d", 30),
        "max_rho_hi_str": frac_to_dec_directed(max_rho_hi, "u", 30),
        "witnesses": witnesses,
    }


# ---------------------------------------------------------------------------
# 7. Exact Closed-Form Normal-Arc Support Fourier & Hurwitz-Blaschke Tail
# ---------------------------------------------------------------------------

def compute_normal_arc_fourier(
    xs: List[int],
    ys: List[int],
    s: int,
    label: str = "",
    max_k_hb: int = 400,
) -> Dict[str, Any]:
    """
    Exact closed-form normal-arc support Fourier coefficients h_hat(k) for k=1..12
    plus Hurwitz-Blaschke partial sum S_K = sum_{k=2}^K (k^2 - 1) |h_hat(k)|^2 (K = max_k_hb)
    against (Perim^2 / (4 pi) - Area) / (2 pi) with exact tail bound Perim^2 / (4 pi^2 K).
    """
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs, ys)
    m = len(hull_ccw)
    assert m >= 3, f"Degenerate convex hull ({m} vertices) for {label}"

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
            # Outward normal of CCW edge v_j -> v_{j+1} is (dy, -dx)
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
        assert abs(arc_sum - two_pi) < mp.mpf("1e-35"), f"Arc sum error: {arc_sum - two_pi}"

        # Exact k=1..12 in 50-digit mpmath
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
        steiner_x = float(mp.mpf(2) * mp.re(h_hat[1]))
        steiner_y = float(mp.mpf(-2) * mp.im(h_hat[1]))

        hb_rhs = (perim * perim / four_pi - area) / two_pi
        hb_tail_ub = (perim * perim) / (mp.mpf(4) * mp.pi * mp.pi * mp.mpf(max_k_hb))
        perim_f64 = float(perim)
        area_f64 = float(area)
        hb_rhs_f64 = float(hb_rhs)
        hb_tail_ub_f64 = float(hb_tail_ub)

        # Fast vectorized float64 evaluation of k=2..max_k_hb using exact vertex coordinates
        # (Exact integration-by-parts formula on normal-arc polygon:
        #   h_hat(k) = (1/(2 pi (k^2 - 1))) * sum_j l_j * exp(-i k theta_j)   for all k >= 2!
        #  Wait: let's verify! h(theta) = <v_j, u(theta)> on [a_j, b_j] =>
        #   h'' + h = sum_j l_j delta(theta - theta_j) where theta_j = edge_angles[j], l_j = |v_{j+1}-v_j|!
        #  Integration by parts twice gives:
        #   (-k^2 + 1) h_hat(k) = (1/(2 pi)) sum_j l_j exp(-i k theta_j)
        #   => |h_hat(k)| = |(1/(2 pi (k^2 - 1))) sum_j l_j exp(-i k theta_j)|!
        #  Note: let's compute via direct vectorized J_int on arcs for exactness & zero sign risk.)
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
        # Overwrite k=2..12 with 50-digit exact values
        for k in range(2, min(13, max_k_hb + 1)):
            c_vec[k - 2] = complex(float(mp.re(h_hat[k])), float(mp.im(h_hat[k])))
        amps_sq = np.abs(c_vec) ** 2
        hb_partial_f64 = float(np.sum((ks.astype(np.float64) ** 2 - 1.0) * amps_sq))
        hb_gap_f64 = hb_rhs_f64 - hb_partial_f64
        even_amps_2_20 = {
            str(2 * k): float(abs(c_vec[2 * k - 2]))
            for k in range(1, min(11, max_k_hb // 2 + 1))
        }

    return {
        "label": label,
        "n": len(xs),
        "n_hull_vertices": m,
        "perim_norm": perim_f64,
        "area_norm": area_f64,
        "steiner_centroid_norm": [steiner_x, steiner_y],
        "mode_amplitudes_1_12": mode_amp,
        "mode_powers_1_12": mode_pow,
        "even_amplitudes_2_20": even_amps_2_20,
        "odd_power_3_11": float(odd_power),
        "even_power_2_12": float(even_power),
        "total_nontrans_power": float(tot_power),
        "odd_fraction": odd_fraction,
        "hb_K": int(max_k_hb),
        "hb_rhs": hb_rhs_f64,
        "hb_partial_sum_K": hb_partial_f64,
        "hb_gap_K": hb_gap_f64,
        "hb_tail_upper_bound_K": hb_tail_ub_f64,
    }


# ---------------------------------------------------------------------------
# 8. Exact Hull Automorphism Order, IsPocketSwitchFamily [V] & Exploratory K_3 Grains [E]
# ---------------------------------------------------------------------------

def exact_hull_automorphism_order(xs: List[int], ys: List[int], hull_ccw: List[int]) -> int:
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
    assert 1 <= aut_order <= 2 * m
    return aut_order


def verify_pocket_switch_family_exact(
    label: str,
    xs: List[int],
    ys: List[int],
    s0: int,
    b0: int,
    step7_witnesses: List[Dict[str, Any]],
) -> Dict[str, Any]:
    """
    Exact Python big-int verification of ALL 6 clauses of IsPocketSwitchFamily + exact
    (s_B, b_B) == (s0, b0) + exact hullIsoCard(E) = |Aut_int(E)| + brute-force up to 2^5=32 configs.
    """
    n = len(xs)
    assert_not_n_confirm(n, f"pocket_family:{label}")
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs, ys)
    m_hull = len(hull_ccw)
    hull_set = set(hull_ccw)
    aut_order_E = exact_hull_automorphism_order(xs, ys, hull_ccw)

    def _empty_rec(status_str: str, n_elig: int = 0, dropped: int = 0) -> Dict[str, Any]:
        return {
            "label": label,
            "n": n,
            "status": status_str,
            "n_hull_vertices": m_hull,
            "hull_iso_card": aut_order_E,
            "n_interior_mobile_ge_1e4": n_elig,
            "k_indep": 0,
            "dropped_zero_step": dropped,
            "all_6_clauses_ok": False,
            "quotient_lb": None,
            "raw_quotient_if_valid": None,
            "m_bf": 0,
            "n_bf_configs": 0,
            "bf_all_exact_ok": False,
            "n_unique_d2_hashes": 0,
            "pockets": [],
            "B_verts": list(range(n)),
            "evidence_tag": f"[E] {status_str} (not a verified IsPocketSwitchFamily)",
        }

    if len(step7_witnesses) == 0:
        return _empty_rec("no_probe_set")

    S_dyad = 1 << 40
    S2 = S_dyad * S_dyad
    thresh_1e4 = Fraction(1, 10**4)
    elig_cands: List[Tuple[Fraction, int, Dict[str, Any]]] = []
    for w in step7_witnesses:
        v = int(w["vertex"])
        ux, uy, kc = int(w["ux"]), int(w["uy"]), int(w["k_cert"])
        if kc <= 0 or (ux == 0 and uy == 0):
            continue
        A_dir = ux * ux + uy * uy
        rho_sq = Fraction(kc * kc * A_dir, S2 * s0)
        with iv_workdps(120):
            rho_lo, _ = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(rho_sq.numerator) / mp.iv.mpf(rho_sq.denominator)))
        if rho_lo < thresh_1e4:
            continue
        if v in hull_set or not is_strict_interior_point(xs, ys, hull_ccw, xs[v], ys[v]):
            continue
        elig_cands.append((rho_lo, -v, w))

    elig_cands.sort(key=lambda t: (t[0], t[1]), reverse=True)

    selected_w: List[Tuple[Fraction, Dict[str, Any]]] = []
    for rho_lo, _nv, w in elig_cands:
        vi = int(w["vertex"])
        ok_sep = True
        for _, wj in selected_w:
            vj = int(wj["vertex"])
            dx = xs[vi] - xs[vj]
            dy = ys[vi] - ys[vj]
            if 25 * (dx * dx + dy * dy) < 121 * s0:
                ok_sep = False
                break
        if ok_sep:
            selected_w.append((rho_lo, w))

    if len(selected_w) == 0:
        return _empty_rec("no_feasible_step", n_elig=len(elig_cands))

    cand_verts_init = [int(w["vertex"]) for _, w in selected_w]
    cand_set = set(cand_verts_init)
    B_tent = [v for v in range(n) if v not in cand_set]

    kept_pockets: List[Dict[str, Any]] = []
    dropped_zero_step = 0
    for idx_p, (rho_lo, w) in enumerate(selected_w):
        v = int(w["vertex"])
        ux, uy, kc = int(w["ux"]), int(w["uy"]), int(w["k_cert"])
        tau_num = 30 + 2 * (idx_p % 8)
        step_i = (kc * tau_num) // (100 * S_dyad)
        step_mode = "direct_floor"
        if step_i > 0:
            dx_i = step_i * ux
            dy_i = step_i * uy
        else:
            step_mode = "rounded_fallback"
            frac_t = Fraction(kc * tau_num, 100 * S_dyad)
            dx_i = int(frac_t * ux)
            dy_i = int(frac_t * uy)

        if dx_i == 0 and dy_i == 0:
            dropped_zero_step += 1
            continue

        x0, y0 = xs[v], ys[v]
        x1, y1 = x0 + dx_i, y0 + dy_i
        if (x1, y1) == (x0, y0) or not is_strict_interior_point(xs, ys, hull_ccw, x1, y1):
            dropped_zero_step += 1
            continue
        ok_b = True
        for bv in B_tent:
            ddx = x1 - xs[bv]
            ddy = y1 - ys[bv]
            d2 = ddx * ddx + ddy * ddy
            if d2 < s0 or d2 > b0:
                ok_b = False
                break
        if not ok_b:
            dropped_zero_step += 1
            continue

        kept_pockets.append({
            "vertex": v,
            "tau_num": tau_num,
            "step_mode": step_mode,
            "step_i": step_i,
            "ux": ux,
            "uy": uy,
            "k_cert": kc,
            "dx": dx_i,
            "dy": dy_i,
            "p0": (x0, y0),
            "p1": (x1, y1),
            "rho_lo_str": frac_to_dec_directed(rho_lo, "d", 25),
        })

    if len(kept_pockets) == 0:
        return _empty_rec("no_feasible_step", n_elig=len(elig_cands), dropped=dropped_zero_step)

    P_indep_set = {pk["vertex"] for pk in kept_pockets}
    B_verts = [v for v in range(n) if v not in P_indep_set]
    B_coords_set = {(xs[v], ys[v]) for v in B_verts}
    k_indep = len(kept_pockets)

    clause1_extreme_in_B = hull_set.issubset(set(B_verts))
    clause2_B_in_conv_E = all(is_in_conv_hull_point(xs, ys, hull_ccw, xs[v], ys[v]) for v in B_verts)
    s_B, b_B = exact_all_pairs_extrema_bigint([xs[v] for v in B_verts], [ys[v] for v in B_verts])
    clause3_B_sep_and_extrema = bool(s_B == s0 and b_B == b0)
    clause4_card_eq_n = bool(len(B_verts) + k_indep == n)

    clause5_pocket_options_valid = True
    for pk in kept_pockets:
        p0, p1 = pk["p0"], pk["p1"]
        if p0 == p1:
            clause5_pocket_options_valid = False
            break
        for opt in (p0, p1):
            if opt in B_coords_set or not is_strict_interior_point(xs, ys, hull_ccw, opt[0], opt[1]):
                clause5_pocket_options_valid = False
                break
            for bv in B_verts:
                ddx = opt[0] - xs[bv]
                ddy = opt[1] - ys[bv]
                d2 = ddx * ddx + ddy * ddy
                if d2 < s0 or d2 > b0:
                    clause5_pocket_options_valid = False
                    break
            if not clause5_pocket_options_valid:
                break
        if not clause5_pocket_options_valid:
            break

    clause6_all_cross_pairs_valid = True
    for i in range(k_indep):
        opts_i = (kept_pockets[i]["p0"], kept_pockets[i]["p1"])
        for j in range(i + 1, k_indep):
            opts_j = (kept_pockets[j]["p0"], kept_pockets[j]["p1"])
            for oi in opts_i:
                for oj in opts_j:
                    ddx = oi[0] - oj[0]
                    ddy = oi[1] - oj[1]
                    d2 = ddx * ddx + ddy * ddy
                    if d2 < s0 or d2 > b0:
                        clause6_all_cross_pairs_valid = False
                        break
                if not clause6_all_cross_pairs_valid:
                    break
            if not clause6_all_cross_pairs_valid:
                break
        if not clause6_all_cross_pairs_valid:
            break

    all_6_ok = bool(
        clause1_extreme_in_B
        and clause2_B_in_conv_E
        and clause3_B_sep_and_extrema
        and clause4_card_eq_n
        and clause5_pocket_options_valid
        and clause6_all_cross_pairs_valid
    )

    raw_quotient_if_valid = ((1 << k_indep) + aut_order_E - 1) // aut_order_E
    quotient_lb: Optional[int] = raw_quotient_if_valid if all_6_ok else None

    m_bf = min(k_indep, 5)
    bf_pockets = kept_pockets[:m_bf]
    bf_verts = [pk["vertex"] for pk in bf_pockets]
    bf_set = set(bf_verts)
    other_verts = [v for v in range(n) if v not in bf_set]
    n_bf_configs = 1 << m_bf
    bf_all_exact_ok = True
    touched_hashes: Set[str] = set()

    for mask in range(n_bf_configs):
        xs_c = list(xs)
        ys_c = list(ys)
        for bit_idx in range(m_bf):
            pk = bf_pockets[bit_idx]
            pt = pk["p1"] if ((mask >> bit_idx) & 1) else pk["p0"]
            xs_c[pk["vertex"]] = pt[0]
            ys_c[pk["vertex"]] = pt[1]
        s_new, b_new = exact_all_pairs_extrema_bigint(xs_c, ys_c)
        det2_ok = all(is_in_conv_hull_point(xs, ys, hull_ccw, xs_c[v], ys_c[v]) for v in bf_verts)
        if s_new != s0 or b_new != b0 or not det2_ok:
            bf_all_exact_ok = False
        d2_touched: List[int] = []
        for idx_a, va in enumerate(bf_verts):
            xa, ya = xs_c[va], ys_c[va]
            for vb in other_verts:
                dx = xa - xs_c[vb]
                dy = ya - ys_c[vb]
                d2_touched.append(dx * dx + dy * dy)
            for idx_b in range(idx_a + 1, m_bf):
                vb = bf_verts[idx_b]
                dx = xa - xs_c[vb]
                dy = ya - ys_c[vb]
                d2_touched.append(dx * dx + dy * dy)
        d2_touched.sort()
        h_obj = hashlib.sha256()
        for val in d2_touched:
            h_obj.update(str(val).encode("ascii"))
            h_obj.update(b",")
        touched_hashes.add(h_obj.hexdigest())

    n_unique_d2_hashes = len(touched_hashes)
    if all_6_ok and quotient_lb is not None and max(quotient_lb, n_unique_d2_hashes) >= 2:
        status = "verified"
        evidence_tag = "[V] exact near-minimiser realization of IsPocketSwitchFamily (no global-minimality claim)"
    elif all_6_ok:
        status = "quotient_lt_2"
        evidence_tag = "[V] exact near-minimiser realization of IsPocketSwitchFamily (quotient_lt_2, no global-minimality claim)"
    else:
        status = "clauses_failed"
        evidence_tag = "[E] clauses_failed (not a verified IsPocketSwitchFamily)"

    pockets_json = [
        {
            "vertex": pk["vertex"],
            "tau_num": pk["tau_num"],
            "step_mode": pk["step_mode"],
            "step_i_str": str(pk["step_i"]),
            "dx_str": str(pk["dx"]),
            "dy_str": str(pk["dy"]),
            "rho_lo_str": pk["rho_lo_str"],
        }
        for pk in kept_pockets
    ]

    return {
        "label": label,
        "n": n,
        "status": status,
        "n_hull_vertices": m_hull,
        "hull_iso_card": aut_order_E,
        "n_interior_mobile_ge_1e4": len(elig_cands),
        "k_indep": k_indep,
        "dropped_zero_step": dropped_zero_step,
        "clauses": {
            "extreme_in_B": clause1_extreme_in_B,
            "B_in_conv_E": clause2_B_in_conv_E,
            "B_sep_and_extrema_exact": clause3_B_sep_and_extrema,
            "card_eq_n": clause4_card_eq_n,
            "pocket_options_valid": clause5_pocket_options_valid,
            "all_cross_pocket_pairs_valid": clause6_all_cross_pairs_valid,
        },
        "all_6_clauses_ok": all_6_ok,
        "quotient_lb": quotient_lb,
        "raw_quotient_if_valid": raw_quotient_if_valid,
        "m_bf": m_bf,
        "n_bf_configs": n_bf_configs,
        "bf_all_exact_ok": bf_all_exact_ok,
        "n_unique_d2_hashes": n_unique_d2_hashes,
        "pockets": pockets_json,
        "B_verts": B_verts,
        "evidence_tag": evidence_tag,
    }


def compute_exploratory_k3_grains_f64(
    P_f64: np.ndarray,
    shell_verts: List[int],
    n_total: int,
    tol_unit: float = 1e-5,
    a2_err_tol: float = 1e-4,
) -> Dict[str, Any]:
    """
    Exploratory [E] K_3-grain telemetry inside shell_verts at float64 tolerance |d - 1| <= 1e-5
    (4*det^2 = 3*d^4 prohibits exact equilateral triangles in Z^2 Cartesian coordinates).
    Uses EXACT set-union cardinality len(set().union(*(tris_of_grain[j] for j in range(g))))
    so |T_1(K_0)| + |union_{j=0}^{g-1} T_1(K_j)| >= 2*n_total - 2.
    """
    sub_pts = P_f64[shell_verts]
    m_sub = len(shell_verts)
    if m_sub < 3:
        return {
            "evidence_tag": "[E] float64 approximate K_3-grain telemetry (not exact Z^2 equilateral)",
            "n_shell": m_sub,
            "n_unit_triangles_shell": 0,
            "n_raw_components": 0,
            "n_a2_grains": 0,
            "top_grain_tris": [],
            "g_cover_approx": None,
            "cover_threshold": 2 * n_total - 2,
        }

    tree = spatial.cKDTree(sub_pts)
    pairs = tree.query_pairs(r=1.0 + tol_unit, output_type="ndarray")
    adj: Dict[int, Set[int]] = {i: set() for i in range(m_sub)}
    for a_i, b_i in pairs:
        a, b = int(a_i), int(b_i)
        d = float(math.hypot(sub_pts[a, 0] - sub_pts[b, 0], sub_pts[a, 1] - sub_pts[b, 1]))
        if abs(d - 1.0) <= tol_unit:
            adj[a].add(b)
            adj[b].add(a)

    tris: List[Tuple[int, int, int]] = []
    for a in range(m_sub):
        for b in adj[a]:
            if b <= a:
                continue
            common = adj[a].intersection(adj[b])
            for c in common:
                if c > b:
                    tris.append((a, b, c))
    tris.sort()

    edge_to_tris: Dict[Tuple[int, int], List[int]] = {}
    for tid, (a, b, c) in enumerate(tris):
        for e in ((a, b), (a, c), (b, c)):
            edge_to_tris.setdefault(e, []).append(tid)

    # Connected components of edge-sharing unit triangles
    visited = [False] * len(tris)
    raw_comps: List[List[int]] = []
    for tid in range(len(tris)):
        if visited[tid]:
            continue
        comp: List[int] = []
        q = deque([tid])
        visited[tid] = True
        while q:
            cur = q.popleft()
            comp.append(cur)
            a, b, c = tris[cur]
            for e in ((a, b), (a, c), (b, c)):
                for nb in edge_to_tris[e]:
                    if not visited[nb]:
                        visited[nb] = True
                        q.append(nb)
        raw_comps.append(comp)

    def _check_a2_fit(comp_tids: List[int]) -> Tuple[bool, float, Set[int]]:
        verts_c: Set[int] = set()
        for t in comp_tids:
            verts_c.update(tris[t])
        # Anchor A_2 frame on first triangle (a0, b0, c0) with positive orientation
        a0, b0, c0 = tris[comp_tids[0]]
        o = sub_pts[a0]
        e1 = sub_pts[b0] - o
        e1 = e1 / max(float(np.linalg.norm(e1)), 1e-15)
        e2_raw = sub_pts[c0] - o
        det = float(e1[0] * e2_raw[1] - e1[1] * e2_raw[0])
        if det < 0.0:
            e2_perp = np.array([e1[1], -e1[0]], dtype=np.float64)
        else:
            e2_perp = np.array([-e1[1], e1[0]], dtype=np.float64)
        e2 = 0.5 * e1 + SQRT3_HALF * e2_perp
        # Solve [e1, e2] @ [u, v] = p - o for each vertex in component
        B_mat = np.column_stack([e1, e2])
        B_inv = np.linalg.inv(B_mat)
        max_err = 0.0
        for v in verts_c:
            uv = B_inv @ (sub_pts[v] - o)
            uv_int = np.rint(uv)
            p_lat = o + uv_int[0] * e1 + uv_int[1] * e2
            err = float(np.linalg.norm(sub_pts[v] - p_lat))
            if err > max_err:
                max_err = err
        return bool(max_err < a2_err_tol), max_err, verts_c

    a2_grains: List[Dict[str, Any]] = []
    for comp in raw_comps:
        ok_a2, max_err, vset = _check_a2_fit(comp)
        if ok_a2:
            tset = {tris[tid] for tid in comp}
            a2_grains.append({
                "n_tris": len(tset),
                "n_verts": len(vset),
                "max_a2_err": max_err,
                "tris_set": tset,
            })

    a2_grains.sort(key=lambda g_rec: (-g_rec["n_tris"], -g_rec["n_verts"], g_rec["max_a2_err"]))

    threshold = 2 * n_total - 2
    g_cover: Optional[int] = None
    if len(a2_grains) > 0:
        t0_count = a2_grains[0]["n_tris"]
        union_tris: Set[Tuple[int, int, int]] = set()
        for idx_g, g_rec in enumerate(a2_grains):
            union_tris |= g_rec["tris_set"]
            if t0_count + len(union_tris) >= threshold:
                g_cover = idx_g + 1
                break

    return {
        "evidence_tag": "[E] float64 approximate K_3-grain telemetry (not exact Z^2 equilateral)",
        "n_shell": m_sub,
        "n_unit_triangles_shell": len(tris),
        "n_raw_components": len(raw_comps),
        "n_a2_grains": len(a2_grains),
        "top_grain_tris": [g_rec["n_tris"] for g_rec in a2_grains[:10]],
        "top_grain_max_a2_err": [g_rec["max_a2_err"] for g_rec in a2_grains[:10]],
        "g_cover_approx": g_cover,
        "cover_threshold": threshold,
    }


# ---------------------------------------------------------------------------
# 9. Exploratory Midpoint Contraction [E] & Connelly Prestress / Blocking LP [E]
# ---------------------------------------------------------------------------

def single_pass_midpoint_contraction_diag(
    P_f64: np.ndarray,
    xs85: Optional[List[int]],
    ys85: Optional[List[int]],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    mid_tol_f64: float = 1e-12,
) -> Dict[str, Any]:
    """
    Single-pass non-chaining exploratory unit-pair midpoint contraction (Spec v4 §2.1.5 [E]).
    Checks BOTH x and y coordinates of exact integer midpoint condition when xs85/ys85 provided.
    """
    s_set: Set[Tuple[int, int]] = {(min(i, j), max(i, j)) for i, j in struts}
    c_set: Set[Tuple[int, int]] = {(min(i, j), max(i, j)) for i, j in cables}
    s_adj: Dict[int, List[int]] = {v: [] for v in verts}
    c_adj: Dict[int, List[int]] = {v: [] for v in verts}
    for i, j in s_set:
        s_adj[i].append(j)
        s_adj[j].append(i)
    for i, j in c_set:
        c_adj[i].append(j)
        c_adj[j].append(i)

    touched_verts: Set[int] = set()
    contracted_mids: List[int] = []
    removed_struts: Set[Tuple[int, int]] = set()
    added_virtual_struts: List[Tuple[int, int]] = []
    max_mid_err = 0.0
    all_int_mid_ok = True

    for p in sorted(verts):
        if p in touched_verts:
            continue
        if len(s_adj[p]) != 2 or len(c_adj[p]) != 0:
            continue
        q1, q2 = sorted(s_adj[p])
        if q1 in touched_verts or q2 in touched_verts:
            continue
        if (q1, q2) in s_set or (q1, q2) in c_set:
            continue
        err = float(np.linalg.norm(P_f64[q1] + P_f64[q2] - 2.0 * P_f64[p]))
        if err > mid_tol_f64:
            continue
        touched_verts.add(p)
        touched_verts.add(q1)
        touched_verts.add(q2)
        contracted_mids.append(p)
        removed_struts.add((min(p, q1), max(p, q1)))
        removed_struts.add((min(p, q2), max(p, q2)))
        added_virtual_struts.append((q1, q2))
        if err > max_mid_err:
            max_mid_err = err
        if xs85 is not None and ys85 is not None:
            ok_int = (xs85[q1] + xs85[q2] == 2 * xs85[p]) and (ys85[q1] + ys85[q2] == 2 * ys85[p])
            if not ok_int:
                all_int_mid_ok = False
        else:
            all_int_mid_ok = False

    removed_set = set(contracted_mids)
    v_red = [v for v in verts if v not in removed_set]
    s_red = sorted((s_set - removed_struts) | set(added_virtual_struts))
    c_red = sorted(c_set)

    M_red = build_unit_eq_matrix_f64(P_f64, v_red, s_red, c_red)
    if M_red.shape[0] > 0 and M_red.shape[1] > 0:
        _, s_vals, _ = np.linalg.svd(M_red.toarray(), full_matrices=True)
        rank_f64 = int(np.sum(s_vals > 1e-9 * s_vals[0])) if (len(s_vals) > 0 and s_vals[0] > 0) else 0
    else:
        rank_f64 = 0
    nullity_f64 = 2 * len(v_red) - rank_f64

    modp_red: Optional[Dict[str, Any]] = None
    if xs85 is not None and ys85 is not None and len(v_red) >= 3 and len(s_red) + len(c_red) > 0:
        modp_red = modp_rank_unrounded_m_raw(xs85, ys85, v_red, s_red, c_red)

    return {
        "evidence_tag": "[E] exploratory single-pass unit-pair midpoint contraction",
        "n_midpoints_contracted": len(contracted_mids),
        "contracted_vertices": contracted_mids,
        "max_midpoint_err_f64": max_mid_err,
        "exact_int_midpoint_ok": bool(all_int_mid_ok) if len(contracted_mids) > 0 else True,
        "n_v_contracted": len(v_red),
        "n_s_contracted": len(s_red),
        "n_c_contracted": len(c_red),
        "left_nullity_contracted_f64": int(nullity_f64),
        "modp_rank_contracted_diag": modp_red,
    }


def _solve_step3_equality_first_ipm(
    M_gn: sparse.csc_matrix, m_s: int, m_c: int
) -> Tuple[Optional[float], Optional[np.ndarray], str]:
    """
    Arm 26A Step 3 equality-first 1-solve IPM Stiemke extraction (Spec v4 §2.1.3):
      1. Attempt exact M_gn w = 0, w >= 0, sum_c w_c = 2 via highs-ipm (presolve=False, crossover=off) FIRST.
      2. ONLY if res_ex.status == 2 (infeasible), compute t_sum_gn via res1 on M_gn and solve slack IPM
         |M_gn w|_1 <= max(5 * t_sum_gn, 1e-12).
      3. Any non-infeasible failure returns (None, None, 'failed') without invoking simplex res1.
    """
    nrows, m = M_gn.shape
    if m_s == 0 or m_c == 0 or nrows == 0:
        return None, None, "failed"

    A_eq_ex = sparse.vstack([
        M_gn,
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
        return None, np.maximum(0.0, res_ex.x[:m]), "exact"

    # Only fall back to res1 + slack IPM when equality-form IPM reports infeasibility (status == 2)
    if int(getattr(res_ex, "status", -1)) != 2:
        return None, None, "failed"

    I_nr = sparse.eye(nrows, format="csc", dtype=np.float64)
    A_eq_1 = sparse.vstack([
        sparse.hstack([M_gn, -I_nr, I_nr], format="csc"),
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m + 2 * nrows),
        ),
    ], format="csc")
    b_eq_1 = np.zeros(nrows + 1, dtype=np.float64)
    b_eq_1[nrows] = 2.0
    c_1 = np.concatenate([np.zeros(m, dtype=np.float64), np.ones(2 * nrows, dtype=np.float64)])
    bounds_1 = [(0.0, None)] * (m + 2 * nrows)
    res1 = linprog_highs(
        c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=True
    )
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        res1 = linprog_highs(
            c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=False
        )
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        return None, None, "failed"
    t_sum_gn = float(np.sum(res1.x[m:]))

    slack_cap = max(5.0 * t_sum_gn, 1e-12)
    A_ub_sl = sparse.csc_matrix(
        (np.ones(2 * nrows, dtype=np.float64), (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64))),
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
        return t_sum_gn, np.maximum(0.0, res_sl.x[:m]), "slack"
    return t_sum_gn, None, "failed"


def _solve_res1_and_ipm_stress_on_graph(
    M_core: sparse.csc_matrix, m_s: int, m_c: int
) -> Tuple[Optional[float], Optional[np.ndarray], str]:
    """
    Solve fresh res1 (highs-ds) + fresh IPM interior stress (highs-ipm, run_crossover='off')
    directly on the FINAL core graph M_core (Spec v4 §2.1.6).
    """
    nrows, m = M_core.shape
    if m_s == 0 or m_c == 0 or nrows == 0:
        return None, None, "failed"

    # Step A: res1 (min sum(r+ + r-) s.t. M w - r+ + r- = 0, sum_c w_c = 2, w >= 0, r+,r- >= 0)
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
    res1 = linprog_highs(
        c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=True
    )
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        res1 = linprog_highs(
            c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=False
        )
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        return None, None, "failed"
    t_sum = float(np.sum(res1.x[m:]))

    # Step B: Attempt exact IPM M w = 0, sum_c w_c = 2, w >= 0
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

    # Fallback slack IPM: |M w|_1 <= max(5 * t_sum, 1e-12)
    slack_cap = max(5.0 * t_sum, 1e-12)
    A_ub_sl = sparse.csc_matrix(
        (np.ones(2 * nrows, dtype=np.float64), (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64))),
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
    """
    Exact edge-length-scaled Connelly stress-Laplacian Omega_omega of:
      Q_omega(v) = sum_{c=(i,j) in C} (omega_c / d_c) ||v_i - v_j||^2
                 - sum_{s=(i,j) in S} (omega_s / d_s) ||v_i - v_j||^2
    where d_e = ||p_i - p_j|| (works on both unit/diam and arbitrary abstract labelled lengths!).
    """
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


def run_connelly_prestress_diag_f64(
    P_f64: np.ndarray,
    D_f64: float,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    omega_override: Optional[np.ndarray] = None,
    allow_kick: bool = True,
    label: str = "",
) -> Dict[str, Any]:
    """
    Exploratory float64 Reduced Connelly Prestress Quadratic Form & Tensegrity2 Blocking LP [E]
    (Spec v4 §2.1.6). Uses FULL SVD on M_core, projects out centered 3D se(2), re-solves fresh
    res1 + fresh IPM stress on FINAL M_core (unless omega_override supplied for ST-4), verifies
    centered Virial rotational zero-mode residual < 1e-9, and solves blocking LP + 2nd-order
    acceleration LP when min_eig_Q_ipm <= 1e-8.
    """
    nv = len(verts)
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    M_core = build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
    U, s_vals, _Vt = np.linalg.svd(M_core.toarray(), full_matrices=True)
    rank_tol = int(np.sum(s_vals > 1e-9 * s_vals[0])) if (len(s_vals) > 0 and s_vals[0] > 0) else 0
    left_nullity_f64 = 2 * nv - rank_tol
    U_null = U[:, rank_tol:]  # shape (2*nv, left_nullity_f64)

    # Centered 3D se(2) rigid-motion basis
    P_sub = P_f64[verts]
    c_core = np.mean(P_sub, axis=0)
    B_rigid = np.zeros((2 * nv, 3), dtype=np.float64)
    for idx in range(nv):
        B_rigid[2 * idx, 0] = 1.0
        B_rigid[2 * idx + 1, 1] = 1.0
        B_rigid[2 * idx, 2] = -(P_sub[idx, 1] - c_core[1])
        B_rigid[2 * idx + 1, 2] = (P_sub[idx, 0] - c_core[0])

    # Orthonormal nonrigid flex basis B_perp in ker(M_core^T) ∩ se(2)^perp
    if left_nullity_f64 == 0:
        B_perp = np.zeros((2 * nv, 0), dtype=np.float64)
    else:
        C_proj = B_rigid.T @ U_null  # shape (3, left_nullity_f64)
        _Uc, sc, Vtc = np.linalg.svd(C_proj, full_matrices=True)
        r_rig = int(np.sum(sc > 1e-9 * sc[0])) if (len(sc) > 0 and sc[0] > 0) else 0
        # Rows r_rig: of Vtc span ker(C_proj)
        K_coeff = Vtc[r_rig:, :].T  # shape (left_nullity_f64, d_f)
        B_perp = U_null @ K_coeff
        if B_perp.shape[1] > 0:
            B_perp, _ = np.linalg.qr(B_perp)

    d_f = int(B_perp.shape[1])
    prestress_eligible = bool(d_f >= 1)
    if not prestress_eligible:
        return {
            "evidence_tag": "[E] float64 reduced Connelly prestress diagnostic",
            "prestress_eligible": False,
            "prestress_status": "skipped_zero_nonrigid_flex",
            "rank_tol_f64": rank_tol,
            "left_nullity_f64": left_nullity_f64,
            "d_f": d_f,
            "omega_core_status": "skipped",
            "virial_rot_resid": None,
            "min_eig_Q_ipm": None,
            "max_eig_Q_ipm": None,
            "n_neg_eigs_Q": None,
            "blocking_lp_status": "skipped",
            "beta_star": None,
            "accel_delta2_opt": None,
            "kick_predicted_improving": False,
            "kick_status": "skipped",
            "kick_q40": None,
        }

    if omega_override is not None:
        t_sum_core = 0.0
        omega_core = np.array(omega_override, dtype=np.float64)
        omega_core_status = "override_exact"
    else:
        t_sum_core, omega_core, omega_core_status = _solve_res1_and_ipm_stress_on_graph(M_core, m_s, m_c)

    if omega_core is None or omega_core_status == "failed":
        return {
            "evidence_tag": "[E] float64 reduced Connelly prestress diagnostic",
            "prestress_eligible": True,
            "prestress_status": "failed_omega_core",
            "rank_tol_f64": rank_tol,
            "left_nullity_f64": left_nullity_f64,
            "d_f": d_f,
            "t_sum_core": t_sum_core,
            "omega_core_status": "failed",
            "virial_rot_resid": None,
            "min_eig_Q_ipm": None,
            "max_eig_Q_ipm": None,
            "n_neg_eigs_Q": None,
            "blocking_lp_status": "skipped",
            "beta_star": None,
            "accel_delta2_opt": None,
            "kick_predicted_improving": False,
            "kick_status": "skipped",
            "kick_q40": None,
        }

    Omega_mat = _assemble_stress_laplacian_f64(P_f64, verts, struts, cables, omega_core)
    v_rot = B_rigid[:, 2]
    v_rot_norm2 = float(np.dot(v_rot, v_rot))
    q_rot = float(v_rot @ (Omega_mat @ v_rot))
    virial_rot_resid = abs(q_rot) / max(1.0, v_rot_norm2)

    H_om = B_perp.T @ Omega_mat @ B_perp
    H_om = 0.5 * (H_om + H_om.T)
    eigs, evecs = np.linalg.eigh(H_om)
    min_eig = float(eigs[0])
    max_eig = float(eigs[-1])
    n_neg = int(np.sum(eigs < -1e-9))

    blocking_lp_status = "not_needed_pos_eig"
    beta_star: Optional[float] = None
    accel_delta2_opt: Optional[float] = None
    kick_predicted_improving = False
    kick_status = "not_triggered"
    kick_q40: Optional[Dict[str, Any]] = None

    if min_eig <= 1e-8:
        v_min = B_perp @ evecs[:, 0]
        v_min = v_min / max(float(np.linalg.norm(v_min)), 1e-15)
        vmap = {v: idx for idx, v in enumerate(verts)}
        # Build Q_omega(v_min) linear functional in omega:
        #   q_coeff[s] = -||v_i - v_j||^2 / d_s,  q_coeff[c] = +||v_i - v_j||^2 / d_c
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

        # Maximize q_coeff^T omega <=> minimize (-q_coeff)^T omega s.t. M_core omega = 0, sum_c omega_c = 2, omega >= 0
        nrows = 2 * nv
        A_eq_b = sparse.vstack([
            M_core,
            sparse.csc_matrix(
                (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
                shape=(1, m),
            ),
        ], format="csc")
        b_eq_b = np.zeros(nrows + 1, dtype=np.float64)
        b_eq_b[nrows] = 2.0
        res_b = linprog_highs(
            c=-q_coeff, A_eq=A_eq_b, b_eq=b_eq_b, bounds=[(0.0, None)] * m, method="highs-ds", presolve=True
        )
        if not (res_b.success and res_b.x is not None and np.all(np.isfinite(res_b.x))):
            res_b = linprog_highs(
                c=-q_coeff, A_eq=A_eq_b, b_eq=b_eq_b, bounds=[(0.0, None)] * m, method="highs-ds", presolve=False
            )
        if res_b.success and res_b.x is not None and np.all(np.isfinite(res_b.x)):
            beta_star = float(np.dot(q_coeff, res_b.x[:m]))
            blocking_lp_status = "exact"
        else:
            # Slack fallback with t_sum_core computed on M_core
            assert t_sum_core is not None
            slack_cap = max(5.0 * t_sum_core, 1e-12)
            I_nr = sparse.eye(nrows, format="csc", dtype=np.float64)
            A_eq_bs = sparse.vstack([
                sparse.hstack([M_core, -I_nr, I_nr], format="csc"),
                sparse.csc_matrix(
                    (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
                    shape=(1, m + 2 * nrows),
                ),
            ], format="csc")
            A_ub_bs = sparse.csc_matrix(
                (np.ones(2 * nrows, dtype=np.float64), (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64))),
                shape=(1, m + 2 * nrows),
            )
            c_bs = np.concatenate([-q_coeff, np.zeros(2 * nrows, dtype=np.float64)])
            res_bs = linprog_highs(
                c=c_bs,
                A_ub=A_ub_bs,
                b_ub=np.array([slack_cap], dtype=np.float64),
                A_eq=A_eq_bs,
                b_eq=b_eq_b,
                bounds=[(0.0, None)] * (m + 2 * nrows),
                method="highs-ds",
                presolve=True,
            )
            if not (res_bs.success and res_bs.x is not None and np.all(np.isfinite(res_bs.x))):
                res_bs = linprog_highs(
                    c=c_bs,
                    A_ub=A_ub_bs,
                    b_ub=np.array([slack_cap], dtype=np.float64),
                    A_eq=A_eq_bs,
                    b_eq=b_eq_b,
                    bounds=[(0.0, None)] * (m + 2 * nrows),
                    method="highs-ds",
                    presolve=False,
                )
            if res_bs.success and res_bs.x is not None and np.all(np.isfinite(res_bs.x)):
                beta_star = float(np.dot(q_coeff, res_bs.x[:m]))
                blocking_lp_status = "slack"
            else:
                blocking_lp_status = "failed"

        if allow_kick and beta_star is not None and beta_star < -1e-7:
            # Second-order acceleration LP:
            #   min delta_2 s.t.
            #     -(<p_i - p_j, a_i - a_j>) <= ||v_i - v_j||^2          (struts)
            #     (<p_i - p_j, a_i - a_j>) - D * delta_2 <= -||v_i - v_j||^2  (cables)
            #     |a_ix|, |a_iy| <= 10.0
            a_rows: List[int] = []
            a_cols: List[int] = []
            a_vals: List[float] = []
            a_rhs: List[float] = []
            rid = 0
            for i, j in struts:
                vi, vj = vmap[i], vmap[j]
                dx = float(P_f64[i, 0] - P_f64[j, 0])
                dy = float(P_f64[i, 1] - P_f64[j, 1])
                dvx = float(v_min[2 * vi] - v_min[2 * vj])
                dvy = float(v_min[2 * vi + 1] - v_min[2 * vj + 1])
                a_rows.extend([rid, rid, rid, rid])
                a_cols.extend([2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1])
                a_vals.extend([-dx, -dy, dx, dy])
                a_rhs.append(dvx * dvx + dvy * dvy)
                rid += 1
            for i, j in cables:
                vi, vj = vmap[i], vmap[j]
                dx = float(P_f64[i, 0] - P_f64[j, 0])
                dy = float(P_f64[i, 1] - P_f64[j, 1])
                dvx = float(v_min[2 * vi] - v_min[2 * vj])
                dvy = float(v_min[2 * vi + 1] - v_min[2 * vj + 1])
                a_rows.extend([rid, rid, rid, rid, rid])
                a_cols.extend([2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1, 2 * nv])
                a_vals.extend([dx, dy, -dx, -dy, -D_f64])
                a_rhs.append(-(dvx * dvx + dvy * dvy))
                rid += 1
            A_acc = sparse.csc_matrix((a_vals, (a_rows, a_cols)), shape=(rid, 2 * nv + 1), dtype=np.float64)
            c_acc = np.zeros(2 * nv + 1, dtype=np.float64)
            c_acc[2 * nv] = 1.0
            b_acc = [(-10.0, 10.0)] * (2 * nv) + [(None, None)]
            res_acc = linprog_highs(
                c=c_acc, A_ub=A_acc, b_ub=np.array(a_rhs, dtype=np.float64), bounds=b_acc, method="highs-ds", presolve=True
            )
            if not (res_acc.success and res_acc.x is not None and np.all(np.isfinite(res_acc.x))):
                res_acc = linprog_highs(
                    c=c_acc, A_ub=A_acc, b_ub=np.array(a_rhs, dtype=np.float64), bounds=b_acc, method="highs-ds", presolve=False
                )
            if res_acc.success and res_acc.x is not None and np.all(np.isfinite(res_acc.x)):
                accel_delta2_opt = float(res_acc.x[2 * nv])
                kick_predicted_improving = bool(accel_delta2_opt < -1e-12)
                t_kick = 2e-3
                P_kick = P_f64.copy()
                a_vec = res_acc.x[: 2 * nv]
                for idx_v, v in enumerate(verts):
                    P_kick[v, 0] += t_kick * float(v_min[2 * idx_v]) + 0.5 * (t_kick ** 2) * float(a_vec[2 * idx_v])
                    P_kick[v, 1] += t_kick * float(v_min[2 * idx_v + 1]) + 0.5 * (t_kick ** 2) * float(a_vec[2 * idx_v + 1])
                opt_k = run_d2_hybrid_v2_and_monotonic_q40_polish(
                    P_kick,
                    gauge_mode="G1_pinned3dof",
                    r0=0.02,
                    r_max=0.15,
                    max_iter=120,
                    polish_iters=60,
                    compute_fourier=False,
                    label=f"kick_{label}",
                )
                if opt_k["exact_valid"]:
                    kick_status = "ok"
                    kick_q40 = {
                        "c_lo_str": opt_k["oracle_q40"]["c_lo_str"],
                        "c_hi_str": opt_k["oracle_q40"]["c_hi_str"],
                        "c_lo_f64": opt_k["oracle_q40"]["c_lo_f64"],
                        "c_hi_f64": opt_k["oracle_q40"]["c_hi_f64"],
                        "stop_reason": opt_k["stop_reason"],
                        "eligible": opt_k["eligible"],
                    }
                else:
                    kick_status = "kick_sltp_failed"
            else:
                kick_status = "accel_lp_infeasible"

    return {
        "evidence_tag": "[E] float64 reduced Connelly prestress diagnostic",
        "prestress_eligible": True,
        "prestress_status": "ok" if virial_rot_resid < 1e-9 else "virial_resid_high",
        "rank_tol_f64": rank_tol,
        "left_nullity_f64": left_nullity_f64,
        "d_f": d_f,
        "t_sum_core": t_sum_core,
        "omega_core_status": omega_core_status,
        "virial_rot_resid": virial_rot_resid,
        "min_eig_Q_ipm": min_eig,
        "max_eig_Q_ipm": max_eig,
        "n_neg_eigs_Q": n_neg,
        "blocking_lp_status": blocking_lp_status,
        "beta_star": beta_star,
        "accel_delta2_opt": accel_delta2_opt,
        "kick_predicted_improving": kick_predicted_improving,
        "kick_status": kick_status,
        "kick_q40": kick_q40,
    }



# ---------------------------------------------------------------------------
# 10. Arm 26A — Compound Catch-22-Free Multi-Scale Post-GN Stiemke Core (Spec v4 §2.1)
# ---------------------------------------------------------------------------

def _step1_multiscale_res2_pool(P_f64: np.ndarray, D_f64: float) -> Dict[str, Any]:
    """
    Spec v4 §2.1.1: Multi-scale res2 support union S_ms on pool(1e-6) (zero 2e-7 truncation).
      - Step 1a: res1 (highs-ds, primal_feasibility_tolerance=1e-9) -> t_sum
      - Step 1b: 4 highs-ipm solves (run_crossover='off', ipm_opt_tol=1e-12):
          3 capped solves u_cap in {1e-2, 1e-5, 1e-8} + 1 analytic-center solve (min 0)
      - w_ms(e) = max_{successful solves} w_e; S_ms = {e : w_ms(e) >= 1e-9}
    """
    n = len(P_f64)
    tree = spatial.cKDTree(P_f64)
    raw_s = tree.query_pairs(r=1.0 + 1e-6, output_type="ndarray")
    struts = sorted((int(min(a, b)), int(max(a, b))) for a, b in raw_s)
    raw_c = _build_cable_pairs_window(P_f64, D_f64, 1e-6)
    cables = sorted((int(min(a, b)), int(max(a, b))) for a, b in raw_c)
    if len(struts) == 0 or len(cables) == 0:
        return {"ok": False, "reason": "step1_pool_empty", "n_pool_s": len(struts), "n_pool_c": len(cables)}

    v_pool = sorted({v for e in struts + cables for v in e})
    if len(v_pool) < 3:
        return {"ok": False, "reason": "step1_pool_lt3", "n_pool_s": len(struts), "n_pool_c": len(cables)}

    M = build_unit_eq_matrix_f64(P_f64, v_pool, struts, cables)
    nrows, m = M.shape
    m_s, m_c = len(struts), len(cables)

    # Step 1a: res1 (min sum(r+ + r-) s.t. M w - r+ + r- = 0, sum_c w_c = 2, w,r+,r- >= 0)
    I_nr = sparse.eye(nrows, format="csc", dtype=np.float64)
    A_eq_1 = sparse.vstack([
        sparse.hstack([M, -I_nr, I_nr], format="csc"),
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m + 2 * nrows),
        ),
    ], format="csc")
    b_eq_1 = np.zeros(nrows + 1, dtype=np.float64)
    b_eq_1[nrows] = 2.0
    c_1 = np.concatenate([np.zeros(m, dtype=np.float64), np.ones(2 * nrows, dtype=np.float64)])
    bounds_1 = [(0.0, None)] * (m + 2 * nrows)

    res1 = linprog_highs(
        c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=True, time_limit=30.0
    )
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        res1 = linprog_highs(
            c=c_1, A_eq=A_eq_1, b_eq=b_eq_1, bounds=bounds_1, method="highs-ds", presolve=False, time_limit=30.0
        )
    if not (res1.success and res1.x is not None and np.all(np.isfinite(res1.x))):
        return {"ok": False, "reason": "step1_res1_failed", "n_pool_s": m_s, "n_pool_c": m_c}

    t_sum = float(np.sum(res1.x[m:]))
    slack_cap = max(5.0 * t_sum, 1e-9)

    # Step 1b: 3 capped IPM solves (u_cap in {1e-2, 1e-5, 1e-8}) + 1 analytic-center solve
    w_ms = np.zeros(m, dtype=np.float64)
    n_ipm_ok = 0
    solve_logs: List[Dict[str, Any]] = []

    # Capped solves: variables [w (m), r+ (nrows), r- (nrows), u (m)]
    n_var_cap = 2 * m + 2 * nrows
    Z_eq_u = sparse.csc_matrix((nrows + 1, m), dtype=np.float64)
    A_eq_cap = sparse.hstack([A_eq_1, Z_eq_u], format="csc")

    I_m = sparse.eye(m, format="csc", dtype=np.float64)
    Z_ub_r = sparse.csc_matrix((m, 2 * nrows), dtype=np.float64)
    A_ub_u_le_w = sparse.hstack([-I_m, Z_ub_r, I_m], format="csc")
    A_ub_sl_cap = sparse.csc_matrix(
        (np.ones(2 * nrows, dtype=np.float64), (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64))),
        shape=(1, n_var_cap),
    )
    A_ub_cap = sparse.vstack([A_ub_u_le_w, A_ub_sl_cap], format="csc")
    b_ub_cap = np.zeros(m + 1, dtype=np.float64)
    b_ub_cap[m] = slack_cap
    c_cap = np.concatenate([np.zeros(m + 2 * nrows, dtype=np.float64), -np.ones(m, dtype=np.float64)])

    for u_cap in (1e-2, 1e-5, 1e-8):
        bnds = [(0.0, None)] * (m + 2 * nrows) + [(0.0, float(u_cap))] * m
        res_c = linprog_highs(
            c=c_cap,
            A_ub=A_ub_cap,
            b_ub=b_ub_cap,
            A_eq=A_eq_cap,
            b_eq=b_eq_1,
            bounds=bnds,
            method="highs-ipm",
            presolve=False,
            ipm_optimality_tolerance=1e-12,
            disable_crossover=True,
            time_limit=45.0,
        )
        ok_c = bool(res_c.success and res_c.x is not None and np.all(np.isfinite(res_c.x)))
        co_nit = int(res_c.crossover_nit) if hasattr(res_c, "crossover_nit") and res_c.crossover_nit is not None else None
        if ok_c:
            w_c = np.maximum(0.0, res_c.x[:m])
            w_ms = np.maximum(w_ms, w_c)
            n_ipm_ok += 1
        solve_logs.append({"mode": f"cap_{u_cap:g}", "ok": ok_c, "crossover_nit": co_nit})

    # Analytic center solve: min 0 under identical equilibrium & slack constraints
    A_ub_ac = sparse.csc_matrix(
        (np.ones(2 * nrows, dtype=np.float64), (np.zeros(2 * nrows, dtype=np.int64), np.arange(m, m + 2 * nrows, dtype=np.int64))),
        shape=(1, m + 2 * nrows),
    )
    res_ac = linprog_highs(
        c=np.zeros(m + 2 * nrows, dtype=np.float64),
        A_ub=A_ub_ac,
        b_ub=np.array([slack_cap], dtype=np.float64),
        A_eq=A_eq_1,
        b_eq=b_eq_1,
        bounds=bounds_1,
        method="highs-ipm",
        presolve=False,
        ipm_optimality_tolerance=1e-12,
        disable_crossover=True,
        time_limit=45.0,
    )
    ok_ac = bool(res_ac.success and res_ac.x is not None and np.all(np.isfinite(res_ac.x)))
    co_nit_ac = int(res_ac.crossover_nit) if hasattr(res_ac, "crossover_nit") and res_ac.crossover_nit is not None else None
    if ok_ac:
        w_ac = np.maximum(0.0, res_ac.x[:m])
        w_ms = np.maximum(w_ms, w_ac)
        n_ipm_ok += 1
    solve_logs.append({"mode": "analytic_center", "ok": ok_ac, "crossover_nit": co_nit_ac})

    if n_ipm_ok == 0:
        return {"ok": False, "reason": "step1_ms_empty", "t_sum": t_sum, "solve_logs": solve_logs}

    s_ms: List[Tuple[int, int]] = []
    c_ms: List[Tuple[int, int]] = []
    w_ms_map: Dict[Tuple[str, int, int], float] = {}
    for idx_s, e in enumerate(struts):
        wv = float(w_ms[idx_s])
        if wv >= 1e-9:
            s_ms.append(e)
            w_ms_map[("s", e[0], e[1])] = wv
    for idx_c, e in enumerate(cables):
        wv = float(w_ms[m_s + idx_c])
        if wv >= 1e-9:
            c_ms.append(e)
            w_ms_map[("c", e[0], e[1])] = wv

    v_ms = sorted({v for e in s_ms + c_ms for v in e})
    if len(v_ms) < 3 or len(s_ms) == 0 or len(c_ms) == 0:
        return {"ok": False, "reason": "step1_ms_empty", "t_sum": t_sum, "solve_logs": solve_logs}

    laman_surplus = (len(s_ms) + len(c_ms)) - (2 * len(v_ms) - 3)
    return {
        "ok": True,
        "reason": "ok",
        "t_sum": t_sum,
        "n_pool_s": m_s,
        "n_pool_c": m_c,
        "n_ipm_ok": n_ipm_ok,
        "solve_logs": solve_logs,
        "v_ms": v_ms,
        "s_ms": s_ms,
        "c_ms": c_ms,
        "w_ms_map": w_ms_map,
        "laman_surplus_pre_gn": int(laman_surplus),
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
    Stall-free unit-normalized primal confirm loop (Spec v4 §2.1.3):
      max sum_e z_e s.t. v in [-1,1]^{2|V|}, 0 <= z_e <= 1, -M^T v + z <= 0
      Cascade: highs-ds(presolve=True) -> highs-ds(presolve=False) -> highs-ipm(presolve=False, crossover=off).
      If max_z <= z_confirm_tol: terminate with confirm_status = 'ok_below_1e7'.
      Else drop all edges with z_e > z_drop and repeat up to max_passes.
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
        if len(verts) < 3 or len(struts) == 0 or len(cables) == 0:
            return {
                "ok": False,
                "confirm_status": "failed_eplus_empty",
                "passes": p_idx - 1,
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
                "v_core": [],
                "s_core": [],
                "c_core": [],
            }

        M = build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
        nrows, m = M.shape
        m_s = len(struts)
        # -M^T v + I z <= 0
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
                "n_v_init": n_v_init,
                "n_s_init": n_s_init,
                "n_c_init": n_c_init,
                "n_v_out": len(verts),
                "n_s_out": len(struts),
                "n_c_out": len(cables),
                "n_dropped_struts": total_dropped_s,
                "n_dropped_cables": total_dropped_c,
                "method_used": last_method,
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

        new_struts: List[Tuple[int, int]] = []
        for idx_s, e in enumerate(struts):
            if float(z_vec[idx_s]) > z_drop:
                total_dropped_s += 1
            else:
                new_struts.append(e)
        new_cables: List[Tuple[int, int]] = []
        for idx_c, e in enumerate(cables):
            if float(z_vec[m_s + idx_c]) > z_drop:
                total_dropped_c += 1
            else:
                new_cables.append(e)

        if len(new_struts) == len(struts) and len(new_cables) == len(cables):
            # Impossible when z_drop == z_confirm_tol, defensive guard
            return {
                "ok": False,
                "confirm_status": "failed_eplus_cap",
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
        "n_v_init": n_v_init,
        "n_s_init": n_s_init,
        "n_c_init": n_c_init,
        "n_v_out": len(verts),
        "n_s_out": len(struts),
        "n_c_out": len(cables),
        "n_dropped_struts": total_dropped_s,
        "n_dropped_cables": total_dropped_c,
        "method_used": last_method,
        "v_core": [],
        "s_core": [],
        "c_core": [],
    }


def _solve_step4_uncapped_interior_stress_f64(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> Optional[np.ndarray]:
    """
    Step-4 uncapped interior self-stress LP (highs-ipm, run_crossover='off') seeking strictly positive
    self-stress omega > 0 with M omega = 0 and sum_c omega_c = 2.
    """
    M = build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
    nrows, m = M.shape
    m_s, m_c = len(struts), len(cables)
    if m_s == 0 or m_c == 0:
        return None
    A_eq = sparse.vstack([
        M,
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m),
        ),
    ], format="csc")
    b_eq = np.zeros(nrows + 1, dtype=np.float64)
    b_eq[nrows] = 2.0

    # First: analytic center (min 0) with highs-ipm crossover off
    res_ac = linprog_highs(
        c=np.zeros(m, dtype=np.float64),
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=[(0.0, None)] * m,
        method="highs-ipm",
        presolve=False,
        ipm_optimality_tolerance=1e-12,
        disable_crossover=True,
        time_limit=45.0,
    )
    if res_ac.success and res_ac.x is not None and np.all(np.isfinite(res_ac.x)):
        w_ac = np.maximum(0.0, res_ac.x[:m])
        if float(np.min(w_ac)) > 1e-12:
            return w_ac

    # Second: max-min t s.t. w_e >= t, M w = 0, sum_c w_c = 2
    A_eq_t = sparse.hstack([A_eq, sparse.csc_matrix((nrows + 1, 1), dtype=np.float64)], format="csc")
    A_ub_t = sparse.hstack([-sparse.eye(m, format="csc", dtype=np.float64), sparse.csc_matrix(np.ones((m, 1), dtype=np.float64))], format="csc")
    c_t = np.zeros(m + 1, dtype=np.float64)
    c_t[m] = -1.0
    res_t = linprog_highs(
        c=c_t,
        A_ub=A_ub_t,
        b_ub=np.zeros(m, dtype=np.float64),
        A_eq=A_eq_t,
        b_eq=b_eq,
        bounds=[(0.0, None)] * (m + 1),
        method="highs-ipm",
        presolve=False,
        ipm_optimality_tolerance=1e-12,
        disable_crossover=True,
        time_limit=45.0,
    )
    if res_t.success and res_t.x is not None and np.all(np.isfinite(res_t.x)):
        w_t = np.maximum(0.0, res_t.x[:m])
        if float(np.min(w_t)) > 1e-12:
            return w_t

    # Fallback: slack IPM from _solve_res1_and_ipm_stress_on_graph
    _ts, w_sl, st_sl = _solve_res1_and_ipm_stress_on_graph(M, m_s, m_c)
    if w_sl is not None and st_sl != "failed" and float(np.min(w_sl)) > 1e-12:
        return w_sl
    return None


def _nudge_outside_core_120d(
    P_mp_in: List[Tuple[Any, Any]],
    D_mp: Any,
    P_pol_f64_in: np.ndarray,
    R_core: List[int],
) -> Tuple[List[Tuple[Any, Any]], np.ndarray, str]:
    """
    Step-5 120-digit midpoint + exact chord-perpendicular nudge + joint LP on R_core.
    """
    P_mp = list(P_mp_in)
    P_pol_f64 = P_pol_f64_in.copy()
    if len(R_core) == 0:
        return P_mp, P_pol_f64, "skipped_empty_R"

    n = len(P_mp)
    D_pol_f64 = float(D_mp)
    D2_pol = D_pol_f64 * D_pol_f64

    def _vertex_margin_mp(p_idx: int, px: Any, py: Any, P_list: List[Tuple[Any, Any]], D2_val: Any) -> Any:
        min_m = mp.mpf("1e9")
        for q in range(n):
            if q == p_idx:
                continue
            dx = px - P_list[q][0]
            dy = py - P_list[q][1]
            d2 = dx * dx + dy * dy
            ms = d2 - mp.mpf(1)
            mc = D2_val - d2
            mv = ms if ms < mc else mc
            if mv < min_m:
                min_m = mv
        return min_m

    nudged_any = False
    with mp.workdps(120):
        D2_mp = D_mp * D_mp
        midpoint_d2_thresh = (mp.mpf(2) - mp.mpf("1e-9")) ** 2
        for r_v in R_core:
            cur_m = _vertex_margin_mp(r_v, P_mp[r_v][0], P_mp[r_v][1], P_mp, D2_mp)
            if cur_m > mp.mpf("1e-11"):
                continue
            pr = P_pol_f64[r_v]
            rays_r: List[Tuple[float, int, np.ndarray, str]] = []
            for q in range(n):
                if q == r_v:
                    continue
                diff = pr - P_pol_f64[q]
                dq = float(math.hypot(diff[0], diff[1]))
                if dq <= 1.0 + 1e-5:
                    rays_r.append((math.atan2(float(diff[1]), float(diff[0])), q, diff / max(dq, 1e-12), "s"))
                elif dq >= D_pol_f64 - 1e-5:
                    rays_r.append((math.atan2(float(-diff[1]), float(-diff[0])), q, -diff / max(dq, 1e-12), "c"))
            cand_start_dirs: List[Tuple[Tuple[Any, Any], List[Tuple[Any, Any]]]] = []
            esc_dirs: List[Tuple[Any, Any]] = []
            if len(rays_r) == 0:
                esc_dirs = [(mp.mpf(1), mp.mpf(0)), (mp.mpf(-1), mp.mpf(0)), (mp.mpf(0), mp.mpf(1)), (mp.mpf(0), mp.mpf(-1))]
            elif len(rays_r) == 1:
                u = rays_r[0][2]
                esc_dirs = [(mp.mpf(float(u[0])), mp.mpf(float(u[1])))]
            else:
                rays_r.sort(key=lambda t: (t[0], t[1]))
                best_g = -1.0
                best_i = 0
                for k in range(len(rays_r)):
                    a0 = rays_r[k][0]
                    a1 = rays_r[k + 1][0] if k + 1 < len(rays_r) else rays_r[0][0] + 2.0 * math.pi
                    if a1 - a0 > best_g:
                        best_g = a1 - a0
                        best_i = k
                j_next = (best_i + 1) % len(rays_r)
                if abs(best_g - math.pi) <= 1e-2:
                    qa, qb = rays_r[best_i][1], rays_r[j_next][1]
                    if rays_r[best_i][3] == "s" and rays_r[j_next][3] == "s":
                        cdx = P_mp[qb][0] - P_mp[qa][0]
                        cdy = P_mp[qb][1] - P_mp[qa][1]
                        dqab2 = cdx * cdx + cdy * cdy
                        if dqab2 >= midpoint_d2_thresh:
                            clen = mp.sqrt(dqab2)
                            chord_perps = [(-cdy / clen, cdx / clen), (cdy / clen, -cdx / clen)]
                            cand_start_dirs.append((
                                ((P_mp[qa][0] + P_mp[qb][0]) / mp.mpf(2), (P_mp[qa][1] + P_mp[qb][1]) / mp.mpf(2)),
                                chord_perps,
                            ))
                    u_ref = rays_r[best_i][2]
                    esc_dirs = [
                        (mp.mpf(-float(u_ref[1])), mp.mpf(float(u_ref[0]))),
                        (mp.mpf(float(u_ref[1])), mp.mpf(-float(u_ref[0]))),
                    ]
                elif best_g > math.pi - 1e-2:
                    th_esc = rays_r[best_i][0] + 0.5 * best_g + math.pi
                    esc_dirs = [(mp.mpf(math.cos(th_esc)), mp.mpf(math.sin(th_esc)))]
            cand_start_dirs.append(((P_mp[r_v][0], P_mp[r_v][1]), esc_dirs))
            best_pos = (P_mp[r_v][0], P_mp[r_v][1])
            best_m = cur_m
            for (sx, sy), dirs_for_s in cand_start_dirs:
                m_base = _vertex_margin_mp(r_v, sx, sy, P_mp, D2_mp)
                if m_base > best_m:
                    best_m = m_base
                    best_pos = (sx, sy)
                for ux, uy in dirs_for_s:
                    for tau in (1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 1e-6):
                        nx = sx + mp.mpf(tau) * ux
                        ny = sy + mp.mpf(tau) * uy
                        mv = _vertex_margin_mp(r_v, nx, ny, P_mp, D2_mp)
                        if mv > best_m:
                            best_m = mv
                            best_pos = (nx, ny)
                        if best_m > mp.mpf("1e-10"):
                            break
                    if best_m > mp.mpf("1e-10"):
                        break
                if best_m > mp.mpf("1e-10"):
                    break
            if best_m > cur_m:
                P_mp[r_v] = best_pos
                P_pol_f64[r_v, 0] = float(best_pos[0])
                P_pol_f64[r_v, 1] = float(best_pos[1])
                nudged_any = True

    rmap = {r_v: idx for idx, r_v in enumerate(R_core)}
    nr = len(R_core)

    def _noncore_margin(P_arr: np.ndarray) -> float:
        min_s_m = 1e9
        min_c_m = 1e9
        for r_v in R_core:
            diff = P_arr - P_arr[r_v]
            d2 = np.sum(diff * diff, axis=1)
            d2[r_v] = 1e9
            ms = float(np.min(d2)) - 1.0
            d2[r_v] = 0.0
            mc = D2_pol - float(np.max(d2))
            if ms < min_s_m:
                min_s_m = ms
            if mc < min_c_m:
                min_c_m = mc
        return min(min_s_m, min_c_m)

    cur_margin = _noncore_margin(P_pol_f64)
    rattler_lp_status = (
        "nudged_clear" if (nudged_any and cur_margin > 1e-12) else (
            "already_clear" if cur_margin > 1e-12 else ("nudged" if nudged_any else "unchanged")
        )
    )
    for b_iter in (1e-5, 1e-7, 1e-9):
        if cur_margin > 1e-12:
            break
        rows_r: List[int] = []
        cols_r: List[int] = []
        vals_r: List[float] = []
        b_r: List[float] = []
        row_id = 0
        for idx_a, r_v in enumerate(R_core):
            diff = P_pol_f64[r_v] - P_pol_f64
            dist_v = np.hypot(diff[:, 0], diff[:, 1])
            for q in range(n):
                if q == r_v or (q in rmap and q < r_v):
                    continue
                dq = float(dist_v[q])
                d2q = dq * dq
                dx, dy = float(diff[q, 0]), float(diff[q, 1])
                if dq <= 1.0 + 1e-3:
                    rows_r.extend([row_id, row_id, row_id])
                    cols_r.extend([2 * idx_a, 2 * idx_a + 1, 2 * nr])
                    vals_r.extend([-2.0 * dx, -2.0 * dy, 1.0])
                    if q in rmap:
                        idx_b = rmap[q]
                        rows_r.extend([row_id, row_id])
                        cols_r.extend([2 * idx_b, 2 * idx_b + 1])
                        vals_r.extend([2.0 * dx, 2.0 * dy])
                    b_r.append(d2q - 1.0)
                    row_id += 1
                elif dq >= D_pol_f64 - 1e-2:
                    rows_r.extend([row_id, row_id, row_id])
                    cols_r.extend([2 * idx_a, 2 * idx_a + 1, 2 * nr])
                    vals_r.extend([2.0 * dx, 2.0 * dy, 1.0])
                    if q in rmap:
                        idx_b = rmap[q]
                        rows_r.extend([row_id, row_id])
                        cols_r.extend([2 * idx_b, 2 * idx_b + 1])
                        vals_r.extend([-2.0 * dx, -2.0 * dy])
                    b_r.append(D2_pol - d2q - 8.0 * b_iter * b_iter)
                    row_id += 1
        if row_id == 0:
            break
        A_rlp = sparse.csc_matrix((vals_r, (rows_r, cols_r)), shape=(row_id, 2 * nr + 1), dtype=np.float64)
        c_rlp = np.zeros(2 * nr + 1, dtype=np.float64)
        c_rlp[2 * nr] = -1.0
        bounds_r = [(-b_iter, b_iter)] * (2 * nr) + [(None, 1.0)]
        res_r = linprog_highs(c=c_rlp, A_ub=A_rlp, b_ub=np.array(b_r, dtype=np.float64), bounds=bounds_r)
        if res_r.success and res_r.x is not None and np.all(np.isfinite(res_r.x)):
            dR = res_r.x[: 2 * nr].reshape(nr, 2)
            P_try = P_pol_f64.copy()
            for idx_a, r_v in enumerate(R_core):
                P_try[r_v] += dR[idx_a]
            new_margin = _noncore_margin(P_try)
            if new_margin > cur_margin:
                P_pol_f64 = P_try
                cur_margin = new_margin
                with mp.workdps(120):
                    for idx_a, r_v in enumerate(R_core):
                        P_mp[r_v] = (
                            P_mp[r_v][0] + mp.mpf(float(dR[idx_a, 0])),
                            P_mp[r_v][1] + mp.mpf(float(dR[idx_a, 1])),
                        )
                rattler_lp_status = "improved"

    return P_mp, P_pol_f64, rattler_lp_status


def certify_stage2_c26(
    xs_in: List[int],
    ys_in: List[int],
    oracle_in: Dict[str, Any],
    run_label: str,
    allow_kick: bool = True,
) -> Dict[str, Any]:
    """
    Arm 26A Compound Catch-22-Free Multi-Scale Post-GN Stiemke Core Certification
    + Exploratory Midpoint Contraction [E] + Exploratory Connelly Prestress Diag [E] (Spec v4 §2.1).
    """
    t0 = time.perf_counter()
    n = len(xs_in)
    assert_not_n_confirm(n, f"stage2_c26:{run_label}")
    s0 = int(oracle_in["min_d2_int"])
    b0 = int(oracle_in["max_d2_int"])
    P0_f64 = ints_to_norm_f64(xs_in, ys_in, s0)
    D0_f64 = float(oracle_in["D_lo_f64"])

    with mp.workdps(120):
        inv_sqrt_s0 = mp.mpf(1) / mp.sqrt(mp.mpf(s0))
        P0_mp = [(mp.mpf(xs_in[i]) * inv_sqrt_s0, mp.mpf(ys_in[i]) * inv_sqrt_s0) for i in range(n)]
        D0_mp = mp.sqrt(mp.mpf(b0) / mp.mpf(s0))

    st1 = _step1_multiscale_res2_pool(P0_f64, D0_f64)
    laman_surplus_pre_gn: Optional[int] = st1.get("laman_surplus_pre_gn")
    gn_info: Dict[str, Any] = {"attempted": False, "converged": False, "gn_drops": 0, "gn_max_res_str": None, "gn_max_res_lt_1e70": False}
    ipm_mode = "not_reached"
    confirm_info: Dict[str, Any] = {"confirm_status": "not_reached", "passes": 0, "max_z_first": None, "max_z_final": None}
    aug_info: Dict[str, Any] = {"aug_status": "not_reached", "n_tight_found": 0, "n_aug_added": 0}
    modp_rank_cand: Optional[int] = None
    modp_rank_nv_cand: Optional[int] = None

    v_core_cur: List[int] = []
    s_core_cur: List[Tuple[int, int]] = []
    c_core_cur: List[Tuple[int, int]] = []
    P_core_f64_cur: np.ndarray = P0_f64
    D_core_f64_cur: float = D0_f64

    def _finish_branch_ia(reason: str, diag: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        with mp.workdps(120):
            xs85_b = [int(mp.nint(P0_mp[i][0] * Q85)) for i in range(n)]
            ys85_b = [int(mp.nint(P0_mp[i][1] * Q85)) for i in range(n)]
        or85_b = eval_exact_oracle_from_ints(xs85_b, ys85_b, Q85)
        if or85_b["exact_valid"]:
            ret_d = max(
                or85_b["c_hi_frac"] - oracle_in["c_lo_frac"],
                oracle_in["c_hi_frac"] - or85_b["c_lo_frac"],
            )
            or85_ok = bool(ret_d <= Fraction(1, 10**7))
        else:
            ret_d = Fraction(999)
            or85_ok = False

        probe_ia = sorted(set(range(n)) - set(v_core_cur)) if len(v_core_cur) > 0 else []
        if or85_ok:
            st7_b = step7_certify_rho_indiv(
                xs85_b, ys85_b, int(or85_b["min_d2_int"]), int(or85_b["max_d2_int"]), probe_ia
            )
        else:
            st7_b = {
                "step7_status": "failed_step7",
                "n_outside_core": len(probe_ia),
                "n_certified_mobile": 0,
                "max_rho_lo_frac": Fraction(0),
                "max_rho_hi_frac": Fraction(0),
                "max_rho_lo_str": "0",
                "max_rho_hi_str": "0",
                "witnesses": [],
            }

        contracted_diag: Optional[Dict[str, Any]] = None
        prestress_diag: Dict[str, Any] = {
            "evidence_tag": "[E] float64 reduced Connelly prestress diagnostic",
            "prestress_eligible": False,
            "prestress_status": "skipped_confirm_not_ok",
            "d_f": 0,
            "omega_core_status": "skipped",
            "virial_rot_resid": None,
            "min_eig_Q_ipm": None,
            "max_eig_Q_ipm": None,
            "n_neg_eigs_Q": None,
            "blocking_lp_status": "skipped",
            "beta_star": None,
            "accel_delta2_opt": None,
            "kick_predicted_improving": False,
            "kick_status": "skipped",
            "kick_q40": None,
        }
        if confirm_info.get("confirm_status") == "ok_below_1e7" and len(v_core_cur) >= 3:
            contracted_diag = single_pass_midpoint_contraction_diag(
                P_core_f64_cur, xs85_b if or85_ok else None, ys85_b if or85_ok else None,
                v_core_cur, s_core_cur, c_core_cur,
            )
            prestress_diag = run_connelly_prestress_diag_f64(
                P_core_f64_cur, D_core_f64_cur, v_core_cur, s_core_cur, c_core_cur,
                allow_kick=allow_kick, label=run_label,
            )

        return {
            "run_label": run_label,
            "n": n,
            "step6_status": "unverified_arch_or_rank_def",
            "core_kind": "second_order_arch_or_rank_deficient",
            "branch_ia_reason": reason,
            "oracle85_valid": or85_ok,
            "step7_status": st7_b["step7_status"],
            "n_v_core": len(v_core_cur),
            "n_s_core": len(s_core_cur),
            "n_c_core": len(c_core_cur),
            "n_outside_core": len(probe_ia),
            "n_certified_mobile": st7_b["n_certified_mobile"],
            "laman_surplus_pre_gn": laman_surplus_pre_gn,
            "step1_t_sum": st1.get("t_sum"),
            "step1_n_ipm_ok": st1.get("n_ipm_ok", 0),
            "step1_solve_logs": st1.get("solve_logs", []),
            "gn_info": gn_info,
            "ipm_mode": ipm_mode,
            "confirm_info": confirm_info,
            "aug_info": aug_info,
            "modp_rank_cand": modp_rank_cand,
            "modp_rank_nv_cand": modp_rank_nv_cand,
            "retention_drift_str": frac_to_dec_directed(ret_d, "u", 20),
            "labelled_eplus_empty_V": False,
            "first_order_rigid_core_algebraic_E_hp": False,
            "contracted_core_diag": contracted_diag,
            "prestress_diag": prestress_diag,
            "branch_ia_diag": diag,
            "step7": st7_b,
            "oracle_q85": or85_b,
            "v_core": list(v_core_cur),
            "xs85": xs85_b,
            "ys85": ys85_b,
            "cert_payload": {
                "Q": "1e85",
                "n": n,
                "core_kind": "second_order_arch_or_rank_deficient",
                "xs_int_str": [str(x) for x in xs85_b],
                "ys_int_str": [str(y) for y in ys85_b],
                "min_d2_int_str": or85_b.get("min_d2_int_str", "0"),
                "max_d2_int_str": or85_b.get("max_d2_int_str", "0"),
                "v_core": list(v_core_cur),
                "struts_core": [[int(i), int(j)] for i, j in s_core_cur],
                "cables_core": [[int(i), int(j)] for i, j in c_core_cur],
                "branch_ia_mobility_probe_set": probe_ia,
            },
            "elapsed_sec": float(time.perf_counter() - t0),
        }

    if not st1.get("ok"):
        return _finish_branch_ia(str(st1.get("reason", "step1_failed")))

    # Step 2: 100-digit Chord-GN BEFORE strict E+ stripping (max_drops=45)
    v_gn = list(st1["v_ms"])
    s_gn = list(st1["s_ms"])
    c_gn = list(st1["c_ms"])
    w_ms_map = st1["w_ms_map"]

    gn_drops = 0
    gn = _chord_gn_polish_100d(P0_mp, D0_mp, v_gn, s_gn, c_gn, max_steps=18)
    while not gn["converged"] and gn_drops < 45:
        m_s_cur = len(s_gn)
        drop_cands: List[Tuple[float, float, str, int, int, int]] = []
        for idx_s, e in enumerate(s_gn):
            rf = float(gn["edge_res"][idx_s])
            if rf > 1e-50:
                drop_cands.append((w_ms_map.get(("s", e[0], e[1]), 0.0), -rf, "s", e[0], e[1], idx_s))
        for idx_c, e in enumerate(c_gn):
            rf = float(gn["edge_res"][m_s_cur + idx_c])
            if rf > 1e-50:
                drop_cands.append((w_ms_map.get(("c", e[0], e[1]), 0.0), -rf, "c", e[0], e[1], idx_c))
        if not drop_cands:
            break
        drop_cands.sort(key=lambda t: (t[0], t[1], t[2], t[3], t[4]))
        _wm, _nrf, dk, _ei, _ej, didx = drop_cands[0]
        if dk == "s":
            s_gn.pop(didx)
        else:
            c_gn.pop(didx)
        gn_drops += 1
        v_gn = sorted({v for e in s_gn + c_gn for v in e})
        if len(v_gn) < 3 or len(s_gn) == 0 or len(c_gn) == 0:
            break
        gn = _chord_gn_polish_100d(P0_mp, D0_mp, v_gn, s_gn, c_gn, max_steps=18)

    with mp.workdps(120):
        gn_lt_70 = bool(gn["max_res"] < mp.mpf("1e-70"))
    gn_info = {
        "attempted": True,
        "converged": bool(gn["converged"] and gn_lt_70 and len(v_gn) >= 3 and len(s_gn) > 0 and len(c_gn) > 0),
        "gn_drops": gn_drops,
        "gn_max_res_str": str(gn["max_res"]),
        "gn_max_res_lt_1e70": gn_lt_70,
        "n_v_gn": len(v_gn),
        "n_s_gn": len(s_gn),
        "n_c_gn": len(c_gn),
    }
    if not gn_info["converged"]:
        return _finish_branch_ia("gn_pre_strip_failed", {"gn_max_res": str(gn["max_res"]), "gn_drops": gn_drops})

    P_gn_mp = gn["P_mp"]
    D_gn_mp = gn["D_mp"]
    P_gn_f64 = np.array([[float(P_gn_mp[i][0]), float(P_gn_mp[i][1])] for i in range(n)], dtype=np.float64)
    D_gn_f64 = float(D_gn_mp)

    # Step 3: 1-solve equality-first IPM Stiemke candidate extraction + stall-free confirm loop (z_drop = z_confirm_tol = 1e-7, 80 passes)
    M_gn = build_unit_eq_matrix_f64(P_gn_f64, v_gn, s_gn, c_gn)
    _ts_gn, w_ipm_gn, ipm_mode = _solve_step3_equality_first_ipm(M_gn, len(s_gn), len(c_gn))
    if w_ipm_gn is None or ipm_mode == "failed":
        return _finish_branch_ia("step3_ipm_failed")

    m_s_gn = len(s_gn)
    s_ipm = [e for idx_s, e in enumerate(s_gn) if float(w_ipm_gn[idx_s]) >= 1e-9]
    c_ipm = [e for idx_c, e in enumerate(c_gn) if float(w_ipm_gn[m_s_gn + idx_c]) >= 1e-9]
    v_ipm = sorted({v for e in s_ipm + c_ipm for v in e})
    if len(v_ipm) < 3 or len(s_ipm) == 0 or len(c_ipm) == 0:
        return _finish_branch_ia("step3_ipm_support_empty")

    conf = _stall_free_confirm_loop_norm(
        P_gn_f64, v_ipm, s_ipm, c_ipm, max_passes=80, z_drop=1e-7, z_confirm_tol=1e-7
    )
    confirm_info = {k: v for k, v in conf.items() if k not in ("v_core", "s_core", "c_core")}
    if not conf["ok"]:
        return _finish_branch_ia(f"step3_confirm:{conf['confirm_status']}")

    v_core_cur = list(conf["v_core"])
    s_core_cur = list(conf["s_core"])
    c_core_cur = list(conf["c_core"])
    P_core_mp_cur = P_gn_mp
    D_core_mp_cur = D_gn_mp
    P_core_f64_cur = P_gn_f64
    D_core_f64_cur = D_gn_f64

    # Step 4: Two-sided geometric bracing augmentation (with clean rollback)
    s_core_set = set(s_core_cur)
    c_core_set = set(c_core_cur)
    sub_P = P_core_f64_cur[v_core_cur]
    sub_tree = spatial.cKDTree(sub_P)
    sub_pairs = sub_tree.query_pairs(r=1.0 + 1e-7, output_type="ndarray")
    E_add: List[Tuple[int, int]] = []
    for a_loc, b_loc in sub_pairs:
        gi, gj = v_core_cur[int(a_loc)], v_core_cur[int(b_loc)]
        e = (min(gi, gj), max(gi, gj))
        if e not in s_core_set and e not in c_core_set:
            E_add.append(e)
    E_add.sort()

    if len(E_add) == 0:
        aug_info = {"aug_status": "no_tight_chords", "n_tight_found": 0, "n_aug_added": 0}
    else:
        s_try = sorted(s_core_set | set(E_add))
        c_try = list(c_core_cur)
        v_try = list(v_core_cur)
        aug_drops = 0
        gn_aug = _chord_gn_polish_100d(P_core_mp_cur, D_core_mp_cur, v_try, s_try, c_try, max_steps=18)
        while not gn_aug["converged"] and aug_drops < 15:
            m_sa = len(s_try)
            # Only drop added chords first; protect original core edges
            dc_aug: List[Tuple[int, float, int, int, int]] = []
            for idx_s, e in enumerate(s_try):
                rf = float(gn_aug["edge_res"][idx_s])
                if rf > 1e-50:
                    prio = 0 if e not in s_core_set else 1
                    dc_aug.append((prio, -rf, e[0], e[1], idx_s))
            if not dc_aug:
                break
            dc_aug.sort(key=lambda t: (t[0], t[1], t[2], t[3]))
            prio, _nrf, _ei, _ej, didx = dc_aug[0]
            if prio == 1:
                break
            s_try.pop(didx)
            aug_drops += 1
            if len(s_try) <= len(s_core_cur):
                break
            gn_aug = _chord_gn_polish_100d(P_core_mp_cur, D_core_mp_cur, v_try, s_try, c_try, max_steps=18)

        with mp.workdps(120):
            gn_aug_ok = bool(gn_aug["converged"] and gn_aug["max_res"] < mp.mpf("1e-70"))
        if gn_aug_ok and len(s_try) > len(s_core_cur) and s_core_set.issubset(set(s_try)):
            P_aug_mp = gn_aug["P_mp"]
            D_aug_mp = gn_aug["D_mp"]
            P_aug_f64 = np.array([[float(P_aug_mp[i][0]), float(P_aug_mp[i][1])] for i in range(n)], dtype=np.float64)
            conf_aug = _stall_free_confirm_loop_norm(
                P_aug_f64, v_try, s_try, c_try, max_passes=1, z_drop=1e-7, z_confirm_tol=1e-7
            )
            if conf_aug["ok"] and conf_aug["n_dropped_struts"] == 0 and conf_aug["n_dropped_cables"] == 0:
                s_core_cur = s_try
                P_core_mp_cur = P_aug_mp
                D_core_mp_cur = D_aug_mp
                P_core_f64_cur = P_aug_f64
                D_core_f64_cur = float(D_aug_mp)
                gn_info["gn_max_res_str"] = str(gn_aug["max_res"])
                gn_info["gn_max_res_lt_1e70"] = True
                aug_info = {
                    "aug_status": "accepted",
                    "n_tight_found": len(E_add),
                    "n_aug_added": len(s_try) - len(s_core_set),
                    "aug_gn_drops": aug_drops,
                }
            else:
                aug_info = {
                    "aug_status": "rolled_back_confirm",
                    "n_tight_found": len(E_add),
                    "n_aug_added": 0,
                    "aug_gn_drops": aug_drops,
                    "aug_confirm_max_z": conf_aug.get("max_z_first"),
                }
        else:
            aug_info = {
                "aug_status": "rolled_back_gn",
                "n_tight_found": len(E_add),
                "n_aug_added": 0,
                "aug_gn_drops": aug_drops,
            }

    # Step 5: Exact Uncontracted Branch Ib Certification on (v_core_cur, s_core_cur, c_core_cur)
    # 5a: Uncapped interior self-stress LP + 15-step 120-digit M_pinv refinement (mandatory r_norm2 < 1e-80 guard)
    w_f64 = _solve_step4_uncapped_interior_stress_f64(P_core_f64_cur, v_core_cur, s_core_cur, c_core_cur)
    if w_f64 is None:
        return _finish_branch_ia("failed_stress_lp")

    M_core_f64 = build_unit_eq_matrix_f64(P_core_f64_cur, v_core_cur, s_core_cur, c_core_cur)
    nv = len(v_core_cur)
    m_s = len(s_core_cur)
    m_c = len(c_core_cur)
    m = m_s + m_c
    M_pinv = np.linalg.pinv(M_core_f64.toarray(), rcond=1e-12)
    vmap = {v: idx for idx, v in enumerate(v_core_cur)}

    with mp.workdps(120):
        def _eval_stress_residual_mp(w_vec_mp: Sequence[Any]) -> Tuple[List[Any], Any, Any]:
            r_vec = [mp.mpf(0) for _ in range(2 * nv)]
            for col, (i, j) in enumerate(s_core_cur):
                vi, vj = vmap[i], vmap[j]
                dx = P_core_mp_cur[i][0] - P_core_mp_cur[j][0]
                dy = P_core_mp_cur[i][1] - P_core_mp_cur[j][1]
                inv_d = mp.mpf(1) / mp.sqrt(dx * dx + dy * dy)
                ux, uy = dx * inv_d, dy * inv_d
                wc = w_vec_mp[col]
                r_vec[2 * vi] += ux * wc
                r_vec[2 * vi + 1] += uy * wc
                r_vec[2 * vj] -= ux * wc
                r_vec[2 * vj + 1] -= uy * wc
            for k_c, (i, j) in enumerate(c_core_cur):
                col = m_s + k_c
                vi, vj = vmap[i], vmap[j]
                dx = P_core_mp_cur[i][0] - P_core_mp_cur[j][0]
                dy = P_core_mp_cur[i][1] - P_core_mp_cur[j][1]
                inv_d = mp.mpf(1) / mp.sqrt(dx * dx + dy * dy)
                ux, uy = dx * inv_d, dy * inv_d
                wc = w_vec_mp[col]
                r_vec[2 * vi] -= ux * wc
                r_vec[2 * vi + 1] -= uy * wc
                r_vec[2 * vj] += ux * wc
                r_vec[2 * vj + 1] += uy * wc
            s_max = max(abs(x) for x in r_vec)
            rn2 = mp.mpf(0) if s_max == 0 else mp.sqrt(sum(x * x for x in r_vec))
            return r_vec, s_max, rn2

        w_mp = [mp.mpf(float(x)) for x in w_f64]
        for _ in range(15):
            r_mp, s_res, r_norm2 = _eval_stress_residual_mp(w_mp)
            if r_norm2 < mp.mpf("1e-90"):
                break
            r_scaled = np.array([float(x / s_res) for x in r_mp], dtype=np.float64)
            dw = M_pinv @ r_scaled
            for idx_w in range(m):
                w_mp[idx_w] = w_mp[idx_w] - s_res * mp.mpf(float(dw[idx_w]))

        _, _, r_norm2 = _eval_stress_residual_mp(w_mp)
        if r_norm2 >= mp.mpf("1e-80") or min(w_mp) <= 0:
            return _finish_branch_ia("failed_stress_refine_guard", {"r_norm2": str(r_norm2)})
        W_SCALE = 10 ** 100
        omega_rat = [Fraction(int(mp.nint(w * W_SCALE)), W_SCALE) for w in w_mp]
        if any(w <= 0 for w in omega_rat):
            return _finish_branch_ia("failed_stress_quant")

    # 5b: Step-5 120-digit midpoint + chord-perp nudge + joint LP on R_core
    R_core = sorted(set(range(n)) - set(v_core_cur))
    P_mp_nudged, P_pol_f64, rattler_lp_status = _nudge_outside_core_120d(
        P_core_mp_cur, D_core_mp_cur, P_core_f64_cur, R_core
    )

    # 5c: Quantize to Q = 10^85, retention <= 1e-7, strict < 10^-70 activity, mod-p rank, Weyl-Farkas
    with mp.workdps(120):
        xs85 = [int(mp.nint(P_mp_nudged[i][0] * Q85)) for i in range(n)]
        ys85 = [int(mp.nint(P_mp_nudged[i][1] * Q85)) for i in range(n)]
    or85 = eval_exact_oracle_from_ints(xs85, ys85, Q85)
    if not or85["exact_valid"]:
        return _finish_branch_ia("failed_q85_oracle")

    ret_drift = max(
        or85["c_hi_frac"] - oracle_in["c_lo_frac"],
        oracle_in["c_hi_frac"] - or85["c_lo_frac"],
    )
    if ret_drift > Fraction(1, 10**7):
        return _finish_branch_ia("failed_retention", {"ret_drift": frac_to_dec_directed(ret_drift, "u", 20)})

    s85 = int(or85["min_d2_int"])
    b85 = int(or85["max_d2_int"])
    scale70 = 10 ** 70
    for i, j in s_core_cur:
        d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
        if (d2 - s85) * scale70 >= s85:
            return _finish_branch_ia("failed_activity_res_strut", {"edge": [i, j]})
    for i, j in c_core_cur:
        d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
        if (b85 - d2) * scale70 >= s85:
            return _finish_branch_ia("failed_activity_res_cable", {"edge": [i, j]})

    modp = modp_rank_unrounded_m_raw(xs85, ys85, v_core_cur, s_core_cur, c_core_cur)
    modp_rank_cand = int(modp["rank_mod_p"])
    modp_rank_nv_cand = len(v_core_cur)
    if not modp["ok"]:
        return _finish_branch_ia("failed_modp_rank", {"modp": modp})

    wf = certify_weyl_rank_and_farkas(xs85, ys85, v_core_cur, s_core_cur, c_core_cur, omega_rat)
    if not wf["ok"]:
        return _finish_branch_ia(wf["status"], {"modp": modp, "weyl_float_s_r": wf.get("weyl", {}).get("float_s_r")})

    st7 = step7_certify_rho_indiv(xs85, ys85, s85, b85, R_core)
    contracted_diag = single_pass_midpoint_contraction_diag(
        P_pol_f64, xs85, ys85, v_core_cur, s_core_cur, c_core_cur
    )

    return {
        "run_label": run_label,
        "n": n,
        "step6_status": "certified",
        "core_kind": "first_order_rigid_uncontracted_core",
        "branch_ia_reason": None,
        "oracle85_valid": True,
        "step7_status": st7["step7_status"],
        "n_v_core": len(v_core_cur),
        "n_s_core": len(s_core_cur),
        "n_c_core": len(c_core_cur),
        "n_outside_core": len(R_core),
        "n_certified_mobile": st7["n_certified_mobile"],
        "laman_surplus_pre_gn": laman_surplus_pre_gn,
        "step1_t_sum": st1.get("t_sum"),
        "step1_n_ipm_ok": st1.get("n_ipm_ok", 0),
        "step1_solve_logs": st1.get("solve_logs", []),
        "gn_info": gn_info,
        "ipm_mode": ipm_mode,
        "confirm_info": confirm_info,
        "aug_info": aug_info,
        "rattler_lp_status": rattler_lp_status,
        "modp": modp,
        "modp_rank_cand": modp_rank_cand,
        "modp_rank_nv_cand": modp_rank_nv_cand,
        "weyl_farkas": strip_frac_fields(wf),
        "delta_cert_frac": wf["delta_cert_frac"],
        "retention_drift_str": frac_to_dec_directed(ret_drift, "u", 20),
        "labelled_eplus_empty_V": True,
        "first_order_rigid_core_algebraic_E_hp": True,
        "contracted_core_diag": contracted_diag,
        "prestress_diag": {
            "evidence_tag": "[E] float64 reduced Connelly prestress diagnostic",
            "prestress_eligible": False,
            "prestress_status": "skipped_first_order_certified",
            "d_f": 0,
            "omega_core_status": "skipped",
            "virial_rot_resid": None,
            "min_eig_Q_ipm": None,
            "max_eig_Q_ipm": None,
            "n_neg_eigs_Q": None,
            "blocking_lp_status": "skipped",
            "beta_star": None,
            "accel_delta2_opt": None,
            "kick_predicted_improving": False,
            "kick_status": "skipped",
            "kick_q40": None,
        },
        "step7": st7,
        "oracle_q85": or85,
        "v_core": list(v_core_cur),
        "xs85": xs85,
        "ys85": ys85,
        "cert_payload": {
            "Q": "1e85",
            "n": n,
            "core_kind": "first_order_rigid_uncontracted_core",
            "xs_int_str": [str(x) for x in xs85],
            "ys_int_str": [str(y) for y in ys85],
            "min_d2_int_str": or85["min_d2_int_str"],
            "max_d2_int_str": or85["max_d2_int_str"],
            "v_core": list(v_core_cur),
            "R_core": R_core,
            "struts_core": [[int(i), int(j)] for i, j in s_core_cur],
            "cables_core": [[int(i), int(j)] for i, j in c_core_cur],
            "omega_rat_str": [f"{w.numerator}/{w.denominator}" for w in omega_rat],
        },
        "elapsed_sec": float(time.perf_counter() - t0),
    }


# ---------------------------------------------------------------------------
# 11. Arm 26B — Steelmanned Vacancy Expulsion (H26-C0) & Detached-371 (H26-C3)
# ---------------------------------------------------------------------------

def strict_interior_step7_ok(n_strict: Any, st7: Any, n_mob: Any) -> bool:
    """Shared fail-closed strict-interior Step-7 predicate (Spec v4 §4.2)."""
    if type(n_strict) is not int or type(n_mob) is not int:
        return False
    if n_strict < 0 or n_mob < 0 or n_mob > n_strict:
        return False
    if n_strict == 0:
        return st7 == "skipped_empty_R" and n_mob == 0
    return st7 == "ok"


def _witness_rho_lo_exact(w: Dict[str, Any], s0: int) -> Fraction:
    ux, uy, kc = int(w["ux"]), int(w["uy"]), int(w["k_cert"])
    if kc <= 0 or (ux == 0 and uy == 0):
        return Fraction(0)
    S_dyad = int(w.get("S", 1 << 40))
    rho_sq = Fraction(kc * kc * (ux * ux + uy * uy), (S_dyad * S_dyad) * s0)
    with iv_workdps(120):
        rlo, _ = mpi_to_frac_pair(mp.iv.sqrt(mp.iv.mpf(rho_sq.numerator) / mp.iv.mpf(rho_sq.denominator)))
    return rlo


def compute_strict_interior_mobility_baseline(
    xs: List[int], ys: List[int], oracle_rec: Dict[str, Any], label: str
) -> Dict[str, Any]:
    """Matched exact det2 > 0 strict-interior Step-7 mobility baseline (Spec v4 §2.2.1)."""
    n = len(xs)
    assert_not_n_confirm(n, f"strict_int_base:{label}")
    s0 = int(oracle_rec["min_d2_int"])
    b0 = int(oracle_rec["max_d2_int"])
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs, ys)
    S_int = [v for v in range(n) if is_strict_interior_vertex(xs, ys, hull_ccw, v)]
    st7 = step7_certify_rho_indiv(xs, ys, s0, b0, S_int)
    ranked_sites: List[Tuple[Fraction, int]] = []
    thresh_1e4 = Fraction(1, 10**4)
    for w in st7["witnesses"]:
        rlo = _witness_rho_lo_exact(w, s0)
        if rlo >= thresh_1e4:
            ranked_sites.append((rlo, int(w["vertex"])))
    ranked_sites.sort(key=lambda t: (-t[0], t[1]))
    return {
        "label": label,
        "n": n,
        "n_hull_vertices": len(hull_ccw),
        "hull_ccw": hull_ccw,
        "n_strict_int_base": len(S_int),
        "base_step7_status": st7["step7_status"],
        "n_int_mob_base": int(st7["n_certified_mobile"]),
        "base_step7_witnesses": st7["witnesses"],
        "c_base_85_lo_frac": oracle_rec["c_lo_frac"],
        "c_base_85_hi_frac": oracle_rec["c_hi_frac"],
        "c_base_85_lo_str": oracle_rec["c_lo_str"],
        "c_base_85_hi_str": oracle_rec["c_hi_str"],
        "selected_mobile_ge_1e4": [(int(v), frac_to_dec_directed(rlo, "d", 25)) for rlo, v in ranked_sites],
    }


def select_voronoi_cavities_for_site(
    P_base: np.ndarray,
    D_base: float,
    hull_ccw: List[int],
    v_rat: int,
    max_cavs: int = 6,
) -> List[Dict[str, Any]]:
    """
    Deterministic Voronoi cavity picker inside Disk(c_E, D/2 + 0.6) (Spec v4 §2.2.1):
      c_E = mean(P_base[hull_ccw]), d_min >= 0.80, d_max <= D + 0.30,
      sorted by (max(0, 1 - d_min) + max(0, d_max - D), -d_min, x_cav, y_cav),
      greedy separation >= 0.5 up to max_cavs.
    """
    c_E = np.mean(P_base[hull_ccw], axis=0)
    r_disk = 0.5 * D_base + 0.6
    P_rem = np.delete(P_base, v_rat, axis=0)
    vor = spatial.Voronoi(P_rem)
    verts = vor.vertices
    cands: List[Tuple[float, float, float, float, float, float]] = []
    for xv in verts:
        if not np.all(np.isfinite(xv)):
            continue
        if float(math.hypot(xv[0] - c_E[0], xv[1] - c_E[1])) > r_disk:
            continue
        diff = P_rem - xv[None, :]
        dists = np.hypot(diff[:, 0], diff[:, 1])
        d_min = float(np.min(dists))
        d_max = float(np.max(dists))
        if d_min < 0.80 or d_max > D_base + 0.30:
            continue
        pen = max(0.0, 1.0 - d_min) + max(0.0, d_max - D_base)
        cands.append((pen, -d_min, float(xv[0]), float(xv[1]), d_min, d_max))

    cands.sort(key=lambda t: (t[0], t[1], t[2], t[3]))
    picked: List[Dict[str, Any]] = []
    for pen, _ndm, cx, cy, d_min, d_max in cands:
        if any(math.hypot(cx - pk["x"], cy - pk["y"]) < 0.5 for pk in picked):
            continue
        picked.append({"x": cx, "y": cy, "penalty": pen, "d_min_init": d_min, "d_max_init": d_max})
        if len(picked) >= max_cavs:
            break
    return picked


def run_expulsion_slot_and_followup(
    slot_id: str,
    target_name: str,
    site_idx: int,
    cav_idx: int,
    v_rat: int,
    cav_info: Dict[str, Any],
    P_base: np.ndarray,
    c_base_85_lo: Fraction,
    n_int_mob_base: int,
) -> Dict[str, Any]:
    P_swap = P_base.copy()
    P_swap[v_rat, 0] = cav_info["x"]
    P_swap[v_rat, 1] = cav_info["y"]
    opt = run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_swap,
        gauge_mode="G1_pinned3dof",
        r0=0.08,
        r_max=0.15,
        max_iter=120,
        polish_iters=60,
        compute_fourier=False,
        label=slot_id,
    )
    or40 = opt["oracle_q40"]
    exact_ok = bool(opt["exact_valid"])
    qualifying = False
    n_strict_int_after: Optional[int] = None
    followup_step7_status: Optional[str] = None
    n_int_mob_after: Optional[int] = None
    mob_reduced: Optional[bool] = None
    followup_step7_witnesses: Optional[List[Dict[str, Any]]] = None

    if exact_ok and or40["c_hi_frac"] >= c_base_85_lo - Fraction(1, 10**5):
        qualifying = True
        xs40, ys40 = opt["xs40"], opt["ys40"]
        s40, b40 = int(or40["min_d2_int"]), int(or40["max_d2_int"])
        hull_a, _ = exact_integer_convex_hull_ccw(xs40, ys40)
        S_int_a = [v for v in range(len(xs40)) if is_strict_interior_vertex(xs40, ys40, hull_a, v)]
        st7_a = step7_certify_rho_indiv(xs40, ys40, s40, b40, S_int_a)
        n_strict_int_after = len(S_int_a)
        followup_step7_status = str(st7_a["step7_status"])
        n_int_mob_after = int(st7_a["n_certified_mobile"])
        mob_reduced = bool(n_int_mob_after < n_int_mob_base)
        followup_step7_witnesses = st7_a["witnesses"]

    return {
        "slot_id": slot_id,
        "target": target_name,
        "site_idx": site_idx,
        "cav_idx": cav_idx,
        "v_rat": v_rat,
        "cav_info": cav_info,
        "dispatch_status": "dispatched",
        "exact_valid": exact_ok,
        "eligible": opt["eligible"],
        "stop_reason": opt["stop_reason"],
        "polish_accepted_monotonic": opt["polish_accepted_monotonic"],
        "oracle_q40": or40,
        "qualifying_followup": qualifying,
        "n_strict_int_after": n_strict_int_after,
        "followup_step7_status": followup_step7_status,
        "n_int_mob_after": n_int_mob_after,
        "mob_reduced": mob_reduced,
        "followup_step7_witnesses": followup_step7_witnesses,
        "xs40": opt["xs40"],
        "ys40": opt["ys40"],
        "elapsed_sec": opt["elapsed_sec"],
    }


# ---------------------------------------------------------------------------
# 12. Arm 26C — Closed-Form D_est(n), Bowed & Micro-Odd Seed Builders (Spec v4 §2.3)
# ---------------------------------------------------------------------------

def d_est_n(n: int) -> float:
    """Closed-form diameter estimate D_est(n) := sqrt((2*sqrt(3)/pi) * n) - 0.30."""
    return math.sqrt((2.0 * SQRT3 / math.pi) * float(n)) - 0.30


def _finalize_seed(
    P: np.ndarray, n: int, rng: np.random.Generator, sigma: float, max_mult: float = 1.25
) -> Tuple[np.ndarray, float]:
    assert len(P) == n, f"Seed cardinality mismatch: {len(P)} != {n}"
    if sigma > 0.0:
        P = P + rng.normal(0.0, sigma, size=P.shape)
    P = P - np.mean(P, axis=0, keepdims=True)
    assert np.all(np.isfinite(P)), "Non-finite seed coordinates"
    d_min, _ = _all_pairs_dmin_dmax(P)
    assert d_min > 0.0, "Zero separation in seed"
    mult = 1.0 / d_min
    assert mult <= max_mult, f"Seed normalization multiplier {mult:.4f} > {max_mult}"
    P_out = P * mult
    P_out = P_out - np.mean(P_out, axis=0, keepdims=True)
    return P_out, mult


def _a2_center_based_cut(n: int, shift: Tuple[float, float]) -> np.ndarray:
    R_est = math.sqrt((SQRT3 / (2.0 * math.pi)) * n) * 1.45 + 5.0
    lim = int(math.ceil(R_est / SQRT3_HALF)) + 3
    sx, sy = shift
    cands: List[Tuple[float, float, float, float, float]] = []
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            x = float(a) + 0.5 * float(b) - sx
            y = SQRT3_HALF * float(b) - sy
            r2 = x * x + y * y
            if r2 <= R_est * R_est:
                cands.append((round(r2, 12), round(x, 12), round(y, 12), x, y))
    cands.sort(key=lambda t: (t[0], t[1], t[2]))
    assert len(cands) >= n
    return np.array([[t[3], t[4]] for t in cands[:n]], dtype=np.float64)


def _exact_a2_diameter_peel(center_uv30: Sequence[int], n: int, max_steps: int = 10) -> np.ndarray:
    assert_not_n_confirm(n, "exact_a2_diameter_peel")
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
    return np.array([[float(a) + 0.5 * float(b) - sx, SQRT3_HALF * float(b) - sy] for a, b in chosen], dtype=np.float64)


def _select_constant_width_a2_lattice(
    n_take: int,
    z_sh: Tuple[float, float],
    beta3: float,
    phi3: float,
) -> List[Tuple[int, int]]:
    """
    Strictly convex constant-width third-harmonic support function cut:
      h(theta) = 0.5 + beta3 * cos(3 * theta + phi3), requiring 8 * |beta3| < 0.5.
    """
    assert 8.0 * abs(beta3) < 0.5 - 1e-9, f"Non-convex support function beta3={beta3}"
    lim = int(math.ceil(math.sqrt(n_take))) + 8
    thetas = (2.0 * math.pi / 360.0) * np.arange(360, dtype=np.float64)
    U = np.column_stack([np.cos(thetas), np.sin(thetas)])
    h_vals = 0.5 + beta3 * np.cos(3.0 * thetas + phi3)
    assert float(np.min(h_vals)) > 0.0

    ab_list: List[Tuple[int, int]] = []
    coords_list: List[Tuple[float, float]] = []
    sx, sy = float(z_sh[0]), float(z_sh[1])
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            ab_list.append((a, b))
            coords_list.append((float(a) + 0.5 * float(b) - sx, SQRT3_HALF * float(b) - sy))
    pts = np.array(coords_list, dtype=np.float64)
    ratios = (pts @ U.T) / h_vals[None, :]
    rhos = np.max(ratios, axis=1)

    order = sorted(
        range(len(ab_list)),
        key=lambda idx: (
            float(rhos[idx]),
            ab_list[idx][0] ** 2 + ab_list[idx][0] * ab_list[idx][1] + ab_list[idx][1] ** 2,
            ab_list[idx][0],
            ab_list[idx][1],
        ),
    )
    assert len(order) >= n_take
    return [ab_list[idx] for idx in order[:n_take]]


def _peel_18_exact_hull(pts_lat_in: List[Tuple[int, int]], n_target: int) -> List[Tuple[int, int]]:
    pts_lat = list(pts_lat_in)
    while len(pts_lat) > n_target:
        hv, _ = exact_integer_convex_hull_ccw([2 * a + b for a, b in pts_lat], [b for a, b in pts_lat])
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
    assert len(pts_lat) == n_target
    return pts_lat


def _apply_radial_bow(P: np.ndarray, kappa: float) -> np.ndarray:
    P_c = P - np.mean(P, axis=0, keepdims=True)
    rad = np.hypot(P_c[:, 0], P_c[:, 1])
    r_max = max(float(np.max(rad)), 1e-9)
    scale = 1.0 - kappa * (rad / r_max) ** 2
    return P_c * scale[:, None]


def build_arm26c_seed(n: int, seed_name: str, center_uv30: Sequence[int]) -> Tuple[np.ndarray, float, str, Optional[float]]:
    """
    Build deterministic Arm 26C seed ONCE (Spec v4 §2.3.2), returning:
      (P_seed, norm_mult, seed_sha256, pre_sltp_abs_hhat3)
    """
    assert_not_n_confirm(n, f"arm26c_seed:{seed_name}")
    rng = np.random.default_rng(deterministic_seed("26C", n, seed_name))
    u30, v30 = int(center_uv30[0]), int(center_uv30[1])
    c_shift = ((u30 + 0.5 * v30) / 30.0, (SQRT3_HALF * v30) / 30.0)
    D_e = d_est_n(n)

    if seed_name == "s2_unbowed":
        P = _exact_a2_diameter_peel(center_uv30, n, max_steps=10)
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s5_unbowed":
        P = _a2_center_based_cut(n, (0.5, 0.0))
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s2_bow_004":
        P = _exact_a2_diameter_peel(center_uv30, n, max_steps=10)
        P = _apply_radial_bow(P, 0.004)
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s2_bow_007":
        P = _exact_a2_diameter_peel(center_uv30, n, max_steps=10)
        P = _apply_radial_bow(P, 0.007)
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s5_bow_005":
        P = _a2_center_based_cut(n, (0.5, 0.0))
        P = _apply_radial_bow(P, 0.005)
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s_micro3_h025_bow":
        beta3 = 2.0 * 0.025 / D_e
        chosen = _select_constant_width_a2_lattice(n + 18, c_shift, beta3, math.pi / 6.0)
        pts_lat = _peel_18_exact_hull(chosen, n)
        P = np.array([[a + 0.5 * b - c_shift[0], SQRT3_HALF * b - c_shift[1]] for a, b in pts_lat], dtype=np.float64)
        P = _apply_radial_bow(P, 0.004)
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s_micro3_h050_bow":
        beta3 = 2.0 * 0.050 / D_e
        chosen = _select_constant_width_a2_lattice(n + 18, c_shift, beta3, math.pi / 12.0)
        pts_lat = _peel_18_exact_hull(chosen, n)
        P = np.array([[a + 0.5 * b - c_shift[0], SQRT3_HALF * b - c_shift[1]] for a, b in pts_lat], dtype=np.float64)
        P = _apply_radial_bow(P, 0.004)
        P_out, mult = _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    elif seed_name == "s3_jitter02":
        P = _a2_center_based_cut(n, c_shift)
        P_out, mult = _finalize_seed(P, n, rng, sigma=0.02, max_mult=1.25)
    else:
        raise ValueError(f"Unknown Arm 26C seed_name: {seed_name}")

    seed_sha = sha256_array(P_out)
    xs_s, ys_s, or_s = quantize_and_eval_q40(P_out)
    pre_h3: Optional[float] = None
    if or_s.get("exact_valid"):
        f_pre = compute_normal_arc_fourier(xs_s, ys_s, int(or_s["min_d2_int"]), label=f"pre_{n}_{seed_name}", max_k_hb=12)
        pre_h3 = float(f_pre["mode_amplitudes_1_12"]["3"])
    return P_out, mult, seed_sha, pre_h3



# ---------------------------------------------------------------------------
# 13. Pre-Registered Mutually Exclusive Exact Fraction Decision Gates (Spec v4 §4)
# ---------------------------------------------------------------------------

def _is_oracle85_ok(cert: Optional[Dict[str, Any]]) -> bool:
    if not isinstance(cert, dict):
        return False
    or85 = cert.get("oracle_q85")
    if not isinstance(or85, dict):
        return False
    if not (bool(cert.get("oracle85_valid", False)) and bool(or85.get("exact_valid", False))):
        return False
    n_out = cert.get("n_outside_core")
    st7 = cert.get("step7_status")
    if type(n_out) is not int or n_out < 0:
        return False
    return (n_out == 0 and st7 == "skipped_empty_R") or (n_out > 0 and st7 == "ok")


def evaluate_gate_26a_core(certs_26a: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """
    Gate 26A-Core (Spec v4 §4.1, first match wins):
      B1: UNRESOLVED_26A_MissingOracleOrVirial [E]
      B2: RECOVERED_FIRST_ORDER_CORES_COMPOUND_PIPELINE [V/E-hp] (N_f1 >= 5)
      B3: EXPLORATORY_SECOND_ORDER_PRESTRESS_DOMINANT [E] (N_f1 + N_f2 >= 5)
      B4: MIXED_OR_RESIDUAL_INSTABILITY [V/E]
    """
    unresolved_reasons: List[str] = []
    f1_targets: List[str] = []
    f2_targets: List[str] = []
    kick_outcomes: Dict[str, Any] = {}

    for cid in T_26A:
        c = certs_26a.get(cid)
        if not _is_oracle85_ok(c):
            unresolved_reasons.append(f"{cid}:missing_or_oracle85_fail")
            continue
        assert c is not None
        conf_st = c.get("confirm_info", {}).get("confirm_status") if isinstance(c.get("confirm_info"), dict) else None
        st6 = c.get("step6_status")
        pd = c.get("prestress_diag")

        if conf_st == "ok_below_1e7" and st6 != "certified":
            if not isinstance(pd, dict) or type(pd.get("d_f")) is not int:
                unresolved_reasons.append(f"{cid}:missing_prestress_diag")
                continue
            d_f = pd["d_f"]
            pe = pd.get("prestress_eligible")
            if d_f >= 1 and pe is not True:
                unresolved_reasons.append(f"{cid}:prestress_eligible_mismatch")
                continue
            if pe is True:
                om_st = pd.get("omega_core_status")
                vrot = pd.get("virial_rot_resid")
                meig = pd.get("min_eig_Q_ipm")
                if (
                    om_st == "failed"
                    or vrot is None
                    or not isinstance(vrot, (int, float))
                    or not math.isfinite(float(vrot))
                    or float(vrot) >= 1e-9
                    or meig is None
                    or not isinstance(meig, (int, float))
                    or not math.isfinite(float(meig))
                ):
                    unresolved_reasons.append(f"{cid}:prestress_or_virial_fail")
                    continue
        elif isinstance(pd, dict) and pd.get("prestress_eligible") is True:
            om_st = pd.get("omega_core_status")
            vrot = pd.get("virial_rot_resid")
            meig = pd.get("min_eig_Q_ipm")
            if (
                om_st == "failed"
                or vrot is None
                or not isinstance(vrot, (int, float))
                or not math.isfinite(float(vrot))
                or float(vrot) >= 1e-9
                or meig is None
                or not isinstance(meig, (int, float))
                or not math.isfinite(float(meig))
            ):
                unresolved_reasons.append(f"{cid}:prestress_or_virial_fail")
                continue

        # Check F1 (exact uncontracted first-order certification)
        rk = c.get("modp_rank_cand")
        nv = c.get("modp_rank_nv_cand")
        dc = c.get("delta_cert_frac")
        is_f1 = bool(
            st6 == "certified"
            and isinstance(dc, Fraction)
            and dc > 0
            and type(rk) is int
            and type(nv) is int
            and nv >= 3
            and rk == 2 * nv - 3
        )
        if is_f1:
            f1_targets.append(cid)
        else:
            gn_lt70 = bool(c.get("gn_info", {}).get("gn_max_res_lt_1e70", False)) if isinstance(c.get("gn_info"), dict) else False
            if (
                isinstance(pd, dict)
                and pd.get("prestress_eligible") is True
                and gn_lt70
                and isinstance(pd.get("min_eig_Q_ipm"), (int, float))
                and math.isfinite(float(pd["min_eig_Q_ipm"]))
                and Fraction(float(pd["min_eig_Q_ipm"])) > Fraction(1, 10**8)
            ):
                f2_targets.append(cid)

        if isinstance(pd, dict) and pd.get("beta_star") is not None and float(pd["beta_star"]) < -1e-7:
            kick_outcomes[cid] = {
                "beta_star": pd.get("beta_star"),
                "accel_delta2_opt": pd.get("accel_delta2_opt"),
                "kick_predicted_improving": pd.get("kick_predicted_improving"),
                "kick_status": pd.get("kick_status"),
                "kick_q40": pd.get("kick_q40"),
            }

    if unresolved_reasons:
        return {
            "gate": "Gate 26A-Core",
            "branch": 1,
            "verdict": "UNRESOLVED_26A_MissingOracleOrVirial [E]",
            "reasons": unresolved_reasons,
            "N_f1": len(f1_targets),
            "N_f2": len(f2_targets),
            "f1_targets": f1_targets,
            "f2_targets": f2_targets,
            "kick_outcomes": kick_outcomes,
        }

    n_f1 = len(f1_targets)
    n_f2 = len(f2_targets)
    if n_f1 >= 5:
        return {
            "gate": "Gate 26A-Core",
            "branch": 2,
            "verdict": "RECOVERED_FIRST_ORDER_CORES_COMPOUND_PIPELINE [V/E-hp]",
            "N_f1": n_f1,
            "N_f2": n_f2,
            "f1_targets": f1_targets,
            "f2_targets": f2_targets,
            "kick_outcomes": kick_outcomes,
        }
    if n_f1 + n_f2 >= 5:
        return {
            "gate": "Gate 26A-Core",
            "branch": 3,
            "verdict": "EXPLORATORY_SECOND_ORDER_PRESTRESS_DOMINANT [E]",
            "N_f1": n_f1,
            "N_f2": n_f2,
            "f1_targets": f1_targets,
            "f2_targets": f2_targets,
            "kick_outcomes": kick_outcomes,
        }
    return {
        "gate": "Gate 26A-Core",
        "branch": 4,
        "verdict": "MIXED_OR_RESIDUAL_INSTABILITY [V/E]",
        "N_f1": n_f1,
        "N_f2": n_f2,
        "f1_targets": f1_targets,
        "f2_targets": f2_targets,
        "kick_outcomes": kick_outcomes,
    }


EXPULSION_SLOT_MANIFEST_26B: Dict[str, List[str]] = {
    "217_c0": [f"26B_vac_217_c0_s{si}_c{ci}" for si in range(3) for ci in range(6)],
    "506_freshwin": [f"26B_vac_506_freshwin_s{si}_c{ci}" for si in range(4) for ci in range(6)],
}
VALID_EXPULSION_STATUSES: Set[str] = {
    "dispatched",
    "skipped_insufficient_mobile_sites",
    "skipped_insufficient_cavities",
}


def evaluate_gate_26b_pockets_and_quotient(
    certs_26a: Dict[str, Dict[str, Any]],
    baselines_26b: Dict[str, Dict[str, Any]],
    expulsion_slots: Dict[str, Dict[str, Any]],
    detached_371: Optional[Dict[str, Any]],
    pockets_26b: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    """
    Gate 26B-PocketsAndQuotient (Spec v4 §4.2, first match wins):
      B1: UNRESOLVED_26B_MissingOracleFollowupOrStraddle [E]
      B2: EXPULSION_REDUCES_INTERIOR_MOBILITY_BOTH_TARGETS [V/E]
      B3: VERIFIED_MULTI_TARGET_ASYMMETRIC_POCKET_FAMILIES [V]
      B4: RETAINED_PARTIAL_POCKETS_OR_DIAGNOSTIC [V/E]
    """
    unresolved_reasons: List[str] = []
    eps_1e5 = Fraction(1, 10**5)

    for cid in T_26A:
        if not _is_oracle85_ok(certs_26a.get(cid)):
            unresolved_reasons.append(f"cert:{cid}:oracle85_fail")
        pk = pockets_26b.get(cid)
        if not isinstance(pk, dict) or "all_6_clauses_ok" not in pk or "hull_iso_card" not in pk:
            unresolved_reasons.append(f"pocket:{cid}:missing")

    for bname in ("217_c0", "506_freshwin"):
        b = baselines_26b.get(bname)
        if not isinstance(b, dict):
            unresolved_reasons.append(f"baseline:{bname}:missing")
            continue
        if not isinstance(b.get("c_base_85_lo_frac"), Fraction) or not isinstance(b.get("c_base_85_hi_frac"), Fraction):
            unresolved_reasons.append(f"baseline:{bname}:missing_c_frac")
        if not strict_interior_step7_ok(b.get("n_strict_int_base"), b.get("base_step7_status"), b.get("n_int_mob_base")):
            unresolved_reasons.append(f"baseline:{bname}:step7_fail")

    if not isinstance(detached_371, dict) or not bool(detached_371.get("exact_valid", False)):
        unresolved_reasons.append("detached_371:missing_or_invalid")
    else:
        or_d = detached_371.get("oracle_q40")
        if not isinstance(or_d, dict) or not isinstance(or_d.get("c_lo_frac"), Fraction) or not isinstance(or_d.get("c_hi_frac"), Fraction):
            unresolved_reasons.append("detached_371:missing_q40_frac")

    reduced_slots_by_target: Dict[str, List[str]] = {"217_c0": [], "506_freshwin": []}
    for bname, slot_ids in EXPULSION_SLOT_MANIFEST_26B.items():
        b = baselines_26b.get(bname)
        have_b = isinstance(b, dict) and isinstance(b.get("c_base_85_lo_frac"), Fraction) and isinstance(b.get("c_base_85_hi_frac"), Fraction)
        thresh_iv = iv_add_const((b["c_base_85_lo_frac"], b["c_base_85_hi_frac"]), -eps_1e5) if have_b else None
        for sid in slot_ids:
            sl = expulsion_slots.get(sid)
            if not isinstance(sl, dict):
                unresolved_reasons.append(f"slot:{sid}:missing")
                continue
            dst = sl.get("dispatch_status")
            if dst not in VALID_EXPULSION_STATUSES:
                unresolved_reasons.append(f"slot:{sid}:unknown_status:{dst}")
                continue
            if dst != "dispatched":
                continue
            or40 = sl.get("oracle_q40")
            if (
                not bool(sl.get("exact_valid", False))
                or not isinstance(or40, dict)
                or not isinstance(or40.get("c_lo_frac"), Fraction)
                or not isinstance(or40.get("c_hi_frac"), Fraction)
            ):
                unresolved_reasons.append(f"slot:{sid}:invalid_q40")
                continue
            if thresh_iv is None:
                continue
            c40_iv = (or40["c_lo_frac"], or40["c_hi_frac"])
            if c40_iv[1] >= thresh_iv[0]:
                if not strict_interior_step7_ok(
                    sl.get("n_strict_int_after"),
                    sl.get("followup_step7_status"),
                    sl.get("n_int_mob_after"),
                ):
                    unresolved_reasons.append(f"slot:{sid}:qualifying_followup_step7_fail")
            if interval_straddles_iv(c40_iv, thresh_iv):
                unresolved_reasons.append(f"slot:{sid}:straddles_base_minus_1e5")
            elif c40_iv[0] >= thresh_iv[1]:
                if (
                    strict_interior_step7_ok(sl.get("n_strict_int_after"), sl.get("followup_step7_status"), sl.get("n_int_mob_after"))
                    and type(b.get("n_int_mob_base")) is int
                    and sl["n_int_mob_after"] < b["n_int_mob_base"]
                ):
                    reduced_slots_by_target[bname].append(sid)

    verified_asym_targets: List[str] = []
    for cid in T_26A:
        pk = pockets_26b.get(cid)
        if (
            isinstance(pk, dict)
            and pk.get("all_6_clauses_ok") is True
            and type(pk.get("quotient_lb")) is int
            and pk["quotient_lb"] >= 2
            and pk.get("hull_iso_card") == 1
        ):
            verified_asym_targets.append(cid)

    if unresolved_reasons:
        return {
            "gate": "Gate 26B-PocketsAndQuotient",
            "branch": 1,
            "verdict": "UNRESOLVED_26B_MissingOracleFollowupOrStraddle [E]",
            "reasons": unresolved_reasons,
            "reduced_slots_by_target": reduced_slots_by_target,
            "verified_asym_targets": verified_asym_targets,
        }

    if len(reduced_slots_by_target["217_c0"]) >= 1 and len(reduced_slots_by_target["506_freshwin"]) >= 1:
        return {
            "gate": "Gate 26B-PocketsAndQuotient",
            "branch": 2,
            "verdict": "EXPULSION_REDUCES_INTERIOR_MOBILITY_BOTH_TARGETS [V/E]",
            "reduced_slots_by_target": reduced_slots_by_target,
            "verified_asym_targets": verified_asym_targets,
        }

    if len(verified_asym_targets) >= 3:
        return {
            "gate": "Gate 26B-PocketsAndQuotient",
            "branch": 3,
            "verdict": "VERIFIED_MULTI_TARGET_ASYMMETRIC_POCKET_FAMILIES [V]",
            "reduced_slots_by_target": reduced_slots_by_target,
            "verified_asym_targets": verified_asym_targets,
        }

    return {
        "gate": "Gate 26B-PocketsAndQuotient",
        "branch": 4,
        "verdict": "RETAINED_PARTIAL_POCKETS_OR_DIAGNOSTIC [V/E]",
        "reduced_slots_by_target": reduced_slots_by_target,
        "verified_asym_targets": verified_asym_targets,
    }


def _required_arm26c_run_ids() -> List[str]:
    rids: List[str] = []
    for n in ARM26C_NS:
        for s in ARM26C_SEEDS_PINNED:
            rids.append(f"26C_n{n}_{s}_G1_pinned3dof")
    for n in ARM26C_PAIRED_ORTH_NS:
        for s in ARM26C_PAIRED_ORTH_SEEDS:
            rids.append(f"26C_n{n}_{s}_G1_orth_se2")
    assert len(rids) == 40
    return rids


def evaluate_gate_26c_cliff_and_micro_odd(runs_26c: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """
    Gate 26C-CliffAndMicroOdd (Spec v4 §4.3, first match wins; Q = 2^40-only):
      B1: UNRESOLVED_26C_MissingSubgroupOrStraddle [E]
      B2: INCONCLUSIVE_26C_Control697Below0295 [E]
      B3: CLIFF_CLOSED_1573_WITH_MICRO_ODD_GAIN [V/E]
      B4: CLIFF_CLOSED_1573_REPAIRED_ROSTER [V/E]
      B5: BELOW_0250_ON_1573_IN_C26_ROSTER [V/E]
    """
    req_ids = _required_arm26c_run_ids()
    unresolved_reasons: List[str] = []
    for rid in req_ids:
        if rid not in runs_26c or not isinstance(runs_26c[rid], dict):
            unresolved_reasons.append(f"missing_run:{rid}")

    elig_by_n: Dict[int, List[Tuple[Fraction, Fraction]]] = {n: [] for n in ARM26C_NS}
    micro_by_n: Dict[int, List[Tuple[Fraction, Fraction]]] = {n: [] for n in (1165, 1395, 1573)}
    bow_by_n: Dict[int, List[Tuple[Fraction, Fraction]]] = {n: [] for n in (1165, 1395, 1573)}

    for rid in req_ids:
        r = runs_26c.get(rid)
        if not isinstance(r, dict) or not bool(r.get("eligible", False)):
            continue
        or40 = r.get("oracle_q40")
        if not isinstance(or40, dict) or not isinstance(or40.get("c_lo_frac"), Fraction) or not isinstance(or40.get("c_hi_frac"), Fraction):
            unresolved_reasons.append(f"missing_frac_on_eligible:{rid}")
            continue
        iv = (or40["c_lo_frac"], or40["c_hi_frac"])
        n = int(r["n"])
        elig_by_n[n].append(iv)
        if n in (1165, 1395, 1573) and r.get("gauge_mode") == "G1_pinned3dof":
            sname = str(r.get("seed_name", ""))
            if sname in ARM26C_MICRO_SEEDS:
                micro_by_n[n].append(iv)
            elif sname in ARM26C_BOW_SEEDS:
                bow_by_n[n].append(iv)

    for n in ARM26C_NS:
        if len(elig_by_n[n]) == 0:
            unresolved_reasons.append(f"empty_eligible_n{n}")
    for n in (1165, 1395, 1573):
        if len(micro_by_n[n]) == 0:
            unresolved_reasons.append(f"empty_micro_n{n}")
        if len(bow_by_n[n]) == 0:
            unresolved_reasons.append(f"empty_bow_n{n}")

    if unresolved_reasons:
        return {
            "gate": "Gate 26C-CliffAndMicroOdd",
            "branch": 1,
            "verdict": "UNRESOLVED_26C_MissingSubgroupOrStraddle [E]",
            "reasons": unresolved_reasons,
        }

    iv_n = {n: iv_max_enclosure(elig_by_n[n]) for n in ARM26C_NS}
    iv_micro = {n: iv_max_enclosure(micro_by_n[n]) for n in (1165, 1395, 1573)}
    iv_bow = {n: iv_max_enclosure(bow_by_n[n]) for n in (1165, 1395, 1573)}
    min_iv_3 = (
        min(iv_n[n][0] for n in (1165, 1395, 1573)),
        min(iv_n[n][1] for n in (1165, 1395, 1573)),
    )

    c_ctrl = Fraction(295, 1000)
    c_250 = Fraction(250, 1000)
    c_margin = Fraction(2, 1000)

    def _fmt_iv(iv: Tuple[Fraction, Fraction]) -> Dict[str, str]:
        return {"lo": frac_to_dec_directed(iv[0], "d", 25), "hi": frac_to_dec_directed(iv[1], "u", 25)}

    summary_ivs = {
        "iv_n": {str(n): _fmt_iv(iv_n[n]) for n in ARM26C_NS},
        "iv_micro": {str(n): _fmt_iv(iv_micro[n]) for n in (1165, 1395, 1573)},
        "iv_bow": {str(n): _fmt_iv(iv_bow[n]) for n in (1165, 1395, 1573)},
        "min_iv_3": _fmt_iv(min_iv_3),
    }

    if interval_straddles_const(iv_n[697], c_ctrl):
        return {
            "gate": "Gate 26C-CliffAndMicroOdd",
            "branch": 1,
            "verdict": "UNRESOLVED_26C_MissingSubgroupOrStraddle [E]",
            "reasons": ["straddle_n697_0295"],
            **summary_ivs,
        }

    if iv_n[697][0] >= c_ctrl and interval_straddles_const(iv_n[1573], c_250):
        return {
            "gate": "Gate 26C-CliffAndMicroOdd",
            "branch": 1,
            "verdict": "UNRESOLVED_26C_MissingSubgroupOrStraddle [E]",
            "reasons": ["straddle_n1573_0250"],
            **summary_ivs,
        }

    if iv_n[1573][0] >= c_250:
        strad_ns = [
            n for n in (1165, 1395, 1573)
            if interval_straddles_iv(iv_micro[n], iv_add_const(iv_bow[n], c_margin))
        ]
        if strad_ns:
            return {
                "gate": "Gate 26C-CliffAndMicroOdd",
                "branch": 1,
                "verdict": "UNRESOLVED_26C_MissingSubgroupOrStraddle [E]",
                "reasons": [f"straddle_micro_vs_bow_n{n}" for n in strad_ns],
                **summary_ivs,
            }

    if iv_n[697][1] < c_ctrl:
        return {
            "gate": "Gate 26C-CliffAndMicroOdd",
            "branch": 2,
            "verdict": "INCONCLUSIVE_26C_Control697Below0295 [E]",
            **summary_ivs,
        }

    micro_wins = [n for n in (1165, 1395, 1573) if iv_micro[n][0] >= iv_bow[n][1] + c_margin]
    if iv_n[1573][0] >= c_250 and len(micro_wins) >= 2:
        return {
            "gate": "Gate 26C-CliffAndMicroOdd",
            "branch": 3,
            "verdict": "CLIFF_CLOSED_1573_WITH_MICRO_ODD_GAIN [V/E]",
            "micro_beats_bow_ns": micro_wins,
            **summary_ivs,
        }

    if iv_n[1573][0] >= c_250:
        return {
            "gate": "Gate 26C-CliffAndMicroOdd",
            "branch": 4,
            "verdict": "CLIFF_CLOSED_1573_REPAIRED_ROSTER [V/E]",
            "micro_beats_bow_ns": micro_wins,
            **summary_ivs,
        }

    return {
        "gate": "Gate 26C-CliffAndMicroOdd",
        "branch": 5,
        "verdict": "BELOW_0250_ON_1573_IN_C26_ROSTER [V/E]",
        "micro_beats_bow_ns": micro_wins,
        **summary_ivs,
    }


# ---------------------------------------------------------------------------
# 14. Mandatory --smoke-test Suite (ST-1..ST-7, 0 Disk I/O, -W error, Spec v4 §3)
# ---------------------------------------------------------------------------

def _run_st7_gate_unit_tests() -> None:
    # --- Gate 26A-Core tests (all 4 branches + sub-conditions) ---
    def _mk_26a(
        st6: str = "certified",
        conf_st: str = "ok_below_1e7",
        or_ok: bool = True,
        n_out: int = 0,
        st7: Optional[str] = None,
        rk: int = 97,
        nv: int = 50,
        dc: Optional[Fraction] = Fraction(1, 100),
        gn_lt70: bool = True,
        d_f: int = 0,
        pe: bool = False,
        om_st: str = "exact",
        vrot: Optional[float] = 1e-14,
        meig: Optional[float] = 0.05,
        beta: Optional[float] = None,
    ) -> Dict[str, Any]:
        st7_v = st7 if st7 is not None else ("skipped_empty_R" if n_out == 0 else "ok")
        return {
            "oracle85_valid": or_ok,
            "oracle_q85": {"exact_valid": or_ok},
            "n_outside_core": n_out,
            "step7_status": st7_v,
            "step6_status": st6,
            "confirm_info": {"confirm_status": conf_st},
            "gn_info": {"gn_max_res_lt_1e70": gn_lt70},
            "modp_rank_cand": rk,
            "modp_rank_nv_cand": nv,
            "delta_cert_frac": dc,
            "prestress_diag": {
                "d_f": d_f,
                "prestress_eligible": pe,
                "omega_core_status": om_st,
                "virial_rot_resid": vrot,
                "min_eig_Q_ipm": meig,
                "beta_star": beta,
            },
        }

    base_26a = {cid: _mk_26a() for cid in T_26A}
    # B1: missing target
    d_miss = dict(base_26a)
    d_miss.pop("217_c0")
    assert evaluate_gate_26a_core(d_miss)["branch"] == 1
    # B1: Step-7 mismatch
    assert evaluate_gate_26a_core({**base_26a, "217_c0": _mk_26a(n_out=1, st7="failed_step7")})["branch"] == 1
    # B1: Virial residual >= 1e-9 on prestress_eligible
    assert evaluate_gate_26a_core({
        **base_26a,
        "217_c0": _mk_26a(st6="unverified_arch_or_rank_def", d_f=1, pe=True, vrot=1e-8),
    })["branch"] == 1
    # B1: omega_core_status == "failed" or min_eig_Q_ipm is None on prestress_eligible
    assert evaluate_gate_26a_core({
        **base_26a,
        "217_c0": _mk_26a(st6="unverified_arch_or_rank_def", d_f=1, pe=True, om_st="failed"),
    })["branch"] == 1
    assert evaluate_gate_26a_core({
        **base_26a,
        "217_c0": _mk_26a(st6="unverified_arch_or_rank_def", d_f=1, pe=True, meig=None),
    })["branch"] == 1
    # B2: N_f1 >= 5
    d_b2 = {cid: _mk_26a() for cid in T_26A[:5]}
    for cid in T_26A[5:]:
        d_b2[cid] = _mk_26a(st6="unverified_arch_or_rank_def", conf_st="failed_eplus_empty")
    assert evaluate_gate_26a_core(d_b2)["branch"] == 2
    # B3: N_f1 = 2, N_f2 = 3 => N_f1 + N_f2 == 5
    d_b3 = {cid: _mk_26a() for cid in T_26A[:2]}
    for cid in T_26A[2:5]:
        d_b3[cid] = _mk_26a(st6="unverified_arch_or_rank_def", d_f=2, pe=True, vrot=1e-13, meig=1e-5, gn_lt70=True)
    for cid in T_26A[5:]:
        d_b3[cid] = _mk_26a(st6="unverified_arch_or_rank_def", d_f=2, pe=True, vrot=1e-13, meig=-1e-3, beta=-1e-4)
    g26a_b3 = evaluate_gate_26a_core(d_b3)
    assert g26a_b3["branch"] == 3 and g26a_b3["N_f1"] == 2 and g26a_b3["N_f2"] == 3
    # B4: N_f1 = 2, N_f2 = 2 (one has gn_lt70=False!) => sum 4 < 5
    d_b4 = dict(d_b3)
    d_b4[T_26A[4]] = _mk_26a(st6="unverified_arch_or_rank_def", d_f=2, pe=True, vrot=1e-13, meig=1e-5, gn_lt70=False)
    assert evaluate_gate_26a_core(d_b4)["branch"] == 4

    # --- Gate 26B-PocketsAndQuotient tests (all 4 branches + fail-closed sub-conditions) ---
    assert strict_interior_step7_ok(0, "skipped_empty_R", 0) is True
    assert strict_interior_step7_ok(0, "ok", 0) is False
    assert strict_interior_step7_ok(0, "skipped_empty_R", 1) is False
    assert strict_interior_step7_ok(5, "ok", 3) is True
    assert strict_interior_step7_ok(5, "skipped_empty_R", 0) is False
    assert strict_interior_step7_ok(5, "ok", 6) is False
    assert strict_interior_step7_ok(True, "ok", 0) is False

    base_26b_meta = {
        "217_c0": {
            "n_strict_int_base": 100, "base_step7_status": "ok", "n_int_mob_base": 3,
            "c_base_85_lo_frac": Fraction(300000, 1000000), "c_base_85_hi_frac": Fraction(300000, 1000000),
        },
        "506_freshwin": {
            "n_strict_int_base": 300, "base_step7_status": "ok", "n_int_mob_base": 4,
            "c_base_85_lo_frac": Fraction(310000, 1000000), "c_base_85_hi_frac": Fraction(310000, 1000000),
        },
    }
    slots_26b_base: Dict[str, Dict[str, Any]] = {}
    for bname, sids in EXPULSION_SLOT_MANIFEST_26B.items():
        for sid in sids:
            slots_26b_base[sid] = {
                "dispatch_status": "dispatched",
                "exact_valid": True,
                "oracle_q40": {"c_lo_frac": Fraction(290000, 1000000), "c_hi_frac": Fraction(290000, 1000000)},
                "n_strict_int_after": None, "followup_step7_status": None, "n_int_mob_after": None,
            }
    det_ok = {"exact_valid": True, "oracle_q40": {"c_lo_frac": Fraction(31, 100), "c_hi_frac": Fraction(31, 100)}}
    pk_non = {cid: {"all_6_clauses_ok": False, "quotient_lb": None, "hull_iso_card": 1} for cid in T_26A}
    pk_asym = {
        cid: {"all_6_clauses_ok": True, "quotient_lb": 4, "hull_iso_card": 1}
        if idx < 3 else {"all_6_clauses_ok": False, "quotient_lb": None, "hull_iso_card": 2}
        for idx, cid in enumerate(T_26A)
    }

    # B1: baseline strict_interior_step7_ok fails (n_strict=0 with st7='ok')
    assert evaluate_gate_26b_pockets_and_quotient(
        base_26a,
        {**base_26b_meta, "217_c0": {**base_26b_meta["217_c0"], "n_strict_int_base": 0, "base_step7_status": "ok", "n_int_mob_base": 0}},
        slots_26b_base, det_ok, pk_non,
    )["branch"] == 1
    # B1: missing slot, unknown dispatch_status, invalid detached_371
    slots_miss_one = dict(slots_26b_base)
    slots_miss_one.pop("26B_vac_506_freshwin_s3_c5")
    assert evaluate_gate_26b_pockets_and_quotient(base_26a, base_26b_meta, slots_miss_one, det_ok, pk_non)["branch"] == 1
    assert evaluate_gate_26b_pockets_and_quotient(
        base_26a, base_26b_meta,
        {**slots_26b_base, "26B_vac_217_c0_s0_c0": {"dispatch_status": "bogus_status"}},
        det_ok, pk_non,
    )["branch"] == 1
    assert evaluate_gate_26b_pockets_and_quotient(
        base_26a, base_26b_meta, slots_26b_base, {"exact_valid": False}, pk_non,
    )["branch"] == 1
    # B1: qualifying slot missing follow-up
    slots_miss_fu = {
        **slots_26b_base,
        "26B_vac_217_c0_s0_c0": {
            "dispatch_status": "dispatched", "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(300000, 1000000), "c_hi_frac": Fraction(300000, 1000000)},
            "n_strict_int_after": None, "followup_step7_status": None, "n_int_mob_after": None,
        },
    }
    assert evaluate_gate_26b_pockets_and_quotient(base_26a, base_26b_meta, slots_miss_fu, det_ok, pk_non)["branch"] == 1
    # B1: slot straddling c_base_85 - 1e-5
    slots_strad = {
        **slots_26b_base,
        "26B_vac_217_c0_s0_c0": {
            "dispatch_status": "dispatched", "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(299989, 1000000), "c_hi_frac": Fraction(299991, 1000000)},
            "n_strict_int_after": 100, "followup_step7_status": "ok", "n_int_mob_after": 2,
        },
    }
    assert evaluate_gate_26b_pockets_and_quotient(base_26a, base_26b_meta, slots_strad, det_ok, pk_non)["branch"] == 1
    # B2: both targets achieve mobility reduction (including valid empty strict interior -> skipped_empty_R, 0!)
    slots_b2 = {
        **slots_26b_base,
        "26B_vac_217_c0_s0_c0": {
            "dispatch_status": "dispatched", "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(299995, 1000000), "c_hi_frac": Fraction(299996, 1000000)},
            "n_strict_int_after": 0, "followup_step7_status": "skipped_empty_R", "n_int_mob_after": 0,
        },
        "26B_vac_506_freshwin_s0_c0": {
            "dispatch_status": "dispatched", "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(309995, 1000000), "c_hi_frac": Fraction(309996, 1000000)},
            "n_strict_int_after": 300, "followup_step7_status": "ok", "n_int_mob_after": 2,
        },
    }
    assert evaluate_gate_26b_pockets_and_quotient(base_26a, base_26b_meta, slots_b2, det_ok, pk_non)["branch"] == 2
    # B3: >= 3 verified asymmetric pocket families (hullIsoCard == 1, quotient_lb >= 2)
    assert evaluate_gate_26b_pockets_and_quotient(base_26a, base_26b_meta, slots_26b_base, det_ok, pk_asym)["branch"] == 3
    # B4: complement (neither B2 nor B3)
    assert evaluate_gate_26b_pockets_and_quotient(base_26a, base_26b_meta, slots_26b_base, det_ok, pk_non)["branch"] == 4

    # --- Gate 26C-CliffAndMicroOdd tests (all 5 branches + subgroup empty + straddles) ---
    def _mk_26c(
        iv697: Tuple[Fraction, Fraction],
        iv_bow_hi3: Dict[int, Tuple[Fraction, Fraction]],
        iv_mic_hi3: Dict[int, Tuple[Fraction, Fraction]],
        drop_micro_1395: bool = False,
    ) -> Dict[str, Dict[str, Any]]:
        out: Dict[str, Dict[str, Any]] = {}
        for n in ARM26C_NS:
            for s in ARM26C_SEEDS_PINNED:
                rid = f"26C_n{n}_{s}_G1_pinned3dof"
                if n == 697:
                    iv = iv697
                elif s in ARM26C_MICRO_SEEDS:
                    iv = iv_mic_hi3[n]
                else:
                    iv = iv_bow_hi3[n]
                elig = not (drop_micro_1395 and n == 1395 and s in ARM26C_MICRO_SEEDS)
                out[rid] = {
                    "n": n, "seed_name": s, "gauge_mode": "G1_pinned3dof",
                    "eligible": elig, "oracle_q40": {"c_lo_frac": iv[0], "c_hi_frac": iv[1]},
                }
        for n in ARM26C_PAIRED_ORTH_NS:
            for s in ARM26C_PAIRED_ORTH_SEEDS:
                rid = f"26C_n{n}_{s}_G1_orth_se2"
                iv = iv697 if n == 697 else iv_bow_hi3[n]
                out[rid] = {
                    "n": n, "seed_name": s, "gauge_mode": "G1_orth_se2",
                    "eligible": True, "oracle_q40": {"c_lo_frac": iv[0], "c_hi_frac": iv[1]},
                }
        return out

    p300 = (Fraction(300, 1000), Fraction(300, 1000))
    p255 = (Fraction(255, 1000), Fraction(255, 1000))
    p258 = (Fraction(258, 1000), Fraction(258, 1000))
    p240 = (Fraction(240, 1000), Fraction(240, 1000))
    # B1: empty micro subgroup on 1395
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c(p300, {1165: p255, 1395: p255, 1573: p255}, {1165: p258, 1395: p258, 1573: p258}, drop_micro_1395=True)
    )["branch"] == 1
    # B1: straddle 697 at 0.295
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c((Fraction(294, 1000), Fraction(296, 1000)), {1165: p255, 1395: p255, 1573: p255}, {1165: p258, 1395: p258, 1573: p258})
    )["branch"] == 1
    # B1: straddle micro vs bow + 0.002 on 1573 when 1573 >= 0.250
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c(p300, {1165: p255, 1395: p255, 1573: p255}, {1165: p258, 1395: p258, 1573: (Fraction(256, 1000), Fraction(258, 1000))})
    )["branch"] == 1
    # B1: cross-condition regression (control=0.290 < 0.295, bow_1573=0.251, micro_1573=[0.251, 0.254] straddles 0.253 -> Branch 1 per Spec v4 line 174!)
    p290 = (Fraction(290, 1000), Fraction(290, 1000))
    p251 = (Fraction(251, 1000), Fraction(251, 1000))
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c(p290, {1165: p251, 1395: p251, 1573: p251}, {1165: p258, 1395: p258, 1573: (Fraction(251, 1000), Fraction(254, 1000))})
    )["branch"] == 1
    # B2: control 697 < 0.295 (no straddle on 1573)
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c((Fraction(290, 1000), Fraction(294, 1000)), {1165: p255, 1395: p255, 1573: p255}, {1165: p258, 1395: p258, 1573: p258})
    )["branch"] == 2
    # B3: 1573 >= 0.250 AND micro beats bow by >= 0.002 on >= 2 of {1165, 1395, 1573}
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c(p300, {1165: p255, 1395: p255, 1573: p255}, {1165: p258, 1395: p258, 1573: p255})
    )["branch"] == 3
    # B4: 1573 >= 0.250, micro beats bow on only 1 size
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c(p300, {1165: p255, 1395: p255, 1573: p255}, {1165: p258, 1395: p255, 1573: p255})
    )["branch"] == 4
    # B5: 1573 < 0.250 (even if micro straddles bow+0.002 on 1165, branch 1 micro straddle only applies when iv_1573[0] >= 0.250!)
    assert evaluate_gate_26c_cliff_and_micro_odd(
        _mk_26c(p300, {1165: p240, 1395: p240, 1573: p240}, {1165: (Fraction(241, 1000), Fraction(243, 1000)), 1395: p240, 1573: p240})
    )["branch"] == 5


def run_smoke_test() -> None:
    """
    Mandatory --smoke-test suite (ST-1..ST-7, Spec v4 §3):
      0 disk I/O, global warnings.simplefilter("error"), synthetic n in {4, 5, 6, 7, 19, 37, 74, 91}.
    """
    global _SMOKE_MODE
    _SMOKE_MODE = True
    t0 = time.perf_counter()

    # Verify smoke firewall blocks open_tracked
    blocked = False
    try:
        open_tracked("experiments/results/cycle25_postgn_chiral_pockets.json")
    except PermissionError:
        blocked = True
    assert blocked, "Smoke firewall failed to block open_tracked!"

    # --- ST-1 (HiGHS-ZeroWarn) ---
    # 5-variable interior-face LP: min 0 s.t. sum(x) = 5, x_i >= 0.1
    A_eq_1 = sparse.csc_matrix(np.ones((1, 5), dtype=np.float64))
    b_eq_1 = np.array([5.0], dtype=np.float64)
    r_ds = linprog_highs(
        c=np.zeros(5, dtype=np.float64), A_eq=A_eq_1, b_eq=b_eq_1, bounds=[(0.1, 5.0)] * 5, method="highs-ds", presolve=False
    )
    assert r_ds.success and r_ds.x is not None
    r_ipm = linprog_highs(
        c=np.zeros(5, dtype=np.float64),
        A_eq=A_eq_1,
        b_eq=b_eq_1,
        bounds=[(0.1, 5.0)] * 5,
        method="highs-ipm",
        presolve=False,
        ipm_optimality_tolerance=1e-12,
        disable_crossover=True,
    )
    assert r_ipm.success and r_ipm.x is not None
    assert float(np.min(r_ipm.x)) > 0.5, f"IPM not interior: {r_ipm.x}"
    co_nit_st1 = getattr(r_ipm, "crossover_nit", 0)
    assert co_nit_st1 == 0, f"Expected crossover_nit == 0, got {co_nit_st1}"
    print(f"[ST-1] HiGHS-ZeroWarn (ds + ipm crossover_nit={co_nit_st1}, min_x={float(np.min(r_ipm.x)):.3f}): PASS")

    # --- ST-2 (HurwitzBlaschke-DirectedTail) ---
    Q12 = 10 ** 12
    xs7 = [int(round(math.cos(2.0 * math.pi * k / 7.0) * Q12)) for k in range(7)]
    ys7 = [int(round(math.sin(2.0 * math.pi * k / 7.0) * Q12)) for k in range(7)]
    s7, b7 = exact_all_pairs_extrema_bigint(xs7, ys7)
    D7 = math.sqrt(b7 / s7)
    f7 = compute_normal_arc_fourier(xs7, ys7, s7, label="st2_reg7", max_k_hb=400)
    assert f7["hb_partial_sum_K"] <= f7["hb_rhs"] + 1e-12
    assert 0.0 <= f7["hb_gap_K"] <= f7["hb_tail_upper_bound_K"], f7
    barbier_7 = D7 - f7["perim_norm"] / math.pi
    for k in range(1, 11):
        assert 2.0 * f7["even_amplitudes_2_20"][str(2 * k)] <= barbier_7 + 1e-11

    asym5 = [(0, 0), (2, 0), (3, 1), (1, 3), (-1, 2)]
    xs5 = [p[0] * Q12 for p in asym5]
    ys5 = [p[1] * Q12 for p in asym5]
    s5, b5 = exact_all_pairs_extrema_bigint(xs5, ys5)
    D5 = math.sqrt(b5 / s5)
    f5 = compute_normal_arc_fourier(xs5, ys5, s5, label="st2_asym5", max_k_hb=400)
    assert f5["hb_partial_sum_K"] <= f5["hb_rhs"] + 1e-12
    assert 0.0 <= f5["hb_gap_K"] <= f5["hb_tail_upper_bound_K"], f5
    barbier_5 = D5 - f5["perim_norm"] / math.pi
    for k in range(1, 11):
        assert 2.0 * f5["even_amplitudes_2_20"][str(2 * k)] <= barbier_5 + 1e-11
    print(
        f"[ST-2] HurwitzBlaschke-DirectedTail (reg7 gap={f7['hb_gap_K']:.3e} <= {f7['hb_tail_upper_bound_K']:.3e}, "
        f"asym5 gap={f5['hb_gap_K']:.3e} <= {f5['hb_tail_upper_bound_K']:.3e}): PASS"
    )

    # --- ST-3 (Stiemke-NoCatch22 & Weyl-Farkas) ---
    # 3a: Unit square + 2 redundant non-supporting edges on 6 vertices (equality-first Step-3 IPM + confirm loop)
    P_sq6 = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0], [0.5, 0.2], [0.5, 0.8]], dtype=np.float64)
    s_sq6 = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (2, 5)]
    c_sq6 = [(0, 2), (1, 3)]
    M_sq6 = build_unit_eq_matrix_f64(P_sq6, [0, 1, 2, 3, 4, 5], s_sq6, c_sq6)
    _ts6, w_ipm6, m_ipm6 = _solve_step3_equality_first_ipm(M_sq6, len(s_sq6), len(c_sq6))
    assert _ts6 is None and w_ipm6 is not None and m_ipm6 == "exact"
    # Regression (Blocker 1): 161-site huge-translation exact extrema oracle must never report false collision (0, 25600)
    s_tr, b_tr = exact_all_pairs_extrema_bigint([10**85 + i for i in range(161)], [10**85] * 161)
    assert (s_tr, b_tr) == (1, 25600), f"Translation regression failed: {(s_tr, b_tr)}"
    # Regression (Blocker 2): coincident 4-site input returns typed invalid row cleanly without ZeroDivisionError
    opt_coinc = run_d2_hybrid_v2_and_monotonic_q40_polish(
        np.array([[0.0, 0.0], [0.0, 0.0], [1.0, 0.0], [0.0, 1.0]], dtype=np.float64),
        gauge_mode="G1_pinned3dof", max_iter=5, polish_iters=2, label="st3_coinc4",
    )
    assert opt_coinc["exact_valid"] is False and opt_coinc["eligible"] is False and opt_coinc["stop_reason"] == "invalid_coincident_init"
    s_keep6 = [e for idx_s, e in enumerate(s_sq6) if float(w_ipm6[idx_s]) >= 1e-9]
    c_keep6 = [e for idx_c, e in enumerate(c_sq6) if float(w_ipm6[len(s_sq6) + idx_c]) >= 1e-9]
    v_keep6 = sorted({v for e in s_keep6 + c_keep6 for v in e})
    conf6 = _stall_free_confirm_loop_norm(P_sq6, v_keep6, s_keep6, c_keep6, max_passes=20, z_drop=1e-7, z_confirm_tol=1e-7)
    assert conf6["ok"] and conf6["max_z_final"] <= 1e-9 and conf6["v_core"] == [0, 1, 2, 3], conf6
    # Also directly exercise z_drop = 1e-7 stripping on unstripped 6-vertex graph
    conf6_direct = _stall_free_confirm_loop_norm(P_sq6, [0, 1, 2, 3, 4, 5], s_sq6, c_sq6, max_passes=20, z_drop=1e-7, z_confirm_tol=1e-7)
    assert conf6_direct["ok"] and conf6_direct["n_dropped_struts"] == 2 and conf6_direct["v_core"] == [0, 1, 2, 3], conf6_direct
    mp_sq4 = modp_rank_unrounded_m_raw([0, 10**10, 10**10, 0], [0, 0, 10**10, 10**10], [0, 1, 2, 3], conf6_direct["s_core"], conf6_direct["c_core"])
    assert mp_sq4["ok"] and mp_sq4["rank_mod_p"] == 5, mp_sq4

    # 3b: Exact 3-by-4 rectangle (rational unit vectors 3/5, 4/5) -> mod-p rank & Weyl-Farkas
    S_r4 = 10 ** 10
    xs_r4 = [0, 3 * S_r4, 3 * S_r4, 0]
    ys_r4 = [0, 0, 4 * S_r4, 4 * S_r4]
    s_r4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    c_r4 = [(0, 2), (1, 3)]
    mp_r4 = modp_rank_unrounded_m_raw(xs_r4, ys_r4, [0, 1, 2, 3], s_r4, c_r4)
    assert mp_r4["ok"] and mp_r4["rank_mod_p"] == 5, mp_r4
    omega_r4 = [Fraction(3, 5), Fraction(4, 5), Fraction(3, 5), Fraction(4, 5), Fraction(1, 1), Fraction(1, 1)]
    wf_r4 = certify_weyl_rank_and_farkas(xs_r4, ys_r4, [0, 1, 2, 3], s_r4, c_r4, omega_r4)
    assert wf_r4["ok"] and wf_r4["delta_cert_frac"] > 0, wf_r4
    print(f"[ST-3] Stiemke-NoCatch22 & Weyl-Farkas (sq6 core=4, rect3x4 rank=5, delta={wf_r4['delta_cert_str'][:12]}): PASS")

    # --- ST-4 (MidpointContraction & Connelly-VirialRot — Fixtures 4a, 4b, 4c) ---
    P5 = np.array([[0.0, 0.0], [-1.0, 0.0], [1.0, 0.0], [0.0, 2.0], [0.0, -2.0]], dtype=np.float64)
    xs5_int = [0, -10**10, 10**10, 0, 0]
    ys5_int = [0, 0, 0, 2 * 10**10, -2 * 10**10]
    sqrt5 = math.sqrt(5.0)

    # Fixture 4a: Unbraced 180° strut midpoint
    s4a = [(0, 1), (0, 2), (3, 4)]
    c4a = [(1, 3), (1, 4), (2, 3), (2, 4)]
    om4a = np.array([1.0 / sqrt5, 1.0 / sqrt5, 2.0 / sqrt5, 0.5, 0.5, 0.5, 0.5], dtype=np.float64)
    mc4a = single_pass_midpoint_contraction_diag(P5, xs5_int, ys5_int, [0, 1, 2, 3, 4], s4a, c4a)
    assert mc4a["n_midpoints_contracted"] == 1 and mc4a["contracted_vertices"] == [0], mc4a
    assert mc4a["exact_int_midpoint_ok"] is True and mc4a["left_nullity_contracted_f64"] == 3, mc4a
    pr4a = run_connelly_prestress_diag_f64(P5, 4.0, [0, 1, 2, 3, 4], s4a, c4a, omega_override=om4a, allow_kick=False, label="st4a")
    assert pr4a["left_nullity_f64"] == 4 and pr4a["d_f"] == 1, pr4a
    assert pr4a["virial_rot_resid"] < 1e-12, pr4a
    assert pr4a["min_eig_Q_ipm"] < -0.5 and abs(pr4a["min_eig_Q_ipm"] - (-sqrt5 / 2.0)) < 1e-9, pr4a

    # Fixture 4b: Taut-cable midpoint (dual of 4a)
    c4b = [(0, 1), (0, 2), (3, 4)]
    s4b = [(1, 3), (1, 4), (2, 3), (2, 4)]
    om4b = np.array([sqrt5 / 4.0, sqrt5 / 4.0, sqrt5 / 4.0, sqrt5 / 4.0, 0.5, 0.5, 1.0], dtype=np.float64)
    pr4b = run_connelly_prestress_diag_f64(P5, 4.0, [0, 1, 2, 3, 4], s4b, c4b, omega_override=om4b, allow_kick=False, label="st4b")
    assert pr4b["left_nullity_f64"] == 4 and pr4b["d_f"] == 1, pr4b
    assert pr4b["virial_rot_resid"] < 1e-12, pr4b
    assert pr4b["min_eig_Q_ipm"] > 0.5 and abs(pr4b["min_eig_Q_ipm"] - 1.25) < 1e-9, pr4b

    # Fixture 4c: Braced 5-site diamond (first-order rigid)
    s4c = [(0, 1), (0, 2), (0, 3), (0, 4)]
    c4c = [(1, 3), (1, 4), (2, 3), (2, 4)]
    pr4c = run_connelly_prestress_diag_f64(P5, 4.0, [0, 1, 2, 3, 4], s4c, c4c, allow_kick=False, label="st4c")
    assert pr4c["left_nullity_f64"] == 3 and pr4c["d_f"] == 0 and pr4c["prestress_eligible"] is False, pr4c
    print(
        f"[ST-4] MidpointContraction & Connelly-VirialRot "
        f"(4a eig={pr4a['min_eig_Q_ipm']:.5f}, 4b eig={pr4b['min_eig_Q_ipm']:.5f}, 4c d_f={pr4c['d_f']}): PASS"
    )

    # --- ST-5 (GrainCover-Approx & Arm26B-Clauses — Fixtures 5a, 5b, 5c, 5d) ---
    # Fixture 5a: 19-point A2 hex disk (a^2 + ab + b^2 <= 4)
    pts19 = [
        [float(a) + 0.5 * float(b), SQRT3_HALF * float(b)]
        for a in range(-4, 5) for b in range(-4, 5)
        if a * a + a * b + b * b <= 4
    ]
    assert len(pts19) == 19
    g5a = compute_exploratory_k3_grains_f64(np.array(pts19, dtype=np.float64), list(range(19)), 19)
    assert g5a["n_a2_grains"] == 1 and g5a["g_cover_approx"] == 1 and g5a["n_unit_triangles_shell"] == 24, g5a

    # Fixture 5b: Two disjoint 15°-rotated 37-point A2 hex disks (a^2+ab+b^2 <= 9, sep (20, 0), n=74)
    disk37 = np.array([
        [float(a) + 0.5 * float(b), SQRT3_HALF * float(b)]
        for a in range(-5, 6) for b in range(-5, 6)
        if a * a + a * b + b * b <= 9
    ], dtype=np.float64)
    assert len(disk37) == 37
    th15 = math.radians(15.0)
    R15 = np.array([[math.cos(th15), -math.sin(th15)], [math.sin(th15), math.cos(th15)]], dtype=np.float64)
    pts74 = np.vstack([disk37, (disk37 @ R15.T) + np.array([20.0, 0.0])])
    g5b = compute_exploratory_k3_grains_f64(pts74, list(range(74)), 74)
    assert g5b["n_a2_grains"] == 2 and g5b["g_cover_approx"] == 2 and g5b["n_unit_triangles_shell"] == 108, g5b

    # Fixture 5c: 7-site square-shell clauses_failed
    S_f7 = 10 ** 10
    xs_f7 = [0, 6 * S_f7, 6 * S_f7, 0, 2 * S_f7, 4 * S_f7, 2 * S_f7]
    ys_f7 = [0, 0, 6 * S_f7, 6 * S_f7, 3 * S_f7, 2 * S_f7, 4 * S_f7]
    s_f7, b_f7 = exact_all_pairs_extrema_bigint(xs_f7, ys_f7)
    assert s_f7 == S_f7 * S_f7
    st7_f7 = step7_certify_rho_indiv(xs_f7, ys_f7, s_f7, b_f7, [6])
    assert st7_f7["n_certified_mobile"] == 1
    pk_5c = verify_pocket_switch_family_exact("st5c_n7", xs_f7, ys_f7, s_f7, b_f7, st7_f7["witnesses"])
    assert pk_5c["status"] == "clauses_failed" and pk_5c["quotient_lb"] is None and pk_5c["evidence_tag"].startswith("[E]"), pk_5c

    # Fixture 5d: collinear boundary exclusion on 6-point square
    S_f6 = 10 ** 10
    xs_f6 = [0, 2 * S_f6, 2 * S_f6, 0, S_f6, S_f6]
    ys_f6 = [0, 0, 2 * S_f6, 2 * S_f6, 0, S_f6]
    hull_f6, _ = exact_integer_convex_hull_ccw(xs_f6, ys_f6)
    strict_f6 = [v for v in range(6) if is_strict_interior_vertex(xs_f6, ys_f6, hull_f6, v)]
    assert strict_f6 == [5], f"Expected strict interior [5], got {strict_f6}"
    print(f"[ST-5] GrainCover-Approx (5a g=1, 5b g=2) & Arm26B-Clauses (5c failed, 5d strict=[5]): PASS")

    # --- ST-6 (D2_hybrid_v2 & G1_orth_se2 on shared n=91 seed) ---
    P91_seed, _m91, sha91, pre_h3_91 = build_arm26c_seed(91, "s_micro3_h025_bow", [0, 0])
    opt_pin = run_d2_hybrid_v2_and_monotonic_q40_polish(
        P91_seed.copy(), gauge_mode="G1_pinned3dof", max_iter=60, polish_iters=20, compute_fourier=True, label="st6_pin91"
    )
    opt_orth = run_d2_hybrid_v2_and_monotonic_q40_polish(
        P91_seed.copy(), gauge_mode="G1_orth_se2", max_iter=60, polish_iters=20, compute_fourier=True, label="st6_orth91"
    )
    assert opt_pin["init_array_sha256"] == sha91 and opt_orth["init_array_sha256"] == sha91
    assert opt_pin["exact_valid"] and opt_orth["exact_valid"]
    for orec in (opt_pin, opt_orth):
        if orec["polish_accepted_monotonic"]:
            s_pre = int(orec["oracle_q40_pre_polish"]["min_d2_int"])
            b_pre = int(orec["oracle_q40_pre_polish"]["max_d2_int"])
            s_post = int(orec["oracle_q40_post_polish"]["min_d2_int"])
            b_post = int(orec["oracle_q40_post_polish"]["max_d2_int"])
            assert b_post * s_pre <= b_pre * s_post
    print(
        f"[ST-6] D2_hybrid_v2 & G1_orth_se2 (n=91 shared sha256={sha91[:12]}, "
        f"pin c={opt_pin['oracle_q40']['c_lo_f64']:.5f}, orth c={opt_orth['oracle_q40']['c_lo_f64']:.5f}): PASS"
    )

    # --- ST-7 (Gate-Partition) ---
    _run_st7_gate_unit_tests()
    print(f"[ST-7] Gate-Partition (all branches of Gates 26A, 26B, 26C): PASS")
    assert _UNEXPECTED_WARNINGS_CAPTURED == 0
    print(f"[SMOKE ALL PASS] 7/7 groups verified, 0 disk I/O, 0 unexpected warnings ({time.perf_counter()-t0:.2f}s)")


# ---------------------------------------------------------------------------
# 15. Allowlisted Decoder, Multiprocessing Workers, Sealed Runner & CLI
# ---------------------------------------------------------------------------

def _decode_allowlisted_cert_entry(
    rel_path: str, entry: Dict[str, Any], expected_n: int, mode: str
) -> Tuple[List[int], List[int], Dict[str, Any]]:
    assert_not_n_confirm(expected_n, f"decode:{rel_path}")
    if mode == "c20_q85":
        assert int(entry["rat_denom_pow10"]) == 85
        xs = [int(s) for s in entry["xs_int_str"]]
        ys = [int(s) for s in entry["ys_int_str"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q85)
        assert or_eval["exact_valid"]
        return xs, ys, or_eval
    if mode in ("c22_q40", "c23_q40"):
        assert int(entry["Q"]) == Q40
        xs = [int(x) for x in entry["xs_int"]]
        ys = [int(y) for y in entry["ys_int"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q40)
        assert or_eval["exact_valid"]
        assert or_eval["min_d2_int"] == int(entry["min_d2_int"])
        assert or_eval["max_d2_int"] == int(entry["max_d2_int"])
        return xs, ys, or_eval
    if mode in ("c24_str", "c25_str"):
        q_raw = str(entry["Q"])
        if q_raw == "1e85":
            Q_use = Q85
        elif q_raw == str(Q40):
            Q_use = Q40
        else:
            raise ValueError(f"Unexpected Q string: {q_raw!r}")
        xs = [int(s) for s in entry["xs_int_str"]]
        ys = [int(s) for s in entry["ys_int_str"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q_use)
        assert or_eval["exact_valid"]
        assert or_eval["min_d2_int"] == int(entry["min_d2_int_str"])
        assert or_eval["max_d2_int"] == int(entry["max_d2_int_str"])
        return xs, ys, or_eval
    raise ValueError(f"Unknown decode mode: {mode}")


def _worker_arm26a(task: Dict[str, Any]) -> Dict[str, Any]:
    res = certify_stage2_c26(
        task["xs_in"], task["ys_in"], task["oracle_in"], task["run_label"], allow_kick=True
    )
    res["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return res


def _worker_arm26b_slot(task: Dict[str, Any]) -> Dict[str, Any]:
    res = run_expulsion_slot_and_followup(
        slot_id=task["slot_id"],
        target_name=task["target_name"],
        site_idx=task["site_idx"],
        cav_idx=task["cav_idx"],
        v_rat=task["v_rat"],
        cav_info=task["cav_info"],
        P_base=np.array(task["P_base"], dtype=np.float64),
        c_base_85_lo=task["c_base_85_lo"],
        n_int_mob_base=task["n_int_mob_base"],
    )
    res["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return res


def _worker_arm26c_run(task: Dict[str, Any]) -> Dict[str, Any]:
    res = run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_init=np.array(task["P_init"], dtype=np.float64),
        gauge_mode=task["gauge_mode"],
        r0=0.08,
        r_max=0.15,
        max_iter=220,
        polish_iters=60,
        compute_fourier=True,
        label=task["run_id"],
    )
    res["run_id"] = task["run_id"]
    res["seed_name"] = task["seed_name"]
    res["seed_sha256"] = task["seed_sha256"]
    res["seed_norm_mult"] = task["seed_norm_mult"]
    res["pre_sltp_abs_hhat3"] = task["pre_sltp_abs_hhat3"]
    res["post_sltp_abs_hhat3"] = (
        float(res["fourier"]["mode_amplitudes_1_12"]["3"]) if isinstance(res.get("fourier"), dict) else None
    )
    assert res["init_array_sha256"] == task["seed_sha256"], "Bit-exact seed SHA mismatch!"
    res["unexpected_warnings_captured"] = _UNEXPECTED_WARNINGS_CAPTURED
    return res


def _strip_cert_for_json(rec: Dict[str, Any]) -> Dict[str, Any]:
    drop = {"xs85", "ys85", "cert_payload", "v_core", "unexpected_warnings_captured"}
    out: Dict[str, Any] = {}
    for k, v in rec.items():
        if k in drop or k.endswith("_frac"):
            continue
        if k in ("oracle_q85", "step7") and isinstance(v, dict):
            out[k] = strip_frac_fields(v)
        else:
            out[k] = v
    return out


def _strip_slot_for_json(sl: Dict[str, Any]) -> Dict[str, Any]:
    drop = {"xs40", "ys40", "followup_step7_witnesses", "unexpected_warnings_captured"}
    out: Dict[str, Any] = {}
    for k, v in sl.items():
        if k in drop or k.endswith("_frac"):
            continue
        if k == "oracle_q40" and isinstance(v, dict):
            out[k] = strip_frac_fields(v)
        else:
            out[k] = v
    return out


def _fmt_opt_f(val: Any, fmt: str = ".6f") -> str:
    if isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val)):
        return format(float(val), fmt)
    return "NA"


def _strip_26c_run_for_json(r: Dict[str, Any]) -> Dict[str, Any]:
    drop = {"xs40", "ys40", "unexpected_warnings_captured"}
    out: Dict[str, Any] = {}
    for k, v in r.items():
        if k in drop or k.endswith("_frac"):
            continue
        if k == "oracle_q40" and isinstance(v, dict):
            out[k] = strip_frac_fields(v)
        else:
            out[k] = v
    return out


def _get_git_head_sha() -> str:
    try:
        out = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True).strip()
        return out
    except Exception:
        return "unknown"


def run_full_sealed(workers: int = 8) -> None:
    t_start = time.perf_counter()
    start_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    print(f"[C26] Starting sealed execution ({SPEC_ID}), workers={workers}")

    # Load all 7 SHA-256 pinned allowlisted inputs via pre-open firewall
    c20_coords = load_tracked_json("experiments/results/cycle20_u8_highprec_coords.json.gz")
    c22_coords = load_tracked_json("experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz")
    c23_coords = load_tracked_json("experiments/results/cycle23_converged_kkt_arch_coords.json.gz")
    c23_meta = load_tracked_json("experiments/results/cycle23_converged_kkt_arch.json")
    c24_coords = load_tracked_json("experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz")
    c25_coords = load_tracked_json("experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz")
    c25_meta = load_tracked_json("experiments/results/cycle25_postgn_chiral_pockets.json")

    grid228_centers: Dict[int, List[int]] = {
        n_g: [int(x) for x in c23_meta["baselines"]["grid228_verified"][str(n_g)]["center_uv30"]]
        for n_g in ARM26C_NS
    }

    # Decode all 9 pinned Arm 26A targets (Spec v4 §2.1)
    t26a_specs = [
        ("217_c0", "experiments/results/cycle20_u8_highprec_coords.json.gz", c20_coords["C15_n217_a2_reul3_1"], 217, "c20_q85"),
        ("506_c22win", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["arm2a_n506_c22win_q40"], 506, "c23_q40"),
        ("506_freshwin", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["arm2b_n506_fresh_winner_q40"], 506, "c23_q40"),
        ("697_c22win", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["arm2a_n697_c22win_q40"], 697, "c23_q40"),
        ("c25_winner_697", "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz", c25_coords["certificates"]["25B_winner_n697_q40"], 697, "c25_str"),
        ("1261_uncon_win", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["2C-B1-uncon_n1261_winner_q40"], 1261, "c23_q40"),
        ("1483_d6_c22win", "experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz", c22_coords["certificates"]["armB1_n1483_d6_winner"], 1483, "c22_q40"),
        ("1483_uncon_c24win", "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz", c24_coords["certificates"]["24A_bkl_1483_d6_c22win_ctrl_nokick"], 1483, "c24_str"),
        ("c25_winner_1573", "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz", c25_coords["certificates"]["25B_winner_n1573_q40"], 1573, "c25_str"),
    ]
    decoded_26a: Dict[str, Dict[str, Any]] = {}
    for cid, rp, ent, n_exp, mode in t26a_specs:
        xs, ys, or_ev = _decode_allowlisted_cert_entry(rp, ent, n_exp, mode)
        decoded_26a[cid] = {"xs": xs, "ys": ys, "oracle": or_ev, "n": n_exp}

    # Decode exact pinned Arm 26B source frames: 25A_base_217_c0 and 25A_base_506_freshwin
    c25_base_frames: Dict[str, Dict[str, Any]] = {}
    for bname, ckey, n_exp in (
        ("217_c0", "25A_base_217_c0", 217),
        ("506_freshwin", "25A_base_506_freshwin", 506),
    ):
        xs_b, ys_b, or_b = _decode_allowlisted_cert_entry(
            "experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz",
            c25_coords["certificates"][ckey],
            n_exp,
            "c25_str",
        )
        c25_base_frames[bname] = {"xs": xs_b, "ys": ys_b, "oracle": or_b, "n": n_exp}

    print(f"[C26] Decoded and verified all 9 Arm 26A targets + 2 Arm 26B source frames ({time.perf_counter()-t_start:.1f}s)")

    all_persisted_coords: Dict[str, Any] = {}
    total_unexpected_warnings = _UNEXPECTED_WARNINGS_CAPTURED

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        # ------------------------------------------------------------------
        # ARM 26A: 9-Target Multi-Scale Post-GN Certification + Prestress Diag
        # ------------------------------------------------------------------
        print("[C26] Arm 26A: Running compound multi-scale post-GN certification + prestress diag on 9 targets...")
        t_26a_tasks = [
            {
                "xs_in": decoded_26a[cid]["xs"],
                "ys_in": decoded_26a[cid]["ys"],
                "oracle_in": decoded_26a[cid]["oracle"],
                "run_label": cid,
            }
            for cid in T_26A
        ]
        certs_26a: Dict[str, Dict[str, Any]] = {}
        for res in ex.map(_worker_arm26a, t_26a_tasks):
            cid = res["run_label"]
            certs_26a[cid] = res
            total_unexpected_warnings += int(res.get("unexpected_warnings_captured", 0))
            all_persisted_coords[f"26A_base_{cid}"] = res["cert_payload"]
            pd = res["prestress_diag"]
            mc = res.get("contracted_core_diag") or {}
            print(
                f"  [26A] {cid}: {res['step6_status']} conf={res['confirm_info'].get('confirm_status')} "
                f"aug={res['aug_info'].get('aug_status')}(+{res['aug_info'].get('n_aug_added', 0)}) "
                f"nv={res['n_v_core']} df={pd.get('d_f')} eig={pd.get('min_eig_Q_ipm')} "
                f"mid={mc.get('n_midpoints_contracted')} ({res['elapsed_sec']:.1f}s)"
            )

        # ------------------------------------------------------------------
        # ARM 26B: Vacancy Expulsion (42 Slots) + Detached-371 + 9-Target Pockets & Grains
        # ------------------------------------------------------------------
        print("[C26] Arm 26B: Computing matched det2>0 baselines, Voronoi expulsion (42 slots), detached-371, pockets & grains...")
        baselines_26b: Dict[str, Dict[str, Any]] = {}
        expulsion_slots: Dict[str, Dict[str, Any]] = {}
        slot_tasks: List[Dict[str, Any]] = []

        for bname, k_vac in (("217_c0", 3), ("506_freshwin", 4)):
            fr = c25_base_frames[bname]
            b_rec = compute_strict_interior_mobility_baseline(fr["xs"], fr["ys"], fr["oracle"], f"25A_base_{bname}")
            baselines_26b[bname] = b_rec
            all_persisted_coords[f"26B_base_step7_{bname}"] = {
                "source_frame": f"25A_base_{bname}",
                "n": b_rec["n"],
                "n_strict_int_base": b_rec["n_strict_int_base"],
                "base_step7_status": b_rec["base_step7_status"],
                "n_int_mob_base": b_rec["n_int_mob_base"],
                "witnesses": b_rec["base_step7_witnesses"],
            }
            b_rec["step7_witnesses_key"] = f"26B_base_step7_{bname}"
            P_b = ints_to_norm_f64(fr["xs"], fr["ys"], int(fr["oracle"]["min_d2_int"]))
            D_b = float(fr["oracle"]["D_lo_f64"])
            sel_sites = [v for v, _r in b_rec["selected_mobile_ge_1e4"][:k_vac]]
            print(
                f"  [26B-Base] {bname}: strict_int={b_rec['n_strict_int_base']} "
                f"mob={b_rec['n_int_mob_base']} selected_ge_1e4={sel_sites}"
            )
            for si in range(k_vac):
                if si >= len(sel_sites):
                    for ci in range(6):
                        sid = f"26B_vac_{bname}_s{si}_c{ci}"
                        expulsion_slots[sid] = {
                            "slot_id": sid,
                            "target": bname,
                            "site_idx": si,
                            "cav_idx": ci,
                            "dispatch_status": "skipped_insufficient_mobile_sites",
                        }
                    continue
                v_rat = sel_sites[si]
                cavs = select_voronoi_cavities_for_site(P_b, D_b, b_rec["hull_ccw"], v_rat, max_cavs=6)
                for ci in range(6):
                    sid = f"26B_vac_{bname}_s{si}_c{ci}"
                    if ci >= len(cavs):
                        expulsion_slots[sid] = {
                            "slot_id": sid,
                            "target": bname,
                            "site_idx": si,
                            "cav_idx": ci,
                            "v_rat": v_rat,
                            "dispatch_status": "skipped_insufficient_cavities",
                        }
                        continue
                    slot_tasks.append({
                        "slot_id": sid,
                        "target_name": bname,
                        "site_idx": si,
                        "cav_idx": ci,
                        "v_rat": v_rat,
                        "cav_info": cavs[ci],
                        "P_base": P_b.tolist(),
                        "c_base_85_lo": b_rec["c_base_85_lo_frac"],
                        "n_int_mob_base": b_rec["n_int_mob_base"],
                    })

        for res_sl in ex.map(_worker_arm26b_slot, slot_tasks):
            sid = res_sl["slot_id"]
            expulsion_slots[sid] = res_sl
            total_unexpected_warnings += int(res_sl.get("unexpected_warnings_captured", 0))
            if res_sl.get("qualifying_followup") and res_sl.get("exact_valid"):
                ckey_sl = f"26B_slot_{sid}_q40"
                or40_sl = res_sl["oracle_q40"]
                all_persisted_coords[ckey_sl] = {
                    "Q": str(Q40),
                    "n": len(res_sl["xs40"]),
                    "slot_id": sid,
                    "target": res_sl["target"],
                    "v_rat": res_sl["v_rat"],
                    "c_lo_str": or40_sl["c_lo_str"],
                    "c_hi_str": or40_sl["c_hi_str"],
                    "min_d2_int_str": or40_sl["min_d2_int_str"],
                    "max_d2_int_str": or40_sl["max_d2_int_str"],
                    "xs_int_str": [str(x) for x in res_sl["xs40"]],
                    "ys_int_str": [str(y) for y in res_sl["ys40"]],
                    "n_strict_int_after": res_sl["n_strict_int_after"],
                    "followup_step7_status": res_sl["followup_step7_status"],
                    "n_int_mob_after": res_sl["n_int_mob_after"],
                    "followup_step7_witnesses": res_sl["followup_step7_witnesses"],
                }
                res_sl["coords_key"] = ckey_sl
                print(
                    f"  [26B-Slot] {sid} (v={res_sl['v_rat']}): QUALIFYING c40={_fmt_opt_f(or40_sl.get('c_lo_f64'))} "
                    f"mob_after={res_sl['n_int_mob_after']} reduced={res_sl['mob_reduced']} ({res_sl['elapsed_sec']:.1f}s)"
                )

        # Zero-parameter detached-371 test (Spec v4 §2.2.2)
        pockets_506_c25 = c25_meta["arm_25c"]["pockets"]["506_freshwin"]["pockets"]
        pk_371_list = [pk for pk in pockets_506_c25 if int(pk["vertex"]) == 371]
        assert len(pk_371_list) == 1, f"Expected unique vertex 371 pocket in C25 JSON, got {len(pk_371_list)}"
        dx_371 = int(pk_371_list[0]["dx_str"])
        dy_371 = int(pk_371_list[0]["dy_str"])
        fr_506 = c25_base_frames["506_freshwin"]
        s0_506 = int(fr_506["oracle"]["min_d2_int"])
        b0_506 = int(fr_506["oracle"]["max_d2_int"])
        xs_det = list(fr_506["xs"])
        ys_det = list(fr_506["ys"])
        xs_det[371] += dx_371
        ys_det[371] += dy_371
        s_det_new, b_det_new = exact_all_pairs_extrema_bigint(xs_det, ys_det)
        assert (s_det_new, b_det_new) == (s0_506, b0_506), (
            f"Detached-371 exact extrema mismatch: {(s_det_new, b_det_new)} != {(s0_506, b0_506)}"
        )
        P_det_init = ints_to_norm_f64(xs_det, ys_det, s_det_new)
        opt_det = run_d2_hybrid_v2_and_monotonic_q40_polish(
            P_det_init,
            gauge_mode="G1_pinned3dof",
            r0=0.08,
            r_max=0.15,
            max_iter=150,
            polish_iters=60,
            compute_fourier=False,
            label="26B_detached_371",
        )
        det_coords_key: Optional[str] = None
        if opt_det["exact_valid"]:
            or40_d = opt_det["oracle_q40"]
            det_coords_key = "26B_detached_371_q40"
            all_persisted_coords[det_coords_key] = {
                "Q": str(Q40),
                "n": len(opt_det["xs40"]),
                "c_lo_str": or40_d["c_lo_str"],
                "c_hi_str": or40_d["c_hi_str"],
                "min_d2_int_str": or40_d["min_d2_int_str"],
                "max_d2_int_str": or40_d["max_d2_int_str"],
                "xs_int_str": [str(x) for x in opt_det["xs40"]],
                "ys_int_str": [str(y) for y in opt_det["ys40"]],
            }
        det_upg_rec: Optional[Dict[str, Any]] = None
        if opt_det["exact_valid"] and opt_det["oracle_q40"]["c_hi_frac"] >= fr_506["oracle"]["c_lo_frac"] + Fraction(1, 10**5):
            det_upg = certify_stage2_c26(opt_det["xs40"], opt_det["ys40"], opt_det["oracle_q40"], "26B_detached_371_upgrade")
            all_persisted_coords["26B_detached_371_q85"] = det_upg["cert_payload"]
            det_upg_rec = _strip_cert_for_json(det_upg)
        detached_371_rec: Dict[str, Any] = {
            "vertex": 371,
            "dx_str": str(dx_371),
            "dy_str": str(dy_371),
            "exact_extrema_preserved": True,
            "exact_valid": bool(opt_det["exact_valid"]),
            "eligible": bool(opt_det["eligible"]),
            "stop_reason": opt_det["stop_reason"],
            "polish_accepted_monotonic": opt_det["polish_accepted_monotonic"],
            "coords_key": det_coords_key,
            "oracle_q40": opt_det["oracle_q40"],
            "q85_upgrade": det_upg_rec,
            "elapsed_sec": opt_det["elapsed_sec"],
        }
        print(
            f"  [26B-Det371] exact_extrema=True, exact_valid={opt_det['exact_valid']}, "
            f"c40=[{_fmt_opt_f(opt_det['oracle_q40'].get('c_lo_f64'))}, {_fmt_opt_f(opt_det['oracle_q40'].get('c_hi_f64'))}] "
            f"base_c85={_fmt_opt_f(fr_506['oracle'].get('c_lo_f64'))} ({opt_det['elapsed_sec']:.1f}s)"
        )

        # Exact Multi-Size IsPocketSwitchFamily [V] & Exploratory K_3-Grain Telemetry [E] across all 9 targets
        pockets_26b: Dict[str, Dict[str, Any]] = {}
        grains_26b: Dict[str, Dict[str, Any]] = {}
        for cid in T_26A:
            c = certs_26a[cid]
            or85 = c.get("oracle_q85", {})
            if not _is_oracle85_ok(c) or "min_d2_int" not in or85 or "max_d2_int" not in or85:
                pockets_26b[cid] = {
                    "label": cid,
                    "n": c["n"],
                    "status": "oracle85_invalid",
                    "n_hull_vertices": 0,
                    "hull_iso_card": None,
                    "n_interior_mobile_ge_1e4": 0,
                    "k_indep": 0,
                    "dropped_zero_step": 0,
                    "all_6_clauses_ok": False,
                    "quotient_lb": None,
                    "raw_quotient_if_valid": None,
                    "m_bf": 0,
                    "n_bf_configs": 0,
                    "bf_all_exact_ok": False,
                    "n_unique_d2_hashes": 0,
                    "pockets": [],
                    "B_verts": [],
                    "evidence_tag": "[E] oracle85_invalid (not a verified IsPocketSwitchFamily)",
                }
                grains_26b[cid] = {
                    "evidence_tag": "[E] oracle85_invalid (grain telemetry skipped)",
                    "shell_source": "oracle85_invalid",
                    "n_shell": 0,
                    "n_unit_triangles_shell": 0,
                    "n_raw_components": 0,
                    "n_a2_grains": 0,
                    "top_grain_tris": [],
                    "g_cover_approx": None,
                    "cover_threshold": 2 * c["n"] - 2,
                }
                print(f"  [26B-Pk/Gr] {cid}: oracle85_invalid (propagated to Gate 26B Branch 1)")
                continue
            xs85, ys85 = c["xs85"], c["ys85"]
            s85, b85 = int(or85["min_d2_int"]), int(or85["max_d2_int"])
            pk = verify_pocket_switch_family_exact(cid, xs85, ys85, s85, b85, c["step7"]["witnesses"])
            pockets_26b[cid] = pk
            P_f64_85 = ints_to_norm_f64(xs85, ys85, s85)
            if pk["all_6_clauses_ok"]:
                shell_v = pk["B_verts"]
                shell_src = "B_verts_verified"
            elif len(c["v_core"]) > 0:
                shell_v = c["v_core"]
                shell_src = "v_core"
            else:
                shell_v = list(range(c["n"]))
                shell_src = "all_vertices"
            gr = compute_exploratory_k3_grains_f64(P_f64_85, shell_v, c["n"])
            gr["shell_source"] = shell_src
            grains_26b[cid] = gr
            print(
                f"  [26B-Pk/Gr] {cid}: pk={pk['status']} k={pk['k_indep']} Aut={pk['hull_iso_card']} "
                f"qlb={pk['quotient_lb']} grains={gr['n_a2_grains']} g_cov={gr['g_cover_approx']}"
            )

        # ------------------------------------------------------------------
        # ARM 26C: 40-Run Bowed vs Micro-Odd & G1_orth_se2 Factorial
        # ------------------------------------------------------------------
        print("[C26] Arm 26C: Building shared seeds & launching 40-run repaired D2_hybrid_v2 factorial...")
        shared_seeds: Dict[Tuple[int, str], Tuple[np.ndarray, float, str, Optional[float]]] = {}
        for n in ARM26C_NS:
            for sname in ARM26C_SEEDS_PINNED:
                shared_seeds[(n, sname)] = build_arm26c_seed(n, sname, grid228_centers[n])

        arm26c_tasks: List[Dict[str, Any]] = []
        for n in ARM26C_NS:
            for sname in ARM26C_SEEDS_PINNED:
                P_s, mult_s, sha_s, pre_h3 = shared_seeds[(n, sname)]
                arm26c_tasks.append({
                    "run_id": f"26C_n{n}_{sname}_G1_pinned3dof",
                    "n": n,
                    "seed_name": sname,
                    "gauge_mode": "G1_pinned3dof",
                    "P_init": P_s.tolist(),
                    "seed_norm_mult": mult_s,
                    "seed_sha256": sha_s,
                    "pre_sltp_abs_hhat3": pre_h3,
                })
        for n in ARM26C_PAIRED_ORTH_NS:
            for sname in ARM26C_PAIRED_ORTH_SEEDS:
                P_s, mult_s, sha_s, pre_h3 = shared_seeds[(n, sname)]
                arm26c_tasks.append({
                    "run_id": f"26C_n{n}_{sname}_G1_orth_se2",
                    "n": n,
                    "seed_name": sname,
                    "gauge_mode": "G1_orth_se2",
                    "P_init": P_s.tolist(),
                    "seed_norm_mult": mult_s,
                    "seed_sha256": sha_s,
                    "pre_sltp_abs_hhat3": pre_h3,
                })
        assert len(arm26c_tasks) == 40

        runs_26c: Dict[str, Dict[str, Any]] = {}
        for res_c in ex.map(_worker_arm26c_run, arm26c_tasks):
            rid = res_c["run_id"]
            runs_26c[rid] = res_c
            total_unexpected_warnings += int(res_c.get("unexpected_warnings_captured", 0))
            or40 = res_c["oracle_q40"]
            print(
                f"  [26C] {rid}: elig={res_c['eligible']} c40={_fmt_opt_f(or40.get('c_lo_f64'))} "
                f"r={res_c['final_r']:.1e} pol={res_c['polish_accepted_monotonic']} "
                f"h3={_fmt_opt_f(res_c.get('pre_sltp_abs_hhat3'), '.4f')}->{_fmt_opt_f(res_c.get('post_sltp_abs_hhat3'), '.4f')} "
                f"({res_c['elapsed_sec']:.1f}s)"
            )

    # Select and persist exact Q = 2^40 Arm 26C winners per size
    arm26c_winners: Dict[str, Any] = {}
    for n in ARM26C_NS:
        elig_n = [r for r in runs_26c.values() if r["n"] == n and r["eligible"]]
        if elig_n:
            elig_n.sort(
                key=lambda r: (r["oracle_q40"]["c_lo_frac"], r["oracle_q40"]["c_hi_frac"], r["run_id"]),
                reverse=True,
            )
            best_r = elig_n[0]
            or40 = best_r["oracle_q40"]
            ckey = f"26C_winner_n{n}_q40"
            all_persisted_coords[ckey] = {
                "Q": str(Q40),
                "n": n,
                "source_run_id": best_r["run_id"],
                "seed_name": best_r["seed_name"],
                "gauge_mode": best_r["gauge_mode"],
                "eligible": True,
                "c_lo_str": or40["c_lo_str"],
                "c_hi_str": or40["c_hi_str"],
                "min_d2_int_str": or40["min_d2_int_str"],
                "max_d2_int_str": or40["max_d2_int_str"],
                "xs_int_str": [str(x) for x in best_r["xs40"]],
                "ys_int_str": [str(y) for y in best_r["ys40"]],
            }
            arm26c_winners[str(n)] = {
                "n": n,
                "winner_eligible": True,
                "source_run_id": best_r["run_id"],
                "seed_name": best_r["seed_name"],
                "gauge_mode": best_r["gauge_mode"],
                "coords_key": ckey,
                "c_lo_str": or40["c_lo_str"],
                "c_hi_str": or40["c_hi_str"],
                "c_lo_f64": or40["c_lo_f64"],
                "c_hi_f64": or40["c_hi_f64"],
            }
        else:
            arm26c_winners[str(n)] = {"n": n, "winner_eligible": False}

    # Evaluate all 3 pre-registered exact Fraction decision gates
    gate_26a = evaluate_gate_26a_core(certs_26a)
    gate_26b = evaluate_gate_26b_pockets_and_quotient(
        certs_26a, baselines_26b, expulsion_slots, detached_371_rec, pockets_26b
    )
    gate_26c = evaluate_gate_26c_cliff_and_micro_odd(runs_26c)

    print(f"[C26] Gate 26A-Core:               B{gate_26a['branch']} — {gate_26a['verdict']}")
    print(f"[C26] Gate 26B-PocketsAndQuotient: B{gate_26b['branch']} — {gate_26b['verdict']}")
    print(f"[C26] Gate 26C-CliffAndMicroOdd:   B{gate_26c['branch']} — {gate_26c['verdict']}")

    assert total_unexpected_warnings == 0, f"Unexpected warnings captured: {total_unexpected_warnings}"

    end_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    out_dir = REPO_ROOT / "experiments" / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "cycle26_stiemke_connelly_pockets.json"
    coords_path = out_dir / "cycle26_stiemke_connelly_pockets_coords.json.gz"

    coords_doc = {
        "spec_id": SPEC_ID,
        "git_head": _get_git_head_sha(),
        "created_utc": end_utc,
        "certificates": all_persisted_coords,
    }
    coords_bytes = json.dumps(coords_doc, indent=2, allow_nan=False).encode("utf-8")
    with gzip.open(coords_path, "wb", compresslevel=6) as gz:
        gz.write(coords_bytes)
    coords_sha256 = sha256_bytes(coords_path.read_bytes())

    pockets_26b_json = {
        cid: {k: v for k, v in pk.items() if k != "B_verts"}
        for cid, pk in pockets_26b.items()
    }
    baselines_26b_json = {
        bname: {k: v for k, v in b.items() if k not in ("hull_ccw", "base_step7_witnesses") and not k.endswith("_frac")}
        for bname, b in baselines_26b.items()
    }
    detached_371_json = {
        k: (strip_frac_fields(v) if k == "oracle_q40" and isinstance(v, dict) else v)
        for k, v in detached_371_rec.items()
    }

    main_doc = {
        "meta": {
            "spec_id": SPEC_ID,
            "script": "experiments/audit_c26_stiemke_connelly_pockets.py",
            "git_head": _get_git_head_sha(),
            "start_utc": start_utc,
            "end_utc": end_utc,
            "elapsed_sec": float(time.perf_counter() - t_start),
            "workers": int(workers),
            "python_version": sys.version.split()[0],
            "platform": platform.platform(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "mpmath_version": mp.__version__,
            "unexpected_warnings_captured": int(total_unexpected_warnings),
            "n_confirm_holdout": sorted(N_CONFIRM),
            "confirm_peeks": 1,
            "tracked_inputs_sha256": dict(_TRACKED_INPUTS_READ),
            "coords_gz_file": "experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz",
            "coords_gz_sha256": coords_sha256,
        },
        "gates": {
            "gate_26a_core": gate_26a,
            "gate_26b_pockets_and_quotient": gate_26b,
            "gate_26c_cliff_and_micro_odd": gate_26c,
        },
        "arm_26a": {
            "targets": list(T_26A),
            "certs": {cid: _strip_cert_for_json(certs_26a[cid]) for cid in T_26A},
        },
        "arm_26b": {
            "matched_strict_interior_baselines": baselines_26b_json,
            "expulsion_slots": {sid: _strip_slot_for_json(expulsion_slots[sid]) for sid in sorted(expulsion_slots)},
            "detached_371": detached_371_json,
            "pockets": pockets_26b_json,
            "exploratory_k3_grains": grains_26b,
        },
        "arm_26c": {
            "ns": list(ARM26C_NS),
            "seeds_pinned": list(ARM26C_SEEDS_PINNED),
            "paired_orth_ns": list(ARM26C_PAIRED_ORTH_NS),
            "paired_orth_seeds": list(ARM26C_PAIRED_ORTH_SEEDS),
            "winners": arm26c_winners,
            "runs": {rid: _strip_26c_run_for_json(runs_26c[rid]) for rid in sorted(runs_26c)},
        },
    }

    json_str = json.dumps(main_doc, indent=2, allow_nan=False)
    json_path.write_text(json_str + "\n", encoding="utf-8")
    print(f"[C26] Wrote {json_path.name} ({len(json_str)} bytes) and {coords_path.name} ({coords_path.stat().st_size} bytes)")
    print(f"[C26] Sealed execution COMPLETE in {time.perf_counter() - t_start:.1f}s")


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #103 Cycle 26 Track 2 Sealed Audit")
    parser.add_argument("--smoke-test", action="store_true", help="Run zero-I/O ST-1..ST-7 smoke suite under -W error")
    parser.add_argument("--workers", type=int, default=8, help="ProcessPoolExecutor worker count for sealed run")
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_test()
    else:
        run_full_sealed(workers=max(1, int(args.workers)))


if __name__ == "__main__":
    main()
