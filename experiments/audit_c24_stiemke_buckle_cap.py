#!/usr/bin/env python3
"""
Erdos Problem #103 — Cycle 24 Track 2 Sealed Investigation
Spec ID: cycle24-stiemke-buckle-cap-v6

Self-contained script (zero imports from audit_c19_* or any prior experiment script).
Implements:
  - Strict pre-open symlink-free allowlist firewall & N_CONFIRM runtime guard
  - Exact single-scale integer oracles (Q = 2^40 & Q = 10^85) with exact binary
    mpmath 1.3.0 `_mpi_` -> Fraction extraction and sign-safe directed 45-digit Decimal
  - All-pairs-checked converged SLTP + L-BFGS-B (unconstrained & oblique-wedge D6 lift)
  - 2-stage 100-digit Stiemke labelled near-core extraction, unrounded M_raw_int mod-p
    rank, signed-magnitude limb BLAS + Python big-int outward Fan-Hoffman Weyl/Farkas
    enclosure, and exact Fraction full-segment rho_indiv certification
  - Arms 24A (Cert + Buckle w/ matched controls), 24B (1483 paired D6/uncon + symbrk),
    24C (697-calibrated hybrid concentric-cap cliff test), 24D (eta-spectrum + fixed-hull)
  - Mutually exclusive single-witness pre-registered Gates 24A, 24B, 24C
"""

from __future__ import annotations

import os

# Pin single-threaded BLAS/OpenMP BEFORE importing NumPy/SciPy (Spec §1.3)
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
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import mpmath as mp
import numpy as np
import scipy
from scipy import optimize, sparse, spatial
from scipy.optimize import OptimizeWarning

# ---------------------------------------------------------------------------
# 1. Constants, Holdout Firewall & Pre-Open Allowlist (Spec §1.1, §1.3)
# ---------------------------------------------------------------------------

SPEC_ID = "cycle24-stiemke-buckle-cap-v6"
SUPERSEDES_SPEC = "cycle24-stiemke-buckle-cap-v5@4f9cb68"
REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

N_CONFIRM: Set[int] = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}
TARGET_NS: Set[int] = {217, 506, 697, 1165, 1261, 1395, 1483, 1573}
SMOKE_ALLOWED_NS: Set[int] = {4, 7, 91, 151}

PINNED_ALLOWLIST: Dict[str, str] = {
    "experiments/results/cycle20_u8_highprec_coords.json.gz":
        "daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080",
    "experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz":
        "e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d",
    "experiments/results/cycle22_vacancy_d6_cliff.json":
        "06ce6aca9c492a7a3f0df028956870089bdf24b77652bce55472d797a88c32cc",
    "experiments/results/cycle23_converged_kkt_arch_coords.json.gz":
        "8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb",
    "experiments/results/cycle23_converged_kkt_arch.json":
        "b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b",
}

Q40 = 1 << 40
Q85 = 10 ** 85
MOD_PRIMES = [1000000007, 1000000009, 1000000021]

SQRT3 = math.sqrt(3.0)
SQRT3_HALF = SQRT3 / 2.0

_SMOKE_MODE = False
_TRACKED_INPUTS_READ: Dict[str, str] = {}
_HIGHS_OPT_WARNINGS_CAPTURED = 0


def assert_not_n_confirm(n: int, context: str = "") -> None:
    if int(n) in N_CONFIRM:
        raise RuntimeError(f"HOLDOUT VIOLATION: n={n} is in N_CONFIRM ({context})")
    if _SMOKE_MODE and int(n) not in SMOKE_ALLOWED_NS:
        raise RuntimeError(f"SMOKE ISOLATION VIOLATION: n={n} not in {SMOKE_ALLOWED_NS} ({context})")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_array(arr: np.ndarray) -> str:
    a = np.ascontiguousarray(arr, dtype=np.float64)
    return hashlib.sha256(a.tobytes()).hexdigest()


def deterministic_seed(arm_id: str, n: int, run_label: str) -> int:
    h = hashlib.sha256(f"c24:{arm_id}:{n}:{run_label}".encode("utf-8")).hexdigest()
    return int(h[:16], 16) % (2**31 - 1)


def open_tracked(rel_path: str) -> bytes:
    """
    Pre-open symlink-free allowlist firewall (Spec §1.1, B-B1).
    Checks allowlist membership and symlink absence BEFORE calling open(),
    hashes exact raw bytes read, and asserts exact pinned SHA-256 match.
    """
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
# 2. Exact Binary `_mpi_` Endpoint Extraction, Directed Decimal & Comparisons
# ---------------------------------------------------------------------------

@contextlib.contextmanager
def iv_workdps(dps: int):
    """Context manager for mp.iv.dps (mpmath 1.3.0 MPIntervalContext has no workdps)."""
    old = mp.iv.dps
    mp.iv.dps = dps
    try:
        yield
    finally:
        mp.iv.dps = old


def mpi_to_frac_pair(iv_val: Any) -> Tuple[Fraction, Fraction]:
    """Extract exact underlying dyadic rational endpoints from mpmath 1.3.0 `_mpi_` (V4-B3)."""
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
    """
    Sign-safe directed Decimal serialization to `sig` significant digits (V4-B3).
    direction == 'd' -> ROUND_FLOOR (guaranteed <= fr)
    direction == 'u' -> ROUND_CEILING (guaranteed >= fr)
    """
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
    s = format(d, "f") if (d == 0 or Decimal("1e-12") <= abs(d) < Decimal("1e20")) else format(d, "e")
    return s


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


def cmp_ge(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> str:
    """Three-way directed interval comparison A >= B."""
    if a[0] >= b[1]:
        return "TRUE"
    if a[1] < b[0]:
        return "FALSE"
    return "UNRESOLVED_INTERVAL"


def cmp_gt(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> str:
    """Three-way directed interval comparison A > B."""
    if a[0] > b[1]:
        return "TRUE"
    if a[1] <= b[0]:
        return "FALSE"
    return "UNRESOLVED_INTERVAL"


def cmp_lt(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> str:
    """Three-way directed interval comparison A < B."""
    if a[1] < b[0]:
        return "TRUE"
    if a[0] >= b[1]:
        return "FALSE"
    return "UNRESOLVED_INTERVAL"


def iv_add_const(a: Tuple[Fraction, Fraction], c: Fraction) -> Tuple[Fraction, Fraction]:
    return (a[0] + c, a[1] + c)


def iv_max_enclosure(ivs: Sequence[Tuple[Fraction, Fraction]]) -> Tuple[Fraction, Fraction]:
    assert len(ivs) > 0, "max_iv called on empty list"
    return (max(x[0] for x in ivs), max(x[1] for x in ivs))


def interval_straddles_const(a: Tuple[Fraction, Fraction], c: Fraction) -> bool:
    return a[0] < c <= a[1]


def interval_straddles_iv(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> bool:
    """True iff A >= B is UNRESOLVED_INTERVAL (i.e. a_hi >= b_lo and a_lo < b_hi)."""
    return a[1] >= b[0] and a[0] < b[1]


# ---------------------------------------------------------------------------
# 3. Exact Single-Scale Big-Integer All-Pairs Oracle (Q = 2^40 & Q = 10^85)
# ---------------------------------------------------------------------------

def exact_all_pairs_extrema_bigint(xs: List[int], ys: List[int]) -> Tuple[int, int]:
    """
    Rigorous all-pairs exact Python big-integer (min_d2_int, max_d2_int) with ZERO
    float64 trust assumptions, accelerated via exact integer box truncation.
    """
    n = len(xs)
    assert n == len(ys) and n >= 2
    max_abs = max(max(abs(x) for x in xs), max(abs(y) for y in ys), 1)

    # Small n: direct exact Python int all-pairs
    if n <= 160:
        s_val = None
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

    # Choose exact power-of-2 shift k so |xs[i] >> k| <= 2^24 (~1.67e7),
    # guaranteeing (|hx_i - hx_j| + 1)^2 + (|hy_i - hy_j| + 1)^2 <= 2*(2^25+1)^2 < 2^52 (exact in int64).
    bits = max_abs.bit_length()
    k = max(0, bits - 24)
    Q_s = 1 << k
    Q_s2 = Q_s * Q_s

    hx = np.array([x >> k for x in xs], dtype=np.int64)
    hy = np.array([y >> k for y in ys], dtype=np.int64)
    assert int(np.max(np.abs(hx))) < (1 << 25) and int(np.max(np.abs(hy))) < (1 << 25)

    # Initial tight exact candidates from float64 pdist + KDTree
    scale_f = float(max_abs)
    pts_f = np.column_stack([
        np.array([x / scale_f for x in xs], dtype=np.float64),
        np.array([y / scale_f for y in ys], dtype=np.float64),
    ])
    tree = spatial.cKDTree(pts_f)
    dists_nn, idxs_nn = tree.query(pts_f, k=2)
    i0 = int(np.argmin(dists_nn[:, 1]))
    j0 = int(idxs_nn[i0, 1])
    s_cand = (xs[i0] - xs[j0]) ** 2 + (ys[i0] - ys[j0]) ** 2

    # Max candidate from convex hull vertices
    try:
        hv = spatial.ConvexHull(pts_f).vertices
    except Exception:
        hv = np.arange(n)
    b_cand = s_cand
    for a_idx in range(len(hv)):
        ia = int(hv[a_idx])
        xa, ya = xs[ia], ys[ia]
        for b_idx in range(a_idx + 1, len(hv)):
            ib = int(hv[b_idx])
            d2 = (xa - xs[ib]) ** 2 + (ya - ys[ib]) ** 2
            if d2 > b_cand:
                b_cand = d2

    # Exact integer thresholds in shifted coordinates:
    # For every pair (i,j):
    #   lo_h2(i,j) * Q_s^2 <= d2_int(i,j) <= hi_h2(i,j) * Q_s^2
    # where adx = |hx[i] - hx[j]|, lo_x = max(0, adx - 1), hi_x = adx + 1.
    # A pair can beat s_cand ONLY IF lo_h2 <= floor(s_cand / Q_s^2).
    # A pair can beat b_cand ONLY IF hi_h2 >= floor(b_cand / Q_s^2) (conservatively ceil - 1 = b_cand // Q_s^2).
    s_thresh = s_cand // Q_s2
    b_thresh = b_cand // Q_s2

    for i in range(n - 1):
        adx = np.abs(hx[i] - hx[i + 1:])
        ady = np.abs(hy[i] - hy[i + 1:])
        lo_x = np.maximum(0, adx - 1)
        lo_y = np.maximum(0, ady - 1)
        lo_h2 = lo_x * lo_x + lo_y * lo_y
        hi_x = adx + 1
        hi_y = ady + 1
        hi_h2 = hi_x * hi_x + hi_y * hi_y

        min_hits = np.nonzero(lo_h2 <= s_thresh)[0]
        if len(min_hits) > 0:
            xi, yi = xs[i], ys[i]
            for off in min_hits:
                j = i + 1 + int(off)
                d2 = (xi - xs[j]) ** 2 + (yi - ys[j]) ** 2
                if d2 < s_cand:
                    s_cand = d2
                    s_thresh = s_cand // Q_s2

        max_hits = np.nonzero(hi_h2 >= b_thresh)[0]
        if len(max_hits) > 0:
            xi, yi = xs[i], ys[i]
            for off in max_hits:
                j = i + 1 + int(off)
                d2 = (xi - xs[j]) ** 2 + (yi - ys[j]) ** 2
                if d2 > b_cand:
                    b_cand = d2
                    b_thresh = b_cand // Q_s2

    return s_cand, b_cand


def eval_exact_oracle_from_ints(
    xs: List[int], ys: List[int], Q: int
) -> Dict[str, Any]:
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
    """Exact integer active-cable count: d2_int * 10^14 >= b * (10^7 - 1)^2 (Spec §3.4)."""
    n = len(xs)
    thresh_num = b * ((10**7 - 1) ** 2)
    scale_14 = 10**14
    max_abs = max(max(abs(x) for x in xs), max(abs(y) for y in ys), 1)
    bits = max_abs.bit_length()
    k = max(0, bits - 24)
    Q_s2 = 1 << (2 * k)
    hx = np.array([x >> k for x in xs], dtype=np.int64)
    hy = np.array([y >> k for y in ys], dtype=np.int64)
    # Pair can satisfy d2_int * 10^14 >= thresh_num ONLY IF hi_h2 * Q_s2 * 10^14 >= thresh_num
    hi_thresh = thresh_num // (Q_s2 * scale_14)
    cnt = 0
    for i in range(n - 1):
        adx = np.abs(hx[i] - hx[i + 1:])
        ady = np.abs(hy[i] - hy[i + 1:])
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


def strip_frac_fields(oracle: Dict[str, Any]) -> Dict[str, Any]:
    """Return JSON-serializable view of oracle dict (dropping Fraction objects)."""
    return {k: v for k, v in oracle.items() if not k.endswith("_frac")}


# ---------------------------------------------------------------------------
# 4. Non-Hanging HiGHS Wrapper & Startup Crossover Probe (S2-B1, Co-Seal Pin 1)
# ---------------------------------------------------------------------------

_HIGHS_CROSSOVER_OFF_CACHED: Any = None


def _probe_highs_crossover_off() -> Any:
    """
    Auto-probe SciPy/HiGHS `run_crossover` disable option ("off" on SciPy >= 1.14 / 1.18.1,
    False on older HiGHS) on a 5-variable interior-face LP (Spec v6 §1.3, V6-B3):
      min -u  s.t.  w1+w2+w3+w4 = 2,  u - w_i <= 0 (i=1..4),  0 <= w_i <= 10,  0 <= u <= 0.25.
    Enabled crossover snaps to a vertex (e.g. [0.25, 0.25, 0.25, 1.25]); disabled crossover
    returns the analytic center [0.5, 0.5, 0.5, 0.5] with explicit crossover_nit == 0.
    Raises RuntimeError if neither option produces verified interior telemetry (zero fail-open).
    """
    global _HIGHS_OPT_WARNINGS_CAPTURED
    c_t = np.array([0.0, 0.0, 0.0, 0.0, -1.0], dtype=np.float64)
    A_eq_t = np.array([[1.0, 1.0, 1.0, 1.0, 0.0]], dtype=np.float64)
    b_eq_t = np.array([2.0], dtype=np.float64)
    A_ub_t = np.array(
        [
            [-1.0, 0.0, 0.0, 0.0, 1.0],
            [0.0, -1.0, 0.0, 0.0, 1.0],
            [0.0, 0.0, -1.0, 0.0, 1.0],
            [0.0, 0.0, 0.0, -1.0, 1.0],
        ],
        dtype=np.float64,
    )
    b_ub_t = np.zeros(4, dtype=np.float64)
    bounds_t = [(0.0, 10.0)] * 4 + [(0.0, 0.25)]
    probe_errors: List[str] = []
    for val in ("off", False):
        opts = {
            "presolve": False,
            "run_crossover": val,
            "maxiter": 50,
            "time_limit": 2.0,
            "threads": 1,
        }
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            try:
                res = optimize.linprog(
                    c=c_t,
                    A_ub=A_ub_t,
                    b_ub=b_ub_t,
                    A_eq=A_eq_t,
                    b_eq=b_eq_t,
                    bounds=bounds_t,
                    method="highs-ipm",
                    options=opts,
                )
            except Exception as exc:
                probe_errors.append(f"{val!r}:exc={type(exc).__name__}:{exc}")
                continue
        bad_warn = False
        for w in caught:
            msg = str(w.message)
            if issubclass(w.category, OptimizeWarning) and "Unrecognized options detected" in msg and (
                "threads" in msg or "run_crossover" in msg
            ):
                _HIGHS_OPT_WARNINGS_CAPTURED += 1
            else:
                bad_warn = True
        co_nit = getattr(res, "crossover_nit", None)
        if (
            not bad_warn
            and res.success
            and res.x is not None
            and co_nit is not None
            and int(co_nit) == 0
            and 0.40 < float(np.min(res.x[:4])) <= float(np.max(res.x[:4])) < 0.60
        ):
            return val
        probe_errors.append(
            f"{val!r}:ok={res.success},bad_warn={bad_warn},co_nit={co_nit},w={None if res.x is None else np.round(res.x[:4], 4).tolist()}"
        )
    raise RuntimeError(
        "HiGHS crossover-disable probe failed (no fail-open permitted, V6-B3): " + "; ".join(probe_errors)
    )


def _get_highs_crossover_off() -> Any:
    global _HIGHS_CROSSOVER_OFF_CACHED
    if _HIGHS_CROSSOVER_OFF_CACHED is None:
        _HIGHS_CROSSOVER_OFF_CACHED = _probe_highs_crossover_off()
    return _HIGHS_CROSSOVER_OFF_CACHED


def linprog_highs(
    c: np.ndarray,
    A_ub: Any = None,
    b_ub: Any = None,
    A_eq: Any = None,
    b_eq: Any = None,
    bounds: Any = None,
    method: str = "highs",
    presolve: bool = True,
    maxiter: int = 50000,
    time_limit: float = 15.0,
    run_crossover: Any = None,
) -> optimize.OptimizeResult:
    global _HIGHS_OPT_WARNINGS_CAPTURED
    opts: Dict[str, Any] = {
        "threads": 1,
        "presolve": bool(presolve),
        "primal_feasibility_tolerance": 1e-9,
        "dual_feasibility_tolerance": 1e-9,
        "maxiter": int(maxiter),
        "time_limit": float(time_limit),
    }
    if run_crossover is not None:
        opts["run_crossover"] = run_crossover
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        res = optimize.linprog(
            c=c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
            bounds=bounds, method=method, options=opts,
        )
    for w in caught:
        msg = str(w.message)
        if issubclass(w.category, OptimizeWarning) and "Unrecognized options detected" in msg and (
            "threads" in msg or "run_crossover" in msg
        ):
            _HIGHS_OPT_WARNINGS_CAPTURED += 1
        else:
            warnings.warn_explicit(w.message, w.category, w.filename, w.lineno)
    return res


# ---------------------------------------------------------------------------
# 5. D6 Exact Whole-Orbit Shells & Linear Oblique-Wedge Parameterization
# ---------------------------------------------------------------------------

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


def count_d6_shells_scalar(n: int) -> Dict[str, Any]:
    """
    Pure scalar D6 origin-shell counting helper (generates ZERO point arrays, V4-B1).
    Counts exact integer shells q = a^2 + ab + b^2 and whole-orbit outer shell fill.
    """
    q_bound = int(math.ceil(n / (2.0 * math.pi / SQRT3) * 1.35)) + 30
    r_lim = math.isqrt(4 * q_bound // 3) + 3
    by_q: Dict[int, Set[Tuple[int, int]]] = {}
    for a in range(-r_lim, r_lim + 1):
        for b in range(-r_lim, r_lim + 1):
            q = a * a + a * b + b * b
            if q <= q_bound:
                by_q.setdefault(q, set()).add((a, b))

    cum = 0
    for q in sorted(by_q.keys()):
        rem_pts = set(by_q[q])
        orbs: List[Tuple[int, Tuple[int, int]]] = []
        while rem_pts:
            seed = min(rem_pts)
            orb = d6_integer_orbit(seed[0], seed[1])
            for pt in orb:
                rem_pts.discard(pt)
            wedge_reps = [(u, v) for (u, v) in orb if u >= 0 and v >= 0 and v <= u]
            rep = min(wedge_reps) if wedge_reps else min(orb)
            orbs.append((len(orb), rep))
        orbs.sort(key=lambda item: (item[0], item[1]))
        shell_sz = sum(o[0] for o in orbs)
        if cum + shell_sz < n:
            cum += shell_sz
            continue
        rem = n - cum
        if rem % 6 != 0:
            return {"reachable": False, "n": n, "q_shell": q, "below_count": cum, "rem": rem}
        size6 = [o for o in orbs if o[0] == 6]
        size12 = [o for o in orbs if o[0] == 12]
        chosen: List[Tuple[int, Tuple[int, int]]] = []
        r_left = rem
        if r_left % 12 == 6:
            if not size6:
                return {"reachable": False, "n": n, "q_shell": q, "below_count": cum, "rem": rem}
            chosen.append(size6[0])
            r_left -= 6
            extra6 = size6[1:]
        else:
            extra6 = size6
        need12 = r_left // 12
        use_p6 = min(need12, len(extra6) // 2)
        for p_idx in range(use_p6):
            chosen.append(extra6[2 * p_idx])
            chosen.append(extra6[2 * p_idx + 1])
        need12 -= use_p6
        if need12 > len(size12):
            return {"reachable": False, "n": n, "q_shell": q, "below_count": cum, "rem": rem}
        chosen.extend(size12[:need12])
        return {
            "reachable": True,
            "n": n,
            "q_shell": q,
            "D_sq_uncompressed": 4 * q,
            "below_count": cum,
            "rem": rem,
            "outer_orbits": chosen,
        }
    return {"reachable": False, "n": n}


def build_d6_origin_cut(n: int) -> Dict[str, Any]:
    """Construct exact whole-orbit D6 origin shell and linear oblique-wedge lift (Spec §2.2, §3.3)."""
    assert_not_n_confirm(n, "build_d6_origin_cut")
    q_bound = int(math.ceil(n / (2.0 * math.pi / SQRT3) * 1.35)) + 30
    r_lim = math.isqrt(4 * q_bound // 3) + 3
    by_q: Dict[int, Set[Tuple[int, int]]] = {}
    for a in range(-r_lim, r_lim + 1):
        for b in range(-r_lim, r_lim + 1):
            q = a * a + a * b + b * b
            if q <= q_bound:
                by_q.setdefault(q, set()).add((a, b))

    cum = 0
    selected_orbs: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = []
    q_shell = -1
    for q in sorted(by_q.keys()):
        rem_pts = set(by_q[q])
        orbs: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = []
        while rem_pts:
            seed = min(rem_pts)
            orb = d6_integer_orbit(seed[0], seed[1])
            for pt in orb:
                rem_pts.discard(pt)
            wedge_reps = [(u, v) for (u, v) in orb if u >= 0 and v >= 0 and v <= u]
            rep = min(wedge_reps) if wedge_reps else min(orb)
            orbs.append((len(orb), rep, orb))
        orbs.sort(key=lambda item: (item[0], item[1]))
        shell_sz = sum(o[0] for o in orbs)
        if cum + shell_sz < n:
            selected_orbs.extend(orbs)
            cum += shell_sz
            continue
        rem = n - cum
        assert rem % 6 == 0, f"n={n} not D6-origin reachable at q={q}, rem={rem}"
        size6 = [o for o in orbs if o[0] == 6]
        size12 = [o for o in orbs if o[0] == 12]
        chosen_outer: List[Tuple[int, Tuple[int, int], List[Tuple[int, int]]]] = []
        r_left = rem
        if r_left % 12 == 6:
            assert len(size6) >= 1, f"n={n} needs size-6 orbit at q={q}"
            chosen_outer.append(size6[0])
            r_left -= 6
            extra6 = size6[1:]
        else:
            extra6 = size6
        need12 = r_left // 12
        use_p6 = min(need12, len(extra6) // 2)
        for p_idx in range(use_p6):
            chosen_outer.append(extra6[2 * p_idx])
            chosen_outer.append(extra6[2 * p_idx + 1])
        need12 -= use_p6
        assert need12 <= len(size12)
        chosen_outer.extend(size12[:need12])
        selected_orbs.extend(chosen_outer)
        q_shell = q
        break

    # Convert canonical integer representatives (a, b) into oblique wedge generators
    # e0 = (1, 0), e30 = (sqrt(3)/2, 1/2).
    # For (a, b) in A2: x = a + b/2, y = (sqrt(3)/2)*b.
    # In oblique basis p = u*e0 + v*e30: v = 2*y = sqrt(3)*b, u = x - (sqrt(3)/2)*v = a - b.
    gens: List[Tuple[str, Tuple[float, ...]]] = []
    for sz, (a, b), _orb in selected_orbs:
        if sz == 1:
            gens.append(("origin", ()))
        elif sz == 6:
            if b == 0:
                gens.append(("ray0", (float(a),)))
            else:
                assert a == b
                gens.append(("ray30", (float(a) * SQRT3,)))
        elif sz == 12:
            v_val = SQRT3 * float(b)
            u_val = float(a - b)
            assert u_val > 1e-5 and v_val > 1e-5
            gens.append(("interior", (u_val, v_val)))
        else:
            raise ValueError(f"Unexpected D6 orbit size {sz}")
    lift = build_d6_oblique_lift(gens)
    assert lift["n"] == n
    lift["q_shell"] = q_shell
    return lift


def build_d6_oblique_lift(gens: List[Tuple[str, Tuple[float, ...]]]) -> Dict[str, Any]:
    """
    Construct exact linear oblique-wedge lift P(theta) = L @ theta (V4-B4).
    Oblique basis: e0 = (1, 0), e30 = (sqrt(3)/2, 1/2).
    Independent exact box bounds:
      ray0: r >= 0.4; ray30: r >= 0.4; interior: u >= 1e-5, v >= 1e-5.
    """
    e0 = np.array([1.0, 0.0], dtype=np.float64)
    e30 = np.array([SQRT3_HALF, 0.5], dtype=np.float64)
    rot6 = [
        np.array([[math.cos(k * math.pi / 3.0), -math.sin(k * math.pi / 3.0)],
                  [math.sin(k * math.pi / 3.0), math.cos(k * math.pi / 3.0)]], dtype=np.float64)
        for k in range(6)
    ]
    d6_mats = d6_float_matrices()

    theta0: List[float] = []
    lbs: List[float] = []
    dof_types: List[str] = []
    rows_l: List[int] = []
    cols_l: List[int] = []
    vals_l: List[float] = []

    pt_idx = 0
    for kind, vals in gens:
        if kind == "origin":
            pt_idx += 1
        elif kind == "ray0":
            c_idx = len(theta0)
            theta0.append(float(vals[0]))
            lbs.append(0.4)
            dof_types.append("ray0")
            for R in rot6:
                vec = R @ e0
                rows_l.extend([2 * pt_idx, 2 * pt_idx + 1])
                cols_l.extend([c_idx, c_idx])
                vals_l.extend([float(vec[0]), float(vec[1])])
                pt_idx += 1
        elif kind == "ray30":
            c_idx = len(theta0)
            theta0.append(float(vals[0]))
            lbs.append(0.4)
            dof_types.append("ray30")
            for R in rot6:
                vec = R @ e30
                rows_l.extend([2 * pt_idx, 2 * pt_idx + 1])
                cols_l.extend([c_idx, c_idx])
                vals_l.extend([float(vec[0]), float(vec[1])])
                pt_idx += 1
        elif kind == "interior":
            cu = len(theta0)
            cv = cu + 1
            theta0.extend([float(vals[0]), float(vals[1])])
            lbs.extend([1e-5, 1e-5])
            dof_types.extend(["u", "v"])
            for M in d6_mats:
                v0 = M @ e0
                v30 = M @ e30
                rows_l.extend([2 * pt_idx, 2 * pt_idx, 2 * pt_idx + 1, 2 * pt_idx + 1])
                cols_l.extend([cu, cv, cu, cv])
                vals_l.extend([float(v0[0]), float(v30[0]), float(v0[1]), float(v30[1])])
                pt_idx += 1
        else:
            raise ValueError(f"Unknown generator kind: {kind}")

    n = pt_idx
    d = len(theta0)
    L = sparse.csc_matrix((vals_l, (rows_l, cols_l)), shape=(2 * n, d), dtype=np.float64)
    th_arr = np.array(theta0, dtype=np.float64)
    P0 = (L @ th_arr).reshape(n, 2)
    return {
        "n": n,
        "d": d,
        "L": L,
        "theta0": th_arr,
        "lbs": np.array(lbs, dtype=np.float64),
        "dof_types": dof_types,
        "gens": gens,
        "P0": P0,
    }


def extract_d6_oblique_fit(P_raw: np.ndarray) -> Dict[str, Any]:
    """
    Deterministic warm D6 orbit extraction (Spec §3.3, V3-B3).
    Returns {"ok": True, "lift": ..., "fit_residual": ...} or {"ok": False, "status": "d6_fit_failed"}.
    """
    n = len(P_raw)
    P = P_raw - np.mean(P_raw, axis=0, keepdims=True)
    radii = np.hypot(P[:, 0], P[:, 1])
    i0 = int(np.argmin(radii))
    if float(radii[i0]) >= 1e-6:
        return {"ok": False, "status": "d6_fit_failed", "reason": "no_origin_vertex"}

    # Sort remaining points by radius and cluster into radial shells (gap > 1e-5)
    other_idx = [i for i in range(n) if i != i0]
    other_idx.sort(key=lambda i: float(radii[i]))
    shells: List[List[int]] = []
    cur_sh: List[int] = [other_idx[0]]
    for idx in other_idx[1:]:
        if float(radii[idx] - radii[cur_sh[-1]]) > 1e-5:
            shells.append(cur_sh)
            cur_sh = [idx]
        else:
            cur_sh.append(idx)
    shells.append(cur_sh)

    sh6 = [sh for sh in shells if len(sh) == 6]
    if not sh6:
        return {"ok": False, "status": "d6_fit_failed", "reason": "no_size6_radial_shell"}

    ref_shell = sh6[0]
    pi3 = math.pi / 3.0
    ang_mods = [math.atan2(float(P[i, 1]), float(P[i, 0])) % pi3 for i in ref_shell]
    theta_ref = min(ang_mods)
    cand_thetas = sorted([theta_ref % pi3, (theta_ref - math.pi / 6.0) % pi3])

    best_fit: Optional[Dict[str, Any]] = None
    for th0 in cand_thetas:
        c, s = math.cos(-th0), math.sin(-th0)
        R = np.array([[c, -s], [s, c]], dtype=np.float64)
        Pr = P @ R.T
        # Fold every non-origin point into fundamental wedge [0, pi/6]
        folded: List[Tuple[float, float, float, float, int]] = []
        for idx in other_idx:
            ang = math.atan2(float(Pr[idx, 1]), float(Pr[idx, 0])) % pi3
            if ang > math.pi / 6.0:
                ang = pi3 - ang
            r = float(math.hypot(Pr[idx, 0], Pr[idx, 1]))
            folded.append((r, ang, r * math.cos(ang), r * math.sin(ang), idx))
        folded.sort(key=lambda t: (round(t[0], 5), round(t[1], 5), t[4]))

        # Greedy deterministic clustering within 1e-5 in folded wedge
        used = [False] * len(folded)
        gens: List[Tuple[str, Tuple[float, ...]]] = [("origin", ())]
        ok_clust = True
        for i in range(len(folded)):
            if used[i]:
                continue
            ri, ai, xi, yi, _ = folded[i]
            cluster = [i]
            used[i] = True
            for j in range(i + 1, len(folded)):
                if used[j]:
                    continue
                if abs(folded[j][0] - ri) > 2e-5:
                    break
                if math.hypot(folded[j][2] - xi, folded[j][3] - yi) <= 1e-5:
                    cluster.append(j)
                    used[j] = True
            rm = float(np.mean([folded[k][0] for k in cluster]))
            am = float(np.mean([folded[k][1] for k in cluster]))
            if len(cluster) == 6:
                if abs(am) < 1e-4:
                    gens.append(("ray0", (rm,)))
                elif abs(am - math.pi / 6.0) < 1e-4:
                    gens.append(("ray30", (rm,)))
                else:
                    ok_clust = False
                    break
            elif len(cluster) == 12:
                xm = rm * math.cos(am)
                ym = rm * math.sin(am)
                v_val = 2.0 * ym
                u_val = xm - SQRT3_HALF * v_val
                if u_val <= 1e-5 or v_val <= 1e-5:
                    ok_clust = False
                    break
                gens.append(("interior", (u_val, v_val)))
            else:
                ok_clust = False
                break

        if not ok_clust:
            continue
        lift = build_d6_oblique_lift(gens)
        if lift["n"] != n:
            continue
        # Match reconstructed points to rotated input Pr via KDTree
        tree = spatial.cKDTree(Pr)
        dists, idxs = tree.query(lift["P0"], k=1)
        if len(set(int(x) for x in idxs)) != n:
            continue
        max_res = float(np.max(dists))
        if best_fit is None or max_res < best_fit["fit_residual"]:
            best_fit = {
                "ok": True,
                "lift": lift,
                "fit_residual": max_res,
                "theta0": th0,
            }

    if best_fit is None or best_fit["fit_residual"] >= 1e-7:
        return {
            "ok": False,
            "status": "d6_fit_failed",
            "fit_residual": None if best_fit is None else best_fit["fit_residual"],
        }
    return best_fit


# ---------------------------------------------------------------------------
# 6. All-Pairs-Checked Converged SLTP + L-BFGS-B (Unconstrained & D6 Oblique)
# ---------------------------------------------------------------------------

def _all_pairs_dmin_dmax(P: np.ndarray) -> Tuple[float, float]:
    d = spatial.distance.pdist(P)
    return float(np.min(d)), float(np.max(d))


def _lbfgs_ratio_obj_grad_cartesian(
    P: np.ndarray,
    strut_pairs: np.ndarray,
    cable_pairs: np.ndarray,
    beta: float = 200.0,
) -> Tuple[float, np.ndarray]:
    """
    Fixed-temperature smooth-ratio surrogate objective (Spec v6 §2.2, S2-B7):
      Phi_ratio(P) = smax_beta(d_C^2) / max(smin_beta(d_S^2), 1e-6)
    where smax_beta(x) = (1/beta) log sum exp(beta x), smin_beta(x) = -(1/beta) log sum exp(-beta x).
    """
    grad = np.zeros_like(P)
    if len(cable_pairs) == 0 or len(strut_pairs) == 0:
        return 1e9, grad

    ci, cj = cable_pairs[:, 0], cable_pairs[:, 1]
    diff_c = P[ci] - P[cj]
    d2_c = np.sum(diff_c * diff_c, axis=1)
    zc = beta * d2_c
    zc_max = float(np.max(zc))
    ec = np.exp(zc - zc_max)
    s_ec = float(np.sum(ec))
    num = (zc_max + math.log(s_ec)) / beta
    wc = ec / s_ec  # d(num)/d(d2_c)

    si, sj = strut_pairs[:, 0], strut_pairs[:, 1]
    diff_s = P[si] - P[sj]
    d2_s = np.sum(diff_s * diff_s, axis=1)
    zs = -beta * d2_s
    zs_max = float(np.max(zs))
    es = np.exp(zs - zs_max)
    s_es = float(np.sum(es))
    smin = -(zs_max + math.log(s_es)) / beta
    den = max(smin, 1e-6)
    ws = es / s_es  # d(smin)/d(d2_s)

    val = num / den
    # d(val)/d(d2_c) = wc / den; d(d2_c)/dP_i = 2*(P_i - P_j)
    gc = (2.0 / den) * wc[:, None] * diff_c
    np.add.at(grad, ci, gc)
    np.add.at(grad, cj, -gc)

    if smin > 1e-6:
        # d(val)/d(d2_s) = -(num / den^2) * ws
        gs = (-2.0 * num / (den * den)) * ws[:, None] * diff_s
        np.add.at(grad, si, gs)
        np.add.at(grad, sj, -gs)

    return val, grad


def _build_cable_pairs_window(P: np.ndarray, D: float, margin: float) -> np.ndarray:
    """Exact all-pairs cable screen d_ij >= D - margin using pdist (Spec §2.2, B-P3)."""
    n = len(P)
    d_cond = spatial.distance.pdist(P)
    thresh = max(0.0, D - margin)
    idx_flat = np.nonzero(d_cond >= thresh)[0]
    if len(idx_flat) == 0:
        return np.empty((0, 2), dtype=np.int64)
    # Map condensed indices to (i, j)
    # Row lengths are n-1, n-2, ..., 1
    row_starts = np.zeros(n, dtype=np.int64)
    row_starts[1:] = np.cumsum(np.arange(n - 1, 0, -1, dtype=np.int64))
    i_idx = np.searchsorted(row_starts, idx_flat, side="right") - 1
    j_idx = i_idx + 1 + (idx_flat - row_starts[i_idx])
    return np.column_stack([i_idx, j_idx])


def run_sltp_and_polish_uncon(
    P_init: np.ndarray,
    r0: float = 0.08,
    max_iter: int = 150,
    r_conv_tol: float = 1e-10,
    polish_maxfun: int = 150,
) -> Dict[str, Any]:
    """
    All-pairs-checked converged SLTP + L-BFGS-B in unconstrained Cartesian coordinates (Spec §2.2).
    """
    n = len(P_init)
    assert_not_n_confirm(n, "run_sltp_and_polish_uncon")
    P = np.array(P_init, dtype=np.float64, copy=True)
    if not np.all(np.isfinite(P)):
        return {"stop_reason": "error_nonfinite", "exact_valid": False, "n": n}
    d_min, d_max = _all_pairs_dmin_dmax(P)
    if d_min <= 1e-12:
        return {"stop_reason": "error_nonfinite", "exact_valid": False, "n": n}
    if abs(d_min - 1.0) > 1e-14:
        P = P / d_min
        d_min, d_max = _all_pairs_dmin_dmax(P)
    mean_p = np.mean(P, axis=0, keepdims=True)
    if float(np.max(np.abs(mean_p))) > 1e-13:
        P = P - mean_p
    D = d_max / d_min

    # Checksum of actual initialized array presented to optimizer (Co-Seal Pin 2)
    init_sha = sha256_array(P)

    r = float(r0)
    r_max = 0.15
    stop_reason = "max_iter"
    small_pred_streak = 0
    iters_done = 0
    n_accept = 0
    n_reject = 0

    for it in range(max_iter):
        iters_done = it + 1
        if r < r_conv_tol:
            stop_reason = "r_conv_tol"
            break

        margin = max(0.25, 8.0 * r)
        tree = spatial.cKDTree(P)
        spairs = tree.query_pairs(r=1.0 + margin, output_type="ndarray")
        cpairs = _build_cable_pairs_window(P, D, margin)

        n_s = len(spairs)
        n_c = len(cpairs)
        n_vars = 2 * n + 1  # [dx_0, dy_0, ..., dx_{n-1}, dy_{n-1}, dD]

        # Build sparse A_ub @ x <= b_ub
        # Struts: -(p_i - p_j) . (dp_i - dp_j) <= (d_ij^2 - 1)/2
        # Cables: +(p_i - p_j) . (dp_i - dp_j) - D * dD <= (D^2 - d_ij^2)/2
        rows: List[np.ndarray] = []
        cols: List[np.ndarray] = []
        vals: List[np.ndarray] = []
        b_parts: List[np.ndarray] = []

        if n_s > 0:
            si, sj = spairs[:, 0], spairs[:, 1]
            diff = P[si] - P[sj]
            d2 = np.sum(diff * diff, axis=1)
            r_idx = np.arange(n_s, dtype=np.int64)
            rows.extend([r_idx, r_idx, r_idx, r_idx])
            cols.extend([2 * si, 2 * si + 1, 2 * sj, 2 * sj + 1])
            vals.extend([-diff[:, 0], -diff[:, 1], diff[:, 0], diff[:, 1]])
            b_parts.append(0.5 * (d2 - 1.0))

        if n_c > 0:
            ci, cj = cpairs[:, 0], cpairs[:, 1]
            diff = P[ci] - P[cj]
            d2 = np.sum(diff * diff, axis=1)
            r_idx = np.arange(n_s, n_s + n_c, dtype=np.int64)
            rows.extend([r_idx, r_idx, r_idx, r_idx, r_idx])
            cols.extend([2 * ci, 2 * ci + 1, 2 * cj, 2 * cj + 1, np.full(n_c, 2 * n, dtype=np.int64)])
            vals.extend([diff[:, 0], diff[:, 1], -diff[:, 0], -diff[:, 1], np.full(n_c, -D, dtype=np.float64)])
            b_parts.append(0.5 * (D * D - d2))

        A_ub = sparse.csc_matrix(
            (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
            shape=(n_s + n_c, n_vars),
            dtype=np.float64,
        )
        b_ub = np.concatenate(b_parts)
        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[2 * n] = 1.0  # minimize dD

        bounds = [(-r, r)] * (2 * n) + [(-D, 1.0)]
        # 3-DOF linear rigid-motion gauge A_eq @ x = 0 (Spec v6 §2.2, S2-B7)
        r2_all = np.sum(P * P, axis=1)
        i0 = int(np.argmin(r2_all))
        d2_from_i0 = np.sum((P - P[i0]) ** 2, axis=1)
        i1 = int(np.argmax(d2_from_i0))
        dv = P[i1] - P[i0]
        A_eq_g = sparse.csc_matrix(
            (
                np.array([1.0, 1.0, -float(dv[1]), float(dv[0])], dtype=np.float64),
                (np.array([0, 1, 2, 2], dtype=np.int64), np.array([2 * i0, 2 * i0 + 1, 2 * i1, 2 * i1 + 1], dtype=np.int64)),
            ),
            shape=(3, n_vars),
            dtype=np.float64,
        )
        b_eq_g = np.zeros(3, dtype=np.float64)
        res = linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_g, b_eq=b_eq_g, bounds=bounds)
        if not res.success or res.x is None or not np.all(np.isfinite(res.x)):
            if r < 1e-9:
                stop_reason = "lp_fail_collapse"
                break
            r *= 0.5
            n_reject += 1
            continue

        dP = res.x[: 2 * n].reshape(n, 2)
        dD = float(res.x[2 * n])
        pred_gain = -dD
        if 0.0 <= pred_gain < 1e-13:
            small_pred_streak += 1
            if small_pred_streak >= 2:
                stop_reason = "pred_tol"
                break
        else:
            small_pred_streak = 0

        P_cand = P + dP
        if not np.all(np.isfinite(P_cand)):
            r *= 0.5
            n_reject += 1
            continue
        d_min_new, d_max_new = _all_pairs_dmin_dmax(P_cand)
        if d_min_new <= 1e-6 or not math.isfinite(d_max_new):
            r *= 0.5
            n_reject += 1
            continue
        R_new = d_max_new / d_min_new
        actual_gain = D - R_new
        if R_new < D - 1e-15:
            P = P_cand / d_min_new
            P -= np.mean(P, axis=0, keepdims=True)
            D = R_new
            n_accept += 1
            if pred_gain > 0.0 and actual_gain >= 0.25 * pred_gain:
                r = min(r_max, 1.35 * r)
        else:
            r *= 0.5
            n_reject += 1

    # Pre-polish exact Q40 oracle
    xs_pre, ys_pre, or_pre = quantize_and_eval_q40(P)
    P_best = P
    xs_best, ys_best, or_best = xs_pre, ys_pre, or_pre
    polish_accepted = False

    if or_pre["exact_valid"] and polish_maxfun > 0:
        tree_pol = spatial.cKDTree(P)
        spairs_pol = tree_pol.query_pairs(r=1.03, output_type="ndarray")
        cpairs_pol = _build_cable_pairs_window(P, D, 0.10)
        best_pol_state = {"ratio": D, "P": P.copy()}

        def fun_and_grad(x_flat: np.ndarray) -> Tuple[float, np.ndarray]:
            Px = x_flat.reshape(n, 2)
            v, g = _lbfgs_ratio_obj_grad_cartesian(Px, spairs_pol, cpairs_pol, beta=200.0)
            if np.all(np.isfinite(Px)):
                dm_c, dx_c = _all_pairs_dmin_dmax(Px)
                if dm_c > 1e-6 and math.isfinite(dx_c):
                    r_c = dx_c / dm_c
                    if r_c < best_pol_state["ratio"]:
                        best_pol_state["ratio"] = r_c
                        best_pol_state["P"] = (Px / dm_c) - np.mean(Px / dm_c, axis=0, keepdims=True)
            return v, g.ravel()

        if len(spairs_pol) > 0 and len(cpairs_pol) > 0:
            optimize.minimize(
                fun_and_grad,
                P.ravel(),
                method="L-BFGS-B",
                jac=True,
                options={"maxfun": polish_maxfun, "ftol": 1e-15, "gtol": 1e-12},
            )
            P_pol = best_pol_state["P"]
            if np.all(np.isfinite(P_pol)):
                xs_post, ys_post, or_post = quantize_and_eval_q40(P_pol)
                if or_post["exact_valid"] and cmp_gt(
                    (or_post["c_lo_frac"], or_post["c_hi_frac"]),
                    (or_pre["c_lo_frac"], or_pre["c_hi_frac"]),
                ) == "TRUE":
                    P_best = P_pol
                    xs_best, ys_best, or_best = xs_post, ys_post, or_post
                    polish_accepted = True

    n_cab_1e7 = exact_active_cable_count_1e7(xs_best, ys_best, or_best["max_d2_int"]) if or_best["exact_valid"] else 0
    return {
        "n": n,
        "init_array_sha256": init_sha,
        "stop_reason": stop_reason,
        "iters_done": iters_done,
        "n_accept": n_accept,
        "n_reject": n_reject,
        "final_r": r,
        "polish_accepted": polish_accepted,
        "exact_valid": bool(or_best["exact_valid"]),
        "n_active_cables_1e7_final": n_cab_1e7,
        "oracle_q40": or_best,
        "xs_q40": xs_best,
        "ys_q40": ys_best,
        "P_final": P_best,
    }


def run_sltp_and_polish_d6(
    lift: Dict[str, Any],
    theta_init: np.ndarray,
    r0: float = 0.08,
    max_iter: int = 150,
    r_conv_tol: float = 1e-10,
    polish_maxfun: int = 150,
) -> Dict[str, Any]:
    """
    All-pairs-checked converged SLTP + L-BFGS-B strictly within D6 linear oblique-wedge lift (V4-B4).
    """
    n = int(lift["n"])
    d = int(lift["d"])
    L = lift["L"]
    lbs = np.array(lift["lbs"], dtype=np.float64)
    assert_not_n_confirm(n, "run_sltp_and_polish_d6")

    theta = np.maximum(np.array(theta_init, dtype=np.float64, copy=True), lbs)
    P = (L @ theta).reshape(n, 2)
    if not np.all(np.isfinite(P)):
        return {"stop_reason": "error_nonfinite", "exact_valid": False, "n": n}
    d_min, d_max = _all_pairs_dmin_dmax(P)
    if d_min <= 1e-12:
        return {"stop_reason": "error_nonfinite", "exact_valid": False, "n": n}
    if abs(d_min - 1.0) > 1e-14:
        theta = np.maximum(theta / d_min, lbs)
        P = (L @ theta).reshape(n, 2)
        d_min, d_max = _all_pairs_dmin_dmax(P)
    D = d_max / d_min

    # Checksum of actual initialized array presented to solver AFTER bound handling (Co-Seal Pin 2)
    init_sha = sha256_array(P)

    r = float(r0)
    r_max = 0.15
    stop_reason = "max_iter"
    small_pred_streak = 0
    iters_done = 0
    n_accept = 0
    n_reject = 0

    # Precompute ambient lift matrix augmented with 0 column for dD: [L, 0]
    zero_col_L = sparse.csc_matrix((2 * n, 1), dtype=np.float64)
    L_aug = sparse.hstack([L, zero_col_L], format="csc")

    for it in range(max_iter):
        iters_done = it + 1
        if r < r_conv_tol:
            stop_reason = "r_conv_tol"
            break

        margin = max(0.25, 8.0 * r)
        tree = spatial.cKDTree(P)
        spairs = tree.query_pairs(r=1.0 + margin, output_type="ndarray")
        cpairs = _build_cable_pairs_window(P, D, margin)
        n_s = len(spairs)
        n_c = len(cpairs)

        rows: List[np.ndarray] = []
        cols: List[np.ndarray] = []
        vals: List[np.ndarray] = []
        b_parts: List[np.ndarray] = []

        if n_s > 0:
            si, sj = spairs[:, 0], spairs[:, 1]
            diff = P[si] - P[sj]
            d2 = np.sum(diff * diff, axis=1)
            r_idx = np.arange(n_s, dtype=np.int64)
            rows.extend([r_idx, r_idx, r_idx, r_idx])
            cols.extend([2 * si, 2 * si + 1, 2 * sj, 2 * sj + 1])
            vals.extend([-diff[:, 0], -diff[:, 1], diff[:, 0], diff[:, 1]])
            b_parts.append(0.5 * (d2 - 1.0))

        if n_c > 0:
            ci, cj = cpairs[:, 0], cpairs[:, 1]
            diff = P[ci] - P[cj]
            d2 = np.sum(diff * diff, axis=1)
            r_idx = np.arange(n_s, n_s + n_c, dtype=np.int64)
            rows.extend([r_idx, r_idx, r_idx, r_idx])
            cols.extend([2 * ci, 2 * ci + 1, 2 * cj, 2 * cj + 1])
            vals.extend([diff[:, 0], diff[:, 1], -diff[:, 0], -diff[:, 1]])
            b_parts.append(0.5 * (D * D - d2))

        A_cart = sparse.csc_matrix(
            (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
            shape=(n_s + n_c, 2 * n),
            dtype=np.float64,
        )
        A_th = A_cart @ L
        dD_col = sparse.csc_matrix(
            (np.full(n_c, -D, dtype=np.float64), (np.arange(n_s, n_s + n_c, dtype=np.int64), np.zeros(n_c, dtype=np.int64))),
            shape=(n_s + n_c, 1),
            dtype=np.float64,
        )
        A_geom = sparse.hstack([A_th, dD_col], format="csc")

        # Ambient trust box -r <= (L dtheta) <= r (Spec §2.2)
        A_ub = sparse.vstack([A_geom, L_aug, -L_aug], format="csc")
        b_ub = np.concatenate([
            np.concatenate(b_parts),
            np.full(2 * n, r, dtype=np.float64),
            np.full(2 * n, r, dtype=np.float64),
        ])
        c_obj = np.zeros(d + 1, dtype=np.float64)
        c_obj[d] = 1.0

        # Generator box bounds: theta + dtheta >= lbs -> dtheta >= lbs - theta
        bounds = [(float(lbs[k] - theta[k]), None) for k in range(d)] + [(-D, 1.0)]
        res = linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
        if not res.success or res.x is None or not np.all(np.isfinite(res.x)):
            if r < 1e-9:
                stop_reason = "lp_fail_collapse"
                break
            r *= 0.5
            n_reject += 1
            continue

        dth = res.x[:d]
        dD = float(res.x[d])
        pred_gain = -dD
        if 0.0 <= pred_gain < 1e-13:
            small_pred_streak += 1
            if small_pred_streak >= 2:
                stop_reason = "pred_tol"
                break
        else:
            small_pred_streak = 0

        th_cand = theta + dth
        if np.any(th_cand < lbs - 1e-12) or not np.all(np.isfinite(th_cand)):
            r *= 0.5
            n_reject += 1
            continue
        th_cand = np.maximum(th_cand, lbs)
        P_cand = (L @ th_cand).reshape(n, 2)
        d_min_new, d_max_new = _all_pairs_dmin_dmax(P_cand)
        if d_min_new <= 1e-6 or not math.isfinite(d_max_new):
            r *= 0.5
            n_reject += 1
            continue
        R_new = d_max_new / d_min_new
        actual_gain = D - R_new
        if R_new < D - 1e-15:
            th_scaled = th_cand / d_min_new
            if np.any(th_scaled < lbs - 1e-12):
                r *= 0.5
                n_reject += 1
                continue
            theta = np.maximum(th_scaled, lbs)
            P = (L @ theta).reshape(n, 2)
            D = R_new
            n_accept += 1
            if pred_gain > 0.0 and actual_gain >= 0.25 * pred_gain:
                r = min(r_max, 1.35 * r)
        else:
            r *= 0.5
            n_reject += 1

    xs_pre, ys_pre, or_pre = quantize_and_eval_q40(P)
    P_best = P
    theta_best = theta
    xs_best, ys_best, or_best = xs_pre, ys_pre, or_pre
    polish_accepted = False

    if or_pre["exact_valid"] and polish_maxfun > 0:
        tree_pol = spatial.cKDTree(P)
        spairs_pol = tree_pol.query_pairs(r=1.03, output_type="ndarray")
        cpairs_pol = _build_cable_pairs_window(P, D, 0.10)
        L_T = L.T.tocsc()
        pol_bounds = [(float(lbs[k]), None) for k in range(d)]
        best_pol_d6 = {"ratio": D, "theta": theta.copy(), "P": P.copy()}

        def fun_and_grad_d6(th_vec: np.ndarray) -> Tuple[float, np.ndarray]:
            Px = (L @ th_vec).reshape(n, 2)
            v, g_cart = _lbfgs_ratio_obj_grad_cartesian(Px, spairs_pol, cpairs_pol, beta=200.0)
            g_th = np.asarray(L_T @ g_cart.ravel(), dtype=np.float64)
            if np.all(np.isfinite(Px)):
                dm_c, dx_c = _all_pairs_dmin_dmax(Px)
                if dm_c > 1e-6 and math.isfinite(dx_c):
                    th_sc = th_vec / dm_c
                    if np.all(th_sc >= lbs - 1e-12):
                        th_cl = np.maximum(th_sc, lbs)
                        P_cl = (L @ th_cl).reshape(n, 2)
                        dm_cl, dx_cl = _all_pairs_dmin_dmax(P_cl)
                        if dm_cl > 1e-6 and math.isfinite(dx_cl):
                            r_c = dx_cl / dm_cl
                            if r_c < best_pol_d6["ratio"]:
                                best_pol_d6["ratio"] = r_c
                                best_pol_d6["theta"] = th_cl
                                best_pol_d6["P"] = P_cl
            return v, g_th

        if len(spairs_pol) > 0 and len(cpairs_pol) > 0:
            optimize.minimize(
                fun_and_grad_d6,
                theta,
                method="L-BFGS-B",
                jac=True,
                bounds=pol_bounds,
                options={"maxfun": polish_maxfun, "ftol": 1e-15, "gtol": 1e-12},
            )
            th_pol = best_pol_d6["theta"]
            P_pol = best_pol_d6["P"]
            if np.all(np.isfinite(P_pol)):
                xs_post, ys_post, or_post = quantize_and_eval_q40(P_pol)
                if or_post["exact_valid"] and cmp_gt(
                    (or_post["c_lo_frac"], or_post["c_hi_frac"]),
                    (or_pre["c_lo_frac"], or_pre["c_hi_frac"]),
                ) == "TRUE":
                    P_best = P_pol
                    theta_best = th_pol
                    xs_best, ys_best, or_best = xs_post, ys_post, or_post
                    polish_accepted = True

    n_cab_1e7 = exact_active_cable_count_1e7(xs_best, ys_best, or_best["max_d2_int"]) if or_best["exact_valid"] else 0
    return {
        "n": n,
        "init_array_sha256": init_sha,
        "stop_reason": stop_reason,
        "iters_done": iters_done,
        "n_accept": n_accept,
        "n_reject": n_reject,
        "final_r": r,
        "polish_accepted": polish_accepted,
        "exact_valid": bool(or_best["exact_valid"]),
        "n_active_cables_1e7_final": n_cab_1e7,
        "oracle_q40": or_best,
        "xs_q40": xs_best,
        "ys_q40": ys_best,
        "P_final": P_best,
        "theta_final": theta_best,
    }


# ---------------------------------------------------------------------------
# 7. Stage-2 100-Digit Stiemke Extraction, Mod-p Rank, Weyl/Farkas & rho_indiv
# ---------------------------------------------------------------------------

def strict_stage1_peeling_count(
    P: np.ndarray, struts: List[Tuple[int, int]], cables: List[Tuple[int, int]]
) -> int:
    """Diagnostic-only strict Stage-1 single-vertex peeling count (strict open-hemisphere rule)."""
    n = len(P)
    adj_s: List[Set[int]] = [set() for _ in range(n)]
    adj_c: List[Set[int]] = [set() for _ in range(n)]
    for i, j in struts:
        adj_s[i].add(j)
        adj_s[j].add(i)
    for i, j in cables:
        adj_c[i].add(j)
        adj_c[j].add(i)
    alive = [True] * n
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if not alive[i]:
                continue
            angs: List[float] = []
            for j in adj_s[i]:
                if alive[j]:
                    angs.append(math.atan2(float(P[i, 1] - P[j, 1]), float(P[i, 0] - P[j, 0])))
            for j in adj_c[i]:
                if alive[j]:
                    angs.append(math.atan2(float(P[j, 1] - P[i, 1]), float(P[j, 0] - P[i, 0])))
            if len(angs) <= 1:
                alive[i] = False
                changed = True
                continue
            angs.sort()
            max_gap = (angs[0] + 2.0 * math.pi) - angs[-1]
            for k in range(len(angs) - 1):
                g = angs[k + 1] - angs[k]
                if g > max_gap:
                    max_gap = g
            if max_gap > math.pi + 1e-12:
                alive[i] = False
                changed = True
    return sum(1 for a in alive if not a)


def build_unit_eq_matrix_f64(
    P: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> sparse.csc_matrix:
    """Normalized equilibrium matrix M_f64 of shape (2*|verts|, |struts|+|cables|)."""
    vmap = {v: idx for idx, v in enumerate(verts)}
    nv = len(verts)
    m = len(struts) + len(cables)
    rows = np.empty(4 * m, dtype=np.int64)
    cols = np.empty(4 * m, dtype=np.int64)
    vals = np.empty(4 * m, dtype=np.float64)
    ptr = 0
    for col, (i, j) in enumerate(struts):
        vi, vj = vmap[i], vmap[j]
        dx = float(P[i, 0] - P[j, 0])
        dy = float(P[i, 1] - P[j, 1])
        dist = math.hypot(dx, dy)
        ux, uy = dx / dist, dy / dist
        rows[ptr : ptr + 4] = [2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1]
        cols[ptr : ptr + 4] = col
        vals[ptr : ptr + 4] = [ux, uy, -ux, -uy]
        ptr += 4
    off = len(struts)
    for k_c, (i, j) in enumerate(cables):
        col = off + k_c
        vi, vj = vmap[i], vmap[j]
        dx = float(P[i, 0] - P[j, 0])
        dy = float(P[i, 1] - P[j, 1])
        dist = math.hypot(dx, dy)
        ux, uy = dx / dist, dy / dist
        rows[ptr : ptr + 4] = [2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1]
        cols[ptr : ptr + 4] = col
        vals[ptr : ptr + 4] = [-ux, -uy, ux, uy]
        ptr += 4
    return sparse.csc_matrix((vals, (rows, cols)), shape=(2 * nv, m), dtype=np.float64)


def _solve_uncapped_stress_lp_f64(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> Optional[np.ndarray]:
    """Solve uncapped interior self-stress LP: max tau s.t. M w = 0, sum_C w = 2, w >= tau > 0."""
    nv = len(verts)
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c
    if nv < 2 or m_c == 0 or m_s == 0:
        return None
    M_core = build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
    A_eq_s = sparse.vstack([
        sparse.hstack([M_core, sparse.csc_matrix((2 * nv, 1), dtype=np.float64)], format="csc"),
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m + 1),
            dtype=np.float64,
        ),
    ], format="csc")
    b_eq_s = np.zeros(2 * nv + 1, dtype=np.float64)
    b_eq_s[2 * nv] = 2.0
    A_ub_s = sparse.hstack([
        -sparse.eye(m, format="csc", dtype=np.float64),
        sparse.csc_matrix(np.ones((m, 1), dtype=np.float64)),
    ], format="csc")
    b_ub_s = np.zeros(m, dtype=np.float64)
    c_s = np.zeros(m + 1, dtype=np.float64)
    c_s[m] = -1.0
    res_s = linprog_highs(
        c=c_s, A_ub=A_ub_s, b_ub=b_ub_s, A_eq=A_eq_s, b_eq=b_eq_s,
        bounds=(0.0, None), time_limit=15.0,
    )
    if not res_s.success or res_s.x is None or float(res_s.x[m]) <= 0.0:
        return None
    return np.array(res_s.x[:m], dtype=np.float64)


def step1_stiemke_heuristic_f64(P: np.ndarray, D: float) -> Dict[str, Any]:
    """
    Step 1 [E] Non-hanging bounded equality-form IPM support LP + pre-peel Stiemke
    core (V_stress_0, E_stress_0, w_stress_0) (Spec v6 §2.3, S2-B1, S2-B2, S2-B5).
    """
    n = len(P)
    tree = spatial.cKDTree(P)
    sp = tree.query_pairs(r=1.0 + 1e-6, output_type="ndarray")
    struts = [(int(a), int(b)) for a, b in sp] if len(sp) > 0 else []
    struts.sort()
    cp = _build_cable_pairs_window(P, D, 1e-6)
    cables = [(int(a), int(b)) for a, b in cp] if len(cp) > 0 else []
    cables.sort()

    n_peel = strict_stage1_peeling_count(P, struts, cables)
    if len(struts) == 0 or len(cables) == 0:
        return {
            "ok": False,
            "status": "failed_step1_empty",
            "n_struts_pool": len(struts),
            "n_cables_pool": len(cables),
            "n_rat_stiemke_f64": n,
            "n_rat_peel_strict": n_peel,
        }

    verts_all = list(range(n))
    M = build_unit_eq_matrix_f64(P, verts_all, struts, cables)
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c
    nr = 2 * n

    # res1: min sum(r+ + r-) s.t. M w + r+ - r- = 0, sum_C w = 2, 0 <= w <= 1000, 0 <= r+- <= 10
    I_nr = sparse.eye(nr, format="csc", dtype=np.float64)
    A_eq1 = sparse.vstack([
        sparse.hstack([M, I_nr, -I_nr], format="csc"),
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, m + 2 * nr),
            dtype=np.float64,
        ),
    ], format="csc")
    b_eq1 = np.zeros(nr + 1, dtype=np.float64)
    b_eq1[nr] = 2.0
    c1 = np.concatenate([np.zeros(m, dtype=np.float64), np.ones(2 * nr, dtype=np.float64)])
    bounds1 = [(0.0, 1000.0)] * m + [(0.0, 10.0)] * (2 * nr)
    res1 = linprog_highs(
        c=c1, A_eq=A_eq1, b_eq=b_eq1, bounds=bounds1,
        method="highs", presolve=True, maxiter=50000, time_limit=10.0,
    )
    if not res1.success or res1.x is None:
        return {
            "ok": False,
            "status": "failed_step1_lp",
            "n_rat_stiemke_f64": n,
            "n_rat_peel_strict": n_peel,
        }
    t_sum = float(np.sum(res1.x[m:]))
    if t_sum / max(1, nr) > 1e-3:
        return {
            "ok": False,
            "status": "failed_step1_lp",
            "t_sum": t_sum,
            "n_rat_stiemke_f64": n,
            "n_rat_peel_strict": n_peel,
        }

    # res2: highs-ipm with presolve=False & crossover disabled, capped u_e objective (S2-B1, S2-B2)
    # Variables: [w (m), r+ (nr), r- (nr), u (m)]
    eps_sum = max(5.0 * t_sum, 1e-11)
    Z_nr_m = sparse.csc_matrix((nr, m), dtype=np.float64)
    A_eq2 = sparse.vstack([
        sparse.hstack([M, I_nr, -I_nr, Z_nr_m], format="csc"),
        sparse.csc_matrix(
            (np.ones(m_c, dtype=np.float64), (np.zeros(m_c, dtype=np.int64), np.arange(m_s, m, dtype=np.int64))),
            shape=(1, 2 * m + 2 * nr),
            dtype=np.float64,
        ),
    ], format="csc")
    b_eq2 = b_eq1

    # Single scalar residual sum row + m rows (u_e - w_e <= 0)
    r_sum_row = sparse.csc_matrix(
        (np.ones(2 * nr, dtype=np.float64), (np.zeros(2 * nr, dtype=np.int64), np.arange(m, m + 2 * nr, dtype=np.int64))),
        shape=(1, 2 * m + 2 * nr),
        dtype=np.float64,
    )
    I_m = sparse.eye(m, format="csc", dtype=np.float64)
    Z_m_2nr = sparse.csc_matrix((m, 2 * nr), dtype=np.float64)
    u_le_w = sparse.hstack([-I_m, Z_m_2nr, I_m], format="csc")
    A_ub2 = sparse.vstack([r_sum_row, u_le_w], format="csc")
    b_ub2 = np.concatenate([np.array([eps_sum], dtype=np.float64), np.zeros(m, dtype=np.float64)])
    c2 = np.concatenate([
        np.zeros(m + 2 * nr, dtype=np.float64),
        -np.ones(m, dtype=np.float64),
    ])
    bounds2 = [(0.0, 1000.0)] * m + [(0.0, 10.0)] * (2 * nr) + [(0.0, 1e-3)] * m
    res2 = linprog_highs(
        c=c2, A_ub=A_ub2, b_ub=b_ub2, A_eq=A_eq2, b_eq=b_eq2, bounds=bounds2,
        method="highs-ipm", presolve=False, maxiter=500, time_limit=10.0,
        run_crossover=_get_highs_crossover_off(),
    )
    w_vec = res2.x[:m] if (res2.success and res2.x is not None) else res1.x[:m]

    # Spec v6 §2.3 Step 1 initial active filter (eliminating 1261 bystander bloat)
    init_struts: List[Tuple[int, int]] = []
    init_cables: List[Tuple[int, int]] = []
    edge_w_pool: Dict[Tuple[str, int, int], float] = {}
    for idx_e, (i, j) in enumerate(struts):
        gap = float(math.hypot(P[i, 0] - P[j, 0], P[i, 1] - P[j, 1]) - 1.0)
        w = float(w_vec[idx_e])
        edge_w_pool[("s", i, j)] = w
        if gap <= 1e-8 or (gap <= 2e-7 and w >= 1e-6):
            init_struts.append((i, j))
    for k_c, (i, j) in enumerate(cables):
        gap = float(D - math.hypot(P[i, 0] - P[j, 0], P[i, 1] - P[j, 1]))
        w = float(w_vec[m_s + k_c])
        edge_w_pool[("c", i, j)] = w
        if gap <= 1e-8 or (gap <= 2e-7 and w >= 1e-6):
            init_cables.append((i, j))

    v_init = sorted({v for e in init_struts + init_cables for v in e})
    if len(v_init) < 3 or len(init_cables) == 0 or len(init_struts) == 0:
        return {
            "ok": False,
            "status": "failed_step1_filter_empty",
            "t_sum": t_sum,
            "n_rat_stiemke_f64": n,
            "n_rat_peel_strict": n_peel,
        }

    # Immediate float64 E+ strip yielding pre-D2-peel (V_stress_0, E_stress_0)
    ep0 = _iterative_eplus_strip(P, v_init, init_struts, init_cables, max_passes=20)
    if not ep0["ok"]:
        # Fallback: also try strictly stress-supported edges (w >= 1e-7) if raw gap edges had slight Q40 jitter
        sup_s = [e for e in init_struts if edge_w_pool.get(("s", e[0], e[1]), 0.0) >= 1e-7]
        sup_c = [e for e in init_cables if edge_w_pool.get(("c", e[0], e[1]), 0.0) >= 1e-7]
        v_sup = sorted({v for e in sup_s + sup_c for v in e})
        if len(v_sup) >= 3 and len(sup_c) > 0 and len(sup_s) > 0:
            ep0 = _iterative_eplus_strip(P, v_sup, sup_s, sup_c, max_passes=20)
    res2_co_raw = getattr(res2, "crossover_nit", None)
    res2_co_nit = int(res2_co_raw) if res2_co_raw is not None else None

    if not ep0["ok"]:
        return {
            "ok": True,
            "status": "step1_eplus_failed",
            "eplus0_ok": False,
            "t_sum": t_sum,
            "eps_sum": eps_sum,
            "res2_crossover_nit": res2_co_nit,
            "v_stress_0": [],
            "struts_stress_0": [],
            "cables_stress_0": [],
            "w_stress_0": [],
            "w_stress_0_source": "eplus_failed",
            "edge_w_pool": edge_w_pool,
            "n_rat_stiemke_f64": n,
            "n_rat_peel_strict": n_peel,
            "n_struts_pool": len(struts),
            "n_cables_pool": len(cables),
        }

    vs0 = ep0["v_stress"]
    ss0 = ep0["struts"]
    cs0 = ep0["cables"]
    w_lp0 = _solve_uncapped_stress_lp_f64(P, vs0, ss0, cs0)
    if w_lp0 is not None:
        w_stress_0 = [float(x) for x in w_lp0]
        w_stress_0_source = "uncapped_eplus_lp"
    else:
        w_stress_0 = []
        w_stress_0_source = "uncapped_lp_failed"

    return {
        "ok": True,
        "status": "ok",
        "eplus0_ok": True,
        "t_sum": t_sum,
        "eps_sum": eps_sum,
        "res2_crossover_nit": res2_co_nit,
        "v_stress_0": vs0,
        "struts_stress_0": ss0,
        "cables_stress_0": cs0,
        "w_stress_0": w_stress_0,
        "w_stress_0_source": w_stress_0_source,
        "edge_w_pool": edge_w_pool,
        "n_rat_stiemke_f64": n - len(vs0),
        "n_rat_peel_strict": n_peel,
        "n_struts_pool": len(struts),
        "n_cables_pool": len(cables),
    }


def _peel_deg_le_two_and_eplus_fixpoint(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_rounds: int = 10,
) -> Dict[str, Any]:
    """
    Step 1B [E]: Alternating (deg <= 2 peel <-> E+ strip) fixed-point decomposition
    with explicit vertex lineage tracking (Spec v6 §2.3 Step 1B, Trap 1 & V6-B2).
    """
    v_init_set = set(verts)
    v_cur = sorted(v_init_set)
    s_cur = list(struts)
    c_cur = list(cables)
    d2_peeled: List[int] = []
    d2_set: Set[int] = set()
    non_peel_lost: List[int] = []
    non_peel_set: Set[int] = set()

    for rnd in range(max_rounds):
        # Inner loop: iteratively peel all vertices with total degree <= 2 in (s_cur U c_cur).
        # Keep v_cur explicitly (never rebuild from edge endpoints!) so newly isolated deg-0
        # vertices are captured in d2_peeled on the next inner pass (V6-B2).
        while True:
            deg: Dict[int, int] = {v: 0 for v in v_cur}
            for i, j in s_cur:
                deg[i] = deg.get(i, 0) + 1
                deg[j] = deg.get(j, 0) + 1
            for i, j in c_cur:
                deg[i] = deg.get(i, 0) + 1
                deg[j] = deg.get(j, 0) + 1
            low = [v for v in v_cur if deg[v] <= 2]
            if not low:
                break
            low_set = set(low)
            for v in low:
                if v not in d2_set and v not in non_peel_set:
                    d2_peeled.append(v)
                    d2_set.add(v)
            s_cur = [(i, j) for (i, j) in s_cur if i not in low_set and j not in low_set]
            c_cur = [(i, j) for (i, j) in c_cur if i not in low_set and j not in low_set]
            v_cur = [v for v in v_cur if v not in low_set]
            if len(v_cur) < 3 or len(c_cur) == 0 or len(s_cur) == 0:
                return {
                    "ok": False,
                    "reason": "peel_collapsed",
                    "d2_peeled": sorted(d2_peeled),
                    "non_peel_lost": sorted(non_peel_lost),
                }

        ep = _iterative_eplus_strip(P_f64, v_cur, s_cur, c_cur, max_passes=20)
        if not ep["ok"]:
            return {
                "ok": False,
                "reason": f"eplus_{ep['status']}",
                "d2_peeled": sorted(d2_peeled),
                "non_peel_lost": sorted(non_peel_lost),
            }
        dropped = ep["n_dropped_struts"] + ep["n_dropped_cables"]
        v_after_ep = sorted(ep["v_stress"])
        ep_lost = set(v_cur) - set(v_after_ep)
        for v in sorted(ep_lost):
            if v not in d2_set and v not in non_peel_set:
                non_peel_lost.append(v)
                non_peel_set.add(v)
        v_cur = v_after_ep
        s_cur = ep["struts"]
        c_cur = ep["cables"]
        if dropped == 0:
            # Verify min_deg >= 3 holds simultaneously with E+ == empty and exact vertex partition!
            deg_chk: Dict[int, int] = {v: 0 for v in v_cur}
            for i, j in s_cur + c_cur:
                deg_chk[i] += 1
                deg_chk[j] += 1
            if min(deg_chk.values()) >= 3:
                v_cur_set = set(v_cur)
                assert v_cur_set.issubset(v_init_set)
                assert d2_set.isdisjoint(non_peel_set)
                assert (v_init_set - v_cur_set) == (d2_set | non_peel_set)
                return {
                    "ok": True,
                    "v_rigid": v_cur,
                    "struts": s_cur,
                    "cables": c_cur,
                    "d2_peeled": sorted(d2_peeled),
                    "non_peel_lost": sorted(non_peel_lost),
                    "rounds": rnd + 1,
                }
    return {
        "ok": False,
        "reason": "fixpoint_cap",
        "d2_peeled": sorted(d2_peeled),
        "non_peel_lost": sorted(non_peel_lost),
    }


def _select_nondegenerate_gauge(
    P: np.ndarray, verts: List[int], cables: List[Tuple[int, int]]
) -> Tuple[List[int], List[int]]:
    """
    Non-degenerate 3-DOF rigid-motion gauge (Spec §2.3 Step 2, B-B4).
    Returns (pinned_local_coords [3 ints], free_local_coords [2*|verts|-3 ints]).
    """
    vmap = {v: idx for idx, v in enumerate(verts)}
    best_pair: Optional[Tuple[int, int]] = None
    best_span = -1.0
    pairs = cables if len(cables) > 0 else []
    for i, j in pairs:
        if i in vmap and j in vmap and i != j:
            sp = max(abs(float(P[j, 0] - P[i, 0])), abs(float(P[j, 1] - P[i, 1])))
            if sp > best_span:
                best_span = sp
                best_pair = (i, j)
    if best_pair is None:
        # Fallback: max-distance pair among verts
        v0 = verts[0]
        v1 = max(verts[1:], key=lambda u: float((P[u, 0] - P[v0, 0]) ** 2 + (P[u, 1] - P[v0, 1]) ** 2))
        v2 = max(verts, key=lambda u: float((P[u, 0] - P[v1, 0]) ** 2 + (P[u, 1] - P[v1, 1]) ** 2))
        best_pair = (v1, v2)
    a, b = best_pair
    va, vb = vmap[a], vmap[b]
    dx = abs(float(P[b, 0] - P[a, 0]))
    dy = abs(float(P[b, 1] - P[a, 1]))
    pin3 = 2 * vb + 1 if dx >= dy else 2 * vb
    pinned = sorted([2 * va, 2 * va + 1, pin3])
    pin_set = set(pinned)
    free = [k for k in range(2 * len(verts)) if k not in pin_set]
    assert len(pinned) == 3 and len(free) == 2 * len(verts) - 3
    return pinned, free


def _chord_gn_polish_100d(
    P_mp_in: List[Tuple[Any, Any]],
    D_mp_in: Any,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_steps: int = 18,
) -> Dict[str, Any]:
    """
    100-digit Chord-Gauss-Newton polish on F(z)=0 with rescaled D-column (-2.0)
    and 1 Jacobian refresh at step 6 if max_res >= 1e-45 (Spec v6 §2.3 Step 2).
    """
    nv = len(verts)
    vmap = {v: idx for idx, v in enumerate(verts)}
    P_f64_0 = np.array([[float(P_mp_in[v][0]), float(P_mp_in[v][1])] for v in range(len(P_mp_in))], dtype=np.float64)
    pinned, free = _select_nondegenerate_gauge(P_f64_0, verts, cables)
    free_map = {lc: idx for idx, lc in enumerate(free)}
    n_free = len(free)
    n_vars = n_free + 1  # last var is du = D * dD (column entry -2.0)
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
            # du = D * dD -> dD = du / D_cur
            D_cur = D_cur - (scale * mp.mpf(float(dz[n_free]))) / D_cur

        # Final residual evaluation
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


def _iterative_eplus_strip(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_passes: int = 20,
) -> Dict[str, Any]:
    """Step 3 [E] complete iterative primal E+ support-union heuristic (Spec §2.3)."""
    rem_s = list(struts)
    rem_c = list(cables)
    dropped_s: List[Tuple[int, int]] = []
    dropped_c: List[Tuple[int, int]] = []

    for p_idx in range(max_passes):
        v_set: Set[int] = set()
        for i, j in rem_s:
            v_set.add(i); v_set.add(j)
        for i, j in rem_c:
            v_set.add(i); v_set.add(j)
        v_cur = sorted(v_set)
        if len(v_cur) < 2 or len(rem_c) == 0:
            return {"ok": False, "status": "failed_eplus_empty"}
        vmap = {v: idx for idx, v in enumerate(v_cur)}
        nv = len(v_cur)
        pinned, _free = _select_nondegenerate_gauge(P_f64, v_cur, rem_c)
        pin_set = set(pinned)

        m_s = len(rem_s)
        m_c = len(rem_c)
        m = m_s + m_c
        # Variables: [v (2*nv), z (m)]
        # Maximize sum z_e => minimize -sum z_e
        # Struts: -(p-q).(v_p - v_q) + z_e <= 0
        # Cables: +(p-q).(v_p - v_q) + z_e <= 0
        rows = np.empty(5 * m, dtype=np.int64)
        cols = np.empty(5 * m, dtype=np.int64)
        vals = np.empty(5 * m, dtype=np.float64)
        ptr = 0
        for col_e, (i, j) in enumerate(rem_s):
            vi, vj = vmap[i], vmap[j]
            dx = float(P_f64[i, 0] - P_f64[j, 0])
            dy = float(P_f64[i, 1] - P_f64[j, 1])
            rows[ptr : ptr + 5] = col_e
            cols[ptr : ptr + 5] = [2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1, 2 * nv + col_e]
            vals[ptr : ptr + 5] = [-dx, -dy, dx, dy, 1.0]
            ptr += 5
        for k_c, (i, j) in enumerate(rem_c):
            col_e = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx = float(P_f64[i, 0] - P_f64[j, 0])
            dy = float(P_f64[i, 1] - P_f64[j, 1])
            rows[ptr : ptr + 5] = col_e
            cols[ptr : ptr + 5] = [2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1, 2 * nv + col_e]
            vals[ptr : ptr + 5] = [dx, dy, -dx, -dy, 1.0]
            ptr += 5

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(m, 2 * nv + m), dtype=np.float64)
        b_ub = np.zeros(m, dtype=np.float64)
        c_obj = np.concatenate([np.zeros(2 * nv, dtype=np.float64), -np.ones(m, dtype=np.float64)])
        bounds = [((0.0, 0.0) if k in pin_set else (-1.0, 1.0)) for k in range(2 * nv)] + [(0.0, 1.0)] * m
        res = linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
        if not res.success or res.x is None:
            return {"ok": False, "status": "failed_eplus_lp"}
        z = res.x[2 * nv :]
        max_z = float(np.max(z)) if len(z) > 0 else 0.0
        pos_s = [idx for idx in range(m_s) if float(z[idx]) > 1e-9]
        pos_c = [idx for idx in range(m_c) if float(z[m_s + idx]) > 1e-9]
        if not pos_s and not pos_c:
            if max_z > 1e-11:
                return {"ok": False, "status": "failed_eplus_gap", "max_z": max_z}
            return {
                "ok": True,
                "status": "ok",
                "v_stress": v_cur,
                "struts": rem_s,
                "cables": rem_c,
                "n_dropped_struts": len(dropped_s),
                "n_dropped_cables": len(dropped_c),
                "passes": p_idx + 1,
                "max_z": max_z,
            }
        pos_s_set = set(pos_s)
        pos_c_set = set(pos_c)
        dropped_s.extend([rem_s[i] for i in pos_s])
        dropped_c.extend([rem_c[i] for i in pos_c])
        rem_s = [e for i, e in enumerate(rem_s) if i not in pos_s_set]
        rem_c = [e for i, e in enumerate(rem_c) if i not in pos_c_set]

    return {"ok": False, "status": "failed_eplus_cap"}


def modp_rank_unrounded_m_raw(
    xs: List[int],
    ys: List[int],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    primes: Sequence[int] = MOD_PRIMES,
) -> Dict[str, Any]:
    """
    Exact characteristic-zero rank lower bound on UNROUNDED, UNNORMALIZED integer
    difference matrix M_raw_int (Spec §2.3 Step 6, B-B3).
    Reduces Python big integers mod p BEFORE any int64 cast.
    """
    nv = len(verts)
    target_rank = 2 * nv - 3
    vmap = {v: idx for idx, v in enumerate(verts)}
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c
    nrows = 2 * nv

    last_rank = -1
    for p in primes:
        # Build dense (nrows x m) int64 matrix with entries reduced mod p in Python int first
        # Transpose to (m x nrows) or eliminate on rows (nrows <= m typically, nrows <= 2966)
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

        # Gaussian elimination over F_p (fully reduced products fit int64: p^2 ~ 1e18 < 9.2e18!)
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
                # Fully reduced product before subtraction: (a - (f * row_r) % p) % p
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
            }

    return {
        "ok": False,
        "prime": int(primes[-1]),
        "rank_mod_p": int(last_rank),
        "target_rank": int(target_rank),
    }


def _split_signed_limbs_int(
    A_in: Any, n_limbs: int, limb_bits: int = 15
) -> List[np.ndarray]:
    """
    Signed-magnitude limb split of exact integer matrix A_in (B-B3, V4-B4).
    Accepts np.ndarray(dtype=int64), np.ndarray(dtype=object of Python int), or List[List[int]].
    Propagates sign to every limb so A = sum_k limbs[k] * 2^(limb_bits * k).
    """
    mask = (1 << limb_bits) - 1
    limit = 1 << (n_limbs * limb_bits)

    if isinstance(A_in, np.ndarray) and A_in.dtype == np.int64:
        # Fast vectorized exact path for int64 arrays (max |x| < 2^62)
        assert limit <= (1 << 62) or int(np.max(np.abs(A_in))) < limit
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
    A_in: Any,
    B_in: Any,
    L_A: int,
    L_B: int,
    limb_bits: int = 15,
) -> np.ndarray:
    """
    Exact matrix multiply A @ B using signed-magnitude 15-bit float64 BLAS limb pairs
    recombined strictly in Python arbitrary-precision int (object ndarray of Python ints; B-B3, V4-B4).
    """
    if isinstance(A_in, np.ndarray):
        m, k_dim = A_in.shape
    else:
        m = len(A_in)
        k_dim = len(A_in[0])
    if isinstance(B_in, np.ndarray):
        k_b, n = B_in.shape
    else:
        k_b = len(B_in)
        n = len(B_in[0])
    assert k_b == k_dim
    # Runtime exact binary64 guard: k_dim * (2^limb_bits - 1)^2 < 2^52
    max_digit = (1 << limb_bits) - 1
    assert k_dim * max_digit * max_digit < (1 << 52), f"BLAS exactness guard failed for k={k_dim}"

    la = _split_signed_limbs_int(A_in, L_A, limb_bits)
    lb = _split_signed_limbs_int(B_in, L_B, limb_bits)
    res = np.zeros((m, n), dtype=object)
    for ia in range(L_A):
        for ib in range(L_B):
            shift = (ia + ib) * limb_bits
            prod = la[ia] @ lb[ib]
            # Exact integer conversion (every entry is exact integer < 2^52)
            prod_i64 = np.rint(prod).astype(np.int64)
            assert float(np.max(np.abs(prod - prod_i64))) == 0.0, "Non-exact BLAS limb product!"
            prod_obj = prod_i64.astype(object)
            if shift > 0:
                res += prod_obj * (1 << shift)
            else:
                res += prod_obj
    if m > 0 and n > 0:
        assert type(res[0, 0]) is int, f"Expected Python int accumulation, got {type(res[0, 0])}"
    return res


def certify_weyl_rank_and_farkas(
    xs: List[int],
    ys: List[int],
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    omega_rat: List[Fraction],
) -> Dict[str, Any]:
    """
    Normative outward rectangular Fan-Hoffman + Gershgorin `certify_weyl_rank`
    (b_bits = 28 primary, b_bits = 42 fallback) + directed Farkas margin (Spec §2.3 Step 6, V4-B4).
    """
    nv = len(verts)
    r = 2 * nv - 3
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c
    nrows = 2 * nv
    vmap = {v: idx for idx, v in enumerate(verts)}
    assert len(omega_rat) == m and all(w > 0 for w in omega_rat)

    # Precompute exact M_unit_iv sparse entries (4 per column) and midpoint floats in mp.iv.dps=120
    with iv_workdps(120):
        # Sparse representation: list per col of 4 (row_idx, iv_val, mid_f64)
        col_entries_iv: List[List[Tuple[int, Any]]] = []
        M_f64 = np.zeros((nrows, m), dtype=np.float64)
        for col, (i, j) in enumerate(struts):
            vi, vj = vmap[i], vmap[j]
            dx_int = xs[i] - xs[j]
            dy_int = ys[i] - ys[j]
            d2_int = dx_int * dx_int + dy_int * dy_int
            inv_d = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(d2_int))
            ux_iv = mp.iv.mpf(dx_int) * inv_d
            uy_iv = mp.iv.mpf(dy_int) * inv_d
            col_entries_iv.append([(2 * vi, ux_iv), (2 * vi + 1, uy_iv), (2 * vj, -ux_iv), (2 * vj + 1, -uy_iv)])
            ux_m = float(ux_iv.mid)
            uy_m = float(uy_iv.mid)
            M_f64[2 * vi, col] = ux_m
            M_f64[2 * vi + 1, col] = uy_m
            M_f64[2 * vj, col] = -ux_m
            M_f64[2 * vj + 1, col] = -uy_m
        for k_c, (i, j) in enumerate(cables):
            col = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx_int = xs[i] - xs[j]
            dy_int = ys[i] - ys[j]
            d2_int = dx_int * dx_int + dy_int * dy_int
            inv_d = mp.iv.mpf(1) / mp.iv.sqrt(mp.iv.mpf(d2_int))
            ux_iv = mp.iv.mpf(dx_int) * inv_d
            uy_iv = mp.iv.mpf(dy_int) * inv_d
            col_entries_iv.append([(2 * vi, -ux_iv), (2 * vi + 1, -uy_iv), (2 * vj, ux_iv), (2 * vj + 1, uy_iv)])
            ux_m = float(ux_iv.mid)
            uy_m = float(uy_iv.mid)
            M_f64[2 * vi, col] = -ux_m
            M_f64[2 * vi + 1, col] = -uy_m
            M_f64[2 * vj, col] = ux_m
            M_f64[2 * vj + 1, col] = uy_m

        # Thin SVD of float64 M (we also quantize M_hat cleanly per b_bits)
        weyl_res: Optional[Dict[str, Any]] = None
        for b_bits, L_UVM, L_T in ((28, 2, 5), (42, 3, 7)):
            q = 1 << b_bits
            q_iv = mp.iv.mpf(q)
            # Quantize M_hat sparse entries to exact Python int
            col_M_hat: List[List[Tuple[int, int]]] = []
            M_hat_f64 = np.zeros((nrows, m), dtype=np.float64)
            e_sq_iv = mp.iv.mpf(0)
            for col in range(m):
                ents_hat: List[Tuple[int, int]] = []
                for row_i, val_iv in col_entries_iv[col]:
                    # Nearest integer from high-precision midpoint
                    val_int = int(mp.nint(val_iv.mid * q))
                    ents_hat.append((row_i, val_int))
                    M_hat_f64[row_i, col] = float(val_int) / float(q)
                    diff_iv = val_iv - mp.iv.mpf(val_int) / q_iv
                    e_sq_iv += diff_iv * diff_iv
                col_M_hat.append(ents_hat)
            _, e_hi_frac = mpi_to_frac_pair(mp.iv.sqrt(e_sq_iv))

            U_f64, s_f64, Vt_f64 = np.linalg.svd(M_hat_f64, full_matrices=False)
            if len(s_f64) < r:
                continue
            # Convert via int64 -> explicit Python int (ZERO float boxing, V4-B4)
            U_hat_i64 = np.rint(U_f64[:, :r] * float(q)).astype(np.int64)
            V_hat_i64 = np.rint(Vt_f64[:r, :].T * float(q)).astype(np.int64)
            assert int(np.max(np.abs(U_hat_i64))) < (1 << (L_UVM * 15))
            assert int(np.max(np.abs(V_hat_i64))) < (1 << (L_UVM * 15))
            U_hat_T_i64 = np.ascontiguousarray(U_hat_i64.T)
            V_hat_T_i64 = np.ascontiguousarray(V_hat_i64.T)

            # Exact sparse T_int = U_hat^T @ M_hat (4 nonzeros per col)
            if b_bits <= 28:
                # 4 * (2^28)^2 = 2^58 < 2^63: provably exact in int64!
                T_int: Any = np.zeros((r, m), dtype=np.int64)
                for col in range(m):
                    ents = col_M_hat[col]
                    acc_col = np.zeros(r, dtype=np.int64)
                    for row_i, mv in ents:
                        acc_col += U_hat_T_i64[:, row_i] * np.int64(mv)
                    T_int[:, col] = acc_col
                assert int(np.max(np.abs(T_int))) < (1 << (L_T * 15))
            else:
                # b_bits == 42: 4 * 2^84 exceeds int64 -> exact Python int object array!
                U_hat_T_obj = U_hat_T_i64.astype(object)
                T_int = np.zeros((r, m), dtype=object)
                for col in range(m):
                    ents = col_M_hat[col]
                    acc_col_obj = np.zeros(r, dtype=object)
                    for row_i, mv in ents:
                        acc_col_obj += U_hat_T_obj[:, row_i] * int(mv)
                    T_int[:, col] = acc_col_obj

            # Exact big-int limb BLAS products for G_U, G_V, B_int (all object arrays of Python ints)
            G_U = exact_limb_matmul_bigint(U_hat_T_i64, U_hat_i64, L_UVM, L_UVM, limb_bits=15)
            G_V = exact_limb_matmul_bigint(V_hat_T_i64, V_hat_i64, L_UVM, L_UVM, limb_bits=15)
            B_int = exact_limb_matmul_bigint(T_int, V_hat_i64, L_T, L_UVM, limb_bits=15)

            # Exact Python-int Gershgorin row sums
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

        # Directed Farkas residual R_hi >= ||M_unit(P_norm) @ omega_rat||_2
        omega_iv = [mp.iv.mpf(w.numerator) / mp.iv.mpf(w.denominator) for w in omega_rat]
        res_vec = [mp.iv.mpf(0) for _ in range(nrows)]
        for col in range(m):
            wc = omega_iv[col]
            for row_i, val_iv in col_entries_iv[col]:
                res_vec[row_i] += val_iv * wc
        r_sq_iv = mp.iv.mpf(0)
        for rv in res_vec:
            r_sq_iv += rv * rv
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
    """
    Exact integer radical dyadic floor + mandatory exact Fraction full-segment check (Spec §2.3 Step 7).
    """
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
        # Strut limit: f_q(t) = A t^2 + 2 Bq t + Cq >= s
        if Bq < 0:
            delta_s = Bq * Bq - A * (Cq - s)
            if delta_s > 0:
                # First violating root t_- = (-Bq - sqrt(delta_s)) / A
                # Exact ceil(sqrt(delta_s) * S)
                prod_s = delta_s * S2
                r_ceil = math.isqrt(prod_s - 1) + 1
                num_s = (-Bq) * S - r_ceil
                k_s = 0 if num_s <= 0 else num_s // A
                if k_min is None or k_s < k_min:
                    k_min = k_s
        # Cable limit: f_q(t) <= b -> positive root t_+ = (-Bq + sqrt(delta_c)) / A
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

    # Mandatory exact Fraction full-segment verification over ALL q != p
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
            # Cable endpoints: max(f(0), f(T)) <= b
            fT = A * T * T + 2 * Bq * T + Cq
            if Cq > b or fT > b:
                return False
            # Strut minimum on [0, T]: f(clamp(-Bq/A, 0, T)) >= s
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
    assert verify_k(k_cert), f"Exact Fraction check failed even at k_cert=0 for p={p}"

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
    """Step 7 [V] exact Fraction full-segment rho_indiv on every p in R_stress (Spec §2.3 Step 7)."""
    if len(R_stress) == 0:
        return {
            "step7_status": "skipped_empty_R",
            "n_outside_core": 0,
            "n_certified_mobile": 0,
            "max_rho_lo_frac": Fraction(0),
            "max_rho_hi_frac": Fraction(0),
            "max_rho_lo_str": "0",
            "witnesses": [],
        }

    n = len(xs)
    Q_dir = 1 << 30
    strut_rhs = s * ((10**6 + 1) ** 2)
    cable_rhs = b * ((10**6 - 1) ** 2)
    scale_12 = 10**12

    # Fast float view only for sorting candidate active rays; exact integer check filters rays
    P_f = ints_to_norm_f64(xs, ys, s)
    witnesses: List[Dict[str, Any]] = []
    max_rho_lo = Fraction(0)
    max_rho_hi = Fraction(0)
    n_mobile = 0

    for p in R_stress:
        xp, yp = xs[p], ys[p]
        rays: List[Tuple[float, int, int, int, str]] = []  # (angle, q_idx, rx_int, ry_int, kind)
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
                # Exact perpendicular integer candidates from rays[best_idx]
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
                "rho_sq_frac": Fraction(0),
                "rho_lo_frac": Fraction(0),
                "rho_hi_frac": Fraction(0),
                "rho_lo_str": "0",
                "rho_hi_str": "0",
            }
        else:
            evals = [_certify_single_ray_exact_fraction(xs, ys, p, s, b, ux, uy) for (ux, uy) in cands]
            # Rank strictly by exact rho_sq_frac (invariant to ||u_rat||, V4-B4)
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
        witnesses.append({k: v for k, v in w_best.items() if not k.endswith("_frac")})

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


def run_stage2_q85_certification(
    xs_in: List[int],
    ys_in: List[int],
    oracle_q40: Dict[str, Any],
    run_label: str,
) -> Dict[str, Any]:
    """
    Complete Spec v6 §2.3 7-Step Stage-2 Q=10^85 Certification:
    Alternating (D_2 <-> E+) fixed-point decomposition, Branch Ib (full or D_2-peeled rigid subcore)
    vs Branch Ia (second_order_arch_or_rank_deficient with exact Q=10^85 oracle + Step-7 mobility).
    """
    t0 = time.perf_counter()
    n = len(xs_in)
    assert_not_n_confirm(n, f"stage2:{run_label}")
    s0 = int(oracle_q40["min_d2_int"])
    b0 = int(oracle_q40["max_d2_int"])
    P0_f64 = ints_to_norm_f64(xs_in, ys_in, s0)
    D0_f64 = float(oracle_q40["D_lo_f64"])

    with mp.workdps(120):
        inv_sqrt_s0 = mp.mpf(1) / mp.sqrt(mp.mpf(s0))
        P0_mp = [(mp.mpf(xs_in[i]) * inv_sqrt_s0, mp.mpf(ys_in[i]) * inv_sqrt_s0) for i in range(n)]
        D0_mp = mp.sqrt(mp.mpf(b0) / mp.mpf(s0))

    # Step 1 [E]: Non-hanging equality-form IPM support LP + pre-D2-peel Stiemke core (V_stress_0, E_stress_0)
    st1 = step1_stiemke_heuristic_f64(P0_f64, D0_f64)
    v_stress_0: List[int] = list(st1.get("v_stress_0", []))
    s_stress_0: List[Tuple[int, int]] = list(st1.get("struts_stress_0", []))
    c_stress_0: List[Tuple[int, int]] = list(st1.get("cables_stress_0", []))
    w_stress_0: List[float] = list(st1.get("w_stress_0", []))
    w_stress_0_source: str = str(st1.get("w_stress_0_source", "step1_failed"))
    n_outside_vstress0 = n - len(v_stress_0) if (st1.get("ok") and st1.get("eplus0_ok", False)) else n

    def _finish_branch_ia(
        reason: str,
        d2_peeled_list: List[int],
        non_peel_lost_list: Optional[List[int]] = None,
        diag: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Step 6B [V]: Clean Branch Ia Q=10^85 coordinates on untouched P0_mp + Step 7 rho_indiv."""
        npl_sorted = sorted(set(non_peel_lost_list or []))
        d2_sorted = sorted(set(d2_peeled_list))
        with mp.workdps(120):
            xs85_b = [int(mp.nint(P0_mp[i][0] * Q85)) for i in range(n)]
            ys85_b = [int(mp.nint(P0_mp[i][1] * Q85)) for i in range(n)]
        or85_b = eval_exact_oracle_from_ints(xs85_b, ys85_b, Q85)
        if or85_b["exact_valid"]:
            ret_d = max(
                or85_b["c_hi_frac"] - oracle_q40["c_lo_frac"],
                oracle_q40["c_hi_frac"] - or85_b["c_lo_frac"],
            )
            or85_ok = bool(ret_d <= Fraction(1, 10**7))
        else:
            ret_d = Fraction(999)
            or85_ok = False
        # Explicitly named Branch Ia mobility probe set (NOT a certified core complement, V6-B2!)
        if st1.get("ok") and st1.get("eplus0_ok", False) and len(v_stress_0) > 0:
            vs0_set = set(v_stress_0)
            probe_ia = sorted((set(range(n)) - vs0_set) | set(d2_sorted))
        else:
            probe_ia = []
        if or85_ok:
            st7_b = step7_certify_rho_indiv(xs85_b, ys85_b, int(or85_b["min_d2_int"]), int(or85_b["max_d2_int"]), probe_ia)
        else:
            st7_b = {
                "step7_status": "failed_step7",
                "n_outside_core": len(probe_ia),
                "n_certified_mobile": 0,
                "max_rho_lo_frac": Fraction(0),
                "max_rho_hi_frac": Fraction(0),
                "max_rho_lo_str": "0",
                "witnesses": [],
            }
        return {
            "run_label": run_label,
            "n": n,
            "step6_status": "unverified_arch_or_rank_def",
            "core_kind": "second_order_arch_or_rank_deficient",
            "branch_ia_reason": reason,
            "oracle85_valid": or85_ok,
            "step7_status": st7_b["step7_status"],
            "n_v_stress_0": len(v_stress_0),
            "n_v_rigid": 0,
            "n_outside_vstress0": n_outside_vstress0,
            "n_d2_peeled": len(d2_sorted),
            "n_non_peel_lost": len(npl_sorted),
            "n_outside_core": len(probe_ia),
            "n_branch_ia_mobility_probe_set": len(probe_ia),
            "n_certified_mobile": st7_b["n_certified_mobile"],
            "n_rat_stiemke_f64_step1": int(st1.get("n_rat_stiemke_f64", n)),
            "n_rat_peel_strict_step1": int(st1.get("n_rat_peel_strict", n)),
            "w_stress_0_source": w_stress_0_source,
            "res2_crossover_nit": st1.get("res2_crossover_nit"),
            "retention_drift_str": frac_to_dec_directed(ret_d, "u", 20),
            "labelled_eplus_empty_V": False,
            "first_order_rigid_core_algebraic_E_hp": False,
            "branch_ia_diag": diag,
            "step7": st7_b,
            "oracle_q85": or85_b,
            "cert_payload": {
                "Q": "1e85",
                "n": n,
                "core_kind": "second_order_arch_or_rank_deficient",
                "xs_int_str": [str(x) for x in xs85_b],
                "ys_int_str": [str(y) for y in ys85_b],
                "min_d2_int_str": or85_b.get("min_d2_int_str", "0"),
                "max_d2_int_str": or85_b.get("max_d2_int_str", "0"),
                "branch_ia_mobility_probe_set": probe_ia,
                "d2_peeled": d2_sorted,
                "non_peel_lost": npl_sorted,
            },
            "v_stress_0": v_stress_0,
            "struts_stress_0": s_stress_0,
            "cables_stress_0": c_stress_0,
            "w_stress_0": w_stress_0,
            "xs85": xs85_b,
            "ys85": ys85_b,
            "elapsed_sec": time.perf_counter() - t0,
        }

    if not st1.get("ok") or not st1.get("eplus0_ok", False):
        return _finish_branch_ia(f"step1:{st1.get('status')}", [])

    # Step 1B [E]: Alternating (D_2 peel <-> E+ strip) fixed-point decomposition
    fp = _peel_deg_le_two_and_eplus_fixpoint(P0_f64, v_stress_0, s_stress_0, c_stress_0, max_rounds=10)
    d2_peeled: List[int] = list(fp.get("d2_peeled", []))
    non_peel_lost: List[int] = list(fp.get("non_peel_lost", []))
    if not fp["ok"]:
        return _finish_branch_ia(f"step1b:{fp.get('reason')}", d2_peeled, non_peel_lost)

    cand_verts = list(fp["v_rigid"])
    cand_struts = list(fp["struts"])
    cand_cables = list(fp["cables"])
    w_pool = st1["edge_w_pool"]
    gn_drops = 0

    # Step 2 [E]: Rescaled 100-digit Chord-GN with 1 Jacobian refresh & up to 15 lowest-w outlier drops
    P_mp = list(P0_mp)
    D_mp = D0_mp
    gn = _chord_gn_polish_100d(P_mp, D_mp, cand_verts, cand_struts, cand_cables, max_steps=18)
    while not gn["converged"] and gn_drops < 15:
        m_s = len(cand_struts)
        # Candidate outlier edges: |F_e| > 1e-50, ordered by lowest w_pool then largest |F_e| (Spec v6 §2.3 Step 2)
        drop_cands: List[Tuple[float, float, str, int]] = []
        for idx_s, e in enumerate(cand_struts):
            rf = float(gn["edge_res"][idx_s])
            if rf > 1e-50:
                wp = w_pool.get(("s", e[0], e[1]), 0.0)
                drop_cands.append((wp, -rf, "s", idx_s))
        for idx_c, e in enumerate(cand_cables):
            rf = float(gn["edge_res"][m_s + idx_c])
            if rf > 1e-50:
                wp = w_pool.get(("c", e[0], e[1]), 0.0)
                drop_cands.append((wp, -rf, "c", idx_c))
        if not drop_cands:
            break
        drop_cands.sort()
        _wp, _nrf, dkind, didx = drop_cands[0]
        prev_cand_verts = set(cand_verts)
        if dkind == "s":
            cand_struts.pop(didx)
        else:
            cand_cables.pop(didx)
        gn_drops += 1
        # Re-enforce (D_2 <-> E+) fixed-point after GN drop; ANY vertex lost due to GN drop goes to non_peel_lost (V6-B2)
        fp_sub = _peel_deg_le_two_and_eplus_fixpoint(P0_f64, cand_verts, cand_struts, cand_cables, max_rounds=10)
        if not fp_sub["ok"]:
            sub_lost = set(fp_sub.get("d2_peeled", [])) | set(fp_sub.get("non_peel_lost", []))
            non_peel_lost = sorted((set(non_peel_lost) | sub_lost) - set(d2_peeled))
            return _finish_branch_ia(f"step2_re_peel:{fp_sub.get('reason')}", d2_peeled, non_peel_lost)
        cand_verts = list(fp_sub["v_rigid"])
        cand_struts = list(fp_sub["struts"])
        cand_cables = list(fp_sub["cables"])
        non_peel_lost = sorted((set(non_peel_lost) | (prev_cand_verts - set(cand_verts))) - set(d2_peeled))
        gn = _chord_gn_polish_100d(P0_mp, D0_mp, cand_verts, cand_struts, cand_cables, max_steps=18)

    if not gn["converged"]:
        return _finish_branch_ia(
            "failed_gn", d2_peeled, non_peel_lost, {"gn_max_res": str(gn["max_res"]), "gn_drops": gn_drops}
        )

    P_mp = gn["P_mp"]
    D_mp = gn["D_mp"]
    P_pol_f64 = np.array([[float(P_mp[i][0]), float(P_mp[i][1])] for i in range(n)], dtype=np.float64)

    # Step 3 [E]: Post-GN E+ & min_deg >= 3 confirmation (with 1 retry if any edge drops)
    ep_post = _iterative_eplus_strip(P_pol_f64, cand_verts, cand_struts, cand_cables, max_passes=20)
    if not ep_post["ok"]:
        return _finish_branch_ia(f"step3:{ep_post['status']}", d2_peeled, non_peel_lost)
    if ep_post["n_dropped_struts"] > 0 or ep_post["n_dropped_cables"] > 0:
        prev_post_verts = set(cand_verts)
        fp2 = _peel_deg_le_two_and_eplus_fixpoint(
            P_pol_f64, ep_post["v_stress"], ep_post["struts"], ep_post["cables"], max_rounds=10
        )
        if not fp2["ok"]:
            post_lost = (prev_post_verts - set(ep_post["v_stress"])) | set(fp2.get("d2_peeled", [])) | set(fp2.get("non_peel_lost", []))
            non_peel_lost = sorted((set(non_peel_lost) | post_lost) - set(d2_peeled))
            return _finish_branch_ia(f"step3_re_peel:{fp2.get('reason')}", d2_peeled, non_peel_lost)
        cand_verts, cand_struts, cand_cables = list(fp2["v_rigid"]), list(fp2["struts"]), list(fp2["cables"])
        non_peel_lost = sorted((set(non_peel_lost) | (prev_post_verts - set(cand_verts))) - set(d2_peeled))
        gn2 = _chord_gn_polish_100d(P_mp, D_mp, cand_verts, cand_struts, cand_cables, max_steps=18)
        if not gn2["converged"]:
            return _finish_branch_ia("failed_gn_repolish", d2_peeled, non_peel_lost)
        P_mp = gn2["P_mp"]
        D_mp = gn2["D_mp"]
        P_pol_f64 = np.array([[float(P_mp[i][0]), float(P_mp[i][1])] for i in range(n)], dtype=np.float64)
        ep_chk = _iterative_eplus_strip(P_pol_f64, cand_verts, cand_struts, cand_cables, max_passes=1)
        if not ep_chk["ok"] or ep_chk["n_dropped_struts"] > 0 or ep_chk["n_dropped_cables"] > 0:
            return _finish_branch_ia("failed_eplus_confirm", d2_peeled, non_peel_lost)

    v_rigid = cand_verts
    s_rigid = cand_struts
    c_rigid = cand_cables
    v_rigid_set = set(v_rigid)
    R_rigid = [i for i in range(n) if i not in v_rigid_set]

    # Step 4 [E]: Uncapped interior self-stress LP + 120-digit M_pinv refinement with MANDATORY final-iterate r_norm2 < 1e-80 guard (V6-B4)
    w_f64 = _solve_uncapped_stress_lp_f64(P_pol_f64, v_rigid, s_rigid, c_rigid)
    if w_f64 is None:
        return _finish_branch_ia("failed_stress_lp", d2_peeled, non_peel_lost)
    M_core_f64 = build_unit_eq_matrix_f64(P_pol_f64, v_rigid, s_rigid, c_rigid)
    nv = len(v_rigid)
    m_s = len(s_rigid)
    m_c = len(c_rigid)
    m = m_s + m_c
    M_pinv = np.linalg.pinv(M_core_f64.toarray(), rcond=1e-12)
    vmap = {v: idx for idx, v in enumerate(v_rigid)}

    with mp.workdps(120):
        def _eval_stress_residual_mp(w_vec_mp: Sequence[Any]) -> Tuple[List[Any], Any, Any]:
            r_vec = [mp.mpf(0) for _ in range(2 * nv)]
            for col, (i, j) in enumerate(s_rigid):
                vi, vj = vmap[i], vmap[j]
                dx = P_mp[i][0] - P_mp[j][0]
                dy = P_mp[i][1] - P_mp[j][1]
                inv_d = mp.mpf(1) / mp.sqrt(dx * dx + dy * dy)
                ux, uy = dx * inv_d, dy * inv_d
                wc = w_vec_mp[col]
                r_vec[2 * vi] += ux * wc
                r_vec[2 * vi + 1] += uy * wc
                r_vec[2 * vj] -= ux * wc
                r_vec[2 * vj + 1] -= uy * wc
            for k_c, (i, j) in enumerate(c_rigid):
                col = m_s + k_c
                vi, vj = vmap[i], vmap[j]
                dx = P_mp[i][0] - P_mp[j][0]
                dy = P_mp[i][1] - P_mp[j][1]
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

        # V6-B4: Recompute residual explicitly on the FINAL returned w_mp AFTER loop exit!
        _, _, r_norm2 = _eval_stress_residual_mp(w_mp)
        if r_norm2 >= mp.mpf("1e-80") or min(w_mp) <= 0:
            return _finish_branch_ia("failed_stress_refine_guard", d2_peeled, non_peel_lost, {"r_norm2": str(r_norm2)})
        W_SCALE = 10 ** 100
        omega_rat = [Fraction(int(mp.nint(w * W_SCALE)), W_SCALE) for w in w_mp]
        if any(w <= 0 for w in omega_rat):
            return _finish_branch_ia("failed_stress_quant", d2_peeled, non_peel_lost)

    # Step 5 [E]: Explicit 120-digit Second-Order Perpendicular/Open-Ray Nudge + Joint Multi-Rattler LP (S2-B4)
    rattler_lp_status = "skipped_empty_R"
    if len(R_rigid) > 0:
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

        # 5a. Explicit second-order midpoint + chord-perpendicular / open-ray nudge for tight/pinched R_rigid vertices
        nudged_any = False
        with mp.workdps(120):
            D2_mp = D_mp * D_mp
            midpoint_d2_thresh = (mp.mpf(2) - mp.mpf("1e-9")) ** 2
            for r_v in R_rigid:
                cur_m = _vertex_margin_mp(r_v, P_mp[r_v][0], P_mp[r_v][1], P_mp, D2_mp)
                if cur_m > mp.mpf("1e-11"):
                    continue
                # Find active rays at 1e-5 window in float64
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
                        # Antipodal pinch: try midpoint of (q1, q2) first with exact chord perpendicular (Spec v6 §2.3 Step 5)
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

        # 5b. Joint multi-rattler max-margin LP pocket re-placement
        rmap = {r_v: idx for idx, r_v in enumerate(R_rigid)}
        nr = len(R_rigid)

        def _noncore_margin(P_arr: np.ndarray) -> float:
            min_s_m = 1e9
            min_c_m = 1e9
            for r_v in R_rigid:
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
        rattler_lp_status = "nudged_clear" if (nudged_any and cur_margin > 1e-12) else (
            "already_clear" if cur_margin > 1e-12 else ("nudged" if nudged_any else "unchanged")
        )
        for b_iter in (1e-5, 1e-7, 1e-9):
            if cur_margin > 1e-12:
                break
            rows_r: List[int] = []
            cols_r: List[int] = []
            vals_r: List[float] = []
            b_r: List[float] = []
            row_id = 0
            for idx_a, r_v in enumerate(R_rigid):
                diff = P_pol_f64[r_v] - P_pol_f64
                dist_v = np.hypot(diff[:, 0], diff[:, 1])
                for q in range(n):
                    if q == r_v:
                        continue
                    if q in rmap and q < r_v:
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
                for idx_a, r_v in enumerate(R_rigid):
                    P_try[r_v] += dR[idx_a]
                new_margin = _noncore_margin(P_try)
                if new_margin > cur_margin:
                    P_pol_f64 = P_try
                    cur_margin = new_margin
                    with mp.workdps(120):
                        for idx_a, r_v in enumerate(R_rigid):
                            P_mp[r_v] = (
                                P_mp[r_v][0] + mp.mpf(float(dR[idx_a, 0])),
                                P_mp[r_v][1] + mp.mpf(float(dR[idx_a, 1])),
                            )
                    rattler_lp_status = "improved"

    # Step 6A [V]: Full Branch Ib Q=10^85 certification on (V_rigid, E_rigid)
    with mp.workdps(120):
        xs85 = [int(mp.nint(P_mp[i][0] * Q85)) for i in range(n)]
        ys85 = [int(mp.nint(P_mp[i][1] * Q85)) for i in range(n)]
    or85 = eval_exact_oracle_from_ints(xs85, ys85, Q85)
    if not or85["exact_valid"]:
        return _finish_branch_ia("failed_q85_oracle", d2_peeled, non_peel_lost)

    ret_drift = max(
        or85["c_hi_frac"] - oracle_q40["c_lo_frac"],
        oracle_q40["c_hi_frac"] - or85["c_lo_frac"],
    )
    if ret_drift > Fraction(1, 10**7):
        return _finish_branch_ia("failed_retention", d2_peeled, non_peel_lost, {"ret_drift": frac_to_dec_directed(ret_drift, "u", 20)})

    s85 = int(or85["min_d2_int"])
    b85 = int(or85["max_d2_int"])
    scale70 = 10**70
    max_s_res_frac = Fraction(0)
    for i, j in s_rigid:
        d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
        if (d2 - s85) * scale70 > s85:
            return _finish_branch_ia("failed_activity_res_strut", d2_peeled, non_peel_lost, {"edge": [i, j]})
        rf = Fraction(d2 - s85, s85)
        if rf > max_s_res_frac:
            max_s_res_frac = rf
    max_c_res_frac = Fraction(0)
    for i, j in c_rigid:
        d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
        if (b85 - d2) * scale70 > s85:
            return _finish_branch_ia("failed_activity_res_cable", d2_peeled, non_peel_lost, {"edge": [i, j]})
        rf = Fraction(b85 - d2, s85)
        if rf > max_c_res_frac:
            max_c_res_frac = rf

    modp = modp_rank_unrounded_m_raw(xs85, ys85, v_rigid, s_rigid, c_rigid)
    if not modp["ok"]:
        return _finish_branch_ia("failed_modp_rank", d2_peeled, non_peel_lost, {"modp": modp})

    wf = certify_weyl_rank_and_farkas(xs85, ys85, v_rigid, s_rigid, c_rigid, omega_rat)
    if not wf["ok"]:
        return _finish_branch_ia(wf["status"], d2_peeled, non_peel_lost, {"modp": modp, "weyl_float_s_r": wf.get("weyl", {}).get("float_s_r")})

    # Step 7 [V]: Exact Fraction full-segment rho_indiv on ALL of R_rigid (including D_2_peeled & non_peel_lost!)
    st7 = step7_certify_rho_indiv(xs85, ys85, s85, b85, R_rigid)

    # V6-B2: Derive core_kind strictly from exact set lineage against V_stress_0
    vs0_set = set(v_stress_0)
    vr_set = set(v_rigid)
    d2_set_final = set(d2_peeled)
    npl_set_final = set(non_peel_lost)
    assert vr_set.issubset(vs0_set), f"Lineage violation: V_rigid not subset of V_stress_0 ({run_label})"
    assert d2_set_final.isdisjoint(npl_set_final), f"Lineage violation: d2_peeled overlaps non_peel_lost ({run_label})"
    assert (vs0_set - vr_set) == (d2_set_final | npl_set_final), (
        f"Lineage violation ({run_label}): |V_stress_0 \\ V_rigid|={len(vs0_set - vr_set)} "
        f"!= |d2|+|non_peel|={len(d2_set_final)}+{len(npl_set_final)}"
    )
    if vr_set == vs0_set:
        core_kind = "first_order_rigid_full_Vstress"
    elif len(npl_set_final) == 0 and (vs0_set - vr_set) == d2_set_final:
        core_kind = "first_order_rigid_subcore_after_D2_peel"
    else:
        core_kind = "first_order_rigid_subcore_reduced"

    return {
        "run_label": run_label,
        "n": n,
        "step6_status": "certified",
        "core_kind": core_kind,
        "oracle85_valid": True,
        "step7_status": st7["step7_status"],
        "n_v_stress_0": len(v_stress_0),
        "n_v_rigid": len(v_rigid),
        "n_outside_vstress0": n_outside_vstress0,
        "n_d2_peeled": len(d2_peeled),
        "n_non_peel_lost": len(non_peel_lost),
        "n_outside_core": len(R_rigid),
        "n_certified_mobile": st7["n_certified_mobile"],
        "n_struts_stress": len(s_rigid),
        "n_cables_stress": len(c_rigid),
        "n_rat_stiemke_f64_step1": st1["n_rat_stiemke_f64"],
        "n_rat_peel_strict_step1": st1["n_rat_peel_strict"],
        "w_stress_0_source": w_stress_0_source,
        "res2_crossover_nit": st1.get("res2_crossover_nit"),
        "gn_drops": gn_drops,
        "rattler_lp_status": rattler_lp_status,
        "retention_drift_str": frac_to_dec_directed(ret_drift, "u", 20),
        "max_core_strut_res_str": frac_to_dec_directed(max_s_res_frac, "u", 20),
        "max_core_cable_res_str": frac_to_dec_directed(max_c_res_frac, "u", 20),
        "labelled_eplus_empty_V": True,
        "first_order_rigid_core_algebraic_E_hp": True,
        "modp": modp,
        "weyl_farkas": {k: v for k, v in wf.items() if not k.endswith("_frac")},
        "step7": st7,
        "oracle_q85": or85,
        "cert_payload": {
            "Q": "1e85",
            "n": n,
            "core_kind": core_kind,
            "xs_int_str": [str(x) for x in xs85],
            "ys_int_str": [str(y) for y in ys85],
            "min_d2_int_str": str(s85),
            "max_d2_int_str": str(b85),
            "v_stress": v_rigid,
            "R_stress": R_rigid,
            "d2_peeled": sorted(d2_peeled),
            "non_peel_lost": sorted(non_peel_lost),
            "struts_stress": s_rigid,
            "cables_stress": c_rigid,
            "omega_rat_num_str": [str(w.numerator) for w in omega_rat],
            "omega_rat_den_str": [str(w.denominator) for w in omega_rat],
            "b_bits": wf["b_bits"],
            "limb_bits": wf["limb_bits"],
            "L_UVM": wf["L_UVM"],
            "L_T": wf["L_T"],
        },
        "v_stress": v_rigid,
        "R_stress": R_rigid,
        "d2_peeled": sorted(d2_peeled),
        "non_peel_lost": sorted(non_peel_lost),
        "struts_stress": s_rigid,
        "cables_stress": c_rigid,
        "omega_rat": omega_rat,
        "v_stress_0": v_stress_0,
        "struts_stress_0": s_stress_0,
        "cables_stress_0": c_stress_0,
        "w_stress_0": w_stress_0,
        "xs85": xs85,
        "ys85": ys85,
        "elapsed_sec": time.perf_counter() - t0,
    }


# ---------------------------------------------------------------------------
# 8. Deterministic Collision-Free Hybrid & Warm Seeds (Spec §3.4, B-B6, V4-B4)
# ---------------------------------------------------------------------------

def _softcore_prerelax(P: np.ndarray, maxiter: int = 25) -> np.ndarray:
    """25-iteration L-BFGS soft-core pre-relaxation Psi_soft (Spec §3.4)."""
    n = len(P)

    def fun_grad(x_flat: np.ndarray) -> Tuple[float, np.ndarray]:
        Px = x_flat.reshape(n, 2)
        val = 1e-3 * float(np.sum(Px * Px))
        grad = 2e-3 * Px
        tree = spatial.cKDTree(Px)
        pairs = tree.query_pairs(r=1.01, output_type="ndarray")
        if len(pairs) > 0:
            si, sj = pairs[:, 0], pairs[:, 1]
            diff = Px[si] - Px[sj]
            d = np.hypot(diff[:, 0], diff[:, 1])
            mask = (d < 1.01) & (d > 1e-12)
            if np.any(mask):
                si, sj = si[mask], sj[mask]
                diff = diff[mask]
                d = d[mask]
                viol = 1.01 - d
                val += float(np.sum(viol * viol))
                coef = (-2.0 * viol / d)[:, None] * diff
                np.add.at(grad, si, coef)
                np.add.at(grad, sj, -coef)
        return val, grad.ravel()

    res = optimize.minimize(fun_grad, P.ravel(), method="L-BFGS-B", jac=True, options={"maxiter": maxiter})
    return res.x.reshape(n, 2) if (res.x is not None and np.all(np.isfinite(res.x))) else P.copy()


def _finalize_seed(P: np.ndarray, n: int, rng: np.random.Generator, sigma: float, max_mult: float = 1.25) -> Tuple[np.ndarray, float]:
    assert len(P) == n, f"Seed cardinality mismatch: {len(P)} != {n}"
    if sigma > 0.0:
        P = P + rng.normal(0.0, sigma, size=P.shape)
    P = P - np.mean(P, axis=0, keepdims=True)
    assert np.all(np.isfinite(P)), "Non-finite seed coordinates"
    d_min, _ = _all_pairs_dmin_dmax(P)
    assert d_min > 0.0, "Zero separation in seed"
    mult = 1.0 / d_min
    assert mult <= max_mult, f"Seed normalization multiplier {mult:.4f} > {max_mult}"
    return P * mult, mult


def _a2_center_based_cut(n: int, shift: Tuple[float, float]) -> np.ndarray:
    """Center-based nearest-n A2 cut shifted by -shift with deterministic sort key (Spec §3.4)."""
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


def exact_a2_diameter_peel(center_uv30: Sequence[int], n: int, max_steps: int = 10) -> np.ndarray:
    """
    Exact integer A2 diameter-peeling cut (C22/Spec v6 §3):
    Exact key K(a,b) = (60a + 30b - (2u30 + v30))^2 + 3*(30b - v30)^2, greedily swapping
    a highest-diameter-degree vertex with the nearest unused lattice point while exact
    integer max_d2 strictly decreases.
    """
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
        # Exact integer convex hull via linear map (2*a + b, b) (det = +2 > 0 preserves all extreme vertices!)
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

    sx = u30 / 30.0 + 0.5 * (v30 / 30.0)
    sy = SQRT3_HALF * (v30 / 30.0)
    P = np.array([[float(a) + 0.5 * float(b) - sx, SQRT3_HALF * float(b) - sy] for a, b in chosen], dtype=np.float64)
    return P


def build_seed_s0_a2disk_concentric_rings(n: int, rng: np.random.Generator) -> Tuple[np.ndarray, float]:
    """Count-matched 2-ring s0_a2disk_concentric_rings (Spec v6 §3, fixes v5 crowding bug)."""
    assert_not_n_confirm(n, "s0_a2disk_concentric_rings")
    R0 = math.sqrt((SQRT3 / (2.0 * math.pi)) * n)
    m1 = max(6, int(math.floor(2.0 * math.pi * max(1.0, R0 - 0.98) / 1.04)))
    m2 = max(6, int(math.floor(2.0 * math.pi * max(1.5, R0 - 0.10) / 1.04)))
    if m1 + m2 >= n - 7:
        rem_cap = max(12, n - 7)
        m1 = rem_cap // 2
        m2 = rem_cap - m1
    n_core = n - (m1 + m2)
    core_P = _a2_center_based_cut(n_core, (0.0, 0.0))
    r_core_max = float(np.max(np.hypot(core_P[:, 0], core_P[:, 1])))
    r1 = r_core_max + 0.95
    r2 = r1 + 0.92
    pts: List[List[float]] = core_P.tolist()
    for j in range(m1):
        ang = 2.0 * math.pi * j / m1
        pts.append([r1 * math.cos(ang), r1 * math.sin(ang)])
    for j in range(m2):
        ang = (2.0 * j + 1.0) * math.pi / m2
        pts.append([r2 * math.cos(ang), r2 * math.sin(ang)])
    P = _softcore_prerelax(np.array(pts, dtype=np.float64), maxiter=25)
    return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)


def build_seed_s1_hex_lenticular_arcs(n: int, rng: np.random.Generator) -> Tuple[np.ndarray, float]:
    """2pi-balanced strided outer-ring s1_hex_lenticular_arcs (Spec v6 §3, fixes v5 crescent bug)."""
    assert_not_n_confirm(n, "s1_hex_lenticular_arcs")
    R0 = math.sqrt((SQRT3 / (2.0 * math.pi)) * n)
    M_cap = int(math.floor(R0 - 0.25))
    M = 0
    for cand_m in range(1, max(1, M_cap) + 1):
        if 1 + 3 * cand_m * (cand_m + 1) <= n - 6:
            M = cand_m
    pts: List[List[float]] = []
    for a in range(-M, M + 1):
        for b in range(-M, M + 1):
            if max(abs(a), abs(b), abs(a + b)) <= M:
                pts.append([float(a) + 0.5 * float(b), SQRT3_HALF * float(b)])
    assert len(pts) == 1 + 3 * M * (M + 1)

    pts_arr = np.array(pts, dtype=np.float64)
    min_clr2 = 0.94 * 0.94
    for k in range(61):
        if len(pts) >= n:
            break
        rk = SQRT3_HALF * M + 0.88 + 0.45 * k
        ratio = min(0.99, 0.96 / (2.0 * rk))
        dtheta = 2.0 * math.asin(ratio)
        mk = max(1, int(math.floor(2.0 * math.pi / dtheta)))
        ring_ok: List[np.ndarray] = []
        for j in range(mk):
            ang = 2.0 * math.pi * j / mk
            cand = np.array([rk * math.cos(ang), rk * math.sin(ang)], dtype=np.float64)
            diff = pts_arr - cand
            if float(np.min(np.sum(diff * diff, axis=1))) >= min_clr2:
                # Also enforce clearance vs already collected candidates on this ring
                if not ring_ok or float(np.min(np.sum((np.array(ring_ok) - cand) ** 2, axis=1))) >= min_clr2:
                    ring_ok.append(cand)
        if not ring_ok:
            continue
        rem = n - len(pts)
        if len(ring_ok) <= rem:
            chosen_ring = ring_ok
        else:
            # Evenly strided around 2*pi (fixes contiguous theta=0 crescent protrusion!)
            chosen_ring = [ring_ok[int(math.floor(t * len(ring_ok) / rem))] for t in range(rem)]
        for c_pt in chosen_ring:
            pts.append([float(c_pt[0]), float(c_pt[1])])
        pts_arr = np.vstack([pts_arr, np.array(chosen_ring, dtype=np.float64)])

    assert len(pts) == n, f"s1_hex_lenticular_arcs failed to reach n={n}: got {len(pts)}"
    P = _softcore_prerelax(pts_arr, maxiter=25)
    return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)


def build_arm24c_seed(n: int, seed_name: str, center_uv30: Sequence[int]) -> Tuple[np.ndarray, float]:
    assert_not_n_confirm(n, f"arm24c_seed:{seed_name}")
    rng = np.random.default_rng(deterministic_seed("24C", n, seed_name))
    if seed_name == "s0_a2disk_concentric_rings":
        return build_seed_s0_a2disk_concentric_rings(n, rng)
    if seed_name == "s1_hex_lenticular_arcs":
        return build_seed_s1_hex_lenticular_arcs(n, rng)
    u30, v30 = int(center_uv30[0]), int(center_uv30[1])
    c_shift = (u30 / 30.0 + 0.5 * (v30 / 30.0), SQRT3_HALF * (v30 / 30.0))
    if seed_name == "s2_grid228_peel_1e3":
        P = exact_a2_diameter_peel(center_uv30, n, max_steps=10)
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    if seed_name in ("s3_grid228_w1", "s4_grid228_w2"):
        P = _a2_center_based_cut(n, c_shift)
        return _finalize_seed(P, n, rng, sigma=0.02, max_mult=1.25)
    if seed_name == "s5_armchair_1e3":
        P = _a2_center_based_cut(n, (0.5, 0.0))
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    if seed_name == "s6_armchair_008":
        P = _a2_center_based_cut(n, (0.5, 0.0))
        return _finalize_seed(P, n, rng, sigma=0.008, max_mult=1.25)
    if seed_name == "s7_radial_bow_1e3":
        P = exact_a2_diameter_peel(center_uv30, n, max_steps=10)
        P -= np.mean(P, axis=0, keepdims=True)
        rad = np.hypot(P[:, 0], P[:, 1])
        r_max = max(float(np.max(rad)), 1e-9)
        scale = 1.0 - 0.006 * (rad / r_max) ** 2
        P = P * scale[:, None]
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    raise ValueError(f"Unknown Arm 24C seed_name: {seed_name}")


# ---------------------------------------------------------------------------
# 9. Arms 24A, 24B, 24C, 24D Execution Helpers (Spec v6 §3)
# ---------------------------------------------------------------------------

T_24A: List[str] = ["506_freshwin", "697_c22win", "1261_uncon_win", "1483_d6_c22win"]
ARM24C_NS: List[int] = [697, 1165, 1395, 1573]
ARM24C_SEEDS: List[str] = [
    "s0_a2disk_concentric_rings",
    "s1_hex_lenticular_arcs",
    "s2_grid228_peel_1e3",
    "s3_grid228_w1",
    "s4_grid228_w2",
    "s5_armchair_1e3",
    "s6_armchair_008",
    "s7_radial_bow_1e3",
]


def _decode_allowlisted_cert_entry(
    rel_path: str, entry: Dict[str, Any], expected_n: int, mode: str
) -> Tuple[List[int], List[int], Dict[str, Any]]:
    """Decode pinned coordinate entry and assert exact (s, b) match (Spec §1.1)."""
    assert_not_n_confirm(expected_n, f"decode:{rel_path}")
    if mode == "c20_q85":
        assert int(entry["rat_denom_pow10"]) == 85
        xs = [int(s) for s in entry["xs_int_str"]]
        ys = [int(s) for s in entry["ys_int_str"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q85)
        assert or_eval["exact_valid"]
        return xs, ys, or_eval
    elif mode == "c22_q40":
        assert int(entry["Q"]) == Q40
        xs = [int(x) for x in entry["xs_int"]]
        ys = [int(y) for y in entry["ys_int"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q40)
        assert or_eval["exact_valid"]
        assert or_eval["min_d2_int"] == int(entry["min_d2_int"])
        assert or_eval["max_d2_int"] == int(entry["max_d2_int"])
        return xs, ys, or_eval
    elif mode == "c23_q40":
        assert int(entry["Q"]) == Q40
        xs = [int(x) for x in entry["xs_int"]]
        ys = [int(y) for y in entry["ys_int"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q40)
        assert or_eval["exact_valid"]
        assert or_eval["min_d2_int"] == int(entry["min_d2_int"])
        assert or_eval["max_d2_int"] == int(entry["max_d2_int"])
        return xs, ys, or_eval
    else:
        raise ValueError(f"Unknown decode mode: {mode}")


def classify_unilateral_buckling_candidates(
    P_norm: np.ndarray,
    D_norm: float,
    v_stress: List[int],
    struts_stress: List[Tuple[int, int]],
    cables_stress: List[Tuple[int, int]],
    omega_rat: List[Fraction],
) -> List[Dict[str, Any]]:
    """
    [E] Stress-Weighted Buckling Candidate Heuristic (Spec §3.2 verbatim from v3 §3.2).
    """
    n = len(P_norm)
    mu = np.mean(P_norm, axis=0)
    m_s = len(struts_stress)

    # Stress weight lookup on undirected edges
    strut_w: Dict[Tuple[int, int], float] = {}
    strut_adj: Dict[int, List[int]] = {v: [] for v in v_stress}
    for idx_s, (i, j) in enumerate(struts_stress):
        a, b = (i, j) if i < j else (j, i)
        w = float(omega_rat[idx_s])
        strut_w[(a, b)] = w
        strut_adj[i].append(j)
        strut_adj[j].append(i)

    cable_w: Dict[Tuple[int, int], float] = {}
    for idx_c, (i, j) in enumerate(cables_stress):
        a, b = (i, j) if i < j else (j, i)
        cable_w[(a, b)] = float(omega_rat[m_s + idx_c])

    # Active pool E_act(1e-6) over ALL n vertices
    tree = spatial.cKDTree(P_norm)
    sp = tree.query_pairs(r=1.0 + 1e-6, output_type="ndarray")
    act_strut_adj: List[List[int]] = [[] for _ in range(n)]
    if len(sp) > 0:
        for a_i, b_i in sp:
            a, b = int(a_i), int(b_i)
            act_strut_adj[a].append(b)
            act_strut_adj[b].append(a)
    cp = _build_cable_pairs_window(P_norm, D_norm, 1e-6)
    act_cable_adj: List[List[int]] = [[] for _ in range(n)]
    if len(cp) > 0:
        for a_i, b_i in cp:
            a, b = int(a_i), int(b_i)
            act_cable_adj[a].append(b)
            act_cable_adj[b].append(a)

    cands: List[Dict[str, Any]] = []
    for p in v_stress:
        nbrs = sorted(strut_adj[p])
        if len(nbrs) < 2:
            continue
        best_pair: Optional[Tuple[float, int, int]] = None  # (-w_arch, q1, q2)
        for idx1 in range(len(nbrs)):
            q1 = nbrs[idx1]
            v1 = P_norm[q1] - P_norm[p]
            n1 = math.hypot(float(v1[0]), float(v1[1]))
            if n1 <= 1e-12:
                continue
            w1 = strut_w[(min(p, q1), max(p, q1))]
            for idx2 in range(idx1 + 1, len(nbrs)):
                q2 = nbrs[idx2]
                v2 = P_norm[q2] - P_norm[p]
                n2 = math.hypot(float(v2[0]), float(v2[1]))
                if n2 <= 1e-12:
                    continue
                cos_ang = max(-1.0, min(1.0, float(v1[0] * v2[0] + v1[1] * v2[1]) / (n1 * n2)))
                ang = math.acos(cos_ang)
                if ang >= math.pi - 1e-2:
                    w2 = strut_w[(min(p, q2), max(p, q2))]
                    w_arch = min(w1, w2)
                    if w_arch >= 1e-4:
                        key = (-w_arch, q1, q2)
                        if best_pair is None or key < best_pair:
                            best_pair = key
        if best_pair is None:
            continue
        w_arch = -best_pair[0]
        q1, q2 = best_pair[1], best_pair[2]
        chord = P_norm[q2] - P_norm[q1]
        c_norm = math.hypot(float(chord[0]), float(chord[1]))
        if c_norm <= 1e-12:
            continue
        # Unit normal e_perp perp (q2 - q1), oriented with e_perp_x > 0 (or e_perp_x == 0, e_perp_y > 0)
        ex = -float(chord[1]) / c_norm
        ey = float(chord[0]) / c_norm
        if ex < -1e-15 or (abs(ex) <= 1e-15 and ey < 0.0):
            ex, ey = -ex, -ey
        e_perp = np.array([ex, ey], dtype=np.float64)

        open_sides: List[Tuple[int, float, float]] = []  # (s, max_opp_w, dot_mu)
        for s_dir in (+1, -1):
            u = float(s_dir) * e_perp
            is_open = True
            max_opp_w = 0.0
            for r_v in act_strut_adj[p]:
                if r_v == q1 or r_v == q2:
                    continue
                dot_val = float(np.dot(P_norm[r_v] - P_norm[p], u))
                if dot_val > 1e-3:
                    w_pr = strut_w.get((min(p, r_v), max(p, r_v)), 0.0)
                    if w_pr > max_opp_w:
                        max_opp_w = w_pr
                    if w_pr >= 1e-4 * w_arch:
                        is_open = False
            for r_v in act_cable_adj[p]:
                dot_val = float(np.dot(P_norm[r_v] - P_norm[p], u))
                if dot_val < -1e-3:
                    w_pr = cable_w.get((min(p, r_v), max(p, r_v)), 0.0)
                    if w_pr > max_opp_w:
                        max_opp_w = w_pr
                    if w_pr >= 1e-4 * w_arch:
                        is_open = False
            if is_open:
                dot_mu = float(np.dot(P_norm[p] - mu, u))
                open_sides.append((s_dir, max_opp_w, dot_mu))

        if len(open_sides) > 0:
            # Select s minimizing max_opp_w, tie-break larger dot_mu, then s = +1
            open_sides.sort(key=lambda t: (t[1], -t[2], 0 if t[0] == 1 else 1))
            chosen_s, chosen_opp, chosen_dot = open_sides[0]
            u_chosen = float(chosen_s) * e_perp
            cands.append({
                "vertex": int(p),
                "q1": int(q1),
                "q2": int(q2),
                "omega_arch": float(w_arch),
                "n_open_sides": len(open_sides),
                "chosen_s": int(chosen_s),
                "ux": float(u_chosen[0]),
                "uy": float(u_chosen[1]),
                "max_opposing_stress": float(chosen_opp),
                "radial_dot": float(chosen_dot),
            })

    # Rank descending by (omega_arch, -p_idx)
    cands.sort(key=lambda d: (-d["omega_arch"], d["vertex"]))
    return cands


def _worker_run_uncon_task(task: Dict[str, Any]) -> Dict[str, Any]:
    """Subprocess-safe worker for unconstrained SLTP + polish + Step-1 heuristic."""
    run_id = task["run_id"]
    P_init = np.array(task["P_init"], dtype=np.float64)
    res = run_sltp_and_polish_uncon(
        P_init,
        r0=float(task["r0"]),
        max_iter=int(task["max_iter"]),
        r_conv_tol=1e-10,
        polish_maxfun=int(task["polish_maxfun"]),
    )
    st1_n_rat: Optional[int] = None
    if res["exact_valid"]:
        P_fin_norm = ints_to_norm_f64(res["xs_q40"], res["ys_q40"], int(res["oracle_q40"]["min_d2_int"]))
        st1 = step1_stiemke_heuristic_f64(P_fin_norm, float(res["oracle_q40"]["D_lo_f64"]))
        st1_n_rat = int(st1["n_rat_stiemke_f64"])
    res["run_id"] = run_id
    res["n_rat_stiemke_f64"] = st1_n_rat
    res["highs_warnings_captured"] = _HIGHS_OPT_WARNINGS_CAPTURED
    return res


def _worker_run_d6_task(task: Dict[str, Any]) -> Dict[str, Any]:
    """Subprocess-safe worker for D6 oblique-wedge SLTP + polish + Step-1 heuristic."""
    run_id = task["run_id"]
    lift = build_d6_oblique_lift(task["gens"])
    theta_init = np.array(task["theta_init"], dtype=np.float64)
    res = run_sltp_and_polish_d6(
        lift,
        theta_init,
        r0=float(task["r0"]),
        max_iter=int(task["max_iter"]),
        r_conv_tol=1e-10,
        polish_maxfun=int(task["polish_maxfun"]),
    )
    st1_n_rat: Optional[int] = None
    if res["exact_valid"]:
        P_fin_norm = ints_to_norm_f64(res["xs_q40"], res["ys_q40"], int(res["oracle_q40"]["min_d2_int"]))
        st1 = step1_stiemke_heuristic_f64(P_fin_norm, float(res["oracle_q40"]["D_lo_f64"]))
        st1_n_rat = int(st1["n_rat_stiemke_f64"])
    res["run_id"] = run_id
    res["n_rat_stiemke_f64"] = st1_n_rat
    res["highs_warnings_captured"] = _HIGHS_OPT_WARNINGS_CAPTURED
    return res


def _worker_run_stage2_task(task: Dict[str, Any]) -> Dict[str, Any]:
    """Subprocess-safe worker for Stage-2 Q=10^85 certification."""
    res = run_stage2_q85_certification(
        task["xs_in"], task["ys_in"], task["oracle_q40"], task["run_label"]
    )
    res["highs_warnings_captured"] = _HIGHS_OPT_WARNINGS_CAPTURED
    return res


# ---------------------------------------------------------------------------
# Arm 24D-1 & 24D-2 Exact Integer Hull & Diagnostics (Spec §3.5)
# ---------------------------------------------------------------------------

def exact_integer_convex_hull_ccw(xs: List[int], ys: List[int]) -> Tuple[List[int], Set[int]]:
    """
    Exact integer Andrew's monotone chain.
    Returns (extreme_ccw_indices, all_frontier_indices) with ZERO float arithmetic.
    """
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

    # Collect ALL convex-hull frontier vertices (extreme + collinear boundary points)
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


def run_arm24d_1_eta_spectrum(
    label: str, xs: List[int], ys: List[int], s: int, b: int, c_lo_f64: float, D_lo_f64: float
) -> Dict[str, Any]:
    """
    Arm 24D-1: Exact integer multi-scale eta-spectrum including ALL convex-hull frontier vertices.
    """
    n = len(xs)
    assert_not_n_confirm(n, f"24D-1:{label}")
    hull_ext, frontier_set = exact_integer_convex_hull_ccw(xs, ys)
    eta_list: List[Tuple[str, int, int]] = [
        ("0", 0, 1),
        ("1e-8", 1, 10**8),
        ("1e-6", 1, 10**6),
        ("1e-4", 1, 10**4),
        ("1e-3", 1, 10**3),
        ("1e-2", 1, 10**2),
        ("1/20", 1, 20),
        ("1/10", 1, 10),
        ("1/7", 1, 7),
    ]
    # Precompute exact shifted int64 coordinates to filter candidate pairs for largest eta=1/7
    max_abs = max(max(abs(x) for x in xs), max(abs(y) for y in ys), 1)
    bits = max_abs.bit_length()
    k_sh = max(0, bits - 24)
    Q_s2 = 1 << (2 * k_sh)
    hx = np.array([x >> k_sh for x in xs], dtype=np.int64)
    hy = np.array([y >> k_sh for y in ys], dtype=np.int64)

    # Collect all pairs with exact d2 * 49 <= s * 64 (eta = 1/7)
    max_rhs = s * 64
    lo_thresh = max_rhs // (Q_s2 * 49) + 1
    cand_pairs: List[Tuple[int, int, int]] = []  # (i, j, d2_int)
    for i in range(n - 1):
        adx = np.abs(hx[i] - hx[i + 1 :])
        ady = np.abs(hy[i] - hy[i + 1 :])
        lo_x = np.maximum(0, adx - 1)
        lo_y = np.maximum(0, ady - 1)
        lo_h2 = lo_x * lo_x + lo_y * lo_y
        hits = np.nonzero(lo_h2 <= lo_thresh)[0]
        if len(hits) > 0:
            xi, yi = xs[i], ys[i]
            for off in hits:
                j = i + 1 + int(off)
                d2 = (xi - xs[j]) ** 2 + (yi - ys[j]) ** 2
                if d2 * 49 <= max_rhs:
                    cand_pairs.append((i, j, d2))

    spectrum: List[Dict[str, Any]] = []
    for name, p_e, q_e in eta_list:
        q2 = q_e * q_e
        rhs = s * ((q_e + p_e) ** 2)
        deg = [0] * n
        m_edges = 0
        for i, j, d2 in cand_pairs:
            if d2 * q2 <= rhs:
                deg[i] += 1
                deg[j] += 1
                m_edges += 1
        max_deg = max(deg) if deg else 0
        max_front_deg = max(deg[v] for v in frontier_set) if frontier_set else 0
        deg_le4 = sum(1 for d_v in deg if d_v <= 4)
        deg_ge5 = n - deg_le4
        eta_f = p_e / q_e
        # Track 1A empirical [E] diagnostics (assuming empirical IsMinimiser proxy D_lo, c_lo)
        low_deg_lb_E = (
            math.pi * (1.0 / SQRT3 - 0.5 + c_lo_f64 / SQRT3 - (4.0 / SQRT3) * eta_f) * D_lo_f64 - 1.0
        )
        harborth_ub_E = (
            3.0 * n
            - ((math.pi / (2.0 * SQRT3)) * (1.0 + 2.0 * c_lo_f64) - (7.0 * math.pi / SQRT3) * eta_f)
            * D_lo_f64
            + 1.0
        ) if eta_f <= 0.1 + 1e-12 else None
        spectrum.append({
            "eta": name,
            "n_edges": m_edges,
            "max_deg": max_deg,
            "max_deg_le_6_V": bool(max_deg <= 6),
            "max_frontier_deg": max_front_deg,
            "max_frontier_deg_le_4_V": bool(max_front_deg <= 4),
            "n_deg_le_4": deg_le4,
            "n_deg_ge_5": deg_ge5,
            "track1A_lowdeg_lb_E": low_deg_lb_E,
            "track1A_harborth_ub_E": harborth_ub_E,
            "satisfies_harborth_diag_E": None if harborth_ub_E is None else bool(m_edges < harborth_ub_E),
        })

    return {
        "label": label,
        "n": n,
        "n_extreme": len(hull_ext),
        "n_frontier": len(frontier_set),
        "spectrum": spectrum,
    }


def _sorted_pair_d2_sha256_and_list(xs: List[int], ys: List[int]) -> Tuple[str, List[int]]:
    n = len(xs)
    d2s: List[int] = []
    for i in range(n):
        xi, yi = xs[i], ys[i]
        for j in range(i + 1, n):
            dx = xi - xs[j]
            dy = yi - ys[j]
            d2s.append(dx * dx + dy * dy)
    d2s.sort()
    h = hashlib.sha256()
    for val in d2s:
        h.update(str(val).encode("ascii"))
        h.update(b",")
    return h.hexdigest(), d2s


def run_arm24d_2_fixed_hull_repack(
    label: str, xs_base: List[int], ys_base: List[int], s0: int, b0: int
) -> Dict[str, Any]:
    """
    Arm 24D-2: Fixed-hull interior re-packing in COMMON fixed baseline integer scale s_0 (B-P6).
    Never renormalizes by sqrt(s_new). Exact integer acceptance: s_new >= s0, b_new == b0, det2 >= 0.
    """
    n = len(xs_base)
    assert_not_n_confirm(n, f"24D-2:{label}")
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs_base, ys_base)
    hull_set = set(hull_ccw)
    interior = [i for i in range(n) if i not in hull_set]
    m_hull = len(hull_ccw)
    n_int = len(interior)

    P_base = ints_to_norm_f64(xs_base, ys_base, s0)
    with mp.workdps(120):
        sqrt_s0 = mp.sqrt(mp.mpf(s0))
        D0_f64 = float(mp.sqrt(mp.mpf(b0) / mp.mpf(s0)))

    base_hash, base_d2_sorted = _sorted_pair_d2_sha256_and_list(xs_base, ys_base)
    st1_base = step1_stiemke_heuristic_f64(P_base, D0_f64)

    # Precompute inward hull edge normals in float64
    P_hull = P_base[hull_ccw]
    edge_p0 = P_hull
    edge_vec = np.roll(P_hull, -1, axis=0) - P_hull
    edge_len = np.hypot(edge_vec[:, 0], edge_vec[:, 1])
    # CCW edge (dx, dy) -> inward unit normal (-dy, dx) / len
    inward_n = np.column_stack([-edge_vec[:, 1] / edge_len, edge_vec[:, 0] / edge_len])
    centroid_hull = np.mean(P_hull, axis=0)

    sigmas = [0.03, 0.08, 0.15, 0.25]
    trials: List[Dict[str, Any]] = []
    for sig in sigmas:
        rng = np.random.default_rng(deterministic_seed("24D-2", n, f"{label}_sig_{sig}"))
        P_cur = P_base.copy()
        P_cur[interior] = P_base[interior] + rng.normal(0.0, sig, size=(n_int, 2))
        # Pull any vertex pushed outside hull strictly back inside
        for idx_i in interior:
            p = P_cur[idx_i]
            for _ in range(15):
                signed = np.sum((p[None, :] - edge_p0) * inward_n, axis=1)
                if float(np.min(signed)) >= 1e-3:
                    break
                p = 0.85 * p + 0.15 * centroid_hull
            P_cur[idx_i] = p

        # Smooth L-BFGS-B strictly on interior coordinates holding P_hull fixed
        P_work = P_cur.copy()

        def obj_grad(x_int_flat: np.ndarray) -> Tuple[float, np.ndarray]:
            P_work[interior] = x_int_flat.reshape(n_int, 2)
            val = 0.0
            grad_all = np.zeros_like(P_work)
            # Strut repulsion target 1 + 1e-5
            target_s = 1.0 + 1e-5
            tree = spatial.cKDTree(P_work)
            pairs = tree.query_pairs(r=target_s, output_type="ndarray")
            if len(pairs) > 0:
                si, sj = pairs[:, 0], pairs[:, 1]
                diff = P_work[si] - P_work[sj]
                d = np.hypot(diff[:, 0], diff[:, 1])
                mask = (d < target_s) & (d > 1e-12)
                if np.any(mask):
                    si, sj = si[mask], sj[mask]
                    diff, d = diff[mask], d[mask]
                    viol = target_s - d
                    val += 100.0 * float(np.sum(viol * viol))
                    coef = (-200.0 * viol / d)[:, None] * diff
                    np.add.at(grad_all, si, coef)
                    np.add.at(grad_all, sj, -coef)
            # Hull containment barrier margin 1e-3
            P_in = P_work[interior]
            # signed[a, k] = (P_in[a] - edge_p0[k]) . inward_n[k]
            signed = (P_in[:, None, 0] - edge_p0[None, :, 0]) * inward_n[None, :, 0] + (
                P_in[:, None, 1] - edge_p0[None, :, 1]
            ) * inward_n[None, :, 1]
            viol_h = np.maximum(0.0, 1e-3 - signed)
            if np.any(viol_h > 0.0):
                val += 50.0 * float(np.sum(viol_h * viol_h))
                # d/dP_in[a] = -100 * sum_k viol_h[a, k] * inward_n[k]
                grad_in = -100.0 * (viol_h @ inward_n)
                grad_all[interior] += grad_in
            # Diameter safety barrier D0 - 1e-5 (on pairs with at least one interior vertex)
            target_c = D0_f64 - 1e-5
            for idx_a in interior:
                diff_c = P_work[idx_a] - P_work
                d_c = np.hypot(diff_c[:, 0], diff_c[:, 1])
                mask_c = d_c > target_c
                if np.any(mask_c):
                    dc_m = d_c[mask_c]
                    vc = dc_m - target_c
                    val += 100.0 * float(np.sum(vc * vc))
                    coef_c = (200.0 * vc / dc_m)[:, None] * diff_c[mask_c]
                    grad_all[idx_a] += np.sum(coef_c, axis=0)
                    grad_all[mask_c] -= coef_c
            return val, grad_all[interior].ravel()

        opt = optimize.minimize(
            obj_grad,
            P_cur[interior].ravel(),
            method="L-BFGS-B",
            jac=True,
            options={"maxfun": 400, "ftol": 1e-15, "gtol": 1e-12},
        )
        if opt.x is not None and np.all(np.isfinite(opt.x)):
            P_cur[interior] = opt.x.reshape(n_int, 2)

        # Quantize strictly interior back to baseline integer scale sqrt(s0), keeping hull_ccw BIT-EXACT!
        xs_new = list(xs_base)
        ys_new = list(ys_base)
        with mp.workdps(120):
            for idx_i in interior:
                xs_new[idx_i] = int(mp.nint(mp.mpf(float(P_cur[idx_i, 0])) * sqrt_s0))
                ys_new[idx_i] = int(mp.nint(mp.mpf(float(P_cur[idx_i, 1])) * sqrt_s0))

        s_new, b_new = exact_all_pairs_extrema_bigint(xs_new, ys_new)
        # Exact integer det2 >= 0 check for all interior vertices vs all CCW hull edges
        det2_ok = True
        for k in range(m_hull):
            ea = hull_ccw[k]
            eb = hull_ccw[(k + 1) % m_hull]
            ex_i = xs_new[eb] - xs_new[ea]
            ey_i = ys_new[eb] - ys_new[ea]
            for v in interior:
                det = ex_i * (ys_new[v] - ys_new[ea]) - ey_i * (xs_new[v] - xs_new[ea])
                if det < 0:
                    det2_ok = False
                    break
            if not det2_ok:
                break

        accepted = bool((s_new >= s0) and (b_new == b0) and det2_ok)
        non_congruent_V: Optional[bool] = None
        new_hash: Optional[str] = None
        st1_sig: Optional[Dict[str, Any]] = None
        if accepted:
            new_hash, new_d2_sorted = _sorted_pair_d2_sha256_and_list(xs_new, ys_new)
            non_congruent_V = bool(new_d2_sorted != base_d2_sorted)
            P_new_norm = ints_to_norm_f64(xs_new, ys_new, s0)
            st1_n = step1_stiemke_heuristic_f64(P_new_norm, D0_f64)
            st1_sig = {
                "ok": bool(st1_n["ok"]),
                "n_rat_stiemke_f64": int(st1_n["n_rat_stiemke_f64"]),
                "n_struts_stress0": len(st1_n.get("struts_stress_0", [])),
                "n_cables_stress0": len(st1_n.get("cables_stress_0", [])),
            }
        trials.append({
            "sigma": sig,
            "accepted_exact_fixed_scale": accepted,
            "s_new_ge_s0": bool(s_new >= s0),
            "b_new_eq_b0": bool(b_new == b0),
            "det2_nonneg_all": det2_ok,
            "d2_multiset_sha256": new_hash,
            "non_congruent_equal_diam_V": non_congruent_V,
            "stiemke_step1_sig_E": st1_sig,
        })

    return {
        "label": label,
        "n": n,
        "n_extreme": m_hull,
        "n_interior": n_int,
        "base_d2_multiset_sha256": base_hash,
        "base_stiemke_step1_sig_E": {
            "ok": bool(st1_base["ok"]),
            "n_rat_stiemke_f64": int(st1_base["n_rat_stiemke_f64"]),
            "n_struts_stress0": len(st1_base.get("struts_stress_0", [])),
            "n_cables_stress0": len(st1_base.get("cables_stress_0", [])),
        },
        "trials": trials,
    }


# ---------------------------------------------------------------------------
# 10. Exact Single-Witness Pre-Registered Gate Evaluators (Spec v6 §4, S2-B6)
# ---------------------------------------------------------------------------

def _is_oracle85_ok(rec: Optional[Dict[str, Any]]) -> bool:
    if rec is None or not bool(rec.get("oracle85_valid", False)):
        return False
    n_out = int(rec.get("n_outside_core", -1))
    s7 = rec.get("step7_status")
    if n_out == 0:
        return s7 == "skipped_empty_R"
    return n_out >= 1 and s7 == "ok"


def _is_rigid_cert_ok(rec: Optional[Dict[str, Any]]) -> bool:
    return _is_oracle85_ok(rec) and rec is not None and rec.get("step6_status") == "certified"


def _extract_c85_iv(rec: Dict[str, Any]) -> Tuple[Fraction, Fraction]:
    or85 = rec["oracle_q85"]
    return (or85["c_lo_frac"], or85["c_hi_frac"])


def _extract_c40_iv(rec: Dict[str, Any]) -> Tuple[Fraction, Fraction]:
    or40 = rec["oracle_q40"]
    return (or40["c_lo_frac"], or40["c_hi_frac"])


def evaluate_gate_24a(
    certs_24a: Dict[str, Dict[str, Any]],
    buckle_runs: Dict[str, Dict[str, Any]],
    u_24a_ids: Sequence[str],
    buckle_certs: Dict[str, Dict[str, Any]],
    open_counts: Dict[str, Optional[int]],
) -> Dict[str, Any]:
    """
    Mutually exclusive, exhaustive Spec v6 Gate 24A evaluator (exact Fraction, zero threshold loosening).
    Distinguishes unavailable classifiers (open_counts[t] is None / skipped_classifier_unavailable)
    from observed zero open candidates so incomplete classifier coverage can never claim Branch 4 support.
    """
    eps_1e5 = Fraction(1, 10**5)
    eps_1e6 = Fraction(1, 10**6)
    required_cert_ids = ["24A_cert_506_c22win"] + [f"24A_cert_{t}" for t in T_24A]
    required_bkl_ids: List[str] = []
    for t in T_24A:
        for slot in ("ctrl_nokick", "top1_2e3", "top2_2e3", "all_1e3", "all_4e3"):
            required_bkl_ids.append(f"24A_bkl_{t}_{slot}")

    # Branch 1: UNRESOLVED checks (oracle85_ok required on T_24A U U_24A)
    unresolved_reasons: List[str] = []
    for cid in required_cert_ids:
        if cid not in certs_24a:
            unresolved_reasons.append(f"missing_cert:{cid}")
    for bid in required_bkl_ids:
        if bid not in buckle_runs:
            unresolved_reasons.append(f"missing_bkl:{bid}")
        else:
            b = buckle_runs[bid]
            ds = b.get("dispatch_status", "dispatched")
            if ds == "dispatched" and not b.get("exact_valid", False):
                unresolved_reasons.append(f"invalid_q40:{bid}")
            elif ds not in ("dispatched", "skipped_zero_open", "skipped_lt2_open", "skipped_classifier_unavailable"):
                unresolved_reasons.append(f"unknown_dispatch_status:{bid}:{ds}")

    for t in T_24A:
        cid = f"24A_cert_{t}"
        if not _is_oracle85_ok(certs_24a.get(cid)):
            unresolved_reasons.append(f"failed_oracle85_or_step7:{cid}")
        ctrl_id = f"24A_bkl_{t}_ctrl_nokick"
        if ctrl_id not in u_24a_ids:
            unresolved_reasons.append(f"missing_ctrl_in_U24A:{ctrl_id}")
    for uid in u_24a_ids:
        if not _is_oracle85_ok(buckle_certs.get(uid)):
            unresolved_reasons.append(f"failed_upgrade_oracle85_or_step7:{uid}")

    if unresolved_reasons:
        return {
            "verdict": "UNRESOLVED_Arm24A_MissingRunOracleOrInterval [E]",
            "reasons": unresolved_reasons,
        }

    base_ivs = {t: _extract_c85_iv(certs_24a[f"24A_cert_{t}"]) for t in T_24A}
    ctrl_ivs = {t: _extract_c85_iv(buckle_certs[f"24A_bkl_{t}_ctrl_nokick"]) for t in T_24A}

    kicked_u_ids = [uid for uid in u_24a_ids if not uid.endswith("_ctrl_nokick")]
    kicked_by_t: Dict[str, List[str]] = {t: [] for t in T_24A}
    for uid in kicked_u_ids:
        matched_t = None
        for t in T_24A:
            if uid.startswith(f"24A_bkl_{t}_"):
                matched_t = t
                break
        if matched_t is None:
            return {
                "verdict": "UNRESOLVED_Arm24A_MissingRunOracleOrInterval [E]",
                "reasons": [f"unmapped_u24a_id:{uid}"],
            }
        kicked_by_t[matched_t].append(uid)

    cmp_cache: Dict[str, Tuple[str, str]] = {}
    for t in T_24A:
        base_plus = iv_add_const(base_ivs[t], eps_1e5)
        ctrl_plus = iv_add_const(ctrl_ivs[t], eps_1e5)
        for uid in kicked_by_t[t]:
            u_iv = _extract_c85_iv(buckle_certs[uid])
            c_base = cmp_ge(u_iv, base_plus)
            c_ctrl = cmp_ge(u_iv, ctrl_plus)
            if c_base == "UNRESOLVED_INTERVAL" or c_ctrl == "UNRESOLVED_INTERVAL":
                return {
                    "verdict": "UNRESOLVED_Arm24A_MissingRunOracleOrInterval [E]",
                    "reasons": [f"interval_straddle:{uid}:base={c_base}:ctrl={c_ctrl}"],
                }
            cmp_cache[uid] = (c_base, c_ctrl)

    classifier_incomplete_targets: List[str] = []
    for t in T_24A:
        t_has_unavail_slot = any(
            buckle_runs[f"24A_bkl_{t}_{slot}"].get("dispatch_status") == "skipped_classifier_unavailable"
            for slot in ("top1_2e3", "top2_2e3", "all_1e3", "all_4e3")
        )
        if open_counts.get(t) is None or t_has_unavail_slot:
            classifier_incomplete_targets.append(t)

    # Branch 2: SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore [V/E-hp]
    for t in T_24A:
        for uid in kicked_by_t[t]:
            c_base, c_ctrl = cmp_cache[uid]
            cert_u = buckle_certs[uid]
            if (
                c_base == "TRUE"
                and c_ctrl == "TRUE"
                and _is_rigid_cert_ok(cert_u)
                and cert_u.get("core_kind") == "first_order_rigid_full_Vstress"
                and int(cert_u.get("n_d2_peeled", -1)) == 0
                and int(cert_u["n_outside_core"]) == 0
            ):
                return {
                    "verdict": "SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore [V/E-hp]",
                    "witness_run_id": uid,
                    "target": t,
                    "core_kind": cert_u.get("core_kind"),
                    "classifier_incomplete_targets": classifier_incomplete_targets,
                }

    # Branch 3: PARTIAL_H24_4_BucklingImprovesDefect_VerifiedPorous [V/E]
    for t in T_24A:
        for uid in kicked_by_t[t]:
            c_base, c_ctrl = cmp_cache[uid]
            cert_u = buckle_certs[uid]
            if (
                c_base == "TRUE"
                and c_ctrl == "TRUE"
                and int(cert_u["n_outside_core"]) >= 1
                and int(cert_u["n_certified_mobile"]) >= 1
            ):
                return {
                    "verdict": "PARTIAL_H24_4_BucklingImprovesDefect_VerifiedPorous [V/E]",
                    "witness_run_id": uid,
                    "target": t,
                    "core_kind": cert_u.get("core_kind"),
                    "step6_status": cert_u.get("step6_status"),
                    "classifier_incomplete_targets": classifier_incomplete_targets,
                }

    # Branch 4: SUPPORT_H24_1_and_H24_5_CertifiedPorousRigidSubcores [V/E-hp]
    b4_failures: List[str] = []
    for t in classifier_incomplete_targets:
        b4_failures.append(f"classifier_unavailable:{t}")
    for t in T_24A:
        ct = certs_24a[f"24A_cert_{t}"]
        if not _is_rigid_cert_ok(ct):
            b4_failures.append(f"cert_not_rigid:{t}:{ct.get('core_kind')}")
        if int(ct["n_outside_core"]) < 5:
            b4_failures.append(f"cert_R_lt_5:{t}:{ct['n_outside_core']}")
        max_rho_lo = ct["step7"]["max_rho_lo_frac"]
        if max_rho_lo < eps_1e6:
            b4_failures.append(f"cert_rho_lt_1e6:{t}:{ct['step7']['max_rho_lo_str']}")
    if not any(open_counts.get(t) is not None and int(open_counts[t]) >= 1 for t in T_24A):
        b4_failures.append("zero_unilateral_open_across_all_T24A")
    for t in T_24A:
        for uid in kicked_by_t[t]:
            c_base, _c_ctrl = cmp_cache[uid]
            cert_u = buckle_certs[uid]
            if c_base != "FALSE":
                b4_failures.append(f"kicked_not_below_base_plus_1e5:{uid}")
            if not _is_rigid_cert_ok(cert_u):
                b4_failures.append(f"kicked_not_rigid:{uid}:{cert_u.get('core_kind')}")
            if int(cert_u["n_outside_core"]) < 5 or int(cert_u["n_certified_mobile"]) < 1:
                b4_failures.append(
                    f"kicked_not_porous_5:{uid}:R={cert_u['n_outside_core']}:mob={cert_u['n_certified_mobile']}"
                )

    if not b4_failures:
        return {
            "verdict": "SUPPORT_H24_1_and_H24_5_CertifiedPorousRigidSubcores [V/E-hp]",
            "open_counts": dict(open_counts),
            "classifier_incomplete_targets": [],
        }

    # Branch 5: Exact complement
    return {
        "verdict": "INCONCLUSIVE_Arm24A_MixedOrRankDeficientOrControlMatched [E]",
        "classifier_incomplete_targets": classifier_incomplete_targets,
        "sub_reasons": b4_failures,
    }


def evaluate_gate_24b(
    runs_24b: Dict[str, Dict[str, Any]],
    d6_fit_ok: bool,
    u_24b_d6_ids: Sequence[str],
    u_24b_uncon_ids: Sequence[str],
    certs_24b: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    """
    Mutually exclusive, exhaustive Spec v6 Gate 24B evaluator (exact Fraction, zero boundary overlap, S2-B6).
    """
    eps = Fraction(1, 10**5)
    required_24b = [
        "24B_pair_warm_s0_d6", "24B_pair_warm_s0_uncon",
        "24B_pair_warm_1e5_d6", "24B_pair_warm_1e5_uncon",
        "24B_pair_warm_1e3_d6", "24B_pair_warm_1e3_uncon",
        "24B_pair_warm_1e2_d6", "24B_pair_warm_1e2_uncon",
        "24B_pair_cold_005_d6", "24B_pair_cold_005_uncon",
        "24B_pair_cold_008_d6", "24B_pair_cold_008_uncon",
        "24B_symbrk_warm_1e5", "24B_symbrk_warm_1e3",
        "24B_symbrk_warm_1e2", "24B_symbrk_cold_005_1e3",
    ]
    unresolved_reasons: List[str] = []
    if not d6_fit_ok:
        unresolved_reasons.append("d6_fit_failed")
    for rid in required_24b:
        if rid not in runs_24b:
            unresolved_reasons.append(f"missing_run:{rid}")
        elif not runs_24b[rid].get("exact_valid", False):
            unresolved_reasons.append(f"invalid_q40:{rid}")
    if len(u_24b_d6_ids) != 7:
        unresolved_reasons.append(f"U_24B_d6_size_not_7:{len(u_24b_d6_ids)}")
    if len(u_24b_uncon_ids) == 0:
        unresolved_reasons.append("U_24B_uncon_empty")
    for uid in list(u_24b_d6_ids) + list(u_24b_uncon_ids):
        if not _is_oracle85_ok(certs_24b.get(uid)):
            unresolved_reasons.append(f"failed_oracle85_or_step7:{uid}")
    if unresolved_reasons:
        return {
            "verdict": "UNRESOLVED_Arm24B_MissingRunOracleOrInterval [E]",
            "reasons": unresolved_reasons,
        }

    d6_ivs = {uid: _extract_c85_iv(certs_24b[uid]) for uid in u_24b_d6_ids}
    unc_ivs = {uid: _extract_c85_iv(certs_24b[uid]) for uid in u_24b_uncon_ids}
    d6_max = iv_max_enclosure(list(d6_ivs.values()))
    unc_max = iv_max_enclosure(list(unc_ivs.values()))
    d6_plus_eps = iv_add_const(d6_max, eps)

    # Check unc_max vs d6_max + eps straddle first
    if interval_straddles_iv(unc_max, d6_plus_eps):
        return {
            "verdict": "UNRESOLVED_Arm24B_MissingRunOracleOrInterval [E]",
            "reasons": ["straddle_unc_vs_d6_plus_eps"],
        }

    # Branch 2: FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]
    if unc_max[0] >= d6_plus_eps[1]:
        best_unc_id = max(u_24b_uncon_ids, key=lambda u: (unc_ivs[u][0], u))
        cu = certs_24b[best_unc_id]
        return {
            "verdict": "FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]",
            "witness_run_id": best_unc_id,
            "witness_core_kind": cu.get("core_kind"),
            "witness_step6_status": cu.get("step6_status"),
            "witness_n_outside_core": int(cu.get("n_outside_core", -1)),
            "witness_n_certified_mobile": int(cu.get("n_certified_mobile", -1)),
        }

    # Here unc_max_hi < d6_max_lo + eps strictly (D6 ties or leads uncon!)
    d6_near_thresh = iv_add_const(d6_max, -eps)
    unc_minus_eps = iv_add_const(unc_max, -eps)
    for uid, iv_r in d6_ivs.items():
        if interval_straddles_iv(iv_r, d6_near_thresh):
            unresolved_reasons.append(f"straddle_d6_near:{uid}")
        if interval_straddles_iv(iv_r, unc_minus_eps):
            unresolved_reasons.append(f"straddle_unc_minus_eps:{uid}")
    if unresolved_reasons:
        return {
            "verdict": "UNRESOLVED_Arm24B_MissingRunOracleOrInterval [E]",
            "reasons": unresolved_reasons,
        }

    s_d6_near = [uid for uid, iv_r in d6_ivs.items() if iv_r[0] >= d6_near_thresh[1]]

    # Branch 3: D6_SingleWitness_FullLabelledNearCore_Lead [V/E-hp]
    for uid in s_d6_near:
        cr = certs_24b[uid]
        if (
            d6_ivs[uid][0] >= unc_minus_eps[1]
            and _is_rigid_cert_ok(cr)
            and cr.get("core_kind") == "first_order_rigid_full_Vstress"
            and int(cr.get("n_d2_peeled", -1)) == 0
            and int(cr["n_outside_core"]) == 0
        ):
            return {
                "verdict": "D6_SingleWitness_FullLabelledNearCore_Lead [V/E-hp]",
                "witness_run_id": uid,
                "s_d6_near": s_d6_near,
            }

    # Branch 4: POROUS_D6_RecordLeadOrTie_H24_3_Undermined [V/E]
    if (
        len(s_d6_near) > 0
        and all(
            int(certs_24b[uid]["n_outside_core"]) >= 1
            and int(certs_24b[uid]["n_certified_mobile"]) >= 1
            for uid in s_d6_near
        )
    ):
        return {
            "verdict": "POROUS_D6_RecordLeadOrTie_H24_3_Undermined [V/E]",
            "s_d6_near": s_d6_near,
        }

    # Branch 5: Exact complement
    return {
        "verdict": "INCONCLUSIVE_Arm24B_MixedCoverageOrUnverifiedMobility [E]",
        "s_d6_near": s_d6_near,
        "near_details": {
            uid: {
                "core_kind": certs_24b[uid].get("core_kind"),
                "step6_status": certs_24b[uid].get("step6_status"),
                "n_outside_core": int(certs_24b[uid]["n_outside_core"]),
                "n_certified_mobile": int(certs_24b[uid]["n_certified_mobile"]),
            }
            for uid in s_d6_near
        },
    }


def evaluate_gate_24c(runs_24c: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """
    Mutually exclusive, exhaustive Gate 24C evaluator (Spec §4 verbatim, exact Fraction).
    """
    required_24c = [f"24C_{n}_{s}" for n in ARM24C_NS for s in ARM24C_SEEDS]
    missing = [rid for rid in required_24c if rid not in runs_24c]
    if missing:
        return {
            "verdict": "UNRESOLVED_Arm24C_MissingControlTestOrInterval [E]",
            "reasons": [f"missing:{m}" for m in missing],
        }

    def is_eligible(r: Dict[str, Any]) -> bool:
        return (
            bool(r.get("exact_valid", False))
            and r.get("stop_reason") in ("r_conv_tol", "pred_tol")
            and int(r.get("n_active_cables_1e7_final", 0)) >= 2
        )

    elig_697 = [runs_24c[f"24C_697_{s}"] for s in ARM24C_SEEDS if is_eligible(runs_24c[f"24C_697_{s}"])]
    elig_1573 = [runs_24c[f"24C_1573_{s}"] for s in ARM24C_SEEDS if is_eligible(runs_24c[f"24C_1573_{s}"])]
    if len(elig_697) == 0 or len(elig_1573) == 0:
        return {
            "verdict": "UNRESOLVED_Arm24C_MissingControlTestOrInterval [E]",
            "reasons": [f"elig_697={len(elig_697)}", f"elig_1573={len(elig_1573)}"],
        }

    iv_697 = iv_max_enclosure([_extract_c40_iv(r) for r in elig_697])
    iv_1573 = iv_max_enclosure([_extract_c40_iv(r) for r in elig_1573])

    t295 = Fraction(295, 1000)
    t230 = Fraction(230, 1000)
    t250 = Fraction(250, 1000)

    if (
        interval_straddles_const(iv_697, t295)
        or interval_straddles_const(iv_1573, t230)
        or interval_straddles_const(iv_1573, t250)
    ):
        return {
            "verdict": "UNRESOLVED_Arm24C_MissingControlTestOrInterval [E]",
            "reasons": ["interval_straddle_on_threshold"],
        }

    # Branch 2: INCONCLUSIVE_Control697Failed [E]
    if iv_697[1] < t295:
        return {
            "verdict": "INCONCLUSIVE_Control697Failed [E]",
            "c697_max_lo_str": frac_to_dec_directed(iv_697[0], "d", 20),
            "c697_max_hi_str": frac_to_dec_directed(iv_697[1], "u", 20),
        }

    # Branch 3: ATTAINED_1573_Above_025_Supports_H24_4 [V/E]
    if iv_1573[0] >= t250:
        return {
            "verdict": "ATTAINED_1573_Above_025_Supports_H24_4 [V/E]",
            "c697_max_lo_str": frac_to_dec_directed(iv_697[0], "d", 20),
            "c1573_max_lo_str": frac_to_dec_directed(iv_1573[0], "d", 20),
        }

    # Branch 4: PERSISTENT_1573_Below_023_ConsistentWith_H24_6 [E]
    if iv_1573[1] < t230:
        return {
            "verdict": "PERSISTENT_1573_Below_023_ConsistentWith_H24_6 [E]",
            "c697_max_lo_str": frac_to_dec_directed(iv_697[0], "d", 20),
            "c1573_max_hi_str": frac_to_dec_directed(iv_1573[1], "u", 20),
        }

    # Branch 5: INTERMEDIATE_1573_023_to_025 [V/E]
    return {
        "verdict": "INTERMEDIATE_1573_023_to_025 [V/E]",
        "c697_max_lo_str": frac_to_dec_directed(iv_697[0], "d", 20),
        "c1573_max_lo_str": frac_to_dec_directed(iv_1573[0], "d", 20),
        "c1573_max_hi_str": frac_to_dec_directed(iv_1573[1], "u", 20),
    }


# ---------------------------------------------------------------------------
# 11. Zero-Read / Zero-Write Comprehensive --smoke-test Suite (Spec §1.2)
# ---------------------------------------------------------------------------

def run_smoke_tests() -> None:
    global _SMOKE_MODE
    _SMOKE_MODE = True
    t0 = time.perf_counter()
    print(f"[SMOKE] Starting Cycle 24 Track 2 zero-read/zero-write smoke suite ({SPEC_ID} §1.2)...")
    co_opt = _get_highs_crossover_off()
    assert co_opt in ("off", False), f"Unexpected crossover_off probe: {co_opt}"

    # Guard 0: verify open_tracked raises PermissionError in smoke mode
    for p_test in list(PINNED_ALLOWLIST.keys()) + ["experiments/results/cycle19_witnesses_and_coords.json.gz"]:
        try:
            open_tracked(p_test)
            raise AssertionError(f"open_tracked unexpectedly succeeded on {p_test}")
        except PermissionError:
            pass
    for n_forb in (247, 506, 697, 1483, 1573):
        try:
            assert_not_n_confirm(n_forb, "smoke_guard_check")
            raise AssertionError(f"Smoke guard failed to block n={n_forb}")
        except RuntimeError:
            pass
    print("[SMOKE 0/6] Pre-open firewall & N_CONFIRM/target isolation guards: PASS")

    # Test 1: Unrounded M_raw_int mod-p rank on rotated 3-4-5 unit square (n=4, exact rank 5)
    xs_sq = [0, 3, -4, -1]
    ys_sq = [0, 4, 3, 7]
    # Struts: 4 sides of length 5; cables: 2 diagonals of length 5*sqrt(2)
    sq_verts = [0, 1, 2, 3]
    sq_struts = [(0, 1), (0, 2), (1, 3), (2, 3)]
    sq_cables = [(0, 3), (1, 2)]
    mp_res = modp_rank_unrounded_m_raw(xs_sq, ys_sq, sq_verts, sq_struts, sq_cables)
    assert mp_res["ok"] and mp_res["rank_mod_p"] == 5 and mp_res["target_rank"] == 5, mp_res
    # Also test Weyl/Farkas directly on the rotated square with exact self-stress omega = [1,1,1,1, sqrt(2), sqrt(2)]
    with mp.workdps(120):
        w_s = Fraction(int(mp.nint(mp.mpf(1) / mp.sqrt(2) * (10**100))), 10**100)
        w_c = Fraction(1, 1)
    wf_sq = certify_weyl_rank_and_farkas(xs_sq, ys_sq, sq_verts, sq_struts, sq_cables, [w_s]*4 + [w_c]*2)
    assert wf_sq["ok"] and wf_sq["sigma_low_frac"] > Fraction(14, 10) and wf_sq["delta_cert_frac"] > Fraction(7, 10), wf_sq
    print(f"[SMOKE 1/6] n=4 rotated square M_raw_int rank=5 & Weyl/Farkas (sigma_low={wf_sq['sigma_low_str'][:12]}, delta={wf_sq['delta_cert_str'][:12]}): PASS")

    # Test 2: Adversarial signed limb-split matmul vs pure-Python big-int oracle at b=28 and b=42
    rng = np.random.default_rng(2402)
    for b_bits, L_A, L_B in ((28, 2, 2), (28, 5, 2), (42, 3, 3), (42, 7, 3)):
        m_t, k_t, n_t = 9, 13, 11
        max_a = (1 << (L_A * 15 - 1)) - 1
        max_b = (1 << (L_B * 15 - 1)) - 1
        A_py = [[int(rng.integers(-1000, 1001)) * (max_a // 1000) for _ in range(k_t)] for _ in range(m_t)]
        B_py = [[int(rng.integers(-1000, 1001)) * (max_b // 1000) for _ in range(n_t)] for _ in range(k_t)]
        # Plant extreme sign flips and max magnitudes
        A_py[0][0] = -max_a
        A_py[0][1] = max_a
        B_py[0][0] = -max_b
        B_py[1][0] = max_b
        got = exact_limb_matmul_bigint(A_py, B_py, L_A, L_B, limb_bits=15)
        for i in range(m_t):
            for j in range(n_t):
                exp = sum(A_py[i][t] * B_py[t][j] for t in range(k_t))
                assert type(got[i, j]) is int and got[i, j] == exp, f"Mismatch at b={b_bits}, ({i},{j})"
    print("[SMOKE 2/6] Adversarial signed limb-split matmul (b=28 & b=42, L_T=5,7) bit-exact vs Python big-int: PASS")

    # Test 3: Exact _mpi_ binary endpoint extraction & sign-safe directed 45-digit Decimal serializer (V4-B3)
    with iv_workdps(120):
        for sgn in (+1, -1):
            iv_s2 = mp.iv.mpf(sgn) * mp.iv.sqrt(mp.iv.mpf(2))
            flo, fhi = mpi_to_frac_pair(iv_s2)
            assert flo <= fhi
            if sgn > 0:
                assert flo * flo <= 2 <= fhi * fhi
            else:
                assert fhi * fhi <= 2 <= flo * flo
            s_lo = frac_to_dec_directed(flo, "d", 45)
            s_hi = frac_to_dec_directed(fhi, "u", 45)
            assert Fraction(s_lo) <= flo <= fhi <= Fraction(s_hi), f"Directed serializer failed for sgn={sgn}"
        # Test iv.sqrt(iv.mpf(num)/iv.mpf(den)) on Fraction inputs (zero, perfect, irrational, extreme)
        for fr in (Fraction(0), Fraction(9, 16), Fraction(2, 1), Fraction(1, 10**60), Fraction(10**60, 3)):
            iv_r = mp.iv.sqrt(mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator))
            rl, rh = mpi_to_frac_pair(iv_r)
            assert rl * rl <= fr <= rh * rh
    print("[SMOKE 3/6] mpmath 1.3.0 _mpi_ -> Fraction & sign-safe 45-digit Decimal serializer (±sqrt(2), extremes): PASS")

    # Test 4: Exact Fraction rho_indiv on all planted edge cases (n=4 & n=7)
    # 4a: 0 rays (well-separated interior vertex 3 in n=4: s=(0,1)=1000^2, b=(0,2)=3041^2)
    xs_0 = [0, 1000, 500, 1500]
    ys_0 = [0, 0, 3000, 1500]
    s_0, b_0 = exact_all_pairs_extrema_bigint(xs_0, ys_0)
    r0 = step7_certify_rho_indiv(xs_0, ys_0, s_0, b_0, [3])
    assert r0["step7_status"] == "ok" and r0["n_certified_mobile"] == 1 and r0["witnesses"][0]["note"] == "zero_rays"
    # 4b: 1 active strut ray
    xs_1 = [0, 1000, 3000, 3000]
    ys_1 = [0, 0, 0, 2000]
    s_1, b_1 = exact_all_pairs_extrema_bigint(xs_1, ys_1)
    r1 = step7_certify_rho_indiv(xs_1, ys_1, s_1, b_1, [1])
    assert r1["step7_status"] == "ok" and r1["n_certified_mobile"] == 1 and r1["witnesses"][0]["note"] == "single_ray"
    # 4c: antipodal-pi (vertex 0 pinched between (-1000,0) and (1000,0), free vertically!)
    xs_ap = [0, -1000, 1000, 0]
    ys_ap = [0, 0, 0, 1800]
    s_ap, b_ap = exact_all_pairs_extrema_bigint(xs_ap, ys_ap)
    rap = step7_certify_rho_indiv(xs_ap, ys_ap, s_ap, b_ap, [0])
    assert rap["step7_status"] == "ok" and rap["n_certified_mobile"] == 1 and rap["witnesses"][0]["note"] == "antipodal_pi_perp"
    # 4d: gap < pi (center of equilateral triangle of unit struts + outer point -> T_cert == 0)
    Q_t = 10**9
    xs_tr = [0, Q_t, -Q_t // 2, -Q_t // 2]
    ys_tr = [0, 0, int(round(SQRT3_HALF * Q_t)), -int(round(SQRT3_HALF * Q_t))]
    s_tr, b_tr = exact_all_pairs_extrema_bigint(xs_tr, ys_tr)
    rtr = step7_certify_rho_indiv(xs_tr, ys_tr, s_tr, b_tr, [0])
    assert rtr["step7_status"] == "ok" and rtr["n_certified_mobile"] == 0 and rtr["witnesses"][0]["note"] == "no_single_ray_gap"
    # 4e: tangent strut & tangent cable & zero-discriminant check via direct _certify_single_ray_exact_fraction
    # Vertex 0 at (0,0), vertex 1 at (1000, 1000), s=1000^2, b=4000^2; moving along (1,0) hits tangent d^2=1000^2 at t=1000 (delta_s == 0!)
    xs_tg = [0, 1000, -1000, 0]
    ys_tg = [0, 1000, -1000, -1500]
    s_tg, b_tg = exact_all_pairs_extrema_bigint(xs_tg, ys_tg)
    rtg = _certify_single_ray_exact_fraction(xs_tg, ys_tg, 0, s_tg, b_tg, 1, 0)
    assert rtg["rho_lo_frac"] > 0
    # 4f: empty R -> skipped_empty_R
    remp = step7_certify_rho_indiv(xs_0, ys_0, s_0, b_0, [])
    assert remp["step7_status"] == "skipped_empty_R"
    print("[SMOKE 4/6] Exact Fraction rho_indiv (0-ray, 1-ray, antipodal-pi, gap<pi, tangent/zero-disc, empty-R): PASS")

    # Test 5: Fixed v6 s0/s1 & exact_a2_diameter_peel on n=151, build_d6_origin_cut(151) q=39, scalar count_d6_shells_scalar(1483) q=403
    rng151 = np.random.default_rng(2405)
    P_s0, m_s0 = build_seed_s0_a2disk_concentric_rings(151, rng151)
    assert P_s0.shape == (151, 2) and np.all(np.isfinite(P_s0)) and m_s0 <= 1.25
    P_s1, m_s1 = build_seed_s1_hex_lenticular_arcs(151, rng151)
    assert P_s1.shape == (151, 2) and np.all(np.isfinite(P_s1)) and m_s1 <= 1.25
    P_peel151 = exact_a2_diameter_peel([0, 0], 151, max_steps=10)
    assert P_peel151.shape == (151, 2) and np.all(np.isfinite(P_peel151))
    lift151 = build_d6_origin_cut(151)
    assert lift151["n"] == 151 and lift151["q_shell"] == 39, lift151["q_shell"]
    sc1483 = count_d6_shells_scalar(1483)
    assert sc1483["reachable"] and sc1483["q_shell"] == 403 and sc1483["below_count"] == 1459 and sc1483["rem"] == 24, sc1483
    assert sc1483["D_sq_uncompressed"] == 1612
    outer_reps = [o[1] for o in sc1483["outer_orbits"]]
    assert outer_reps == [(14, 9), (19, 2)] or sorted(outer_reps) == [(14, 9), (19, 2)], outer_reps
    print(f"[SMOKE 5/6] v6 s0/s1/peel (n=151, mults={m_s0:.3f}/{m_s1:.3f}), D6(151) q=39, scalar D6(1483) q=403 (1459+24): PASS")

    # Test 6: Synthetic n=91 end-to-end (oblique D6 SLTP + L-BFGS-B + paired SHA-256 bit-equality + Stage-2 Q=10^85 + ALL Gate branches)
    lift91 = build_d6_origin_cut(91)
    assert lift91["n"] == 91
    # Prepare shared D6 start and test bit-exact paired SHA-256 at solver entry (Co-Seal Pin 2)
    th_s = np.maximum(lift91["theta0"].copy(), lift91["lbs"])
    P_tmp = (lift91["L"] @ th_s).reshape(91, 2)
    dm_tmp, _ = _all_pairs_dmin_dmax(P_tmp)
    th_shared = np.maximum(th_s / dm_tmp, lift91["lbs"])
    P_shared = (lift91["L"] @ th_shared).reshape(91, 2)
    sha_shared = sha256_array(P_shared)

    # Capture any non-HiGHS warnings strictly!
    with warnings.catch_warnings(record=True) as w_all:
        warnings.simplefilter("always")
        res91_d6 = run_sltp_and_polish_d6(lift91, th_shared, r0=0.05, max_iter=35, polish_maxfun=40)
        res91_un = run_sltp_and_polish_uncon(P_shared, r0=0.05, max_iter=35, polish_maxfun=40)
    assert len(w_all) == 0, f"Unexpected non-HiGHS warnings during D6/uncon SLTP+polish: {[str(w.message) for w in w_all]}"
    assert res91_d6["exact_valid"] and res91_un["exact_valid"]
    assert res91_d6["init_array_sha256"] == sha_shared, "D6 solver entry mutated paired start!"
    assert res91_un["init_array_sha256"] == sha_shared, "Uncon solver entry mutated paired start!"

    # Run full Stage-2 Q=10^85 certification on:
    # (a) converged symmetry-broken n=91 -> Branch Ib (first_order_rigid_full_Vstress)
    rng91 = np.random.default_rng(2406)
    P_91_brk = P_shared + rng91.normal(0.0, 0.01, size=P_shared.shape)
    res91_brk = run_sltp_and_polish_uncon(P_91_brk, r0=0.08, max_iter=120, polish_maxfun=120)
    assert res91_brk["exact_valid"]
    cert91 = run_stage2_q85_certification(res91_brk["xs_q40"], res91_brk["ys_q40"], res91_brk["oracle_q40"], "smoke_n91_uncon")
    assert cert91["step6_status"] == "certified" and _is_rigid_cert_ok(cert91), f"Smoke n=91 Branch Ib failed: {cert91.get('step6_status')}"

    # (b) unbowed D6 n=91 -> Branch Ia (second_order_arch_or_rank_deficient, oracle85_valid=True, n_v_rigid==0, explicit probe set)
    cert91_ia = run_stage2_q85_certification(res91_d6["xs_q40"], res91_d6["ys_q40"], res91_d6["oracle_q40"], "smoke_n91_d6_ia")
    assert cert91_ia["step6_status"] == "unverified_arch_or_rank_def" and cert91_ia["core_kind"] == "second_order_arch_or_rank_deficient"
    assert cert91_ia["n_v_rigid"] == 0, cert91_ia
    assert "branch_ia_mobility_probe_set" in cert91_ia["cert_payload"] and "R_rigid" not in cert91_ia["cert_payload"]
    assert _is_oracle85_ok(cert91_ia), f"Smoke n=91 Branch Ia oracle85 failed: {cert91_ia.get('branch_ia_reason')}"

    # (c) End-to-end Branch Ib peeled-core fixture: n=151 s2_grid228_peel_1e3 (Spec v6 §1.2, V6-B1)
    # Verifies real D_2 peel -> Step-5 perpendicular nudge prevents s85 theft -> <1e-70 core activity ->
    # certified first_order_rigid_subcore_after_D2_peel -> exact Step-7 rho_lo > 0 on EVERY peeled D_2 vertex!
    P151_peel, _ = build_arm24c_seed(151, "s2_grid228_peel_1e3", [0, 0])
    res151_peel = run_sltp_and_polish_uncon(P151_peel, r0=0.08, max_iter=120, polish_maxfun=120)
    assert res151_peel["exact_valid"]
    cert151_p = run_stage2_q85_certification(res151_peel["xs_q40"], res151_peel["ys_q40"], res151_peel["oracle_q40"], "smoke_n151_d2peel")
    assert cert151_p["step6_status"] == "certified" and _is_rigid_cert_ok(cert151_p), f"Smoke n=151 peeled core failed: {cert151_p.get('step6_status')}"
    assert cert151_p["core_kind"] == "first_order_rigid_subcore_after_D2_peel", cert151_p["core_kind"]
    assert cert151_p["n_d2_peeled"] >= 1 and cert151_p["n_non_peel_lost"] == 0, (cert151_p["n_d2_peeled"], cert151_p["n_non_peel_lost"])
    assert Fraction(cert151_p["max_core_strut_res_str"]) <= Fraction(1, 10**70)
    assert Fraction(cert151_p["max_core_cable_res_str"]) <= Fraction(1, 10**70)
    w_by_v_151 = {int(w["vertex"]): w for w in cert151_p["step7"]["witnesses"]}
    for v_d2 in cert151_p["d2_peeled"]:
        assert v_d2 in w_by_v_151 and Fraction(w_by_v_151[v_d2]["rho_lo_str"]) > 0, (
            f"Peeled D_2 vertex {v_d2} failed exact Step-7 positive mobility: {w_by_v_151.get(v_d2)}"
        )

    # (d) n=7 unbalanced bowtie -> tests clean Step-1 fallback into Step 6B Branch Ia (oracle85_valid=True)
    P7_bow = np.array([
        [-1.0, 0.0],
        [1.0, 0.0],
        [-1.0 - SQRT3_HALF, 0.5],
        [-1.0 - SQRT3_HALF, -0.5],
        [1.0 + SQRT3_HALF, 0.5],
        [1.0 + SQRT3_HALF, -0.5],
        [0.0, 0.0],
    ], dtype=np.float64)
    xs7b, ys7b, or7b = quantize_and_eval_q40(P7_bow)
    assert or7b["exact_valid"]
    cert7_arch = run_stage2_q85_certification(xs7b, ys7b, or7b, "smoke_n7_bowtie_arch")
    assert cert7_arch["step6_status"] == "unverified_arch_or_rank_def" and cert7_arch["core_kind"] == "second_order_arch_or_rank_deficient"
    assert cert7_arch["n_v_rigid"] == 0 and _is_oracle85_ok(cert7_arch)

    # (e) Direct unit tests of Step 1B alternating (D_2 peel <-> E+ strip) lineage (V6-B2):
    # (e1) Appended deg-2 vertex on n=91 core
    P91_f = ints_to_norm_f64(cert91["xs85"], cert91["ys85"], int(cert91["oracle_q85"]["min_d2_int"]))
    P92_syn = np.vstack([P91_f, np.array([[0.0, 0.0]])])
    syn_v = list(cert91["v_stress"]) + [91]
    syn_s = list(cert91["struts_stress"]) + [(91, cert91["v_stress"][0]), (91, cert91["v_stress"][1])]
    fp_syn = _peel_deg_le_two_and_eplus_fixpoint(P92_syn, syn_v, syn_s, list(cert91["cables_stress"]))
    assert fp_syn["ok"] and fp_syn["d2_peeled"] == [91] and fp_syn["non_peel_lost"] == [] and len(fp_syn["v_rigid"]) == len(cert91["v_stress"]), fp_syn
    # (e2) 8-vertex surviving 4-clique + 3-leaf star (star center 4 becomes deg-0 after leaves 5,6,7 peel -> MUST appear in d2_peeled!)
    P8_star = np.array([
        [0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [1.0, 1.0],
        [5.0, 0.0], [6.0, 0.0], [4.5, SQRT3_HALF], [4.5, -SQRT3_HALF],
    ], dtype=np.float64)
    fp_star = _peel_deg_le_two_and_eplus_fixpoint(
        P8_star,
        [0, 1, 2, 3, 4, 5, 6, 7],
        [(0, 1), (0, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7)],
        [(0, 3), (1, 2)],
    )
    assert fp_star["ok"] and fp_star["v_rigid"] == [0, 1, 2, 3] and fp_star["d2_peeled"] == [4, 5, 6, 7] and fp_star["non_peel_lost"] == [], fp_star

    # Test D6 warm-fit recovery on rotated n=91 P_shared, D6 multi-step compression on n=151,
    # unilateral buckling classifier, and Arm 24D-1/24D-2 on n=91
    rot_ang = 0.37
    R_t = np.array([[math.cos(rot_ang), -math.sin(rot_ang)], [math.sin(rot_ang), math.cos(rot_ang)]])
    fit91 = extract_d6_oblique_fit(P_shared @ R_t.T)
    assert fit91["ok"] and fit91["fit_residual"] < 1e-12, fit91

    th151 = lift151["theta0"].copy()
    r_max_151 = float(np.max(np.hypot(lift151["P0"][:, 0], lift151["P0"][:, 1])))
    idx_t = 0
    for kind, _ in lift151["gens"]:
        if kind == "origin":
            continue
        elif kind in ("ray0", "ray30"):
            rg = float(th151[idx_t])
            th151[idx_t] *= 1.0 - 0.008 * ((rg / r_max_151) ** 2)
            idx_t += 1
        else:
            u_v, v_v = float(th151[idx_t]), float(th151[idx_t + 1])
            rg = math.hypot(u_v + SQRT3_HALF * v_v, 0.5 * v_v)
            th151[idx_t : idx_t + 2] *= 1.0 - 0.008 * ((rg / r_max_151) ** 2)
            idx_t += 2
    with warnings.catch_warnings(record=True) as w_151:
        warnings.simplefilter("always")
        res151_d6 = run_sltp_and_polish_d6(lift151, th151, r0=0.05, max_iter=30, polish_maxfun=40)
    assert len(w_151) == 0, f"Unexpected warnings in D6 n=151 polish: {[str(w.message) for w in w_151]}"
    assert res151_d6["exact_valid"] and res151_d6["n_accept"] >= 1, res151_d6["stop_reason"]

    P91_cert_f = ints_to_norm_f64(cert91["xs85"], cert91["ys85"], int(cert91["oracle_q85"]["min_d2_int"]))
    _cands91 = classify_unilateral_buckling_candidates(
        P91_cert_f, float(cert91["oracle_q85"]["D_lo_f64"]),
        cert91["v_stress"], cert91["struts_stress"], cert91["cables_stress"], cert91["omega_rat"],
    )
    assert isinstance(_cands91, list)

    d1_91 = run_arm24d_1_eta_spectrum(
        "smoke_n91", cert91["xs85"], cert91["ys85"],
        int(cert91["oracle_q85"]["min_d2_int"]), int(cert91["oracle_q85"]["max_d2_int"]),
        float(cert91["oracle_q85"]["c_lo_f64"]), float(cert91["oracle_q85"]["D_lo_f64"]),
    )
    assert all(row["max_deg_le_6_V"] and row["max_frontier_deg_le_4_V"] for row in d1_91["spectrum"])

    d2_91 = run_arm24d_2_fixed_hull_repack(
        "smoke_n91", cert91["xs85"], cert91["ys85"],
        int(cert91["oracle_q85"]["min_d2_int"]), int(cert91["oracle_q85"]["max_d2_int"]),
    )
    assert len(d2_91["trials"]) == 4

    # Planted Gate 24A, 24B, 24C exhaustive unit tests (Spec v6 §1.2, §4, S2-B6)
    def _mk_cert(
        c_lo: Fraction,
        c_hi: Fraction,
        n_out: int,
        n_mob: int,
        max_rho: Fraction = Fraction(1, 10**4),
        s6: str = "certified",
        s7: Optional[str] = None,
        core_kind: Optional[str] = None,
        n_d2: int = 0,
        or85_ok: bool = True,
    ) -> Dict[str, Any]:
        if s7 is None:
            s7 = "skipped_empty_R" if n_out == 0 else "ok"
        if core_kind is None:
            if s6 != "certified":
                core_kind = "second_order_arch_or_rank_deficient"
            else:
                core_kind = "first_order_rigid_full_Vstress" if n_d2 == 0 else "first_order_rigid_subcore_after_D2_peel"
        return {
            "step6_status": s6,
            "core_kind": core_kind,
            "oracle85_valid": or85_ok,
            "step7_status": s7,
            "n_d2_peeled": n_d2,
            "n_outside_core": n_out,
            "n_certified_mobile": n_mob,
            "step7": {"max_rho_lo_frac": max_rho, "max_rho_lo_str": str(float(max_rho))},
            "oracle_q85": {"c_lo_frac": c_lo, "c_hi_frac": c_hi},
        }

    # Gate 24B planted tests (including exact unc == d6 + eps, Branch Ia D6 losers, and V4-B2 mixed-witness trap!)
    req24b = {
        rid: {"exact_valid": True}
        for rid in [
            "24B_pair_warm_s0_d6", "24B_pair_warm_s0_uncon",
            "24B_pair_warm_1e5_d6", "24B_pair_warm_1e5_uncon",
            "24B_pair_warm_1e3_d6", "24B_pair_warm_1e3_uncon",
            "24B_pair_warm_1e2_d6", "24B_pair_warm_1e2_uncon",
            "24B_pair_cold_005_d6", "24B_pair_cold_005_uncon",
            "24B_pair_cold_008_d6", "24B_pair_cold_008_uncon",
            "24B_symbrk_warm_1e5", "24B_symbrk_warm_1e3",
            "24B_symbrk_warm_1e2", "24B_symbrk_cold_005_1e3",
        ]
    }
    d6_ids = ["24A_cert_1483_d6_c22win", "24B_pair_warm_s0_d6", "24B_pair_warm_1e5_d6", "24B_pair_warm_1e3_d6", "24B_pair_warm_1e2_d6", "24B_pair_cold_005_d6", "24B_pair_cold_008_d6"]
    unc_ids = ["24B_pair_warm_s0_uncon"]
    eps5 = Fraction(1, 10**5)
    # 6a: Exact unc == d6 + eps + Branch Ia D6 losers -> FALSIFY_D6 (zero boundary overlap!)
    certs_trap = {uid: _mk_cert(Fraction(1) - 3*eps5, Fraction(1) - 3*eps5, 5, 5, s6="unverified_arch_or_rank_def") for uid in d6_ids}
    certs_trap[d6_ids[0]] = _mk_cert(Fraction(1) - eps5, Fraction(1) - eps5, 5, 5, s6="unverified_arch_or_rank_def")
    certs_trap[d6_ids[1]] = _mk_cert(Fraction(1) - 2*eps5, Fraction(1) - 2*eps5, 0, 0)
    certs_trap[unc_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 5, 5)
    g24b_trap = evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_trap)
    assert g24b_trap["verdict"].startswith("FALSIFY_D6_RecordSuperiority"), g24b_trap
    # 6a2: V4-B2 mixed-witness trap when D6 leads/ties (U=1-0.5eps, D_best=1-eps porous, D_cov=1-2eps R=0 -> MUST NOT trigger Branch 3!)
    certs_v4b2 = {uid: _mk_cert(Fraction(1) - 3*eps5, Fraction(1) - 3*eps5, 5, 5) for uid in d6_ids}
    certs_v4b2[d6_ids[0]] = _mk_cert(Fraction(1) - eps5, Fraction(1) - eps5, 5, 5)
    certs_v4b2[d6_ids[1]] = _mk_cert(Fraction(1) - 2*eps5, Fraction(1) - 2*eps5, 0, 0)
    certs_v4b2[unc_ids[0]] = _mk_cert(Fraction(1) - eps5 / 2, Fraction(1) - eps5 / 2, 5, 5)
    assert evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_v4b2)["verdict"].startswith("INCONCLUSIVE_Arm24B")
    # 6b: Single-witness Branch 3 (must be full Vstress, n_d2 == 0!)
    certs_b3 = {uid: _mk_cert(Fraction(1) - 3*eps5, Fraction(1) - 3*eps5, 5, 5) for uid in d6_ids}
    certs_b3[d6_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 0, 0, n_d2=0)
    certs_b3[unc_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 5, 5)
    assert evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_b3)["verdict"].startswith("D6_SingleWitness_FullLabelledNearCore")
    # 6c: Porous lead Branch 4
    certs_b4 = {uid: _mk_cert(Fraction(1) - 3*eps5, Fraction(1) - 3*eps5, 5, 5) for uid in d6_ids}
    certs_b4[d6_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 6, 6)
    certs_b4[unc_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 5, 5)
    assert evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_b4)["verdict"].startswith("POROUS_D6_RecordLeadOrTie")
    # 6d: Branch 5 mixed coverage / unverified mobility (R>=1, mob==0)
    certs_b5 = dict(certs_b4)
    certs_b5[d6_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 6, 0)
    assert evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_b5)["verdict"].startswith("INCONCLUSIVE_Arm24B")
    # 6e: Branch 1 failed step7 / straddling interval
    certs_b1 = dict(certs_b4)
    certs_b1[d6_ids[0]] = _mk_cert(Fraction(1), Fraction(1), 6, 6, s7="skipped_empty_R")
    assert evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_b1)["verdict"].startswith("UNRESOLVED_Arm24B")
    certs_str = dict(certs_b4)
    certs_str[unc_ids[0]] = _mk_cert(Fraction(1), Fraction(1) + 2*eps5, 5, 5)
    assert evaluate_gate_24b(req24b, True, d6_ids, unc_ids, certs_str)["verdict"].startswith("UNRESOLVED_Arm24B")

    # Gate 24A planted tests (including Branch Ia 1483 baseline + improving buckled witness!)
    certs_24a_base = {"24A_cert_506_c22win": _mk_cert(Fraction(3, 10), Fraction(3, 10), 6, 6)}
    bkl_runs_base: Dict[str, Dict[str, Any]] = {}
    u24a_base: List[str] = []
    bkl_certs_base: Dict[str, Dict[str, Any]] = {}
    for t in T_24A:
        certs_24a_base[f"24A_cert_{t}"] = _mk_cert(Fraction(3, 10), Fraction(3, 10), 6, 6)
        for slot in ("ctrl_nokick", "top1_2e3", "top2_2e3", "all_1e3", "all_4e3"):
            bid = f"24A_bkl_{t}_{slot}"
            bkl_runs_base[bid] = {"dispatch_status": "dispatched", "exact_valid": True}
            u24a_base.append(bid)
            bkl_certs_base[bid] = _mk_cert(Fraction(3, 10), Fraction(3, 10), 6, 6)
    open_c = {t: 2 for t in T_24A}
    # Branch 4 (Support H24-1/H24-5)
    assert evaluate_gate_24a(certs_24a_base, bkl_runs_base, u24a_base, bkl_certs_base, open_c)["verdict"].startswith("SUPPORT_H24_1_and_H24_5")
    # Incomplete classifier coverage (1 target unavailable, 3 valid) -> MUST NOT claim Branch 4 support!
    bkl_runs_unavail = dict(bkl_runs_base)
    u24a_unavail = [uid for uid in u24a_base if not (uid.startswith("24A_bkl_697_c22win_") and not uid.endswith("_ctrl_nokick"))]
    for slot in ("top1_2e3", "top2_2e3", "all_1e3", "all_4e3"):
        bkl_runs_unavail[f"24A_bkl_697_c22win_{slot}"] = {
            "dispatch_status": "skipped_classifier_unavailable",
            "classifier_stress_source": "uncapped_lp_failed",
            "n_unilateral_open": None,
            "exact_valid": False,
        }
    open_c_unavail: Dict[str, Optional[int]] = {t: (None if t == "697_c22win" else 2) for t in T_24A}
    g24a_unavail = evaluate_gate_24a(certs_24a_base, bkl_runs_unavail, u24a_unavail, bkl_certs_base, open_c_unavail)
    assert g24a_unavail["verdict"].startswith("INCONCLUSIVE_Arm24A") and g24a_unavail["classifier_incomplete_targets"] == ["697_c22win"], g24a_unavail
    # Branch 2 (FullLabelledNearCore even when 1483 baseline & ctrl are Branch Ia!)
    certs_ia1483 = dict(certs_24a_base)
    certs_ia1483["24A_cert_1483_d6_c22win"] = _mk_cert(Fraction(3, 10), Fraction(3, 10), 24, 24, s6="unverified_arch_or_rank_def")
    bkl_b2 = dict(bkl_certs_base)
    bkl_b2["24A_bkl_1483_d6_c22win_ctrl_nokick"] = _mk_cert(Fraction(3, 10), Fraction(3, 10), 24, 24, s6="unverified_arch_or_rank_def")
    bkl_b2["24A_bkl_1483_d6_c22win_top1_2e3"] = _mk_cert(Fraction(3, 10) + 2*eps5, Fraction(3, 10) + 2*eps5, 0, 0, n_d2=0)
    assert evaluate_gate_24a(certs_ia1483, bkl_runs_base, u24a_base, bkl_b2, open_c)["verdict"].startswith("SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore")
    # Ensure reduced subcore (non_peel_lost > 0) cannot masquerade as full V_stress in Gate 24A Branch 2
    bkl_b2_red = dict(bkl_b2)
    bkl_b2_red["24A_bkl_1483_d6_c22win_top1_2e3"] = _mk_cert(
        Fraction(3, 10) + 2*eps5, Fraction(3, 10) + 2*eps5, 0, 0, n_d2=0, core_kind="first_order_rigid_subcore_reduced"
    )
    assert not evaluate_gate_24a(certs_ia1483, bkl_runs_base, u24a_base, bkl_b2_red, open_c)["verdict"].startswith("SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore")
    # Branch 3 (VerifiedPorous improvement)
    bkl_b3 = dict(bkl_certs_base)
    bkl_b3["24A_bkl_506_freshwin_top1_2e3"] = _mk_cert(Fraction(3, 10) + 2*eps5, Fraction(3, 10) + 2*eps5, 4, 4)
    assert evaluate_gate_24a(certs_ia1483, bkl_runs_base, u24a_base, bkl_b3, open_c)["verdict"].startswith("PARTIAL_H24_4")
    # Branch 5 (INCONCLUSIVE when 1483 baseline is Branch Ia and no kick improves)
    assert evaluate_gate_24a(certs_ia1483, bkl_runs_base, u24a_base, bkl_certs_base, open_c)["verdict"].startswith("INCONCLUSIVE_Arm24A")
    # Branch 1 (UNRESOLVED straddle)
    bkl_b1 = dict(bkl_certs_base)
    bkl_b1["24A_bkl_506_freshwin_top1_2e3"] = _mk_cert(Fraction(3, 10), Fraction(3, 10) + 2*eps5, 6, 6)
    assert evaluate_gate_24a(certs_24a_base, bkl_runs_base, u24a_base, bkl_b1, open_c)["verdict"].startswith("UNRESOLVED_Arm24A")

    # Gate 24C planted tests (all 5 branches)
    def _mk_24c(c697: Tuple[Fraction, Fraction], c1573: Tuple[Fraction, Fraction]) -> Dict[str, Dict[str, Any]]:
        d: Dict[str, Dict[str, Any]] = {}
        for n_v in ARM24C_NS:
            for s_v in ARM24C_SEEDS:
                iv_v = c697 if n_v == 697 else (c1573 if n_v == 1573 else (Fraction(2, 10), Fraction(2, 10)))
                d[f"24C_{n_v}_{s_v}"] = {
                    "exact_valid": True,
                    "stop_reason": "r_conv_tol",
                    "n_active_cables_1e7_final": 3,
                    "oracle_q40": {"c_lo_frac": iv_v[0], "c_hi_frac": iv_v[1]},
                }
        return d

    assert evaluate_gate_24c(_mk_24c((Fraction(290, 1000), Fraction(300, 1000)), (Fraction(260, 1000), Fraction(260, 1000))))["verdict"].startswith("UNRESOLVED_Arm24C")
    assert evaluate_gate_24c(_mk_24c((Fraction(280, 1000), Fraction(280, 1000)), (Fraction(260, 1000), Fraction(260, 1000))))["verdict"].startswith("INCONCLUSIVE_Control697Failed")
    assert evaluate_gate_24c(_mk_24c((Fraction(300, 1000), Fraction(300, 1000)), (Fraction(260, 1000), Fraction(260, 1000))))["verdict"].startswith("ATTAINED_1573")
    assert evaluate_gate_24c(_mk_24c((Fraction(300, 1000), Fraction(300, 1000)), (Fraction(210, 1000), Fraction(210, 1000))))["verdict"].startswith("PERSISTENT_1573")
    assert evaluate_gate_24c(_mk_24c((Fraction(300, 1000), Fraction(300, 1000)), (Fraction(240, 1000), Fraction(240, 1000))))["verdict"].startswith("INTERMEDIATE_1573")

    assert len(_TRACKED_INPUTS_READ) == 0, "Smoke mode read allowlisted files!"
    print(
        f"[SMOKE 6/6] n=91 end-to-end (D6/uncon paired SHA-256 exact match, Stage-2 cert={cert91['step6_status']}, "
        f"R={cert91['n_outside_core']}, b_bits={cert91['weyl_farkas']['b_bits']}), n=151 peeled Branch Ib "
        f"(kind={cert151_p['core_kind']}, d2={cert151_p['n_d2_peeled']}, R={cert151_p['n_outside_core']}, "
        f"mob={cert151_p['n_certified_mobile']}, nudge={cert151_p['rattler_lp_status']}), 8-vert star lineage, "
        f"zero non-HiGHS warnings (HiGHS option warnings narrowly captured={_HIGHS_OPT_WARNINGS_CAPTURED}) & all Gate 24A/24B/24C tests: PASS"
    )
    print(f"[SMOKE] ALL 6 GROUPS PASSED in {time.perf_counter() - t0:.2f}s (0 files read, 0 files written).")


# ---------------------------------------------------------------------------
# 12. Full Sealed Pipeline Execution & Artifact Writer (Spec §1.3, §3, §4)
# ---------------------------------------------------------------------------

def _git_head_sha() -> str:
    try:
        out = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True).strip()
        return out
    except Exception:
        return "unknown"


def _strip_cert_for_json(cert: Dict[str, Any]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in cert.items():
        if k in (
            "cert_payload", "omega_rat", "xs85", "ys85",
            "v_stress", "R_stress", "struts_stress", "cables_stress",
            "v_stress_0", "struts_stress_0", "cables_stress_0", "w_stress_0",
        ):
            continue
        if k == "oracle_q85":
            out[k] = strip_frac_fields(v)
        elif k == "step7":
            out[k] = {sk: sv for sk, sv in v.items() if not sk.endswith("_frac")}
        elif not k.endswith("_frac"):
            out[k] = v
    return out


def _strip_opt_for_json(opt: Dict[str, Any]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in opt.items():
        if k in ("xs_q40", "ys_q40", "P_final", "theta_final"):
            continue
        if k == "oracle_q40":
            out[k] = strip_frac_fields(v)
        else:
            out[k] = v
    return out


def run_full_sealed(workers: int = 8) -> None:
    utc_started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    t_start = time.perf_counter()
    print(f"[C24] Starting sealed execution ({SPEC_ID}) with workers={workers}...")

    # Compute sealed self-hashes (script & spec)
    script_sha = sha256_bytes(pathlib.Path(__file__).read_bytes())
    spec_path = REPO_ROOT / "docs/specs/cycle24_stiemke_buckle_cap_spec.md"
    spec_sha = sha256_bytes(spec_path.read_bytes())
    git_head = _git_head_sha()

    # Load all 5 allowlisted inputs strictly through open_tracked
    c20_coords = load_tracked_json("experiments/results/cycle20_u8_highprec_coords.json.gz")
    c22_coords = load_tracked_json("experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz")
    c22_meta = load_tracked_json("experiments/results/cycle22_vacancy_d6_cliff.json")
    c23_coords = load_tracked_json("experiments/results/cycle23_converged_kkt_arch_coords.json.gz")
    c23_meta = load_tracked_json("experiments/results/cycle23_converged_kkt_arch.json")

    # Decode baseline coordinates with exact (s, b) assertions
    xs_217, ys_217, or_217 = _decode_allowlisted_cert_entry(
        "experiments/results/cycle20_u8_highprec_coords.json.gz",
        c20_coords["C15_n217_a2_reul3_1"], 217, "c20_q85",
    )
    xs_1483, ys_1483, or_1483 = _decode_allowlisted_cert_entry(
        "experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz",
        c22_coords["certificates"]["armB1_n1483_d6_winner"], 1483, "c22_q40",
    )
    xs_506_c22, ys_506_c22, or_506_c22 = _decode_allowlisted_cert_entry(
        "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        c23_coords["certificates"]["arm2a_n506_c22win_q40"], 506, "c23_q40",
    )
    xs_506_fr, ys_506_fr, or_506_fr = _decode_allowlisted_cert_entry(
        "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        c23_coords["certificates"]["arm2b_n506_fresh_winner_q40"], 506, "c23_q40",
    )
    xs_697, ys_697, or_697 = _decode_allowlisted_cert_entry(
        "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        c23_coords["certificates"]["arm2a_n697_c22win_q40"], 697, "c23_q40",
    )
    xs_1261, ys_1261, or_1261 = _decode_allowlisted_cert_entry(
        "experiments/results/cycle23_converged_kkt_arch_coords.json.gz",
        c23_coords["certificates"]["2C-B1-uncon_n1261_winner_q40"], 1261, "c23_q40",
    )

    total_highs_warnings = _HIGHS_OPT_WARNINGS_CAPTURED
    coords_store: Dict[str, Any] = {}

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
        # -------------------------------------------------------------------
        # ARM 24A-CERT (5 baseline Stage-2 Q=10^85 certifications)
        # -------------------------------------------------------------------
        print("[C24] Phase A1: Arm 24A-Cert (5 baseline Q=10^85 certifications)...")
        cert24a_tasks = [
            {"run_label": "24A_cert_506_c22win", "xs_in": xs_506_c22, "ys_in": ys_506_c22, "oracle_q40": or_506_c22},
            {"run_label": "24A_cert_506_freshwin", "xs_in": xs_506_fr, "ys_in": ys_506_fr, "oracle_q40": or_506_fr},
            {"run_label": "24A_cert_697_c22win", "xs_in": xs_697, "ys_in": ys_697, "oracle_q40": or_697},
            {"run_label": "24A_cert_1261_uncon_win", "xs_in": xs_1261, "ys_in": ys_1261, "oracle_q40": or_1261},
            {"run_label": "24A_cert_1483_d6_c22win", "xs_in": xs_1483, "ys_in": ys_1483, "oracle_q40": or_1483},
        ]
        certs_24a: Dict[str, Dict[str, Any]] = {}
        futs_a1 = {pool.submit(_worker_run_stage2_task, tk): tk["run_label"] for tk in cert24a_tasks}
        for fut in concurrent.futures.as_completed(futs_a1):
            r = fut.result()
            total_highs_warnings += int(r.get("highs_warnings_captured", 0))
            lbl = r["run_label"]
            certs_24a[lbl] = r
            if r.get("oracle85_valid"):
                coords_store[lbl] = r["cert_payload"]
            print(
                f"  [24A-Cert] {lbl}: step6={r['step6_status']}, kind={r.get('core_kind')}, "
                f"step7={r['step7_status']}, |R|={r.get('n_outside_core')} (d2={r.get('n_d2_peeled')}), "
                f"mob={r.get('n_certified_mobile')}, c85_lo={r.get('oracle_q85', {}).get('c_lo_str', 'N/A')[:14]} ({r['elapsed_sec']:.1f}s)"
            )

        # -------------------------------------------------------------------
        # ARM 24A-BUCKLE (20 required slots: 4 targets x 5) + ARM 24B (16) + ARM 24C (32)
        # Dispatch all SLTP optimization tasks concurrently in one pool wave!
        # -------------------------------------------------------------------
        print("[C24] Phase B: Building & dispatching Arm 24A-Buckle (20), Arm 24B (16), Arm 24C (32) SLTP runs...")
        base_inputs_t24a = {
            "506_freshwin": (xs_506_fr, ys_506_fr, or_506_fr),
            "697_c22win": (xs_697, ys_697, or_697),
            "1261_uncon_win": (xs_1261, ys_1261, or_1261),
            "1483_d6_c22win": (xs_1483, ys_1483, or_1483),
        }
        open_cands_24a: Dict[str, List[Dict[str, Any]]] = {}
        open_counts_24a: Dict[str, Optional[int]] = {}
        classifier_stress_sources: Dict[str, str] = {}
        buckle_runs: Dict[str, Dict[str, Any]] = {}
        uncon_futs: Dict[concurrent.futures.Future, Tuple[str, str]] = {}  # fut -> (arm, run_id)
        d6_futs: Dict[concurrent.futures.Future, str] = {}

        for t in T_24A:
            ct = certs_24a[f"24A_cert_{t}"]
            # S2-B5 + V6-B5: Run buckling classifier strictly on PRE-D2-PEEL (V_stress_0, E_stress_0, w_stress_0)
            # ONLY when w_stress_0_source == "uncapped_eplus_lp" (never silently substituting pool weights!),
            # regardless of Step 6 Weyl status (fixes Trap 3!). When unavailable, record open_counts=None
            # and tag kicked slots skipped_classifier_unavailable (never conflating missing with observed zero).
            if ct.get("oracle85_valid"):
                P_b = ints_to_norm_f64(ct["xs85"], ct["ys85"], int(ct["oracle_q85"]["min_d2_int"]))
                D_b = float(ct["oracle_q85"]["D_lo_f64"])
            else:
                xs_b, ys_b, or_b = base_inputs_t24a[t]
                P_b = ints_to_norm_f64(xs_b, ys_b, int(or_b["min_d2_int"]))
                D_b = float(or_b["D_lo_f64"])
            src_w0 = str(ct.get("w_stress_0_source", "missing"))
            classifier_stress_sources[t] = src_w0
            classifier_ok = (
                src_w0 == "uncapped_eplus_lp"
                and len(ct.get("v_stress_0", [])) > 0
                and len(ct.get("w_stress_0", [])) == (
                    len(ct.get("struts_stress_0", [])) + len(ct.get("cables_stress_0", []))
                )
            )
            if classifier_ok:
                # Convert baseline Q40 P0 for classifier geometry when Branch Ib nudged R_rigid
                xs_b0, ys_b0, or_b0 = base_inputs_t24a[t]
                P_cls = ints_to_norm_f64(xs_b0, ys_b0, int(or_b0["min_d2_int"]))
                D_cls = float(or_b0["D_lo_f64"])
                cands = classify_unilateral_buckling_candidates(
                    P_cls, D_cls, ct["v_stress_0"], ct["struts_stress_0"], ct["cables_stress_0"], ct["w_stress_0"]
                )
                open_cands_24a[t] = cands
                open_counts_24a[t] = len(cands)
            else:
                cands = []
                open_cands_24a[t] = []
                open_counts_24a[t] = None
            print(f"  [24A-Classifier] {t}: stress_source={src_w0}, n_unilateral_open = {open_counts_24a[t]}")

            # Slot 1: ctrl_nokick (ALWAYS dispatched)
            rid_ctrl = f"24A_bkl_{t}_ctrl_nokick"
            uncon_futs[pool.submit(_worker_run_uncon_task, {
                "run_id": rid_ctrl, "P_init": P_b.tolist(), "r0": 0.02, "max_iter": 120, "polish_maxfun": 150
            })] = ("24A", rid_ctrl)

            # Slots 2-5: kicked runs
            slot_specs = [
                ("top1_2e3", 1, 2e-3, "skipped_zero_open"),
                ("top2_2e3", 2, 2e-3, "skipped_lt2_open"),
                ("all_1e3", -1, 1e-3, "skipped_zero_open"),
                ("all_4e3", -1, 4e-3, "skipped_zero_open"),
            ]
            for sname, k_take, amp, skip_tag in slot_specs:
                rid = f"24A_bkl_{t}_{sname}"
                if not classifier_ok:
                    buckle_runs[rid] = {
                        "run_id": rid,
                        "dispatch_status": "skipped_classifier_unavailable",
                        "classifier_stress_source": src_w0,
                        "n_unilateral_open": None,
                        "exact_valid": False,
                    }
                    continue
                min_req = 1 if k_take != 2 else 2
                if len(cands) < min_req:
                    buckle_runs[rid] = {
                        "run_id": rid,
                        "dispatch_status": skip_tag,
                        "n_unilateral_open": len(cands),
                        "exact_valid": False,
                    }
                    continue
                chosen = cands if k_take == -1 else cands[:k_take]
                P_k = P_b.copy()
                for cd in chosen:
                    P_k[cd["vertex"], 0] += amp * cd["ux"]
                    P_k[cd["vertex"], 1] += amp * cd["uy"]
                uncon_futs[pool.submit(_worker_run_uncon_task, {
                    "run_id": rid, "P_init": P_k.tolist(), "r0": 0.02, "max_iter": 120, "polish_maxfun": 150
                })] = ("24A", rid)

        # Arm 24B (16 runs at n = 1483)
        P_1483_base = ints_to_norm_f64(xs_1483, ys_1483, int(or_1483["min_d2_int"]))
        warm_fit = extract_d6_oblique_fit(P_1483_base)
        d6_fit_ok = bool(warm_fit["ok"])
        print(f"  [24B-Fit] armB1_n1483_d6_winner oblique fit: ok={d6_fit_ok}, residual={warm_fit.get('fit_residual')}")
        cold_lift_1483 = build_d6_origin_cut(1483)
        assert cold_lift_1483["q_shell"] == 403

        arm24b_paired_hashes: Dict[str, str] = {}
        arm24b_runs: Dict[str, Dict[str, Any]] = {}

        if d6_fit_ok:
            warm_lift = warm_fit["lift"]
            warm_th0 = warm_lift["theta0"].copy()
            warm_lbs = warm_lift["lbs"]

            def _prep_shared_d6(lift_d: Dict[str, Any], th_raw: np.ndarray) -> Tuple[np.ndarray, np.ndarray, str]:
                th_c = np.maximum(th_raw, lift_d["lbs"])
                P_t = (lift_d["L"] @ th_c).reshape(lift_d["n"], 2)
                dm, _ = _all_pairs_dmin_dmax(P_t)
                th_n = np.maximum(th_c / dm, lift_d["lbs"])
                P_n = (lift_d["L"] @ th_n).reshape(lift_d["n"], 2)
                return th_n, P_n, sha256_array(P_n)

            # 4 warm paired starts
            warm_P_s0: Optional[np.ndarray] = None
            for tag, sig in (("s0", 0.0), ("1e5", 1e-5), ("1e3", 1e-3), ("1e2", 1e-2)):
                th_in = warm_th0.copy()
                if sig > 0.0:
                    rng_b = np.random.default_rng(deterministic_seed("24B", 1483, f"pair_warm_{tag}"))
                    th_in = th_in + rng_b.normal(0.0, sig, size=th_in.shape)
                th_sh, P_sh, sha_sh = _prep_shared_d6(warm_lift, th_in)
                if tag == "s0":
                    warm_P_s0 = P_sh
                arm24b_paired_hashes[f"warm_{tag}"] = sha_sh
                rid_d6 = f"24B_pair_warm_{tag}_d6"
                rid_un = f"24B_pair_warm_{tag}_uncon"
                d6_futs[pool.submit(_worker_run_d6_task, {
                    "run_id": rid_d6, "gens": warm_lift["gens"], "theta_init": th_sh.tolist(),
                    "r0": 0.08, "max_iter": 150, "polish_maxfun": 150,
                })] = rid_d6
                uncon_futs[pool.submit(_worker_run_uncon_task, {
                    "run_id": rid_un, "P_init": P_sh.tolist(),
                    "r0": 0.08, "max_iter": 150, "polish_maxfun": 150,
                })] = ("24B", rid_un)

            # 2 cold paired starts (radial compression applied to oblique generators)
            cold_P_005: Optional[np.ndarray] = None
            cold_th0 = cold_lift_1483["theta0"].copy()
            # Compute generator radii for radial bow scaling
            gen_radii = []
            idx_t = 0
            for kind, _vals in cold_lift_1483["gens"]:
                if kind == "origin":
                    continue
                elif kind in ("ray0", "ray30"):
                    gen_radii.append((idx_t, 1, float(cold_th0[idx_t])))
                    idx_t += 1
                elif kind == "interior":
                    u_v, v_v = float(cold_th0[idx_t]), float(cold_th0[idx_t + 1])
                    px_v = u_v + SQRT3_HALF * v_v
                    py_v = 0.5 * v_v
                    gen_radii.append((idx_t, 2, math.hypot(px_v, py_v)))
                    idx_t += 2
            r_max_c = max(g[2] for g in gen_radii)
            for tag, coeff in (("005", 0.005), ("008", 0.008)):
                th_in = cold_th0.copy()
                for pos, cnt, rg in gen_radii:
                    sc = 1.0 - coeff * ((rg / r_max_c) ** 2)
                    th_in[pos : pos + cnt] *= sc
                th_sh, P_sh, sha_sh = _prep_shared_d6(cold_lift_1483, th_in)
                if tag == "005":
                    cold_P_005 = P_sh
                arm24b_paired_hashes[f"cold_{tag}"] = sha_sh
                rid_d6 = f"24B_pair_cold_{tag}_d6"
                rid_un = f"24B_pair_cold_{tag}_uncon"
                d6_futs[pool.submit(_worker_run_d6_task, {
                    "run_id": rid_d6, "gens": cold_lift_1483["gens"], "theta_init": th_sh.tolist(),
                    "r0": 0.08, "max_iter": 150, "polish_maxfun": 150,
                })] = rid_d6
                uncon_futs[pool.submit(_worker_run_uncon_task, {
                    "run_id": rid_un, "P_init": P_sh.tolist(),
                    "r0": 0.08, "max_iter": 150, "polish_maxfun": 150,
                })] = ("24B", rid_un)

            # 4 symmetry-breaking runs
            assert warm_P_s0 is not None and cold_P_005 is not None
            symbrk_specs = [
                ("24B_symbrk_warm_1e5", warm_P_s0, 1e-5),
                ("24B_symbrk_warm_1e3", warm_P_s0, 1e-3),
                ("24B_symbrk_warm_1e2", warm_P_s0, 1e-2),
                ("24B_symbrk_cold_005_1e3", cold_P_005, 1e-3),
            ]
            for rid_sb, P_base_sb, sig_sb in symbrk_specs:
                rng_sb = np.random.default_rng(deterministic_seed("24B", 1483, rid_sb))
                P_sb = P_base_sb + rng_sb.normal(0.0, sig_sb, size=P_base_sb.shape)
                uncon_futs[pool.submit(_worker_run_uncon_task, {
                    "run_id": rid_sb, "P_init": P_sb.tolist(),
                    "r0": 0.08, "max_iter": 150, "polish_maxfun": 150,
                })] = ("24B", rid_sb)

        # Arm 24C (32 runs across 697, 1165, 1395, 1573)
        grid228 = c23_meta["baselines"]["grid228_verified"]
        arm24c_seed_mults: Dict[str, float] = {}
        arm24c_runs: Dict[str, Dict[str, Any]] = {}
        for n_c in ARM24C_NS:
            uv30 = grid228[str(n_c)]["center_uv30"]
            for sname in ARM24C_SEEDS:
                rid_c = f"24C_{n_c}_{sname}"
                P_seed, mult = build_arm24c_seed(n_c, sname, uv30)
                arm24c_seed_mults[rid_c] = float(mult)
                uncon_futs[pool.submit(_worker_run_uncon_task, {
                    "run_id": rid_c, "P_init": P_seed.tolist(),
                    "r0": 0.08, "max_iter": 150, "polish_maxfun": 150,
                })] = ("24C", rid_c)

        # Collect ALL SLTP + L-BFGS-B results
        all_sltp_futs = list(uncon_futs.keys()) + list(d6_futs.keys())
        done_cnt = 0
        for fut in concurrent.futures.as_completed(all_sltp_futs):
            r = fut.result()
            total_highs_warnings += int(r.get("highs_warnings_captured", 0))
            done_cnt += 1
            if fut in d6_futs:
                rid = d6_futs[fut]
                arm24b_runs[rid] = r
                c_s = r["oracle_q40"]["c_lo_str"][:12] if r["exact_valid"] else "INVALID"
                print(f"  [SLTP {done_cnt}/{len(all_sltp_futs)}] {rid}: stop={r['stop_reason']}, c40_lo={c_s}, rat1={r['n_rat_stiemke_f64']}")
            else:
                arm, rid = uncon_futs[fut]
                if arm == "24A":
                    r["dispatch_status"] = "dispatched"
                    buckle_runs[rid] = r
                elif arm == "24B":
                    arm24b_runs[rid] = r
                else:
                    r["seed_norm_mult"] = arm24c_seed_mults[rid]
                    arm24c_runs[rid] = r
                c_s = r["oracle_q40"]["c_lo_str"][:12] if r["exact_valid"] else "INVALID"
                print(f"  [SLTP {done_cnt}/{len(all_sltp_futs)}] {rid}: stop={r['stop_reason']}, c40_lo={c_s}, cab={r['n_active_cables_1e7_final']}, rat1={r['n_rat_stiemke_f64']}")

        # Verify bit-exact paired starting hashes for ALL 6 Arm 24B pairs (Co-Seal Pin 2!)
        paired_hash_checks: Dict[str, Any] = {}
        if d6_fit_ok:
            for ptag, exp_sha in arm24b_paired_hashes.items():
                r_d6 = arm24b_runs[f"24B_pair_{ptag}_d6"]
                r_un = arm24b_runs[f"24B_pair_{ptag}_uncon"]
                eq = (r_d6["init_array_sha256"] == exp_sha) and (r_un["init_array_sha256"] == exp_sha)
                assert eq, f"Paired SHA-256 mismatch on {ptag}: d6={r_d6['init_array_sha256']}, un={r_un['init_array_sha256']}, exp={exp_sha}"
                paired_hash_checks[ptag] = {
                    "expected_sha256": exp_sha,
                    "d6_solver_entry_sha256": r_d6["init_array_sha256"],
                    "uncon_solver_entry_sha256": r_un["init_array_sha256"],
                    "bit_exact_match": eq,
                }
            print("  [24B-Paired] All 6 paired-start solver-entry SHA-256 hashes verified BIT-EXACT!")

        # -------------------------------------------------------------------
        # PHASE C: Form Planned Upgrade Sets U_24A, U_24B_d6, U_24B_uncon & Run Stage-2 Certs
        # -------------------------------------------------------------------
        print("[C24] Phase C: Forming planned Stage-2 upgrade sets U_24A, U_24B_d6, U_24B_uncon...")
        delta_2 = Fraction(2, 10**7)
        u_24a_ids: List[str] = []
        for t in T_24A:
            u_24a_ids.append(f"24A_bkl_{t}_ctrl_nokick")
            ct = certs_24a[f"24A_cert_{t}"]
            base_lo = ct["oracle_q85"]["c_lo_frac"] if ct.get("oracle85_valid") else base_inputs_t24a[t][2]["c_lo_frac"]
            thresh_a = base_lo - Fraction(1, 10**4) - delta_2
            for sname in ("top1_2e3", "top2_2e3", "all_1e3", "all_4e3"):
                rid = f"24A_bkl_{t}_{sname}"
                br = buckle_runs[rid]
                if br.get("dispatch_status") == "dispatched" and br.get("exact_valid"):
                    if br["oracle_q40"]["c_hi_frac"] >= thresh_a or br.get("n_rat_stiemke_f64") == 0:
                        u_24a_ids.append(rid)

        u_24b_d6_ids: List[str] = ["24A_cert_1483_d6_c22win"]
        u_24b_uncon_ids: List[str] = []
        if d6_fit_ok:
            for ptag in ("warm_s0", "warm_1e5", "warm_1e3", "warm_1e2", "cold_005", "cold_008"):
                u_24b_d6_ids.append(f"24B_pair_{ptag}_d6")
            uncon_24b_all = [
                f"24B_pair_{ptag}_uncon" for ptag in ("warm_s0", "warm_1e5", "warm_1e3", "warm_1e2", "cold_005", "cold_008")
            ] + ["24B_symbrk_warm_1e5", "24B_symbrk_warm_1e3", "24B_symbrk_warm_1e2", "24B_symbrk_cold_005_1e3"]
            valid_uncon = [rid for rid in uncon_24b_all if arm24b_runs[rid].get("exact_valid")]
            if valid_uncon:
                max_uncon_lo = max(arm24b_runs[rid]["oracle_q40"]["c_lo_frac"] for rid in valid_uncon)
                thresh_b = max_uncon_lo - Fraction(1, 10**5) - delta_2
                for rid in valid_uncon:
                    if arm24b_runs[rid]["oracle_q40"]["c_hi_frac"] >= thresh_b:
                        u_24b_uncon_ids.append(rid)

        print(f"  [Upgrades] |U_24A|={len(u_24a_ids)}, |U_24B_d6|={len(u_24b_d6_ids)} (all 7), |U_24B_uncon|={len(u_24b_uncon_ids)}")

        stage2_futs: Dict[concurrent.futures.Future, Tuple[str, str]] = {}
        for uid in u_24a_ids:
            br = buckle_runs[uid]
            if br.get("exact_valid"):
                stage2_futs[pool.submit(_worker_run_stage2_task, {
                    "run_label": uid, "xs_in": br["xs_q40"], "ys_in": br["ys_q40"], "oracle_q40": br["oracle_q40"]
                })] = ("24A", uid)

        certs_24b: Dict[str, Dict[str, Any]] = {"24A_cert_1483_d6_c22win": certs_24a["24A_cert_1483_d6_c22win"]}
        for uid in u_24b_d6_ids[1:] + u_24b_uncon_ids:
            br = arm24b_runs[uid]
            if br.get("exact_valid"):
                stage2_futs[pool.submit(_worker_run_stage2_task, {
                    "run_label": uid, "xs_in": br["xs_q40"], "ys_in": br["ys_q40"], "oracle_q40": br["oracle_q40"]
                })] = ("24B", uid)

        buckle_certs: Dict[str, Dict[str, Any]] = {}
        done_c2 = 0
        for fut in concurrent.futures.as_completed(stage2_futs):
            arm, uid = stage2_futs[fut]
            r = fut.result()
            total_highs_warnings += int(r.get("highs_warnings_captured", 0))
            done_c2 += 1
            if arm == "24A":
                buckle_certs[uid] = r
            else:
                certs_24b[uid] = r
            if r.get("oracle85_valid"):
                coords_store[uid] = r["cert_payload"]
            print(
                f"  [Stage2 {done_c2}/{len(stage2_futs)}] {uid}: step6={r['step6_status']}, kind={r.get('core_kind')}, "
                f"step7={r['step7_status']}, |R|={r.get('n_outside_core')} (d2={r.get('n_d2_peeled')}), "
                f"mob={r.get('n_certified_mobile')}, c85_lo={r.get('oracle_q85', {}).get('c_lo_str', 'N/A')[:14]} ({r['elapsed_sec']:.1f}s)"
            )

    # -----------------------------------------------------------------------
    # Arm 24C Winner Persistence (all 4 targets)
    # -----------------------------------------------------------------------
    arm24c_winners: Dict[str, Any] = {}
    for n_c in ARM24C_NS:
        rids_n = [f"24C_{n_c}_{s}" for s in ARM24C_SEEDS]
        elig = [
            arm24c_runs[rid]
            for rid in rids_n
            if arm24c_runs[rid].get("exact_valid")
            and arm24c_runs[rid].get("stop_reason") in ("r_conv_tol", "pred_tol")
            and int(arm24c_runs[rid].get("n_active_cables_1e7_final", 0)) >= 2
        ]
        all_valid = [arm24c_runs[rid] for rid in rids_n if arm24c_runs[rid].get("exact_valid")]
        pool_win = elig if elig else all_valid
        pool_win.sort(key=lambda r: (-r["oracle_q40"]["c_lo_frac"], r["run_id"]))
        best_r = pool_win[0]
        w_key = f"24C_winner_n{n_c}_q40"
        coords_store[w_key] = {
            "Q": str(Q40),
            "n": n_c,
            "source_run_id": best_r["run_id"],
            "eligible": bool(len(elig) > 0),
            "xs_int_str": [str(x) for x in best_r["xs_q40"]],
            "ys_int_str": [str(y) for y in best_r["ys_q40"]],
            "min_d2_int_str": best_r["oracle_q40"]["min_d2_int_str"],
            "max_d2_int_str": best_r["oracle_q40"]["max_d2_int_str"],
            "c_lo_str": best_r["oracle_q40"]["c_lo_str"],
            "c_hi_str": best_r["oracle_q40"]["c_hi_str"],
        }
        arm24c_winners[str(n_c)] = {
            "n": n_c,
            "n_eligible": len(elig),
            "winner_run_id": best_r["run_id"],
            "winner_eligible": bool(len(elig) > 0),
            "winner_c40_lo_str": best_r["oracle_q40"]["c_lo_str"],
            "winner_c40_hi_str": best_r["oracle_q40"]["c_hi_str"],
            "winner_c40_lo_f64": best_r["oracle_q40"]["c_lo_f64"],
            "fallback_all_valid_max_c40_lo_f64": max(r["oracle_q40"]["c_lo_f64"] for r in all_valid) if all_valid else None,
            "grid228_baseline_c": float(grid228[str(n_c)]["c_grid228"]),
            "coords_key": w_key,
        }

    # -----------------------------------------------------------------------
    # ARM 24D: Exploratory Diagnostics (24D-1 eta-spectrum + 24D-2 fixed-hull)
    # -----------------------------------------------------------------------
    print("[C24] Phase D: Running Arm 24D-1 (exact eta-spectrum) & Arm 24D-2 (fixed-hull re-packing)...")
    arm24d_1: List[Dict[str, Any]] = []
    for lbl in ["24A_cert_506_c22win", "24A_cert_506_freshwin", "24A_cert_697_c22win", "24A_cert_1261_uncon_win", "24A_cert_1483_d6_c22win"]:
        cr = certs_24a[lbl]
        if cr.get("oracle85_valid"):
            arm24d_1.append(run_arm24d_1_eta_spectrum(
                lbl, cr["xs85"], cr["ys85"],
                int(cr["oracle_q85"]["min_d2_int"]), int(cr["oracle_q85"]["max_d2_int"]),
                float(cr["oracle_q85"]["c_lo_f64"]), float(cr["oracle_q85"]["D_lo_f64"]),
            ))
    # Plus Arm 24C n=1573 winner
    w1573_id = arm24c_winners["1573"]["winner_run_id"]
    r1573 = arm24c_runs[w1573_id]
    arm24d_1.append(run_arm24d_1_eta_spectrum(
        f"24C_1573_winner:{w1573_id}", r1573["xs_q40"], r1573["ys_q40"],
        int(r1573["oracle_q40"]["min_d2_int"]), int(r1573["oracle_q40"]["max_d2_int"]),
        float(r1573["oracle_q40"]["c_lo_f64"]), float(r1573["oracle_q40"]["D_lo_f64"]),
    ))

    arm24d_2 = {
        "217_c0": run_arm24d_2_fixed_hull_repack(
            "217_c0", xs_217, ys_217, int(or_217["min_d2_int"]), int(or_217["max_d2_int"])
        ),
        "506_freshwin": run_arm24d_2_fixed_hull_repack(
            "506_freshwin", xs_506_fr, ys_506_fr, int(or_506_fr["min_d2_int"]), int(or_506_fr["max_d2_int"])
        ),
    }

    # -----------------------------------------------------------------------
    # Pre-Registered Decision Gates (Exact Fraction Single-Witness Evaluators)
    # -----------------------------------------------------------------------
    gate_24a = evaluate_gate_24a(certs_24a, buckle_runs, u_24a_ids, buckle_certs, open_counts_24a)
    gate_24b = evaluate_gate_24b(arm24b_runs, d6_fit_ok, u_24b_d6_ids, u_24b_uncon_ids, certs_24b)
    gate_24c = evaluate_gate_24c(arm24c_runs)

    # Paired D6 vs Uncon deltas for Arm 24B reporting
    paired_deltas_24b: Dict[str, Any] = {}
    if d6_fit_ok:
        for ptag in ("warm_s0", "warm_1e5", "warm_1e3", "warm_1e2", "cold_005", "cold_008"):
            rd = arm24b_runs[f"24B_pair_{ptag}_d6"]
            ru = arm24b_runs[f"24B_pair_{ptag}_uncon"]
            if rd["exact_valid"] and ru["exact_valid"]:
                diff_lo = ru["oracle_q40"]["c_lo_frac"] - rd["oracle_q40"]["c_hi_frac"]
                diff_hi = ru["oracle_q40"]["c_hi_frac"] - rd["oracle_q40"]["c_lo_frac"]
                paired_deltas_24b[ptag] = {
                    "d6_c40_lo_f64": rd["oracle_q40"]["c_lo_f64"],
                    "uncon_c40_lo_f64": ru["oracle_q40"]["c_lo_f64"],
                    "uncon_minus_d6_lo_str": frac_to_dec_directed(diff_lo, "d", 20),
                    "uncon_minus_d6_hi_str": frac_to_dec_directed(diff_hi, "u", 20),
                }

    utc_finished = datetime.datetime.now(datetime.timezone.utc).isoformat()
    wall_sec = time.perf_counter() - t_start

    results_payload = {
        "meta": {
            "sealed": {
                "spec_id": SPEC_ID,
                "supersedes": SUPERSEDES_SPEC,
                "git_head_sha": git_head,
                "script_sha256": script_sha,
                "spec_sha256": spec_sha,
                "inputs_sha256": dict(_TRACKED_INPUTS_READ),
            },
            "execution": {
                "utc_started": utc_started,
                "utc_finished": utc_finished,
                "wall_time_sec": wall_sec,
                "workers": workers,
                "confirm_peeks": 1,
                "highs_crossover_off_opt": str(_get_highs_crossover_off()),
                "highs_known_opt_warnings_captured": total_highs_warnings,
                "python_version": platform.python_version(),
                "numpy_version": np.__version__,
                "scipy_version": scipy.__version__,
                "mpmath_version": mp.__version__,
            },
        },
        "gates": {
            "gate_24a": gate_24a,
            "gate_24b": gate_24b,
            "gate_24c": gate_24c,
        },
        "arm_24a": {
            "certs": {k: _strip_cert_for_json(v) for k, v in certs_24a.items()},
            "classifier_stress_sources": classifier_stress_sources,
            "unilateral_open_candidates": open_cands_24a,
            "unilateral_open_counts": open_counts_24a,
            "buckle_runs": {k: _strip_opt_for_json(v) for k, v in buckle_runs.items()},
            "u_24a_ids": u_24a_ids,
            "buckle_certs": {k: _strip_cert_for_json(v) for k, v in buckle_certs.items()},
        },
        "arm_24b": {
            "d6_fit_ok": d6_fit_ok,
            "d6_fit_residual": warm_fit.get("fit_residual"),
            "cold_q_shell": cold_lift_1483["q_shell"],
            "paired_hash_checks": paired_hash_checks,
            "paired_deltas_q40": paired_deltas_24b,
            "runs": {k: _strip_opt_for_json(v) for k, v in arm24b_runs.items()},
            "u_24b_d6_ids": u_24b_d6_ids,
            "u_24b_uncon_ids": u_24b_uncon_ids,
            "certs": {k: _strip_cert_for_json(v) for k, v in certs_24b.items()},
        },
        "arm_24c": {
            "winners": arm24c_winners,
            "runs": {k: _strip_opt_for_json(v) for k, v in arm24c_runs.items()},
        },
        "arm_24d": {
            "arm_24d_1_eta_spectrum": arm24d_1,
            "arm_24d_2_fixed_hull_repack": arm24d_2,
        },
    }

    out_json = REPO_ROOT / "experiments/results/cycle24_stiemke_buckle_cap.json"
    out_gz = REPO_ROOT / "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz"
    out_json.write_text(json.dumps(results_payload, indent=2, sort_keys=True), encoding="utf-8")
    coords_bytes = json.dumps(
        {"spec_id": SPEC_ID, "git_head_sha": git_head, "certificates": coords_store},
        sort_keys=True,
    ).encode("utf-8")
    with gzip.open(out_gz, "wb", compresslevel=6) as gz:
        gz.write(coords_bytes)

    print(f"\n[C24] COMPLETE in {wall_sec:.1f}s!")
    print(f"  Gate 24A: {gate_24a['verdict']}")
    print(f"  Gate 24B: {gate_24b['verdict']}")
    print(f"  Gate 24C: {gate_24c['verdict']}")
    print(f"  Wrote: {out_json.name}, {out_gz.name} ({len(coords_store)} exact certs/winners persisted)")


def main() -> None:
    ap = argparse.ArgumentParser(description=f"Cycle 24 Track 2 Sealed Audit ({SPEC_ID})")
    ap.add_argument("--smoke-test", action="store_true", help="Run zero-read/zero-write synthetic smoke suite")
    ap.add_argument("--workers", type=int, default=8, help="Parallel worker processes for sealed run")
    args = ap.parse_args()
    if args.smoke_test:
        run_smoke_tests()
    else:
        run_full_sealed(workers=max(1, int(args.workers)))


if __name__ == "__main__":
    main()
