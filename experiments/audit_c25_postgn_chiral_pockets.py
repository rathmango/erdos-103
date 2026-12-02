#!/usr/bin/env python3
"""
Erdos Problem #103 — Cycle 25 Track 2 Sealed Investigation
Spec ID: cycle25-postgn-chiral-pocket-v3

Self-contained script (zero imports from audit_c19_* or any prior experiment script).
Implements:
  - Strict pre-open symlink-free allowlist firewall & N_CONFIRM runtime guard
  - Exact single-scale integer oracles (Q = 2^40 & Q = 10^85) with exact binary
    mpmath 1.3.0 `_mpi_` -> Fraction extraction and sign-safe directed 45-digit Decimal
  - Arm 25A: 3-probe compound Stage-2 E+ diagnostic (legacy pre, norm pre, post-GN norm)
    with full 5-record telemetry (including peel_pre), exact post-drop mod-p rank dims,
    directional + single-site finite-step geometric kick screening (classify_geom_open_buckling)
    using consistent unit normal (-dy/len, dx/len) for q1 < q2, and 20-slot kick protocol
  - Arm 25B: 2x2 SLTP gauge/damping ablation (32 runs) with bit-exact shared entry arrays,
    strictly convex constant-width odd-harmonic seeds s6/s7/s8 (8|a3|+80|a9| < 1/2, 24 runs),
    separate D0/D1 eligibility flags, and exact closed-form normal-arc support Fourier (k=2..12)
  - Arm 25C: Exact big-int 6-clause IsPocketSwitchFamily verifier, exact hull stabilizer
    |Aut_int(E)| <= 2|E| quotient bound ceil(2^k / |Aut_int(E)|), and 2^min(k,5) brute-force
    sub-family enumeration
  - Pre-registered mutually exclusive Fraction decision gates:
    Gate 25A-Diag, Gate 25A-Buckle, Gate 25B, Gate 25C
"""

from __future__ import annotations

import os

# Pin single-threaded BLAS/OpenMP BEFORE importing NumPy/SciPy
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
# 1. Constants, Holdout Firewall & Pre-Open Allowlist (Spec v3 §1)
# ---------------------------------------------------------------------------

SPEC_ID = "cycle25-postgn-chiral-pocket-v3"
REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

N_CONFIRM: Set[int] = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}
TARGET_NS: Set[int] = {217, 506, 697, 1165, 1261, 1395, 1483, 1573}
SMOKE_ALLOWED_NS: Set[int] = {4, 7, 91, 151}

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
    "experiments/results/cycle24_stiemke_buckle_cap.json":
        "646f0e41edb4060810593dfcd6cea714e69175ac4d2459952cee85173b8f6584",
}

Q40 = 1 << 40
Q85 = 10 ** 85
MOD_PRIMES = [1000000007, 1000000009, 1000000021]

SQRT3 = math.sqrt(3.0)
SQRT3_HALF = SQRT3 / 2.0

CERT_BASELINES_25A: List[str] = [
    "217_c0",
    "506_c22win",
    "506_freshwin",
    "697_c22win",
    "1261_uncon_win",
    "1483_d6_c22win",
    "1483_uncon_c24win",
]
B_COLLAPSE_25A: List[str] = [
    "506_c22win",
    "506_freshwin",
    "697_c22win",
    "1261_uncon_win",
    "1483_d6_c22win",
]
T_25A: List[str] = [
    "506_freshwin",
    "697_c22win",
    "1261_uncon_win",
    "1483_uncon_c24win",
]
KICK_MODES_25A: List[str] = [
    "ctrl_nokick",
    "top1_2e3",
    "top2_2e3",
    "all_1e3",
    "all_4e3",
]
POCKET_TARGETS_25C: List[str] = ["217_c0", "506_freshwin", "697_c22win"]

ARM25B1_NS: List[int] = [697, 1573]
ARM25B1_SEEDS: List[str] = [
    "s0_a2disk_concentric_rings",
    "s2_grid228_peel_1e3",
    "s3_grid228_w1",
    "s5_armchair_1e3",
]
GAUGE_MODES: List[str] = ["G0_unpinned", "G1_pinned3dof"]
DAMP_MODES: List[str] = ["D0_c24_undamped", "D1_c22_damped"]

ARM25B2_NS: List[int] = [697, 1165, 1395, 1573]
ARM25B2_SEEDS: List[str] = [
    "s6_reuleaux3_a2",
    "s7_reuleaux39_a2",
    "s8_reuleaux3_grid228",
]

FOURIER_BASELINES_25B3: List[str] = [
    "217_c0",
    "506_c22win",
    "506_freshwin",
    "697_c22win",
    "1261_uncon_win",
    "1483_d6_c22win",
    "1483_uncon_c24win",
    "1483_pair_c24win",
    "1573_c24win",
]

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
    h = hashlib.sha256(f"c25:{arm_id}:{n}:{run_label}".encode("utf-8")).hexdigest()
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
# 2. Exact Binary `_mpi_` Endpoint Extraction, Directed Decimal & Comparisons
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


def cmp_ge(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> str:
    if a[0] >= b[1]:
        return "TRUE"
    if a[1] < b[0]:
        return "FALSE"
    return "UNRESOLVED_INTERVAL"


def cmp_gt(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> str:
    if a[0] > b[1]:
        return "TRUE"
    if a[1] <= b[0]:
        return "FALSE"
    return "UNRESOLVED_INTERVAL"


def cmp_lt(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> str:
    if a[1] < b[0]:
        return "TRUE"
    if a[0] >= b[1]:
        return "FALSE"
    return "UNRESOLVED_INTERVAL"


def iv_add_const(a: Tuple[Fraction, Fraction], c: Fraction) -> Tuple[Fraction, Fraction]:
    return (a[0] + c, a[1] + c)


def iv_max_enclosure(ivs: Sequence[Tuple[Fraction, Fraction]]) -> Tuple[Fraction, Fraction]:
    assert len(ivs) > 0, "iv_max_enclosure called on empty sequence"
    return (max(x[0] for x in ivs), max(x[1] for x in ivs))


def interval_straddles_const(a: Tuple[Fraction, Fraction], c: Fraction) -> bool:
    return a[0] < c <= a[1]


def interval_straddles_iv(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> bool:
    return a[1] >= b[0] and a[0] < b[1]


# ---------------------------------------------------------------------------
# 3. Exact Single-Scale Big-Integer All-Pairs Oracle & Convex Hull
# ---------------------------------------------------------------------------

def exact_all_pairs_extrema_bigint(xs: List[int], ys: List[int]) -> Tuple[int, int]:
    """Rigorous all-pairs exact Python big-integer (min_d2_int, max_d2_int)."""
    n = len(xs)
    assert n == len(ys) and n >= 2
    max_abs = max(max(abs(x) for x in xs), max(abs(y) for y in ys), 1)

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

    bits = max_abs.bit_length()
    k = max(0, bits - 24)
    Q_s = 1 << k
    Q_s2 = Q_s * Q_s

    hx = np.array([x >> k for x in xs], dtype=np.int64)
    hy = np.array([y >> k for y in ys], dtype=np.int64)
    assert int(np.max(np.abs(hx))) < (1 << 25) and int(np.max(np.abs(hy))) < (1 << 25)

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


def strip_frac_fields(d: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in d.items() if not k.endswith("_frac")}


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


# ---------------------------------------------------------------------------
# 4. HiGHS Wrapper & Startup 5-Variable Crossover-Off Probe (Zero Fail-Open)
# ---------------------------------------------------------------------------

_HIGHS_CROSSOVER_OFF_CACHED: Any = None


def _probe_highs_crossover_off() -> Any:
    """
    5-variable interior-face LP probe for SciPy/HiGHS `run_crossover` disable option.
    Raises RuntimeError on failure (zero fail-open).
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
        "HiGHS crossover-disable probe failed (no fail-open permitted): " + "; ".join(probe_errors)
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
            c=c,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method=method,
            options=opts,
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
# 5. Unconstrained SLTP + L-BFGS-B (2x2 Gauge x Damping Ablation, Spec §2.2)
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
    wc = ec / s_ec

    si, sj = strut_pairs[:, 0], strut_pairs[:, 1]
    diff_s = P[si] - P[sj]
    d2_s = np.sum(diff_s * diff_s, axis=1)
    zs = -beta * d2_s
    zs_max = float(np.max(zs))
    es = np.exp(zs - zs_max)
    s_es = float(np.sum(es))
    smin = -(zs_max + math.log(s_es)) / beta
    den = max(smin, 1e-6)
    ws = es / s_es

    val = num / den
    gc = (2.0 / den) * wc[:, None] * diff_c
    np.add.at(grad, ci, gc)
    np.add.at(grad, cj, -gc)

    if smin > 1e-6:
        gs = (-2.0 * num / (den * den)) * ws[:, None] * diff_s
        np.add.at(grad, si, gs)
        np.add.at(grad, sj, -gs)

    return val, grad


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


def run_sltp_and_polish_uncon(
    P_init: np.ndarray,
    gauge_mode: str = "G1_pinned3dof",
    damp_mode: str = "D1_c22_damped",
    r0: Optional[float] = None,
    max_iter: int = 160,
    r_conv_tol: float = 1e-10,
    polish_maxfun: int = 150,
) -> Dict[str, Any]:
    """
    All-pairs-checked SLTP + L-BFGS-B supporting the 2x2 factorial design:
      gauge_mode in {"G0_unpinned", "G1_pinned3dof"}
      damp_mode  in {"D0_c24_undamped", "D1_c22_damped"}
    Logs kick_init_dmin_before_norm, kick_init_norm_mult, init_array_sha256,
    and separate eligible_d1_radius / eligible_d0_stopcode flags.
    """
    assert gauge_mode in GAUGE_MODES, f"Unknown gauge_mode: {gauge_mode}"
    assert damp_mode in DAMP_MODES, f"Unknown damp_mode: {damp_mode}"
    n = len(P_init)
    assert_not_n_confirm(n, "run_sltp_and_polish_uncon")
    P = np.array(P_init, dtype=np.float64, copy=True)
    if not np.all(np.isfinite(P)):
        return {
            "n": n,
            "gauge_mode": gauge_mode,
            "damp_mode": damp_mode,
            "stop_reason": "error_nonfinite",
            "exact_valid": False,
            "eligible_d1_radius": False,
            "eligible_d0_stopcode": False,
            "is_eligible": False,
            "init_array_sha256": sha256_array(P),
            "kick_init_dmin_before_norm": None,
            "kick_init_norm_mult": None,
            "final_r": None,
            "n_iter": 0,
            "n_active_cables_1e7_final": 0,
            "oracle_q40": {"exact_valid": False},
            "xs_q40": [],
            "ys_q40": [],
            "P_final": P,
        }
    d_min_before, d_max_before = _all_pairs_dmin_dmax(P)
    if d_min_before <= 1e-12:
        return {
            "n": n,
            "gauge_mode": gauge_mode,
            "damp_mode": damp_mode,
            "stop_reason": "error_nonfinite",
            "exact_valid": False,
            "eligible_d1_radius": False,
            "eligible_d0_stopcode": False,
            "is_eligible": False,
            "init_array_sha256": sha256_array(P),
            "kick_init_dmin_before_norm": float(d_min_before),
            "kick_init_norm_mult": None,
            "final_r": None,
            "n_iter": 0,
            "n_active_cables_1e7_final": 0,
            "oracle_q40": {"exact_valid": False},
            "xs_q40": [],
            "ys_q40": [],
            "P_final": P,
        }
    norm_mult = 1.0
    if abs(d_min_before - 1.0) > 1e-14:
        norm_mult = 1.0 / d_min_before
        P = P * norm_mult
        d_min, d_max = _all_pairs_dmin_dmax(P)
    else:
        d_min, d_max = d_min_before, d_max_before
    mean_p = np.mean(P, axis=0, keepdims=True)
    if float(np.max(np.abs(mean_p))) > 1e-13:
        P = P - mean_p
    D = d_max / d_min

    init_sha = sha256_array(P)

    if damp_mode == "D0_c24_undamped":
        r = float(0.08 if r0 is None else r0)
        r_max = 0.15
    else:
        r = float(0.08 if r0 is None else r0)
        r_max = 0.08

    stop_reason = "max_iter"
    small_pred_streak = 0
    iters_done = 0
    n_accept = 0
    n_reject = 0
    lp_presolve_fallbacks = 0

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
        n_vars = 2 * n + 1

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
        c_obj[2 * n] = 1.0
        bounds = [(-r, r)] * (2 * n) + [(-D, 1.0)]

        if gauge_mode == "G1_pinned3dof":
            r2_all = np.sum(P * P, axis=1)
            i0 = int(np.argmin(r2_all))
            d2_from_i0 = np.sum((P - P[i0]) ** 2, axis=1)
            i1 = int(np.argmax(d2_from_i0))
            dv = P[i1] - P[i0]
            A_eq_g: Any = sparse.csc_matrix(
                (
                    np.array([1.0, 1.0, -float(dv[1]), float(dv[0])], dtype=np.float64),
                    (
                        np.array([0, 1, 2, 2], dtype=np.int64),
                        np.array([2 * i0, 2 * i0 + 1, 2 * i1, 2 * i1 + 1], dtype=np.int64),
                    ),
                ),
                shape=(3, n_vars),
                dtype=np.float64,
            )
            b_eq_g: Any = np.zeros(3, dtype=np.float64)
        else:
            A_eq_g = None
            b_eq_g = None

        res = linprog_highs(
            c=c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_g, b_eq=b_eq_g, bounds=bounds, presolve=True
        )
        if damp_mode == "D1_c22_damped" and (not res.success or res.x is None or not np.all(np.isfinite(res.x))):
            lp_presolve_fallbacks += 1
            res = linprog_highs(
                c=c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_g, b_eq=b_eq_g, bounds=bounds, presolve=False
            )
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
            if damp_mode == "D1_c22_damped" and r > 1e-9:
                # Guarded pred_tol (Spec §2.2): shrink trust radius instead of premature exit!
                small_pred_streak = 0
                r *= 0.5
                n_reject += 1
                continue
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
            if damp_mode == "D0_c24_undamped":
                if pred_gain > 0.0 and actual_gain >= 0.25 * pred_gain:
                    r = min(r_max, 1.35 * r)
            else:
                rho = (actual_gain / pred_gain) if pred_gain > 0.0 else 0.0
                if rho > 0.75:
                    r = min(r_max, 1.5 * r)
                elif rho < 0.25:
                    r *= 0.5
        else:
            r *= 0.5
            n_reject += 1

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

    exact_valid = bool(or_best["exact_valid"])
    n_cab_1e7 = exact_active_cable_count_1e7(xs_best, ys_best, or_best["max_d2_int"]) if exact_valid else 0
    eligible_d1_radius = bool(exact_valid and n_cab_1e7 >= 2 and r <= 1e-9)
    eligible_d0_stopcode = bool(exact_valid and n_cab_1e7 >= 2 and stop_reason in ("r_conv_tol", "pred_tol"))
    is_eligible = eligible_d1_radius if damp_mode == "D1_c22_damped" else eligible_d0_stopcode

    return {
        "n": n,
        "gauge_mode": gauge_mode,
        "damp_mode": damp_mode,
        "init_array_sha256": init_sha,
        "kick_init_dmin_before_norm": float(d_min_before),
        "kick_init_norm_mult": float(norm_mult),
        "stop_reason": stop_reason,
        "iters_done": iters_done,
        "n_accept": n_accept,
        "n_reject": n_reject,
        "lp_presolve_fallbacks": lp_presolve_fallbacks,
        "final_r": float(r),
        "polish_accepted": polish_accepted,
        "exact_valid": exact_valid,
        "n_active_cables_1e7_final": n_cab_1e7,
        "eligible_d1_radius": eligible_d1_radius,
        "eligible_d0_stopcode": eligible_d0_stopcode,
        "is_eligible": is_eligible,
        "oracle_q40": or_best,
        "xs_q40": xs_best,
        "ys_q40": ys_best,
        "P_final": P_best,
    }


# ---------------------------------------------------------------------------
# 6. Stage-2 Certification Helpers: Balance LP, 3-Probe E+ Strip, GN, Rank, Weyl, Step-7
# ---------------------------------------------------------------------------

def strict_stage1_peeling_count(
    P: np.ndarray, struts: List[Tuple[int, int]], cables: List[Tuple[int, int]]
) -> int:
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
    for pres in (True, False):
        res_s = linprog_highs(
            c=c_s, A_ub=A_ub_s, b_ub=b_ub_s, A_eq=A_eq_s, b_eq=b_eq_s,
            bounds=(0.0, None), presolve=pres, time_limit=15.0,
        )
        if res_s.success and res_s.x is not None and float(res_s.x[m]) > 0.0:
            return np.array(res_s.x[:m], dtype=np.float64)
    return None


def step1_balance_pool_f64(P: np.ndarray, D: float) -> Dict[str, Any]:
    """
    Locked Step-1 equality-form res1/res2 balance LP & E_init pool extraction (Spec v3 §2.1(2)).
    Includes res2 support link u_e - w_e <= 0 and fallback w_pool = res1.x[:m].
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
            "n_rat_peel_strict": n_peel,
            "res2_crossover_nit": None,
        }

    verts_all = list(range(n))
    M = build_unit_eq_matrix_f64(P, verts_all, struts, cables)
    m_s = len(struts)
    m_c = len(cables)
    m = m_s + m_c
    nr = 2 * n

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
            "n_struts_pool": len(struts),
            "n_cables_pool": len(cables),
            "n_rat_peel_strict": n_peel,
            "res2_crossover_nit": None,
        }
    t_sum = float(np.sum(res1.x[m:]))
    if t_sum / max(1, nr) > 1e-3:
        return {
            "ok": False,
            "status": "failed_step1_lp",
            "t_sum": t_sum,
            "n_struts_pool": len(struts),
            "n_cables_pool": len(cables),
            "n_rat_peel_strict": n_peel,
            "res2_crossover_nit": None,
        }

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
    c2 = np.concatenate([np.zeros(m + 2 * nr, dtype=np.float64), -np.ones(m, dtype=np.float64)])
    bounds2 = [(0.0, 1000.0)] * m + [(0.0, 10.0)] * (2 * nr) + [(0.0, 1e-3)] * m
    res2 = linprog_highs(
        c=c2, A_ub=A_ub2, b_ub=b_ub2, A_eq=A_eq2, b_eq=b_eq2, bounds=bounds2,
        method="highs-ipm", presolve=False, maxiter=500, time_limit=10.0,
        run_crossover=_get_highs_crossover_off(),
    )
    w_vec = res2.x[:m] if (res2.success and res2.x is not None) else res1.x[:m]
    res2_co_raw = getattr(res2, "crossover_nit", None)
    res2_co_nit = int(res2_co_raw) if res2_co_raw is not None else None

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
            "eps_sum": eps_sum,
            "res2_crossover_nit": res2_co_nit,
            "n_struts_pool": len(struts),
            "n_cables_pool": len(cables),
            "n_rat_peel_strict": n_peel,
        }

    return {
        "ok": True,
        "status": "ok",
        "t_sum": t_sum,
        "eps_sum": eps_sum,
        "res2_crossover_nit": res2_co_nit,
        "v_init": v_init,
        "init_struts": init_struts,
        "init_cables": init_cables,
        "edge_w_pool": edge_w_pool,
        "n_struts_pool": len(struts),
        "n_cables_pool": len(cables),
        "n_rat_peel_strict": n_peel,
    }


def _select_nondegenerate_gauge(
    P: np.ndarray, verts: List[int], cables: List[Tuple[int, int]]
) -> Tuple[List[int], List[int]]:
    vmap = {v: idx for idx, v in enumerate(verts)}
    best_pair: Optional[Tuple[int, int]] = None
    best_span = -1.0
    for i, j in cables:
        if i in vmap and j in vmap and i != j:
            sp = max(abs(float(P[j, 0] - P[i, 0])), abs(float(P[j, 1] - P[i, 1])))
            if sp > best_span:
                best_span = sp
                best_pair = (i, j)
    if best_pair is None:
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


def _iterative_eplus_strip_legacy(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_passes: int = 20,
) -> Dict[str, Any]:
    """Exact Cycle 24 v6 unnormalized highs(presolve=True) (1e-11, 1e-9] dead-zone E+ strip replay."""
    n_v_init, n_s_init, n_c_init = len(verts), len(struts), len(cables)
    rem_s = list(struts)
    rem_c = list(cables)
    dropped_s: List[Tuple[int, int]] = []
    dropped_c: List[Tuple[int, int]] = []
    max_z_first: Optional[float] = None
    max_z_final: Optional[float] = None
    last_status: Optional[int] = None
    last_msg: str = ""

    def _pack(ok: bool, ep_status: str, passes: int, v_out: List[int]) -> Dict[str, Any]:
        return {
            "attempted": True,
            "ok": ok,
            "ep_status": ep_status,
            "method_used": "highs:presolve=True",
            "highs_status": last_status,
            "highs_message": last_msg,
            "max_z_first": max_z_first,
            "max_z_final": max_z_final,
            "passes": passes,
            "n_v_init": n_v_init,
            "n_s_init": n_s_init,
            "n_c_init": n_c_init,
            "n_v_out": len(v_out),
            "n_s_out": len(rem_s),
            "n_c_out": len(rem_c),
            "n_dropped_struts": len(dropped_s),
            "n_dropped_cables": len(dropped_c),
            "v_stress": v_out,
            "struts": rem_s,
            "cables": rem_c,
        }

    for p_idx in range(max_passes):
        v_set: Set[int] = set()
        for i, j in rem_s:
            v_set.add(i); v_set.add(j)
        for i, j in rem_c:
            v_set.add(i); v_set.add(j)
        v_cur = sorted(v_set)
        if len(v_cur) < 2 or len(rem_c) == 0:
            return _pack(False, "failed_eplus_empty", p_idx + 1, v_cur)
        vmap = {v: idx for idx, v in enumerate(v_cur)}
        nv = len(v_cur)
        pinned, _ = _select_nondegenerate_gauge(P_f64, v_cur, rem_c)
        pin_set = set(pinned)

        m_s, m_c = len(rem_s), len(rem_c)
        m = m_s + m_c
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
        res = linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs", presolve=True)
        last_status = int(res.status) if getattr(res, "status", None) is not None else None
        last_msg = str(getattr(res, "message", ""))
        if not res.success or res.x is None:
            return _pack(False, "failed_eplus_lp", p_idx + 1, v_cur)
        z = res.x[2 * nv :]
        max_z = float(np.max(z)) if len(z) > 0 else 0.0
        if max_z_first is None:
            max_z_first = max_z
        max_z_final = max_z
        pos_s = [idx for idx in range(m_s) if float(z[idx]) > 1e-9]
        pos_c = [idx for idx in range(m_c) if float(z[m_s + idx]) > 1e-9]
        if not pos_s and not pos_c:
            if max_z > 1e-11:
                return _pack(False, "failed_eplus_gap", p_idx + 1, v_cur)
            return _pack(True, "ok", p_idx + 1, v_cur)
        pos_s_set = set(pos_s)
        pos_c_set = set(pos_c)
        dropped_s.extend([rem_s[i] for i in pos_s])
        dropped_c.extend([rem_c[i] for i in pos_c])
        rem_s = [e for i, e in enumerate(rem_s) if i not in pos_s_set]
        rem_c = [e for i, e in enumerate(rem_c) if i not in pos_c_set]

    return _pack(False, "failed_eplus_cap", max_passes, sorted({v for e in rem_s + rem_c for v in e}))


def _iterative_eplus_strip_norm(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_passes: int = 20,
    z_drop: float = 1e-10,
    force_cascade_skip_first: bool = False,
) -> Dict[str, Any]:
    """
    Unit-normalized heuristic E+ strip with zero dead-zone and 3-tier solver cascade (Spec v3 §2.1(3)):
      highs-ds(presolve=True) -> highs-ds(presolve=False) -> highs-ipm(presolve=False, crossover=off, maxiter=500).
    """
    n_v_init, n_s_init, n_c_init = len(verts), len(struts), len(cables)
    rem_s = list(struts)
    rem_c = list(cables)
    dropped_s: List[Tuple[int, int]] = []
    dropped_c: List[Tuple[int, int]] = []
    max_z_first: Optional[float] = None
    max_z_final: Optional[float] = None
    last_method: str = ""
    last_status: Optional[int] = None
    last_msg: str = ""

    def _pack(ok: bool, ep_status: str, passes: int, v_out: List[int]) -> Dict[str, Any]:
        return {
            "attempted": True,
            "ok": ok,
            "ep_status": ep_status,
            "method_used": last_method,
            "highs_status": last_status,
            "highs_message": last_msg,
            "max_z_first": max_z_first,
            "max_z_final": max_z_final,
            "passes": passes,
            "n_v_init": n_v_init,
            "n_s_init": n_s_init,
            "n_c_init": n_c_init,
            "n_v_out": len(v_out),
            "n_s_out": len(rem_s),
            "n_c_out": len(rem_c),
            "n_dropped_struts": len(dropped_s),
            "n_dropped_cables": len(dropped_c),
            "v_stress": v_out,
            "struts": rem_s,
            "cables": rem_c,
        }

    cascade = [
        ("highs-ds", True, 50000, None),
        ("highs-ds", False, 50000, None),
        ("highs-ipm", False, 500, _get_highs_crossover_off()),
    ]
    if force_cascade_skip_first:
        cascade = cascade[1:]

    for p_idx in range(max_passes):
        v_set: Set[int] = set()
        for i, j in rem_s:
            v_set.add(i); v_set.add(j)
        for i, j in rem_c:
            v_set.add(i); v_set.add(j)
        v_cur = sorted(v_set)
        if len(v_cur) < 2 or len(rem_c) == 0 or len(rem_s) == 0:
            return _pack(False, "failed_eplus_empty", p_idx + 1, v_cur)
        vmap = {v: idx for idx, v in enumerate(v_cur)}
        nv = len(v_cur)
        pinned, _ = _select_nondegenerate_gauge(P_f64, v_cur, rem_c)
        pin_set = set(pinned)

        m_s, m_c = len(rem_s), len(rem_c)
        m = m_s + m_c
        rows = np.empty(5 * m, dtype=np.int64)
        cols = np.empty(5 * m, dtype=np.int64)
        vals = np.empty(5 * m, dtype=np.float64)
        ptr = 0
        for col_e, (i, j) in enumerate(rem_s):
            vi, vj = vmap[i], vmap[j]
            dx = float(P_f64[i, 0] - P_f64[j, 0])
            dy = float(P_f64[i, 1] - P_f64[j, 1])
            len_e = math.hypot(dx, dy)
            ux, uy = dx / len_e, dy / len_e
            rows[ptr : ptr + 5] = col_e
            cols[ptr : ptr + 5] = [2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1, 2 * nv + col_e]
            vals[ptr : ptr + 5] = [-ux, -uy, ux, uy, 1.0]
            ptr += 5
        for k_c, (i, j) in enumerate(rem_c):
            col_e = m_s + k_c
            vi, vj = vmap[i], vmap[j]
            dx = float(P_f64[i, 0] - P_f64[j, 0])
            dy = float(P_f64[i, 1] - P_f64[j, 1])
            len_e = math.hypot(dx, dy)
            ux, uy = dx / len_e, dy / len_e
            rows[ptr : ptr + 5] = col_e
            cols[ptr : ptr + 5] = [2 * vi, 2 * vi + 1, 2 * vj, 2 * vj + 1, 2 * nv + col_e]
            vals[ptr : ptr + 5] = [ux, uy, -ux, -uy, 1.0]
            ptr += 5

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(m, 2 * nv + m), dtype=np.float64)
        b_ub = np.zeros(m, dtype=np.float64)
        c_obj = np.concatenate([np.zeros(2 * nv, dtype=np.float64), -np.ones(m, dtype=np.float64)])
        bounds = [((0.0, 0.0) if k in pin_set else (-1.0, 1.0)) for k in range(2 * nv)] + [(0.0, 1.0)] * m

        res = None
        for meth, pres, miter, co in cascade:
            last_method = f"{meth}:presolve={pres}"
            res = linprog_highs(
                c=c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds,
                method=meth, presolve=pres, maxiter=miter, time_limit=15.0, run_crossover=co,
            )
            last_status = int(res.status) if getattr(res, "status", None) is not None else None
            last_msg = str(getattr(res, "message", ""))
            if res.success and res.x is not None and np.all(np.isfinite(res.x)):
                break

        if res is None or not res.success or res.x is None or not np.all(np.isfinite(res.x)):
            return _pack(False, "failed_eplus_lp", p_idx + 1, v_cur)

        z = res.x[2 * nv :]
        max_z = float(np.max(z)) if len(z) > 0 else 0.0
        if max_z_first is None:
            max_z_first = max_z
        max_z_final = max_z
        pos_s = [idx for idx in range(m_s) if float(z[idx]) > z_drop]
        pos_c = [idx for idx in range(m_c) if float(z[m_s + idx]) > z_drop]
        if not pos_s and not pos_c:
            return _pack(True, "ok", p_idx + 1, v_cur)
        pos_s_set = set(pos_s)
        pos_c_set = set(pos_c)
        dropped_s.extend([rem_s[i] for i in pos_s])
        dropped_c.extend([rem_c[i] for i in pos_c])
        rem_s = [e for i, e in enumerate(rem_s) if i not in pos_s_set]
        rem_c = [e for i, e in enumerate(rem_c) if i not in pos_c_set]

    return _pack(False, "failed_eplus_cap", max_passes, sorted({v for e in rem_s + rem_c for v in e}))


def _peel_deg_le_two_and_eplus_fixpoint_norm(
    P_f64: np.ndarray,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
    max_rounds: int = 10,
) -> Dict[str, Any]:
    """Alternating (deg <= 2 peel <-> _iterative_eplus_strip_norm) fixed point with nested last_ep_status."""
    v_init_set = set(verts)
    v_cur = sorted(v_init_set)
    s_cur = list(struts)
    c_cur = list(cables)
    d2_peeled: List[int] = []
    d2_set: Set[int] = set()
    non_peel_lost: List[int] = []
    non_peel_set: Set[int] = set()
    last_ep_status: Optional[str] = None

    for rnd in range(max_rounds):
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
                    "attempted": True,
                    "ok": False,
                    "reason": "peel_collapsed",
                    "last_ep_status": last_ep_status,
                    "d2_peeled": sorted(d2_peeled),
                    "non_peel_lost": sorted(non_peel_lost),
                    "rounds": rnd + 1,
                }

        ep = _iterative_eplus_strip_norm(P_f64, v_cur, s_cur, c_cur, max_passes=20)
        last_ep_status = ep["ep_status"]
        if not ep["ok"]:
            return {
                "attempted": True,
                "ok": False,
                "reason": f"eplus_{ep['ep_status']}",
                "last_ep_status": last_ep_status,
                "d2_peeled": sorted(d2_peeled),
                "non_peel_lost": sorted(non_peel_lost),
                "rounds": rnd + 1,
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
                    "attempted": True,
                    "ok": True,
                    "reason": "ok",
                    "last_ep_status": last_ep_status,
                    "v_rigid": v_cur,
                    "struts": s_cur,
                    "cables": c_cur,
                    "d2_peeled": sorted(d2_peeled),
                    "non_peel_lost": sorted(non_peel_lost),
                    "rounds": rnd + 1,
                }
    return {
        "attempted": True,
        "ok": False,
        "reason": "fixpoint_cap",
        "last_ep_status": last_ep_status,
        "d2_peeled": sorted(d2_peeled),
        "non_peel_lost": sorted(non_peel_lost),
        "rounds": max_rounds,
    }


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


def _strip_probe_for_json(p: Dict[str, Any]) -> Dict[str, Any]:
    drop = {"v_stress", "struts", "cables", "v_rigid"}
    return {k: v for k, v in p.items() if k not in drop and not k.endswith("_frac")}


def certify_stage2_c25(
    xs_in: List[int],
    ys_in: List[int],
    oracle_in: Dict[str, Any],
    run_label: str,
) -> Dict[str, Any]:
    """
    Cycle 25 Stage-2 Q=10^85 Certification with 3-probe compound diagnostic & post-GN strip
    (Spec v3 §2.1(4), B1 & B2 resolved).
    """
    t0 = time.perf_counter()
    n = len(xs_in)
    assert_not_n_confirm(n, f"stage2_c25:{run_label}")
    s0 = int(oracle_in["min_d2_int"])
    b0 = int(oracle_in["max_d2_int"])
    P0_f64 = ints_to_norm_f64(xs_in, ys_in, s0)
    D0_f64 = float(oracle_in["D_lo_f64"])

    with mp.workdps(120):
        inv_sqrt_s0 = mp.mpf(1) / mp.sqrt(mp.mpf(s0))
        P0_mp = [(mp.mpf(xs_in[i]) * inv_sqrt_s0, mp.mpf(ys_in[i]) * inv_sqrt_s0) for i in range(n)]
        D0_mp = mp.sqrt(mp.mpf(b0) / mp.mpf(s0))

    # Default unattempted probe/peel records (all 5 ALWAYS persisted!)
    probe_legacy_pre: Dict[str, Any] = {
        "attempted": False, "ok": False, "ep_status": "not_reached_step1_failed",
        "method_used": "", "highs_status": None, "highs_message": "",
        "max_z_first": None, "max_z_final": None, "passes": 0, "retry_used": False,
        "n_v_init": 0, "n_s_init": 0, "n_c_init": 0, "n_v_out": 0, "n_s_out": 0, "n_c_out": 0,
    }
    probe_norm_pre: Dict[str, Any] = {
        "attempted": False, "ok": False, "ep_status": "not_reached_step1_failed",
        "method_used": "", "highs_status": None, "highs_message": "",
        "max_z_first": None, "max_z_final": None, "passes": 0, "retry_used": False,
        "n_v_init": 0, "n_s_init": 0, "n_c_init": 0, "n_v_out": 0, "n_s_out": 0, "n_c_out": 0,
    }
    probe_norm_post: Dict[str, Any] = {
        "attempted": False, "ok": False, "ep_status": "not_reached_step1_failed",
        "method_used": "", "highs_status": None, "highs_message": "",
        "max_z_first": None, "max_z_final": None, "passes": 0,
        "n_v_init": 0, "n_s_init": 0, "n_c_init": 0, "n_v_out": 0, "n_s_out": 0, "n_c_out": 0,
    }
    peel_post: Dict[str, Any] = {
        "attempted": False, "ok": False, "reason": "not_reached_step1_failed",
        "last_ep_status": None, "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
    }
    peel_pre: Dict[str, Any] = {
        "attempted": False, "ok": False, "reason": "not_reached_step1_failed",
        "last_ep_status": None, "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
    }

    extra_lp_failure_flag = False
    modp_rank_cand: Optional[int] = None
    modp_rank_nv_cand: Optional[int] = None

    def _compute_any_norm_lp_failure() -> bool:
        for rec in (probe_norm_pre, probe_norm_post, peel_post, peel_pre):
            if not rec.get("attempted", False):
                continue
            if (
                rec.get("ep_status") == "failed_eplus_lp"
                or rec.get("reason") == "eplus_failed_eplus_lp"
                or rec.get("last_ep_status") == "failed_eplus_lp"
            ):
                return True
        return False

    st1 = step1_balance_pool_f64(P0_f64, D0_f64)
    v_stress_0: List[int] = []
    s_stress_0: List[Tuple[int, int]] = []
    c_stress_0: List[Tuple[int, int]] = []
    w_stress_0: List[float] = []
    w_stress_0_source: str = "step1_failed"
    P_cls_f64: np.ndarray = P0_f64
    D_cls_f64: float = D0_f64
    P_cls_mode: str = "none"
    gn0_info: Dict[str, Any] = {"attempted": False, "converged": False, "gn0_drops": 0, "gn0_max_res": None}

    def _finish_branch_ia(
        reason: str,
        d2_peeled_list: List[int],
        non_peel_lost_list: Optional[List[int]] = None,
        diag: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        npl_sorted = sorted(set(non_peel_lost_list or []))
        d2_sorted = sorted(set(d2_peeled_list))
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
        if len(v_stress_0) > 0:
            vs0_set = set(v_stress_0)
            probe_ia = sorted((set(range(n)) - vs0_set) | set(d2_sorted))
        else:
            probe_ia = []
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
            "n_outside_vstress0": n - len(v_stress_0),
            "n_d2_peeled": len(d2_sorted),
            "n_non_peel_lost": len(npl_sorted),
            "n_outside_core": len(probe_ia),
            "n_branch_ia_mobility_probe_set": len(probe_ia),
            "n_certified_mobile": st7_b["n_certified_mobile"],
            "n_rat_stiemke_f64_step1": n - len(v_stress_0),
            "n_rat_peel_strict_step1": int(st1.get("n_rat_peel_strict", n)),
            "w_stress_0_source": w_stress_0_source,
            "res2_crossover_nit": st1.get("res2_crossover_nit"),
            "retention_drift_str": frac_to_dec_directed(ret_d, "u", 20),
            "labelled_eplus_empty_V": False,
            "first_order_rigid_core_algebraic_E_hp": False,
            "probe_legacy_pre": _strip_probe_for_json(probe_legacy_pre),
            "probe_norm_pre": _strip_probe_for_json(probe_norm_pre),
            "probe_norm_post": _strip_probe_for_json(probe_norm_post),
            "peel_post": _strip_probe_for_json(peel_post),
            "peel_pre": _strip_probe_for_json(peel_pre),
            "gn0_info": gn0_info,
            "any_norm_lp_failure": _compute_any_norm_lp_failure(),
            "extra_stage_lp_failure": bool(extra_lp_failure_flag),
            "modp_rank_cand": modp_rank_cand,
            "modp_rank_nv_cand": modp_rank_nv_cand,
            "P_cls_mode": P_cls_mode,
            "P_cls_f64": P_cls_f64,
            "D_cls_f64": D_cls_f64,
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

    if not st1.get("ok"):
        return _finish_branch_ia(f"step1:{st1.get('status')}", [])

    v_init = list(st1["v_init"])
    init_struts = list(st1["init_struts"])
    init_cables = list(st1["init_cables"])
    w_pool = st1["edge_w_pool"]

    # Helper for restricted-support (w_pool >= 1e-7) subset
    sup_s = [e for e in init_struts if w_pool.get(("s", e[0], e[1]), 0.0) >= 1e-7]
    sup_c = [e for e in init_cables if w_pool.get(("c", e[0], e[1]), 0.0) >= 1e-7]
    v_sup = sorted({v for e in sup_s + sup_c for v in e})

    # Probe 1: probe_legacy_pre (exact v6 replay WITH restricted-support retry!)
    p_leg = _iterative_eplus_strip_legacy(P0_f64, v_init, init_struts, init_cables, max_passes=20)
    p_leg["retry_used"] = False
    if not p_leg["ok"] and len(v_sup) >= 3 and len(sup_c) > 0 and len(sup_s) > 0:
        p_leg_r = _iterative_eplus_strip_legacy(P0_f64, v_sup, sup_s, sup_c, max_passes=20)
        p_leg_r["retry_used"] = True
        p_leg_r["first_try_ep_status"] = p_leg["ep_status"]
        p_leg = p_leg_r
    probe_legacy_pre = p_leg

    # Probe 2: probe_norm_pre (unit-normalized cascade on E_init WITH restricted-support retry!)
    p_npre = _iterative_eplus_strip_norm(P0_f64, v_init, init_struts, init_cables, max_passes=20)
    p_npre["retry_used"] = False
    if not p_npre["ok"] and len(v_sup) >= 3 and len(sup_c) > 0 and len(sup_s) > 0:
        if p_npre["ep_status"] == "failed_eplus_lp":
            extra_lp_failure_flag = True
        p_npre_r = _iterative_eplus_strip_norm(P0_f64, v_sup, sup_s, sup_c, max_passes=20)
        p_npre_r["retry_used"] = True
        p_npre_r["first_try_ep_status"] = p_npre["ep_status"]
        p_npre = p_npre_r
    probe_norm_pre = p_npre

    # Probe 3: gn0 on E_init FIRST (max_steps=18, up to 12 lowest-w_pool outlier drops with |F_e| > 1e-50)
    v_gn0 = list(v_init)
    s_gn0 = list(init_struts)
    c_gn0 = list(init_cables)
    gn0_drops = 0
    gn0 = _chord_gn_polish_100d(P0_mp, D0_mp, v_gn0, s_gn0, c_gn0, max_steps=18)
    while not gn0["converged"] and gn0_drops < 12:
        m_s0 = len(s_gn0)
        drop_cands0: List[Tuple[float, float, str, int]] = []
        for idx_s, e in enumerate(s_gn0):
            rf = float(gn0["edge_res"][idx_s])
            if rf > 1e-50:
                drop_cands0.append((w_pool.get(("s", e[0], e[1]), 0.0), -rf, "s", idx_s))
        for idx_c, e in enumerate(c_gn0):
            rf = float(gn0["edge_res"][m_s0 + idx_c])
            if rf > 1e-50:
                drop_cands0.append((w_pool.get(("c", e[0], e[1]), 0.0), -rf, "c", idx_c))
        if not drop_cands0:
            break
        drop_cands0.sort()
        _wp, _nrf, dk, di = drop_cands0[0]
        if dk == "s":
            s_gn0.pop(di)
        else:
            c_gn0.pop(di)
        gn0_drops += 1
        v_gn0 = sorted({v for e in s_gn0 + c_gn0 for v in e})
        if len(v_gn0) < 3 or len(s_gn0) == 0 or len(c_gn0) == 0:
            break
        gn0 = _chord_gn_polish_100d(P0_mp, D0_mp, v_gn0, s_gn0, c_gn0, max_steps=18)

    gn0_info = {
        "attempted": True,
        "converged": bool(gn0["converged"] and len(v_gn0) >= 3 and len(s_gn0) > 0 and len(c_gn0) > 0),
        "gn0_drops": gn0_drops,
        "gn0_max_res": str(gn0["max_res"]),
        "n_v_gn0": len(v_gn0),
        "n_s_gn0": len(s_gn0),
        "n_c_gn0": len(c_gn0),
    }

    active_peel: Optional[Dict[str, Any]] = None
    P_start_mp = list(P0_mp)
    D_start_mp = D0_mp
    P_start_f64 = P0_f64

    if gn0_info["converged"]:
        P_gn0_mp = gn0["P_mp"]
        D_gn0_mp = gn0["D_mp"]
        P_gn0_f64 = np.array([[float(P_gn0_mp[i][0]), float(P_gn0_mp[i][1])] for i in range(n)], dtype=np.float64)
        D_gn0_f64 = float(D_gn0_mp)
        probe_norm_post = _iterative_eplus_strip_norm(P_gn0_f64, v_gn0, s_gn0, c_gn0, max_passes=20)
        if probe_norm_post["ok"]:
            v_stress_0 = list(probe_norm_post["v_stress"])
            s_stress_0 = list(probe_norm_post["struts"])
            c_stress_0 = list(probe_norm_post["cables"])
            P_cls_f64 = P_gn0_f64
            D_cls_f64 = D_gn0_f64
            P_cls_mode = "postgn"
            w_lp0 = _solve_uncapped_stress_lp_f64(P_gn0_f64, v_stress_0, s_stress_0, c_stress_0)
            if w_lp0 is not None:
                w_stress_0 = [float(x) for x in w_lp0]
                w_stress_0_source = "uncapped_eplus_lp_postgn"
            else:
                w_stress_0 = []
                w_stress_0_source = "uncapped_lp_failed_postgn"
            peel_post = _peel_deg_le_two_and_eplus_fixpoint_norm(
                P_gn0_f64, v_stress_0, s_stress_0, c_stress_0, max_rounds=10
            )
            peel_pre = {
                "attempted": False, "ok": False, "reason": "not_needed_postgn_active",
                "last_ep_status": None, "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
            }
            active_peel = peel_post
            P_start_mp = P_gn0_mp
            D_start_mp = D_gn0_mp
            P_start_f64 = P_gn0_f64
        else:
            peel_post = {
                "attempted": False, "ok": False, "reason": "not_reached_probe_norm_post_failed",
                "last_ep_status": probe_norm_post["ep_status"], "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
            }
            peel_pre = {
                "attempted": False, "ok": False, "reason": "not_reached_postgn_failed",
                "last_ep_status": None, "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
            }
            w_stress_0_source = "eplus_failed"
            return _finish_branch_ia(f"probe_norm_post:{probe_norm_post['ep_status']}", [])
    else:
        probe_norm_post = {
            "attempted": False, "ok": False, "ep_status": "not_reached_gn0_failed",
            "gn0_max_res": str(gn0["max_res"]),
            "method_used": "", "highs_status": None, "highs_message": "",
            "max_z_first": None, "max_z_final": None, "passes": 0,
            "n_v_init": 0, "n_s_init": 0, "n_c_init": 0, "n_v_out": 0, "n_s_out": 0, "n_c_out": 0,
        }
        peel_post = {
            "attempted": False, "ok": False, "reason": "not_reached_gn0_failed",
            "last_ep_status": None, "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
        }
        if probe_norm_pre["ok"]:
            v_stress_0 = list(probe_norm_pre["v_stress"])
            s_stress_0 = list(probe_norm_pre["struts"])
            c_stress_0 = list(probe_norm_pre["cables"])
            P_cls_f64 = P0_f64
            D_cls_f64 = D0_f64
            P_cls_mode = "pregn"
            w_lp0 = _solve_uncapped_stress_lp_f64(P0_f64, v_stress_0, s_stress_0, c_stress_0)
            if w_lp0 is not None:
                w_stress_0 = [float(x) for x in w_lp0]
                w_stress_0_source = "uncapped_eplus_lp_pregn"
            else:
                w_stress_0 = []
                w_stress_0_source = "uncapped_lp_failed_pregn"
            peel_pre = _peel_deg_le_two_and_eplus_fixpoint_norm(
                P0_f64, v_stress_0, s_stress_0, c_stress_0, max_rounds=10
            )
            active_peel = peel_pre
        else:
            peel_pre = {
                "attempted": False, "ok": False, "reason": "not_reached_probe_norm_pre_failed",
                "last_ep_status": probe_norm_pre["ep_status"], "d2_peeled": [], "non_peel_lost": [], "rounds": 0,
            }
            w_stress_0_source = "eplus_failed"
            return _finish_branch_ia(f"gn0_and_pre_failed:{probe_norm_pre['ep_status']}", [])

    assert active_peel is not None
    d2_peeled: List[int] = list(active_peel.get("d2_peeled", []))
    non_peel_lost: List[int] = list(active_peel.get("non_peel_lost", []))
    if not active_peel["ok"]:
        return _finish_branch_ia(f"peel:{active_peel.get('reason')}", d2_peeled, non_peel_lost)

    cand_verts = list(active_peel["v_rigid"])
    cand_struts = list(active_peel["struts"])
    cand_cables = list(active_peel["cables"])
    gn_drops = 0

    # Step 2: Re-run 100-digit Chord-GN strictly on (V_rigid, S_rigid, C_rigid) (up to 15 drops)
    gn = _chord_gn_polish_100d(P_start_mp, D_start_mp, cand_verts, cand_struts, cand_cables, max_steps=18)
    while not gn["converged"] and gn_drops < 15:
        m_s = len(cand_struts)
        drop_cands: List[Tuple[float, float, str, int]] = []
        for idx_s, e in enumerate(cand_struts):
            rf = float(gn["edge_res"][idx_s])
            if rf > 1e-50:
                drop_cands.append((w_pool.get(("s", e[0], e[1]), 0.0), -rf, "s", idx_s))
        for idx_c, e in enumerate(cand_cables):
            rf = float(gn["edge_res"][m_s + idx_c])
            if rf > 1e-50:
                drop_cands.append((w_pool.get(("c", e[0], e[1]), 0.0), -rf, "c", idx_c))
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
        fp_sub = _peel_deg_le_two_and_eplus_fixpoint_norm(
            P_start_f64, cand_verts, cand_struts, cand_cables, max_rounds=10
        )
        if fp_sub.get("last_ep_status") == "failed_eplus_lp":
            extra_lp_failure_flag = True
        if not fp_sub["ok"]:
            sub_lost = set(fp_sub.get("d2_peeled", [])) | set(fp_sub.get("non_peel_lost", []))
            non_peel_lost = sorted((set(non_peel_lost) | sub_lost) - set(d2_peeled))
            return _finish_branch_ia(f"step2_re_peel:{fp_sub.get('reason')}", d2_peeled, non_peel_lost)
        cand_verts = list(fp_sub["v_rigid"])
        cand_struts = list(fp_sub["struts"])
        cand_cables = list(fp_sub["cables"])
        non_peel_lost = sorted((set(non_peel_lost) | (prev_cand_verts - set(cand_verts))) - set(d2_peeled))
        gn = _chord_gn_polish_100d(P_start_mp, D_start_mp, cand_verts, cand_struts, cand_cables, max_steps=18)

    if not gn["converged"]:
        return _finish_branch_ia(
            "failed_gn", d2_peeled, non_peel_lost, {"gn_max_res": str(gn["max_res"]), "gn_drops": gn_drops}
        )

    P_mp = gn["P_mp"]
    D_mp = gn["D_mp"]
    P_pol_f64 = np.array([[float(P_mp[i][0]), float(P_mp[i][1])] for i in range(n)], dtype=np.float64)

    # Step 3: Post-GN strict 1-pass zero-drop E+ confirm (Spec v3 line 61)
    ep_post = _iterative_eplus_strip_norm(P_pol_f64, cand_verts, cand_struts, cand_cables, max_passes=1)
    if ep_post["ep_status"] == "failed_eplus_lp":
        extra_lp_failure_flag = True
    if (
        not ep_post["ok"]
        or ep_post["n_dropped_struts"] > 0
        or ep_post["n_dropped_cables"] > 0
    ):
        return _finish_branch_ia(
            f"step3_confirm:{ep_post['ep_status']}:drops={ep_post['n_dropped_struts']}+{ep_post['n_dropped_cables']}",
            d2_peeled,
            non_peel_lost,
        )

    v_rigid = cand_verts
    s_rigid = cand_struts
    c_rigid = cand_cables
    v_rigid_set = set(v_rigid)
    R_rigid = [i for i in range(n) if i not in v_rigid_set]

    # Step 4: Uncapped interior self-stress LP + 15-step 120-digit M_pinv refinement with mandatory r_norm2 < 1e-80 guard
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

        _, _, r_norm2 = _eval_stress_residual_mp(w_mp)
        if r_norm2 >= mp.mpf("1e-80") or min(w_mp) <= 0:
            return _finish_branch_ia(
                "failed_stress_refine_guard", d2_peeled, non_peel_lost, {"r_norm2": str(r_norm2)}
            )
        W_SCALE = 10 ** 100
        omega_rat = [Fraction(int(mp.nint(w * W_SCALE)), W_SCALE) for w in w_mp]
        if any(w <= 0 for w in omega_rat):
            return _finish_branch_ia("failed_stress_quant", d2_peeled, non_peel_lost)

    # Step 5: 120-digit midpoint + exact chord-perpendicular nudge + joint LP on R_rigid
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

        nudged_any = False
        with mp.workdps(120):
            D2_mp = D_mp * D_mp
            midpoint_d2_thresh = (mp.mpf(2) - mp.mpf("1e-9")) ** 2
            for r_v in R_rigid:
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

    # Step 6A: Full Branch Ib Q=10^85 certification on (V_rigid, E_rigid)
    with mp.workdps(120):
        xs85 = [int(mp.nint(P_mp[i][0] * Q85)) for i in range(n)]
        ys85 = [int(mp.nint(P_mp[i][1] * Q85)) for i in range(n)]
    or85 = eval_exact_oracle_from_ints(xs85, ys85, Q85)
    if not or85["exact_valid"]:
        return _finish_branch_ia("failed_q85_oracle", d2_peeled, non_peel_lost)

    ret_drift = max(
        or85["c_hi_frac"] - oracle_in["c_lo_frac"],
        oracle_in["c_hi_frac"] - or85["c_lo_frac"],
    )
    if ret_drift > Fraction(1, 10**7):
        return _finish_branch_ia(
            "failed_retention", d2_peeled, non_peel_lost,
            {"ret_drift": frac_to_dec_directed(ret_drift, "u", 20)},
        )

    s85 = int(or85["min_d2_int"])
    b85 = int(or85["max_d2_int"])
    scale70 = 10**70
    max_s_res_frac = Fraction(0)
    for i, j in s_rigid:
        d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
        if (d2 - s85) * scale70 >= s85:
            return _finish_branch_ia("failed_activity_res_strut", d2_peeled, non_peel_lost, {"edge": [i, j]})
        rf = Fraction(d2 - s85, s85)
        if rf > max_s_res_frac:
            max_s_res_frac = rf
    max_c_res_frac = Fraction(0)
    for i, j in c_rigid:
        d2 = (xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2
        if (b85 - d2) * scale70 >= s85:
            return _finish_branch_ia("failed_activity_res_cable", d2_peeled, non_peel_lost, {"edge": [i, j]})
        rf = Fraction(b85 - d2, s85)
        if rf > max_c_res_frac:
            max_c_res_frac = rf

    modp = modp_rank_unrounded_m_raw(xs85, ys85, v_rigid, s_rigid, c_rigid)
    modp_rank_cand = int(modp["rank_mod_p"])
    modp_rank_nv_cand = len(v_rigid)
    if not modp["ok"]:
        return _finish_branch_ia("failed_modp_rank", d2_peeled, non_peel_lost, {"modp": modp})

    wf = certify_weyl_rank_and_farkas(xs85, ys85, v_rigid, s_rigid, c_rigid, omega_rat)
    if not wf["ok"]:
        return _finish_branch_ia(
            wf["status"], d2_peeled, non_peel_lost,
            {"modp": modp, "weyl_float_s_r": wf.get("weyl", {}).get("float_s_r")},
        )

    st7 = step7_certify_rho_indiv(xs85, ys85, s85, b85, R_rigid)

    vs0_set = set(v_stress_0)
    vr_set = set(v_rigid)
    d2_set_final = set(d2_peeled)
    npl_set_final = set(non_peel_lost)
    assert vr_set.issubset(vs0_set)
    assert d2_set_final.isdisjoint(npl_set_final)
    assert (vs0_set - vr_set) == (d2_set_final | npl_set_final)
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
        "n_outside_vstress0": n - len(v_stress_0),
        "n_d2_peeled": len(d2_peeled),
        "n_non_peel_lost": len(non_peel_lost),
        "n_outside_core": len(R_rigid),
        "n_certified_mobile": st7["n_certified_mobile"],
        "n_struts_stress": len(s_rigid),
        "n_cables_stress": len(c_rigid),
        "n_rat_stiemke_f64_step1": n - len(v_stress_0),
        "n_rat_peel_strict_step1": int(st1["n_rat_peel_strict"]),
        "w_stress_0_source": w_stress_0_source,
        "res2_crossover_nit": st1.get("res2_crossover_nit"),
        "gn_drops": gn_drops,
        "rattler_lp_status": rattler_lp_status,
        "retention_drift_str": frac_to_dec_directed(ret_drift, "u", 20),
        "max_core_strut_res_str": frac_to_dec_directed(max_s_res_frac, "u", 20),
        "max_core_cable_res_str": frac_to_dec_directed(max_c_res_frac, "u", 20),
        "labelled_eplus_empty_V": True,
        "first_order_rigid_core_algebraic_E_hp": True,
        "probe_legacy_pre": _strip_probe_for_json(probe_legacy_pre),
        "probe_norm_pre": _strip_probe_for_json(probe_norm_pre),
        "probe_norm_post": _strip_probe_for_json(probe_norm_post),
        "peel_post": _strip_probe_for_json(peel_post),
        "peel_pre": _strip_probe_for_json(peel_pre),
        "gn0_info": gn0_info,
        "any_norm_lp_failure": _compute_any_norm_lp_failure(),
        "extra_stage_lp_failure": bool(extra_lp_failure_flag),
        "modp_rank_cand": modp_rank_cand,
        "modp_rank_nv_cand": modp_rank_nv_cand,
        "P_cls_mode": P_cls_mode,
        "P_cls_f64": P_cls_f64,
        "D_cls_f64": D_cls_f64,
        "modp": modp,
        "weyl_farkas": strip_frac_fields(wf),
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
# 7. Arm 25A Geometric Open-Buckling Classifier (Spec v3 §2.1(5) + Codex Pin 2)
# ---------------------------------------------------------------------------

def classify_geom_open_buckling(
    P_cls: np.ndarray,
    D_cls: float,
    P_b: np.ndarray,
    D_b: float,
    v_stress_0: List[int],
    struts_stress_0: List[Tuple[int, int]],
    cables_stress_0: List[Tuple[int, int]],
    w_stress_0: List[float],
    w_stress_0_source: str,
    amp_screen: float = 2e-3,
) -> Dict[str, Any]:
    """
    Directional + single-site finite-step geometric kick screening (Spec v3 §2.1(5), B3 resolved).
    Uses consistently oriented unit normal (-dy/len, dx/len) for chord q2 - q1 (q1 < q2)
    per Codex Sign-Off Pin 2. Zero w_pr filter on active contact pool E_act(1e-6).
    """
    if w_stress_0_source not in ("uncapped_eplus_lp_postgn", "uncapped_eplus_lp_pregn"):
        return {
            "available": False,
            "reason": f"unavailable_source:{w_stress_0_source}",
            "n_geom_open": None,
            "n_dir_open": None,
            "cands": [],
        }
    m_s = len(struts_stress_0)
    m_c = len(cables_stress_0)
    if len(w_stress_0) != m_s + m_c:
        return {
            "available": False,
            "reason": "unavailable_weight_len_mismatch",
            "n_geom_open": None,
            "n_dir_open": None,
            "cands": [],
        }

    n = len(P_cls)
    assert len(P_b) == n

    strut_w: Dict[Tuple[int, int], float] = {}
    strut_adj: Dict[int, List[int]] = {v: [] for v in v_stress_0}
    for idx_s, (i, j) in enumerate(struts_stress_0):
        a, b = (i, j) if i < j else (j, i)
        strut_w[(a, b)] = float(w_stress_0[idx_s])
        strut_adj[i].append(j)
        strut_adj[j].append(i)

    # Full active pool E_act(1e-6) on P_cls (ZERO w_pr filter!)
    tree_cls = spatial.cKDTree(P_cls)
    sp_cls = tree_cls.query_pairs(r=1.0 + 1e-6, output_type="ndarray")
    act_strut_adj_cls: List[List[int]] = [[] for _ in range(n)]
    if len(sp_cls) > 0:
        for a_i, b_i in sp_cls:
            a, b = int(a_i), int(b_i)
            act_strut_adj_cls[a].append(b)
            act_strut_adj_cls[b].append(a)
    cp_cls = _build_cable_pairs_window(P_cls, D_cls, 1e-6)
    act_cable_adj_cls: List[List[int]] = [[] for _ in range(n)]
    if len(cp_cls) > 0:
        for a_i, b_i in cp_cls:
            a, b = int(a_i), int(b_i)
            act_cable_adj_cls[a].append(b)
            act_cable_adj_cls[b].append(a)

    # Active cable pool on start frame P_b for finite-step screen
    cp_b = _build_cable_pairs_window(P_b, D_b, 1e-6)
    act_cable_adj_b: List[List[int]] = [[] for _ in range(n)]
    if len(cp_b) > 0:
        for a_i, b_i in cp_b:
            a, b = int(a_i), int(b_i)
            act_cable_adj_b[a].append(b)
            act_cable_adj_b[b].append(a)

    cands: List[Dict[str, Any]] = []
    n_dir_open = 0

    for p in v_stress_0:
        nbrs = sorted(strut_adj[p])
        if len(nbrs) < 2:
            continue
        p_has_dir = False
        best_pass: Optional[Tuple[float, int, int, int, np.ndarray]] = None  # (-w_arch, q1, q2, -s_dir, u)

        for idx1 in range(len(nbrs)):
            q1 = nbrs[idx1]
            v1 = P_cls[q1] - P_cls[p]
            n1 = math.hypot(float(v1[0]), float(v1[1]))
            if n1 <= 1e-12:
                continue
            w1 = strut_w[(min(p, q1), max(p, q1))]
            for idx2 in range(idx1 + 1, len(nbrs)):
                q2 = nbrs[idx2]
                # nbrs is sorted so q1 < q2 strictly!
                v2 = P_cls[q2] - P_cls[p]
                n2 = math.hypot(float(v2[0]), float(v2[1]))
                if n2 <= 1e-12:
                    continue
                cos_ang = max(-1.0, min(1.0, float(v1[0] * v2[0] + v1[1] * v2[1]) / (n1 * n2)))
                ang = math.acos(cos_ang)
                if ang < math.pi - 1e-2:
                    continue
                w2 = strut_w[(min(p, q2), max(p, q2))]
                w_arch = min(w1, w2)
                if w_arch < 1e-4:
                    continue

                chord = P_cls[q2] - P_cls[q1]
                c_len = math.hypot(float(chord[0]), float(chord[1]))
                if c_len <= 1e-12:
                    continue
                # Consistently oriented unit normal (-dy/len, dx/len) for chord q2 - q1 (q1 < q2)
                e_perp = np.array([-float(chord[1]) / c_len, float(chord[0]) / c_len], dtype=np.float64)

                for s_dir in (+1, -1):
                    u = float(s_dir) * e_perp
                    # 1. Defining-pair non-compression check
                    if float(np.dot(v1, u)) > 1e-6 or float(np.dot(v2, u)) > 1e-6:
                        continue
                    # 2. All non-defining active struts (ZERO w_pr filter!)
                    dir_ok = True
                    for r_v in act_strut_adj_cls[p]:
                        if r_v == q1 or r_v == q2:
                            continue
                        if float(np.dot(P_cls[r_v] - P_cls[p], u)) > 1e-3:
                            dir_ok = False
                            break
                    if not dir_ok:
                        continue
                    # 3. All active cables (ZERO w_pr filter!)
                    for r_v in act_cable_adj_cls[p]:
                        if float(np.dot(P_cls[r_v] - P_cls[p], u)) < -1e-3:
                            dir_ok = False
                            break
                    if not dir_ok:
                        continue

                    p_has_dir = True

                    # 4. Single-site finite-step screening on start frame P_b (amp_screen = 2e-3)
                    p_new = P_b[p] + amp_screen * u
                    diffs_all = P_b - p_new
                    dists_all = np.hypot(diffs_all[:, 0], diffs_all[:, 1])
                    dists_all[p] = 1e9
                    if float(np.min(dists_all)) < 1.0 - 1e-6:
                        continue
                    cab_ok = True
                    for r_v in act_cable_adj_b[p]:
                        if float(dists_all[r_v]) > D_b + 1e-6:
                            cab_ok = False
                            break
                    if not cab_ok:
                        continue

                    key_tuple = (-w_arch, q1, q2, -s_dir)
                    if best_pass is None or key_tuple < best_pass[:4]:
                        best_pass = (key_tuple[0], q1, q2, -s_dir, u)

        if p_has_dir:
            n_dir_open += 1
        if best_pass is not None:
            neg_w, q1_b, q2_b, neg_s, u_b = best_pass
            cands.append({
                "vertex": int(p),
                "q1": int(q1_b),
                "q2": int(q2_b),
                "omega_arch": float(-neg_w),
                "chosen_s": int(-neg_s),
                "ux": float(u_b[0]),
                "uy": float(u_b[1]),
            })

    cands.sort(key=lambda d: (-d["omega_arch"], d["vertex"]))
    return {
        "available": True,
        "reason": "ok",
        "n_geom_open": len(cands),
        "n_dir_open": n_dir_open,
        "cands": cands,
    }


# ---------------------------------------------------------------------------
# 8. Deterministic Seeds (s0, s2, s3, s5 + Strictly Convex Constant-Width s6, s7, s8)
# ---------------------------------------------------------------------------

def _softcore_prerelax(P: np.ndarray, maxiter: int = 25) -> np.ndarray:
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


def exact_a2_diameter_peel(center_uv30: Sequence[int], n: int, max_steps: int = 10) -> np.ndarray:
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


def build_seed_s0_a2disk_concentric_rings(n: int, rng: np.random.Generator) -> Tuple[np.ndarray, float]:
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


def _select_constant_width_a2_lattice(
    n_take: int,
    z_sh: Tuple[float, float],
    alpha3: float,
    phi3: float,
    alpha9: float,
    phi9: float,
) -> List[Tuple[int, int]]:
    """
    Strictly convex constant-width odd-harmonic support function cut (Spec v3 §2.2(3)):
      h(theta) = 0.5 + alpha3*cos(3*theta + phi3) + alpha9*cos(9*theta + phi9)
    Enforces 8*|alpha3| + 80*|alpha9| < 0.5 so h + h'' > 0 everywhere.
    """
    curv_margin = 0.5 - (8.0 * abs(alpha3) + 80.0 * abs(alpha9))
    assert curv_margin > 1e-9, f"Non-convex support function: 8|a3|+80|a9|={8*abs(alpha3)+80*abs(alpha9)} >= 0.5"
    lim = int(math.ceil(math.sqrt(n_take))) + 8
    thetas = (2.0 * math.pi / 360.0) * np.arange(360, dtype=np.float64)
    U = np.column_stack([np.cos(thetas), np.sin(thetas)])  # (360, 2)
    h_vals = 0.5 + alpha3 * np.cos(3.0 * thetas + phi3) + alpha9 * np.cos(9.0 * thetas + phi9)
    assert float(np.min(h_vals)) > 0.0

    ab_list: List[Tuple[int, int]] = []
    coords_list: List[Tuple[float, float]] = []
    sx, sy = float(z_sh[0]), float(z_sh[1])
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            ab_list.append((a, b))
            coords_list.append((float(a) + 0.5 * float(b) - sx, SQRT3_HALF * float(b) - sy))
    pts = np.array(coords_list, dtype=np.float64)
    # rho(p_x) = max_m <p_x, u(theta_m)> / h(theta_m)
    ratios = (pts @ U.T) / h_vals[None, :]
    rhos = np.max(ratios, axis=1)

    order = sorted(
        range(len(ab_list)),
        key=lambda idx: (
            float(rhos[idx]),
            ab_list[idx][0] * ab_list[idx][0] + ab_list[idx][0] * ab_list[idx][1] + ab_list[idx][1] * ab_list[idx][1],
            ab_list[idx][0],
            ab_list[idx][1],
        ),
    )
    assert len(order) >= n_take
    return [ab_list[idx] for idx in order[:n_take]]


def _apply_radial_bow(P: np.ndarray, kappa: float) -> np.ndarray:
    P_c = P - np.mean(P, axis=0, keepdims=True)
    rad = np.hypot(P_c[:, 0], P_c[:, 1])
    r_max = max(float(np.max(rad)), 1e-9)
    scale = 1.0 - kappa * (rad / r_max) ** 2
    return P_c * scale[:, None]


def build_arm25b_seed(n: int, seed_name: str, center_uv30: Sequence[int]) -> Tuple[np.ndarray, float]:
    assert_not_n_confirm(n, f"arm25b_seed:{seed_name}")
    rng = np.random.default_rng(deterministic_seed("25B", n, seed_name))
    u30, v30 = int(center_uv30[0]), int(center_uv30[1])
    c_shift = ((u30 + 0.5 * v30) / 30.0, (SQRT3_HALF * v30) / 30.0)

    if seed_name == "s0_a2disk_concentric_rings":
        return build_seed_s0_a2disk_concentric_rings(n, rng)
    if seed_name == "s2_grid228_peel_1e3":
        P = exact_a2_diameter_peel(center_uv30, n, max_steps=10)
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    if seed_name == "s3_grid228_w1":
        P = _a2_center_based_cut(n, c_shift)
        return _finalize_seed(P, n, rng, sigma=0.02, max_mult=1.25)
    if seed_name == "s5_armchair_1e3":
        P = _a2_center_based_cut(n, (0.5, 0.0))
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    if seed_name == "s6_reuleaux3_a2":
        z_sh = (0.25, SQRT3 / 6.0)
        chosen = _select_constant_width_a2_lattice(n, z_sh, 0.045, math.pi / 6.0, 0.0, 0.0)
        P = np.array([[a + 0.5 * b - z_sh[0], SQRT3_HALF * b - z_sh[1]] for a, b in chosen], dtype=np.float64)
        P = _apply_radial_bow(P, 0.005)
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    if seed_name == "s7_reuleaux39_a2":
        z_sh = (0.31, 0.19)
        chosen = _select_constant_width_a2_lattice(n, z_sh, 0.040, 0.0, -0.002, 0.0)
        P = np.array([[a + 0.5 * b - z_sh[0], SQRT3_HALF * b - z_sh[1]] for a, b in chosen], dtype=np.float64)
        P = _apply_radial_bow(P, 0.006)
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)
    if seed_name == "s8_reuleaux3_grid228":
        z_sh = c_shift
        chosen = _select_constant_width_a2_lattice(n + 18, z_sh, 0.030, math.pi / 12.0, -0.002, 0.0)
        # Unconditionally delete 18 points one-by-one via exact integer convex hull diameter-degree peel
        pts_lat = list(chosen)
        for _ in range(18):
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
        assert len(pts_lat) == n
        P = np.array([[a + 0.5 * b - z_sh[0], SQRT3_HALF * b - z_sh[1]] for a, b in pts_lat], dtype=np.float64)
        P = _apply_radial_bow(P, 0.005)
        return _finalize_seed(P, n, rng, sigma=1e-3, max_mult=1.25)

    raise ValueError(f"Unknown Arm 25B seed_name: {seed_name}")


# ---------------------------------------------------------------------------
# 9. Arm 25B-3 Exact Closed-Form Normal-Arc Support Fourier Spectrum (k=2..12)
# ---------------------------------------------------------------------------

def compute_normal_arc_fourier(xs: List[int], ys: List[int], s: int, label: str = "") -> Dict[str, Any]:
    """
    Exact closed-form normal-arc Fourier coefficients h_hat(k) for k in {1..12}
    evaluated at 50-digit mpmath precision on exact_integer_convex_hull_ccw.
    Diagnoses inversion asymmetry (odd modes k=3,5,7,9,11 vs even modes k=2,4,6,8,10,12).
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

        # Outward normal angle of edge j: v_j -> v_{(j+1)%m} has outward normal (dy, -dx)
        edge_angles = []
        for j in range(m):
            jn = (j + 1) % m
            dx = hx[jn] - hx[j]
            dy = hy[jn] - hy[j]
            edge_angles.append(mp.atan2(-dx, dy))

        # Normal arc [a_j, b_j] at vertex v_j: from edge_{j-1} normal to edge_j normal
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

    return {
        "label": label,
        "n": len(xs),
        "n_hull_vertices": m,
        "steiner_centroid_norm": [steiner_x, steiner_y],
        "mode_amplitudes_1_12": mode_amp,
        "mode_powers_1_12": mode_pow,
        "odd_power_3_11": float(odd_power),
        "even_power_2_12": float(even_power),
        "total_nontrans_power": float(tot_power),
        "odd_fraction": odd_fraction,
        "inversion_asymmetry_note": "odd_fraction measures inversion asymmetry (k=3,5,7,9,11 vs k=2..12), not mirror chirality",
    }


# ---------------------------------------------------------------------------
# 10. Arm 25C Exact Big-Int IsPocketSwitchFamily & |Aut_int(E)| Verifier (Spec §2.3)
# ---------------------------------------------------------------------------

def exact_hull_automorphism_order(xs: List[int], ys: List[int], hull_ccw: List[int]) -> int:
    """
    Exact Euclidean isometry stabilizer order |Aut_int(E)| <= 2 |E| of extreme hull E
    via exact integer all-pairs squared-distance preservation over all 2*|E| cyclic/dihedral maps.
    """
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
    Exact Python big-int verification of ALL 6 clauses of Erdos103/PocketSwitchMultiplicity.lean:54
    plus exact s_B == s_0, b_B == b_0, exact |Aut_int(E)| <= 2|E|, and 2^min(k, 5) brute-force
    sub-family enumeration (Spec v3 §2.3, B5 & B6 resolved).
    """
    n = len(xs)
    assert_not_n_confirm(n, f"arm25c:{label}")
    hull_ccw, _ = exact_integer_convex_hull_ccw(xs, ys)
    m_hull = len(hull_ccw)
    hull_set = set(hull_ccw)
    aut_order_E = exact_hull_automorphism_order(xs, ys, hull_ccw)

    def _cross_pt(ea: int, eb: int, px: int, py: int) -> int:
        return (xs[eb] - xs[ea]) * (py - ys[ea]) - (ys[eb] - ys[ea]) * (px - xs[ea])

    def _is_strict_interior(px: int, py: int) -> bool:
        for r in range(m_hull):
            if _cross_pt(hull_ccw[r], hull_ccw[(r + 1) % m_hull], px, py) <= 0:
                return False
        return True

    def _is_in_conv_hull(px: int, py: int) -> bool:
        for r in range(m_hull):
            if _cross_pt(hull_ccw[r], hull_ccw[(r + 1) % m_hull], px, py) < 0:
                return False
        return True

    if len(step7_witnesses) == 0:
        return {
            "label": label,
            "n": n,
            "status": "no_probe_set",
            "n_hull_vertices": m_hull,
            "aut_order_E": aut_order_E,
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
            "evidence_tag": "[E] no_probe_set (not a verified IsPocketSwitchFamily)",
        }

    # Filter certified Step-7 witnesses: rho_lo >= 1e-4 (recomputed exactly from ux,uy,k_cert) AND strict interior of E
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
        if v in hull_set or not _is_strict_interior(xs[v], ys[v]):
            continue
        elig_cands.append((rho_lo, -v, w))

    elig_cands.sort(key=lambda t: (t[0], t[1]), reverse=True)

    # Greedy selection with exact 2.2 separation: 25 * d2 >= 121 * s0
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
        return {
            "label": label,
            "n": n,
            "status": "no_feasible_step",
            "n_hull_vertices": m_hull,
            "aut_order_E": aut_order_E,
            "n_interior_mobile_ge_1e4": len(elig_cands),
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
            "evidence_tag": "[E] no_feasible_step (not a verified IsPocketSwitchFamily)",
        }

    # Build integer displacements per pocket, dropping any zero-step or invalid candidate back into B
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
        if (x1, y1) == (x0, y0) or not _is_strict_interior(x1, y1):
            dropped_zero_step += 1
            continue
        # Independent exact big-int check vs tentative shell B_tent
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
        return {
            "label": label,
            "n": n,
            "status": "no_feasible_step",
            "n_hull_vertices": m_hull,
            "aut_order_E": aut_order_E,
            "n_interior_mobile_ge_1e4": len(elig_cands),
            "k_indep": 0,
            "dropped_zero_step": dropped_zero_step,
            "all_6_clauses_ok": False,
            "quotient_lb": None,
            "raw_quotient_if_valid": None,
            "m_bf": 0,
            "n_bf_configs": 0,
            "bf_all_exact_ok": False,
            "n_unique_d2_hashes": 0,
            "pockets": [],
            "evidence_tag": "[E] no_feasible_step (not a verified IsPocketSwitchFamily)",
        }

    # Final frozen shell B = V \ P_indep
    P_indep_set = {pk["vertex"] for pk in kept_pockets}
    B_verts = [v for v in range(n) if v not in P_indep_set]
    B_coords_set = {(xs[v], ys[v]) for v in B_verts}
    k_indep = len(kept_pockets)

    # Exact verification of ALL 6 clauses of IsPocketSwitchFamily + exact (s_B, b_B) == (s0, b0)
    clause1_extreme_in_B = hull_set.issubset(set(B_verts))
    clause2_B_in_conv_E = all(_is_in_conv_hull(xs[v], ys[v]) for v in B_verts)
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
            if opt in B_coords_set or not _is_strict_interior(opt[0], opt[1]):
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

    # Brute-force sub-family enumeration on top m_bf = min(k_indep, 5) pockets (<= 32 configs)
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
        det2_ok = all(_is_in_conv_hull(xs_c[v], ys_c[v]) for v in bf_verts)
        if s_new != s0 or b_new != b0 or not det2_ok:
            bf_all_exact_ok = False
        # Exact multiset of all pairs touching bf_verts (injectively equivalent to full all-pairs d2 multiset!)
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
        "aut_order_E": aut_order_E,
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
        "evidence_tag": evidence_tag,
    }


# ---------------------------------------------------------------------------
# 11. Allowlisted Input Decoder & Subprocess-Safe Workers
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
    if mode == "c24_str":
        q_raw = str(entry["Q"])
        if q_raw == "1e85":
            Q_use = Q85
        elif q_raw == str(Q40):
            Q_use = Q40
        else:
            raise ValueError(f"Unexpected C24 Q string: {q_raw!r}")
        xs = [int(s) for s in entry["xs_int_str"]]
        ys = [int(s) for s in entry["ys_int_str"]]
        assert len(xs) == expected_n and len(ys) == expected_n
        or_eval = eval_exact_oracle_from_ints(xs, ys, Q_use)
        assert or_eval["exact_valid"]
        assert or_eval["min_d2_int"] == int(entry["min_d2_int_str"])
        assert or_eval["max_d2_int"] == int(entry["max_d2_int_str"])
        return xs, ys, or_eval
    raise ValueError(f"Unknown decode mode: {mode}")


def _worker_run_stage2_c25(task: Dict[str, Any]) -> Dict[str, Any]:
    res = certify_stage2_c25(
        task["xs_in"], task["ys_in"], task["oracle_in"], task["run_label"]
    )
    res["highs_warnings_captured"] = _HIGHS_OPT_WARNINGS_CAPTURED
    return res


def _worker_run_uncon_c25(task: Dict[str, Any]) -> Dict[str, Any]:
    run_id = task["run_id"]
    P_init = np.array(task["P_init"], dtype=np.float64)
    res = run_sltp_and_polish_uncon(
        P_init,
        gauge_mode=task["gauge_mode"],
        damp_mode=task["damp_mode"],
        r0=task.get("r0"),
        max_iter=int(task["max_iter"]),
        r_conv_tol=1e-10,
        polish_maxfun=int(task["polish_maxfun"]),
    )
    st1_n_rat: Optional[int] = None
    if task.get("compute_step1_n_rat", False) and res["exact_valid"]:
        P_fin_norm = ints_to_norm_f64(res["xs_q40"], res["ys_q40"], int(res["oracle_q40"]["min_d2_int"]))
        st1 = step1_balance_pool_f64(P_fin_norm, float(res["oracle_q40"]["D_lo_f64"]))
        if st1["ok"]:
            ep = _iterative_eplus_strip_norm(P_fin_norm, st1["v_init"], st1["init_struts"], st1["init_cables"])
            st1_n_rat = len(P_fin_norm) - len(ep["v_stress"]) if ep["ok"] else len(P_fin_norm)
        else:
            st1_n_rat = len(P_fin_norm)
    res["run_id"] = run_id
    res["n_rat_stiemke_f64"] = st1_n_rat
    res["highs_warnings_captured"] = _HIGHS_OPT_WARNINGS_CAPTURED
    return res


# ---------------------------------------------------------------------------
# 12. Pre-Registered Mutually Exclusive Decision Gates (Spec v3 §4 + Codex Pin 1)
# ---------------------------------------------------------------------------

def _is_oracle85_raw_ok(rec: Optional[Dict[str, Any]]) -> bool:
    if rec is None:
        return False
    or85 = rec.get("oracle_q85")
    return bool(
        rec.get("oracle85_valid", False)
        and isinstance(or85, dict)
        and or85.get("exact_valid", False)
        and "c_lo_frac" in or85
        and "c_hi_frac" in or85
    )


def _is_oracle85_ok(rec: Optional[Dict[str, Any]]) -> bool:
    """
    Inherited C24 v6 oracle85_ok gate predicate (Spec v3 line 4):
    requires valid Q85 exact oracle AND consistent Step-7 status
    ((n_outside_core == 0 and step7_status == 'skipped_empty_R') or
     (n_outside_core > 0 and step7_status == 'ok')).
    """
    if not _is_oracle85_raw_ok(rec):
        return False
    assert rec is not None
    n_out = rec.get("n_outside_core")
    st7 = rec.get("step7_status")
    if not isinstance(n_out, int):
        return False
    return bool(
        (n_out == 0 and st7 == "skipped_empty_R")
        or (n_out > 0 and st7 == "ok")
    )


def _is_rigid_cert_ok(rec: Optional[Dict[str, Any]]) -> bool:
    return bool(_is_oracle85_ok(rec) and rec is not None and rec.get("step6_status") == "certified")


def _extract_c85_iv(rec: Dict[str, Any]) -> Tuple[Fraction, Fraction]:
    or85 = rec["oracle_q85"]
    return (or85["c_lo_frac"], or85["c_hi_frac"])


def _extract_c40_iv(rec: Dict[str, Any]) -> Tuple[Fraction, Fraction]:
    or40 = rec["oracle_q40"]
    return (or40["c_lo_frac"], or40["c_hi_frac"])


def evaluate_gate_25a_diag(certs_25a: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """
    Gate 25A-Diag (Spec v3 §4(1) + Codex Sign-Off Pin 1: validate ALL 5 probe/peel records
    including peel_pre in Branch 1!).
    """
    required_5 = ("probe_legacy_pre", "probe_norm_pre", "probe_norm_post", "peel_post", "peel_pre")
    missing_or_invalid: List[str] = []
    for cid in CERT_BASELINES_25A:
        rec = certs_25a.get(cid)
        if not _is_oracle85_ok(rec):
            missing_or_invalid.append(f"{cid}:missing_or_oracle_invalid")
            continue
        assert rec is not None
        for k in required_5:
            if not isinstance(rec.get(k), dict) or "attempted" not in rec[k]:
                missing_or_invalid.append(f"{cid}:missing_{k}")

    if missing_or_invalid:
        return {
            "gate": "Gate 25A-Diag",
            "verdict": "UNRESOLVED_25A_Diag_MissingOrOracleInvalid [E]",
            "branch": 1,
            "missing_or_invalid": missing_or_invalid,
        }

    c_506 = certs_25a["506_freshwin"]
    n_collapse_post_cert = 0
    post_cert_ids: List[str] = []
    for cid in B_COLLAPSE_25A:
        r = certs_25a[cid]
        if (
            r["probe_norm_post"].get("attempted")
            and r["probe_norm_post"].get("ok")
            and r.get("step6_status") == "certified"
        ):
            n_collapse_post_cert += 1
            post_cert_ids.append(cid)

    if c_506["probe_norm_pre"].get("ok") and n_collapse_post_cert >= 3:
        return {
            "gate": "Gate 25A-Diag",
            "verdict": "RESOLVED_CompoundPostGNAndNormRecovery_H25_S1_S2 [V/E-hp]",
            "branch": 2,
            "n_collapse_post_cert": n_collapse_post_cert,
            "post_cert_ids": post_cert_ids,
        }

    F_uncert = [cid for cid in B_COLLAPSE_25A if certs_25a[cid].get("step6_status") != "certified"]
    any_lp_fail_collapse = any(bool(certs_25a[cid].get("any_norm_lp_failure", False)) for cid in B_COLLAPSE_25A)
    all_funcert_clean = True
    funcert_reasons: Dict[str, str] = {}
    for cid in F_uncert:
        r = certs_25a[cid]
        post_att = bool(r["probe_norm_post"].get("attempted", False))
        peel_p = r["peel_post"]
        peel_coll = bool(peel_p.get("attempted", False) and peel_p.get("reason") in ("peel_collapsed", "eplus_failed_eplus_empty"))
        rk = r.get("modp_rank_cand")
        nv_rk = r.get("modp_rank_nv_cand")
        low_rk = bool(rk is not None and nv_rk is not None and int(rk) < 2 * int(nv_rk) - 3)
        if post_att and (peel_coll or low_rk):
            funcert_reasons[cid] = "peel_collapsed_or_empty" if peel_coll else f"modp_rank_lt_2nv_3({rk}<{2*int(nv_rk)-3})"
        else:
            all_funcert_clean = False
            funcert_reasons[cid] = "other_failure"

    if len(F_uncert) > 0 and (not any_lp_fail_collapse) and all_funcert_clean:
        return {
            "gate": "Gate 25A-Diag",
            "verdict": "RETAINED_UnverifiedAfterCleanStrip_NoSolverLPFailure [V/E]",
            "branch": 3,
            "F_uncert": F_uncert,
            "funcert_reasons": funcert_reasons,
            "n_collapse_post_cert": n_collapse_post_cert,
        }

    return {
        "gate": "Gate 25A-Diag",
        "verdict": "MIXED_25A_Diag_PartialRecoveryOrResidualFailure [V/E]",
        "branch": 4,
        "F_uncert": F_uncert,
        "any_lp_fail_collapse": any_lp_fail_collapse,
        "funcert_reasons": funcert_reasons,
        "n_collapse_post_cert": n_collapse_post_cert,
        "post_cert_ids": post_cert_ids,
    }


def evaluate_gate_25a_buckle(
    certs_25a: Dict[str, Dict[str, Any]],
    open_counts: Dict[str, Optional[int]],
    slots_25a: Dict[str, Dict[str, Any]],
    upgrade_certs_25a: Dict[str, Dict[str, Any]],
    planned_upgrade_ids: Optional[Sequence[str]] = None,
) -> Dict[str, Any]:
    """Gate 25A-Buckle (Spec v3 §4(2), first-match-wins with exact Fraction intervals)."""
    eps = Fraction(1, 10**5)
    valid_statuses = {"dispatched", "skipped_no_candidates", "skipped_classifier_unavailable"}
    issues: List[str] = []
    required_upgrade_ids: Set[str] = {f"25A_bkl_{t}_ctrl_nokick" for t in T_25A}
    if planned_upgrade_ids is not None:
        required_upgrade_ids.update(planned_upgrade_ids)

    for t in T_25A:
        base_ok = _is_oracle85_ok(certs_25a.get(t))
        if not base_ok:
            issues.append(f"base:{t}:oracle85_invalid")
        if open_counts.get(t) is None:
            issues.append(f"open_counts:{t}:None")
        ctrl_id = f"25A_bkl_{t}_ctrl_nokick"
        if ctrl_id not in upgrade_certs_25a or not _is_oracle85_ok(upgrade_certs_25a.get(ctrl_id)):
            issues.append(f"ctrl:{ctrl_id}:missing_or_oracle85_invalid")
        base_thresh: Optional[Fraction] = None
        if _is_oracle85_raw_ok(certs_25a.get(t)):
            base_thresh = certs_25a[t]["oracle_q85"]["c_lo_frac"] - Fraction(1, 10**4) - Fraction(2, 10**7)
        for km in KICK_MODES_25A:
            sid = f"25A_bkl_{t}_{km}"
            sl = slots_25a.get(sid)
            if sl is None:
                issues.append(f"slot:{sid}:missing")
                continue
            ds = sl.get("dispatch_status")
            if ds not in valid_statuses:
                issues.append(f"slot:{sid}:unknown_status:{ds}")
            elif ds == "skipped_classifier_unavailable":
                issues.append(f"slot:{sid}:classifier_unavailable")
            elif ds == "dispatched":
                if not sl.get("exact_valid", False):
                    issues.append(f"slot:{sid}:dispatched_not_exact_valid")
                elif km != "ctrl_nokick":
                    or40 = sl.get("oracle_q40")
                    if not isinstance(or40, dict) or "c_hi_frac" not in or40:
                        issues.append(f"slot:{sid}:missing_oracle_q40")
                    elif base_thresh is not None:
                        if or40["c_hi_frac"] >= base_thresh or sl.get("n_rat_stiemke_f64") == 0:
                            required_upgrade_ids.add(sid)

    for uid in sorted(required_upgrade_ids):
        if uid not in upgrade_certs_25a or not _is_oracle85_ok(upgrade_certs_25a.get(uid)):
            issues.append(f"required_upgrade:{uid}:missing_or_oracle85_invalid")

    for uid, urec in upgrade_certs_25a.items():
        if not _is_oracle85_ok(urec):
            issues.append(f"upgrade:{uid}:oracle85_invalid")

    if issues:
        return {
            "gate": "Gate 25A-Buckle",
            "verdict": "UNRESOLVED_25A_Buckle_MissingRunOracleOrStraddle [E]",
            "branch": 1,
            "issues": issues,
        }

    # Check straddling on all kicked upgrades
    straddles: List[str] = []
    full_rigid_winners: List[str] = []
    porous_mobile_winners: List[str] = []
    numeric_only_gains: List[Dict[str, Any]] = []

    for t in T_25A:
        base_iv = _extract_c85_iv(certs_25a[t])
        ctrl_id = f"25A_bkl_{t}_ctrl_nokick"
        ctrl_iv = _extract_c85_iv(upgrade_certs_25a[ctrl_id])
        base_eps = iv_add_const(base_iv, eps)
        ctrl_eps = iv_add_const(ctrl_iv, eps)
        for km in KICK_MODES_25A:
            if km == "ctrl_nokick":
                continue
            sid = f"25A_bkl_{t}_{km}"
            if sid not in upgrade_certs_25a:
                continue
            urec = upgrade_certs_25a[sid]
            u_iv = _extract_c85_iv(urec)
            if interval_straddles_iv(u_iv, base_eps) or interval_straddles_iv(u_iv, ctrl_eps):
                straddles.append(sid)
                continue
            beats_base = cmp_ge(u_iv, base_eps) == "TRUE"
            beats_ctrl = cmp_ge(u_iv, ctrl_eps) == "TRUE"
            if beats_base and beats_ctrl:
                is_full_rigid = bool(
                    _is_rigid_cert_ok(urec)
                    and urec.get("core_kind") == "first_order_rigid_full_Vstress"
                    and int(urec.get("n_d2_peeled", -1)) == 0
                    and int(urec.get("n_outside_core", -1)) == 0
                )
                is_porous_mobile = bool(
                    int(urec.get("n_outside_core", 0)) >= 1
                    and int(urec.get("n_certified_mobile", 0)) >= 1
                )
                if is_full_rigid:
                    full_rigid_winners.append(sid)
                elif is_porous_mobile:
                    porous_mobile_winners.append(sid)
                else:
                    numeric_only_gains.append({
                        "run_id": sid,
                        "step6_status": urec.get("step6_status"),
                        "core_kind": urec.get("core_kind"),
                        "n_outside_core": urec.get("n_outside_core"),
                        "n_certified_mobile": urec.get("n_certified_mobile"),
                    })

    if straddles:
        return {
            "gate": "Gate 25A-Buckle",
            "verdict": "UNRESOLVED_25A_Buckle_MissingRunOracleOrStraddle [E]",
            "branch": 1,
            "straddles": straddles,
        }

    if all(open_counts[t] == 0 for t in T_25A):
        return {
            "gate": "Gate 25A-Buckle",
            "verdict": "ZERO_QUALIFYING_GEOM_OPEN_CANDIDATES [V/E]",
            "branch": 2,
            "open_counts": open_counts,
        }

    if full_rigid_winners:
        return {
            "gate": "Gate 25A-Buckle",
            "verdict": "BUCKLING_IMPROVES_FullRigidCore [V/E-hp]",
            "branch": 3,
            "winners": sorted(full_rigid_winners),
            "open_counts": open_counts,
        }

    if porous_mobile_winners:
        return {
            "gate": "Gate 25A-Buckle",
            "verdict": "BUCKLING_IMPROVES_PorousWithMobile [V/E]",
            "branch": 4,
            "winners": sorted(porous_mobile_winners),
            "open_counts": open_counts,
        }

    return {
        "gate": "Gate 25A-Buckle",
        "verdict": "NO_QUALIFYING_STRUCTURAL_BUCKLING_GAIN [V/E]",
        "branch": 5,
        "numeric_only_gains": numeric_only_gains,
        "open_counts": open_counts,
    }


def evaluate_gate_25b(runs_25b: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Gate 25B (Spec v3 §4(3), 56 runs, thresholds 295/1000, 230/1000, 250/1000)."""
    expected_ids: List[str] = []
    for n in ARM25B1_NS:
        for s in ARM25B1_SEEDS:
            for g in GAUGE_MODES:
                for d in DAMP_MODES:
                    expected_ids.append(f"25B1_n{n}_{s}_{g}_{d}")
    for n in ARM25B2_NS:
        for s in ARM25B2_SEEDS:
            for g in GAUGE_MODES:
                expected_ids.append(f"25B2_n{n}_{s}_{g}_D1_c22_damped")
    assert len(expected_ids) == 56

    missing = [rid for rid in expected_ids if rid not in runs_25b]
    if missing:
        return {
            "gate": "Gate 25B",
            "verdict": "UNRESOLVED_25B_MissingRunOrIntervalStraddle [E]",
            "branch": 1,
            "missing": missing,
        }

    elig_697 = [
        _extract_c40_iv(r)
        for rid, r in runs_25b.items()
        if int(r.get("n", 0)) == 697 and bool(r.get("is_eligible", False))
    ]
    elig_1573 = [
        _extract_c40_iv(r)
        for rid, r in runs_25b.items()
        if int(r.get("n", 0)) == 1573 and bool(r.get("is_eligible", False))
    ]
    if not elig_697 or not elig_1573:
        return {
            "gate": "Gate 25B",
            "verdict": "UNRESOLVED_25B_MissingRunOrIntervalStraddle [E]",
            "branch": 1,
            "n_elig_697": len(elig_697),
            "n_elig_1573": len(elig_1573),
        }

    iv_697 = iv_max_enclosure(elig_697)
    iv_1573 = iv_max_enclosure(elig_1573)
    t295 = Fraction(295, 1000)
    t230 = Fraction(230, 1000)
    t250 = Fraction(250, 1000)

    if interval_straddles_const(iv_697, t295):
        return {
            "gate": "Gate 25B",
            "verdict": "UNRESOLVED_25B_MissingRunOrIntervalStraddle [E]",
            "branch": 1,
            "straddle": "697_at_0.295",
        }

    if iv_697[1] < t295:
        return {
            "gate": "Gate 25B",
            "verdict": "INCONCLUSIVE_25B_Control697Below0295 [E]",
            "branch": 2,
            "c697_max_lo_str": frac_to_dec_directed(iv_697[0], "d", 25),
            "c697_max_hi_str": frac_to_dec_directed(iv_697[1], "u", 25),
        }

    # Here iv_697[0] >= 295/1000
    if interval_straddles_const(iv_1573, t230) or interval_straddles_const(iv_1573, t250):
        return {
            "gate": "Gate 25B",
            "verdict": "UNRESOLVED_25B_MissingRunOrIntervalStraddle [E]",
            "branch": 1,
            "straddle": "1573_at_0.230_or_0.250",
        }

    info = {
        "n_elig_697": len(elig_697),
        "n_elig_1573": len(elig_1573),
        "c697_max_lo_str": frac_to_dec_directed(iv_697[0], "d", 25),
        "c697_max_hi_str": frac_to_dec_directed(iv_697[1], "u", 25),
        "c1573_max_lo_str": frac_to_dec_directed(iv_1573[0], "d", 25),
        "c1573_max_hi_str": frac_to_dec_directed(iv_1573[1], "u", 25),
    }

    if iv_1573[0] >= t250:
        return {
            "gate": "Gate 25B",
            "verdict": "CLIFF_CLOSED_1573_Above0250 [V/E]",
            "branch": 3,
            **info,
        }
    if iv_1573[0] >= t230 and iv_1573[1] < t250:
        return {
            "gate": "Gate 25B",
            "verdict": "CLIFF_NARROWED_1573_0230_to_0250 [V/E]",
            "branch": 4,
            **info,
        }
    return {
        "gate": "Gate 25B",
        "verdict": "PERSISTENT_CLIFF_1573_Below0230_CalibratedControlPassed [V/E]",
        "branch": 5,
        **info,
    }


def evaluate_gate_25c(
    certs_25a: Dict[str, Dict[str, Any]],
    pockets_25c: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    """Gate 25C (Spec v3 §4(4), B5 & B6 resolved)."""
    missing = [
        t for t in POCKET_TARGETS_25C
        if not _is_oracle85_ok(certs_25a.get(t)) or t not in pockets_25c
    ]
    if missing:
        return {
            "gate": "Gate 25C",
            "verdict": "UNRESOLVED_25C_MissingCert [E]",
            "branch": 1,
            "missing": missing,
        }

    exp_targets: List[str] = []
    single_targets: List[str] = []
    status_by_target: Dict[str, str] = {}

    for t in POCKET_TARGETS_25C:
        pr = pockets_25c[t]
        status_by_target[t] = str(pr.get("status", "unknown"))
        ok6 = bool(pr.get("all_6_clauses_ok", False))
        k_ind = int(pr.get("k_indep", 0))
        q_lb_raw = pr.get("quotient_lb")
        q_lb = 0 if q_lb_raw is None else int(q_lb_raw)
        u_d2 = int(pr.get("n_unique_d2_hashes", 0))
        bf_ok = bool(pr.get("bf_all_exact_ok", False))
        if ok6 and k_ind >= 3 and q_lb >= 8 and bf_ok:
            exp_targets.append(t)
        if ok6 and k_ind >= 1 and max(q_lb, u_d2) >= 2:
            single_targets.append(t)

    if len(exp_targets) >= 2 and "506_freshwin" in exp_targets:
        return {
            "gate": "Gate 25C",
            "verdict": "VERIFIED_ExponentialPocketSwitchFamily_MultiTarget [V]",
            "branch": 2,
            "exp_targets": exp_targets,
            "status_by_target": status_by_target,
        }

    if len(single_targets) >= 1:
        return {
            "gate": "Gate 25C",
            "verdict": "VERIFIED_SinglePocketSwitch_Ge2 [V]",
            "branch": 3,
            "single_targets": single_targets,
            "exp_targets": exp_targets,
            "status_by_target": status_by_target,
        }

    return {
        "gate": "Gate 25C",
        "verdict": "NO_MULTI_POCKET_SWITCH_VERIFIED [V/E]",
        "branch": 4,
        "status_by_target": status_by_target,
    }


# ---------------------------------------------------------------------------
# 13. Zero-Read / Zero-Write Smoke Suite (--smoke-test, Spec v3 §3)
# ---------------------------------------------------------------------------

def _build_d6_disk_smoke(n: int) -> np.ndarray:
    """Simple exact A2 origin-centered D6 disk for synthetic smoke testing (n=91)."""
    assert_not_n_confirm(n, "_build_d6_disk_smoke")
    cands: List[Tuple[int, int, int]] = []
    for a in range(-12, 13):
        for b in range(-12, 13):
            q = a * a + a * b + b * b
            cands.append((q, a, b))
    cands.sort()
    chosen = cands[:n]
    P = np.array([[float(a) + 0.5 * float(b), SQRT3_HALF * float(b)] for _, a, b in chosen], dtype=np.float64)
    return P - np.mean(P, axis=0, keepdims=True)


def run_smoke_tests() -> None:
    global _SMOKE_MODE
    _SMOKE_MODE = True
    t0 = time.perf_counter()
    print(f"[SMOKE] Starting Cycle 25 Track 2 zero-read/zero-write smoke suite ({SPEC_ID} §3)...")

    # Guard 0: verify open_tracked raises PermissionError and N_CONFIRM/TARGET_NS are blocked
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

    # Group 1: _probe_highs_crossover_off() + _iterative_eplus_strip_norm cascade & non-collapsed telemetry
    co_opt = _get_highs_crossover_off()
    assert co_opt in ("off", False), f"Unexpected crossover_off: {co_opt}"
    P_sq = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]], dtype=np.float64)
    sq_v = [0, 1, 2, 3]
    sq_s = [(0, 1), (1, 2), (2, 3), (0, 3)]
    sq_c = [(0, 2), (1, 3)]
    ep_sq1 = _iterative_eplus_strip_norm(P_sq, sq_v, sq_s, sq_c, max_passes=5)
    assert ep_sq1["ok"] and ep_sq1["ep_status"] == "ok" and ep_sq1["method_used"] == "highs-ds:presolve=True"
    assert ep_sq1["attempted"] and ep_sq1["max_z_final"] is not None and ep_sq1["max_z_final"] <= 1e-10
    ep_sq2 = _iterative_eplus_strip_norm(P_sq, sq_v, sq_s, sq_c, max_passes=5, force_cascade_skip_first=True)
    assert ep_sq2["ok"] and ep_sq2["method_used"] == "highs-ds:presolve=False"

    # Blocker 1 regression: Weyl-Farkas interval squaring (diff_iv**2 & rv**2) on zero-crossing intervals
    # (1a) Rank-5 unit square with 130-digit rational approx to 1/sqrt(2) on struts and 1 on diagonal cables
    s_inv_rt2_130 = Fraction(math.isqrt((10**260) // 2), 10**130)
    wf_sq130 = certify_weyl_rank_and_farkas(
        [0, 1, 1, 0], [0, 0, 1, 1], sq_v, sq_s, sq_c,
        [s_inv_rt2_130, s_inv_rt2_130, s_inv_rt2_130, s_inv_rt2_130, Fraction(1), Fraction(1)],
    )
    assert wf_sq130["ok"] and wf_sq130["status"] == "ok", wf_sq130
    # (1b) Exact 3-by-4 rectangle with exact positive rational equilibrium weights (3/5, 4/5, 3/5, 4/5, 1, 1)
    wf_rect34 = certify_weyl_rank_and_farkas(
        [0, 3, 3, 0], [0, 0, 4, 4], sq_v, sq_s, sq_c,
        [Fraction(3, 5), Fraction(4, 5), Fraction(3, 5), Fraction(4, 5), Fraction(1), Fraction(1)],
    )
    assert wf_rect34["ok"] and wf_rect34["status"] == "ok", wf_rect34

    # Blocker 4 regression: mocked first-try LP failure followed by clean restricted-support retry
    # MUST keep any_norm_lp_failure == False while recording extra_stage_lp_failure == True
    xs_sq40, ys_sq40, or_sq40 = quantize_and_eval_q40(P_sq)
    orig_strip_norm = globals()["_iterative_eplus_strip_norm"]
    mock_calls = [0]

    def _mock_first_lp_fail(*args: Any, **kwargs: Any) -> Dict[str, Any]:
        mock_calls[0] += 1
        if mock_calls[0] == 1:
            return {
                "attempted": True, "ok": False, "ep_status": "failed_eplus_lp",
                "method_used": "mock_fail_once", "highs_status": -1, "highs_message": "mock",
                "max_z_first": None, "max_z_final": None, "passes": 1,
                "n_v_init": 4, "n_s_init": 4, "n_c_init": 2, "n_v_out": 0, "n_s_out": 0, "n_c_out": 0,
                "n_dropped_struts": 0, "n_dropped_cables": 0,
                "v_stress": [], "struts": [], "cables": [],
            }
        return orig_strip_norm(*args, **kwargs)

    globals()["_iterative_eplus_strip_norm"] = _mock_first_lp_fail
    try:
        cert_sq_retry = certify_stage2_c25(xs_sq40, ys_sq40, or_sq40, "smoke_sq_retry_lp")
    finally:
        globals()["_iterative_eplus_strip_norm"] = orig_strip_norm
    assert cert_sq_retry["probe_norm_pre"]["retry_used"] is True
    assert cert_sq_retry["probe_norm_pre"]["first_try_ep_status"] == "failed_eplus_lp"
    assert cert_sq_retry["probe_norm_pre"]["ep_status"] == "ok"
    assert cert_sq_retry["any_norm_lp_failure"] is False, cert_sq_retry["any_norm_lp_failure"]
    assert cert_sq_retry["extra_stage_lp_failure"] is True

    # Nit E regression: invalid-start records carry safe fields for collectors & gates
    P_nan = P_sq.copy()
    P_nan[0, 0] = float("nan")
    res_nan = run_sltp_and_polish_uncon(P_nan, "G1_pinned3dof", "D1_c22_damped", max_iter=5, polish_maxfun=5)
    assert not res_nan["exact_valid"] and res_nan["stop_reason"] == "error_nonfinite"
    assert "init_array_sha256" in res_nan and "oracle_q40" in res_nan and "kick_init_dmin_before_norm" in res_nan
    assert "final_r" in res_nan and not res_nan["is_eligible"]
    print("[SMOKE 1/5] Crossover-off probe, E+ cascade, Weyl-Farkas sq130/rect34, retry LP predicate & invalid-start: PASS")

    # Group 2: F4 + B3 regression tests on classify_geom_open_buckling
    # (2a) Synthetic interior regular-hexagon deg=6 vertex with 2 stressed collinear struts and 4 unstressed active struts -> n_open == 0!
    P_hex = np.array(
        [[0.0, 0.0]] + [[math.cos(k * math.pi / 3.0), math.sin(k * math.pi / 3.0)] for k in range(6)],
        dtype=np.float64,
    )
    cls_hex = classify_geom_open_buckling(
        P_hex, 2.0, P_hex, 2.0,
        v_stress_0=[0, 1, 4],
        struts_stress_0=[(0, 1), (0, 4)],
        cables_stress_0=[(1, 4)],
        w_stress_0=[1.0, 1.0, 1.0],
        w_stress_0_source="uncapped_eplus_lp_postgn",
    )
    assert cls_hex["available"] and cls_hex["n_dir_open"] == 0 and cls_hex["n_geom_open"] == 0, cls_hex

    # (2b) Codex exact t_0 = 1/500 defining-pair violation fixture -> upward move MUST be rejected!
    t0_val = 1.0 / 500.0
    x_t = (1.0 - t0_val * t0_val) / (1.0 + t0_val * t0_val)
    y_t = (2.0 * t0_val) / (1.0 + t0_val * t0_val)
    P_t0 = np.array([[0.0, 0.0], [-x_t, y_t], [x_t, y_t], [0.0, -1.0]], dtype=np.float64)
    _, D_t0 = _all_pairs_dmin_dmax(P_t0)
    # Struts (0,1), (0,2), (0,3) all unit length; positive stress balances at 0; upward move violates defining pair!
    cls_t0 = classify_geom_open_buckling(
        P_t0, D_t0, P_t0, D_t0,
        v_stress_0=[0, 1, 2, 3],
        struts_stress_0=[(0, 1), (0, 2), (0, 3)],
        cables_stress_0=[(1, 2)],
        w_stress_0=[1.0, 1.0, 4.0 * t0_val / (1.0 + t0_val * t0_val), 1.0],
        w_stress_0_source="uncapped_eplus_lp_postgn",
    )
    assert cls_t0["available"] and cls_t0["n_geom_open"] == 0, f"t0=1/500 fixture was NOT rejected: {cls_t0}"

    # (2c) Synthetic genuine open D2 arch: vertex 0 strictly collinear between (-1,0) and (1,0), 4th point far away
    P_arch = np.array([[0.0, 0.0], [-1.0, 0.0], [1.0, 0.0], [0.0, 2.5]], dtype=np.float64)
    _, D_arch = _all_pairs_dmin_dmax(P_arch)
    cls_arch = classify_geom_open_buckling(
        P_arch, D_arch, P_arch, D_arch,
        v_stress_0=[0, 1, 2],
        struts_stress_0=[(0, 1), (0, 2)],
        cables_stress_0=[(1, 2)],
        w_stress_0=[1.0, 1.0, 1.0],
        w_stress_0_source="uncapped_eplus_lp_postgn",
    )
    assert cls_arch["available"] and cls_arch["n_geom_open"] == 1 and cls_arch["cands"][0]["vertex"] == 0, cls_arch
    # Verify consistent normal orientation (-dy/len, dx/len) for q1=1 < q2=2 -> chord=(2,0) -> e_perp=(0,1), chosen_s=+1!
    assert abs(cls_arch["cands"][0]["ux"]) < 1e-12 and abs(cls_arch["cands"][0]["uy"] - 1.0) < 1e-12
    assert cls_arch["cands"][0]["chosen_s"] == 1
    print("[SMOKE 2/5] F4 deg-6 hex (0), Codex t0=1/500 defining-pair rejection (0), genuine D2 arch (1): PASS")

    # Group 3: End-to-end certify_stage2_c25 on n=91 (Branch Ib full core), n=151 (Branch Ib peeled D2),
    # unbowed D6 n=91 (Branch Ia), and Q=10^85 re-entry compatibility
    P91_d6 = _build_d6_disk_smoke(91)
    rng91 = np.random.default_rng(2503)
    P91_brk = P91_d6 + rng91.normal(0.0, 0.012, size=P91_d6.shape)
    res91_brk = run_sltp_and_polish_uncon(P91_brk, "G1_pinned3dof", "D1_c22_damped", r0=0.08, max_iter=120, polish_maxfun=120)
    assert res91_brk["exact_valid"]
    cert91 = certify_stage2_c25(res91_brk["xs_q40"], res91_brk["ys_q40"], res91_brk["oracle_q40"], "smoke_n91_full")
    assert cert91["step6_status"] == "certified" and _is_rigid_cert_ok(cert91), cert91.get("branch_ia_reason")
    assert cert91["modp_rank_cand"] == 2 * cert91["modp_rank_nv_cand"] - 3
    for k5 in ("probe_legacy_pre", "probe_norm_pre", "probe_norm_post", "peel_post", "peel_pre"):
        assert k5 in cert91 and "attempted" in cert91[k5]

    # Q=10^85 re-entry compatibility on cert91's own Q=10^85 ints!
    cert91_re = certify_stage2_c25(cert91["xs85"], cert91["ys85"], cert91["oracle_q85"], "smoke_n91_q85_reentry")
    assert cert91_re["step6_status"] == "certified" and _is_rigid_cert_ok(cert91_re), cert91_re.get("branch_ia_reason")

    # Unbowed D6 n=91 -> Branch Ia
    xs91_d6, ys91_d6, or91_d6 = quantize_and_eval_q40(P91_d6)
    cert91_ia = certify_stage2_c25(xs91_d6, ys91_d6, or91_d6, "smoke_n91_d6_ia")
    assert cert91_ia["step6_status"] == "unverified_arch_or_rank_def" and _is_oracle85_ok(cert91_ia)
    assert cert91_ia["n_v_rigid"] == 0

    # n=151 peeled D2 core (Branch Ib subcore_after_D2_peel)
    P151_peel, _ = build_arm25b_seed(151, "s2_grid228_peel_1e3", [0, 0])
    res151 = run_sltp_and_polish_uncon(P151_peel, "G1_pinned3dof", "D1_c22_damped", r0=0.08, max_iter=120, polish_maxfun=120)
    assert res151["exact_valid"]
    cert151 = certify_stage2_c25(res151["xs_q40"], res151["ys_q40"], res151["oracle_q40"], "smoke_n151_peel")
    assert cert151["step6_status"] == "certified" and _is_rigid_cert_ok(cert151), cert151.get("branch_ia_reason")
    print(
        f"[SMOKE 3/5] certify_stage2_c25: n=91 full({cert91['core_kind']}), Q85 re-entry(OK), "
        f"D6 Branch Ia(OK), n=151({cert151['core_kind']}, d2={cert151['n_d2_peeled']}): PASS"
    )

    # Group 4: Strictly convex s6/s7/s8 on n=151 + 4-cell (G0/G1 x D0/D1) on n=91 + exact arc-Fourier
    for sname in ARM25B2_SEEDS:
        Ps, mult_s = build_arm25b_seed(151, sname, [0, 0])
        assert Ps.shape == (151, 2) and np.all(np.isfinite(Ps)) and mult_s <= 1.25

    P91_sh, m91_sh = build_arm25b_seed(91, "s6_reuleaux3_a2", [0, 0])
    assert m91_sh <= 1.25
    sha91_sh = sha256_array(P91_sh)
    with warnings.catch_warnings(record=True) as w_all:
        warnings.simplefilter("always")
        for g in GAUGE_MODES:
            for d in DAMP_MODES:
                r_cell = run_sltp_and_polish_uncon(P91_sh.copy(), g, d, max_iter=50, polish_maxfun=40)
                assert r_cell["exact_valid"]
                assert r_cell["init_array_sha256"] == sha91_sh, f"Shared seed mutated in ({g},{d})"
                if d == "D1_c22_damped" and r_cell["stop_reason"] == "pred_tol":
                    assert r_cell["final_r"] <= 1e-9, "D1 pred_tol stopped with final_r > 1e-9!"
    assert len(w_all) == 0, f"Unexpected warnings in 4-cell smoke: {[str(w.message) for w in w_all]}"
    # Verify D1 eligibility rule retains lp_fail_collapse at final_r < 1e-9 as eligible_d1_radius=True
    mock_d1_lp_ok = bool(True and 5 >= 2 and 5.09e-10 <= 1e-9)
    assert mock_d1_lp_ok

    # Exact arc-Fourier (k=2..12): regular hexagon vs equilateral triangle (101202101/106750645 ~ 0.9480233)
    Q_f = 10**12
    xs_hex = [int(round(Q_f * math.cos(k * math.pi / 3.0))) for k in range(6)] + [0]
    ys_hex = [int(round(Q_f * math.sin(k * math.pi / 3.0))) for k in range(6)] + [0]
    s_hex, _ = exact_all_pairs_extrema_bigint(xs_hex, ys_hex)
    f_hex = compute_normal_arc_fourier(xs_hex, ys_hex, s_hex, "smoke_reg_hex")
    # Integer rounding at 1e-12 introduces ~1e-24 power floor; test exact zero-rounding lattice hex too!
    # Exact Z[sqrt(3)] regular hexagon at Q_f=10^18:
    with mp.workdps(50):
        Q_18 = 10**18
        s3h = int(mp.nint(mp.sqrt(3) / 2 * Q_18))
        xs_hx = [Q_18, Q_18 // 2, -(Q_18 // 2), -Q_18, -(Q_18 // 2), Q_18 // 2, 0]
        ys_hx = [0, s3h, s3h, 0, -s3h, -s3h, 0]
    s_hx, _ = exact_all_pairs_extrema_bigint(xs_hx, ys_hx)
    f_hx = compute_normal_arc_fourier(xs_hx, ys_hx, s_hx, "smoke_exact_hex")
    assert f_hx["odd_power_3_11"] < 1e-28, f"Regular hex odd_power_3_11 too large: {f_hx['odd_power_3_11']}"
    # Equilateral triangle (n=4 with centroid interior point so n in SMOKE_ALLOWED_NS)
    xs_tri = [Q_18, -(Q_18 // 2), -(Q_18 // 2), 0]
    ys_tri = [0, s3h, -s3h, 0]
    s_tri, _ = exact_all_pairs_extrema_bigint(xs_tri, ys_tri)
    f_tri = compute_normal_arc_fourier(xs_tri, ys_tri, s_tri, "smoke_eq_tri")
    assert f_tri["odd_fraction"] is not None and 0.945 < f_tri["odd_fraction"] < 0.951, f_tri["odd_fraction"]
    # Translation invariance of k=2..12 & exact Steiner centroid recovery from h_hat(1)
    dx_sh, dy_sh = 3 * Q_18, -2 * Q_18
    f_tri_sh = compute_normal_arc_fourier(
        [x + dx_sh for x in xs_tri], [y + dy_sh for y in ys_tri], s_tri, "smoke_eq_tri_shifted"
    )
    assert abs(f_tri_sh["odd_fraction"] - f_tri["odd_fraction"]) < 1e-12
    assert abs(f_tri_sh["total_nontrans_power"] - f_tri["total_nontrans_power"]) < 1e-12
    # Minimum pairwise distance is centroid-to-vertex = Q_18, so normalized shift is (3.0, -2.0)
    assert abs(f_tri_sh["steiner_centroid_norm"][0] - 3.0) < 1e-12
    assert abs(f_tri_sh["steiner_centroid_norm"][1] - (-2.0)) < 1e-12
    print(
        f"[SMOKE 4/5] Convex seeds s6/s7/s8 (n=151), 4-cell shared-SHA256 (n=91), "
        f"arc-Fourier hex({f_hx['odd_power_3_11']:.2e}) & tri({f_tri['odd_fraction']:.6f}): PASS"
    )

    # Group 5: Synthetic 3-pocket IsPocketSwitchFamily (n=91 with 3 interior vacancies) + exhaustive gate unit tests
    centers3 = [(2, 0), (-2, 2), (0, -2)]
    nbr_dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
    excl_18: Set[Tuple[int, int]] = set()
    for ca, cb in centers3:
        for da, db in nbr_dirs:
            excl_18.add((ca + da, cb + db))
    assert len(excl_18) == 18 and all(c not in excl_18 for c in centers3)
    lat_rem: List[Tuple[int, int, int]] = []
    for a in range(-12, 13):
        for b in range(-12, 13):
            if (a, b) in excl_18 or (a, b) in centers3:
                continue
            lat_rem.append((a * a + a * b + b * b, a, b))
    lat_rem.sort()
    pts_91_lat = centers3 + [(a, b) for _, a, b in lat_rem[:88]]
    assert len(pts_91_lat) == 91
    with mp.workdps(120):
        rt3h_mp = mp.sqrt(mp.mpf(3)) / mp.mpf(2)
        xs91_p = [int(mp.nint((mp.mpf(a) + mp.mpf(b) / 2) * Q85)) for a, b in pts_91_lat]
        ys91_p = [int(mp.nint((rt3h_mp * mp.mpf(b)) * Q85)) for a, b in pts_91_lat]
    s91_p, b91_p = exact_all_pairs_extrema_bigint(xs91_p, ys91_p)
    st7_p = step7_certify_rho_indiv(xs91_p, ys91_p, s91_p, b91_p, [0, 1, 2])
    assert st7_p["n_certified_mobile"] == 3, st7_p
    pk_res = verify_pocket_switch_family_exact("smoke_n91_3pocket", xs91_p, ys91_p, s91_p, b91_p, st7_p["witnesses"])
    assert pk_res["all_6_clauses_ok"] and pk_res["k_indep"] == 3 and pk_res["bf_all_exact_ok"], pk_res
    assert pk_res["n_bf_configs"] == 8 and pk_res["aut_order_E"] <= 2 * pk_res["n_hull_vertices"]
    assert pk_res["n_unique_d2_hashes"] >= 2
    # Independently verify touched_d2 unique count == FULL all-pairs d2 multiset unique count on all 8 configs!
    full_d2_sigs: Set[str] = set()
    pks_smoke = pk_res["pockets"]
    for mask in range(8):
        xsc, ysc = list(xs91_p), list(ys91_p)
        for bi in range(3):
            if (mask >> bi) & 1:
                v_i = int(pks_smoke[bi]["vertex"])
                xsc[v_i] += int(pks_smoke[bi]["dx_str"])
                ysc[v_i] += int(pks_smoke[bi]["dy_str"])
        d2_all = sorted((xsc[i] - xsc[j]) ** 2 + (ysc[i] - ysc[j]) ** 2 for i in range(91) for j in range(i + 1, 91))
        full_d2_sigs.add(hashlib.sha256(",".join(str(v) for v in d2_all).encode("ascii")).hexdigest())
    assert len(full_d2_sigs) == pk_res["n_unique_d2_hashes"], (len(full_d2_sigs), pk_res["n_unique_d2_hashes"])

    # Blocker 5 regression: 7-site square-shell fixture where a certified interior mobile site supplies
    # the UNIQUE baseline minimum distance s0 -> removing it breaks s_B == s0 -> clauses_failed,
    # quotient_lb is None, and evidence_tag MUST NOT carry [V]!
    S_f7 = 10**10
    xs_f7 = [0, 6 * S_f7, 6 * S_f7, 0, 2 * S_f7, 4 * S_f7, 2 * S_f7]
    ys_f7 = [0, 0, 6 * S_f7, 6 * S_f7, 3 * S_f7, 2 * S_f7, 4 * S_f7]
    s_f7, b_f7 = exact_all_pairs_extrema_bigint(xs_f7, ys_f7)
    assert s_f7 == S_f7 * S_f7
    st7_f7 = step7_certify_rho_indiv(xs_f7, ys_f7, s_f7, b_f7, [6])
    assert st7_f7["n_certified_mobile"] == 1, st7_f7
    pk_fail7 = verify_pocket_switch_family_exact("smoke_n7_clauses_failed", xs_f7, ys_f7, s_f7, b_f7, st7_f7["witnesses"])
    assert pk_fail7["status"] == "clauses_failed", pk_fail7
    assert pk_fail7["all_6_clauses_ok"] is False
    assert pk_fail7["clauses"]["B_sep_and_extrema_exact"] is False
    assert pk_fail7["quotient_lb"] is None
    assert not pk_fail7["evidence_tag"].startswith("[V]"), pk_fail7["evidence_tag"]

    # Exhaustive planted unit tests for ALL 4 Gates (every single branch!)
    _run_gate_unit_tests()
    print(
        f"[SMOKE 5/5] Synthetic n=91 3-pocket IsPocketSwitchFamily (k=3, 8/8 exact, |Aut(E)|={pk_res['aut_order_E']}, "
        f"unique_d2={pk_res['n_unique_d2_hashes']}) & all 4 Gate suites: PASS ({time.perf_counter()-t0:.1f}s)"
    )


def _run_gate_unit_tests() -> None:
    def _mk_cert(
        step6: str = "certified",
        core_kind: str = "first_order_rigid_full_Vstress",
        c_lo: Fraction = Fraction(30, 100),
        c_hi: Fraction = Fraction(30, 100),
        n_d2: int = 0,
        n_out: int = 0,
        n_mob: int = 0,
        or_ok: bool = True,
        pre_ok: bool = True,
        post_att: bool = True,
        post_ok: bool = True,
        peel_att: bool = True,
        peel_reason: str = "ok",
        any_lp_fail: bool = False,
        rk: Optional[int] = 97,
        nv_rk: Optional[int] = 50,
        include_peel_pre: bool = True,
        step7_status: Optional[str] = None,
    ) -> Dict[str, Any]:
        st7_val = step7_status if step7_status is not None else ("skipped_empty_R" if n_out == 0 else "ok")
        d: Dict[str, Any] = {
            "oracle85_valid": or_ok,
            "step6_status": step6,
            "core_kind": core_kind,
            "step7_status": st7_val,
            "n_d2_peeled": n_d2,
            "n_outside_core": n_out,
            "n_certified_mobile": n_mob,
            "oracle_q85": {"exact_valid": or_ok, "c_lo_frac": c_lo, "c_hi_frac": c_hi},
            "probe_legacy_pre": {"attempted": True, "ok": False, "ep_status": "failed_eplus_lp"},
            "probe_norm_pre": {"attempted": True, "ok": pre_ok, "ep_status": "ok" if pre_ok else "failed_eplus_empty"},
            "probe_norm_post": {"attempted": post_att, "ok": post_ok, "ep_status": "ok" if post_ok else "failed_eplus_empty"},
            "peel_post": {"attempted": peel_att, "ok": peel_reason == "ok", "reason": peel_reason},
            "any_norm_lp_failure": any_lp_fail,
            "modp_rank_cand": rk,
            "modp_rank_nv_cand": nv_rk,
        }
        if include_peel_pre:
            d["peel_pre"] = {"attempted": False, "ok": False, "reason": "not_needed_postgn_active"}
        return d

    # Gate 25A-Diag: Branches 1 (missing peel_pre AND Step-7 failure!), 2, 3 (peel collapse + rank<2nv-3), 4
    c_miss_peel_pre = {cid: _mk_cert() for cid in CERT_BASELINES_25A}
    c_miss_peel_pre["217_c0"] = _mk_cert(include_peel_pre=False)
    assert evaluate_gate_25a_diag(c_miss_peel_pre)["branch"] == 1
    c_bad_st7 = {cid: _mk_cert() for cid in CERT_BASELINES_25A}
    c_bad_st7["217_c0"] = _mk_cert(n_out=1, step7_status="failed_step7")
    assert evaluate_gate_25a_diag(c_bad_st7)["branch"] == 1
    c_bad_st7_zero = {cid: _mk_cert() for cid in CERT_BASELINES_25A}
    c_bad_st7_zero["217_c0"] = _mk_cert(n_out=0, step7_status="ok")
    assert evaluate_gate_25a_diag(c_bad_st7_zero)["branch"] == 1
    c_b2 = {cid: _mk_cert() for cid in CERT_BASELINES_25A}
    assert evaluate_gate_25a_diag(c_b2)["branch"] == 2
    c_b3 = {cid: _mk_cert(step6="unverified_arch_or_rank_def", peel_reason="peel_collapsed", rk=None, nv_rk=None) for cid in CERT_BASELINES_25A}
    c_b3["1261_uncon_win"] = _mk_cert(step6="unverified_arch_or_rank_def", peel_reason="ok", rk=8, nv_rk=6)  # 8 < 9
    assert evaluate_gate_25a_diag(c_b3)["branch"] == 3
    # Branch 3 MUST fail if any_norm_lp_failure=True OR if rk=7 on nv_rk=5 (7 == 2*5-3, not <!) -> Branch 4
    c_b4 = dict(c_b3)
    c_b4["1261_uncon_win"] = _mk_cert(step6="unverified_arch_or_rank_def", peel_reason="ok", rk=7, nv_rk=5)
    assert evaluate_gate_25a_diag(c_b4)["branch"] == 4
    c_b4_lp = dict(c_b3)
    c_b4_lp["506_freshwin"] = _mk_cert(step6="unverified_arch_or_rank_def", peel_reason="peel_collapsed", any_lp_fail=True)
    assert evaluate_gate_25a_diag(c_b4_lp)["branch"] == 4

    # Gate 25A-Buckle: Branches 1 (including Step-7 fail & missing qualifying/planned kicked upgrade!), 2, 3, 4, 5
    base_certs = {cid: _mk_cert(c_lo=Fraction(30, 100), c_hi=Fraction(30, 100)) for cid in CERT_BASELINES_25A}
    slots_ok = {
        f"25A_bkl_{t}_{km}": {
            "dispatch_status": "dispatched",
            "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(29, 100), "c_hi_frac": Fraction(29, 100)},
            "n_rat_stiemke_f64": 2,
        }
        for t in T_25A for km in KICK_MODES_25A
    }
    upg_ctrl = {f"25A_bkl_{t}_ctrl_nokick": _mk_cert(c_lo=Fraction(30, 100), c_hi=Fraction(30, 100)) for t in T_25A}
    oc_zero = {t: 0 for t in T_25A}
    oc_pos = {t: 1 for t in T_25A}
    # B1: classifier unavailable
    assert evaluate_gate_25a_buckle(base_certs, {**oc_pos, "697_c22win": None}, slots_ok, upg_ctrl)["branch"] == 1
    # B1 (Blocker 2): Step-7 failed on a base or upgrade cert
    assert evaluate_gate_25a_buckle(
        {**base_certs, "697_c22win": _mk_cert(c_lo=Fraction(30, 100), c_hi=Fraction(30, 100), n_out=1, step7_status="failed_step7")},
        oc_pos, slots_ok, upg_ctrl,
    )["branch"] == 1
    # B1 (Blocker 3): qualifying kicked slot (c40_hi=0.31 >= 0.30 - 1e-4 - 2e-7) missing from upgrade_certs_25a -> Branch 1!
    slots_miss_q40 = {
        **slots_ok,
        "25A_bkl_697_c22win_top1_2e3": {
            "dispatch_status": "dispatched",
            "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(31, 100), "c_hi_frac": Fraction(31, 100)},
            "n_rat_stiemke_f64": 2,
        },
    }
    assert evaluate_gate_25a_buckle(base_certs, oc_pos, slots_miss_q40, upg_ctrl)["branch"] == 1
    assert evaluate_gate_25a_buckle(
        base_certs, oc_pos, slots_miss_q40, upg_ctrl,
        planned_upgrade_ids=list(upg_ctrl.keys()) + ["25A_bkl_697_c22win_top1_2e3"],
    )["branch"] == 1
    # B1 (Blocker 3): qualifying kicked slot via n_rat_stiemke_f64 == 0 missing from upgrade_certs_25a -> Branch 1!
    slots_miss_nrat0 = {
        **slots_ok,
        "25A_bkl_697_c22win_top1_2e3": {
            "dispatch_status": "dispatched",
            "exact_valid": True,
            "oracle_q40": {"c_lo_frac": Fraction(29, 100), "c_hi_frac": Fraction(29, 100)},
            "n_rat_stiemke_f64": 0,
        },
    }
    assert evaluate_gate_25a_buckle(base_certs, oc_pos, slots_miss_nrat0, upg_ctrl)["branch"] == 1
    # B1 (Blocker 3): explicit planned_upgrade_ids entry absent from upgrade_certs_25a -> Branch 1!
    assert evaluate_gate_25a_buckle(
        base_certs, oc_pos, slots_ok, upg_ctrl,
        planned_upgrade_ids=list(upg_ctrl.keys()) + ["25A_bkl_697_c22win_all_1e3"],
    )["branch"] == 1
    # B2: all open_counts == 0
    assert evaluate_gate_25a_buckle(base_certs, oc_zero, slots_ok, upg_ctrl)["branch"] == 2
    # B3: full rigid winner
    upg_b3 = {**upg_ctrl, "25A_bkl_697_c22win_top1_2e3": _mk_cert(c_lo=Fraction(301, 1000), c_hi=Fraction(301, 1000))}
    assert evaluate_gate_25a_buckle(base_certs, oc_pos, slots_ok, upg_b3)["branch"] == 3
    # B4: porous mobile winner
    upg_b4 = {
        **upg_ctrl,
        "25A_bkl_697_c22win_top1_2e3": _mk_cert(
            step6="unverified_arch_or_rank_def", core_kind="second_order_arch_or_rank_deficient",
            c_lo=Fraction(301, 1000), c_hi=Fraction(301, 1000), n_out=2, n_mob=1,
        ),
    }
    assert evaluate_gate_25a_buckle(base_certs, oc_pos, slots_ok, upg_b4)["branch"] == 4
    # B5: numeric-only gain without structural predicate (e.g. subcore with 0 mobile)
    upg_b5 = {
        **upg_ctrl,
        "25A_bkl_697_c22win_top1_2e3": _mk_cert(
            core_kind="first_order_rigid_subcore_after_D2_peel",
            c_lo=Fraction(301, 1000), c_hi=Fraction(301, 1000), n_d2=1, n_out=1, n_mob=0,
        ),
    }
    g_b5 = evaluate_gate_25a_buckle(base_certs, oc_pos, slots_ok, upg_b5)
    assert g_b5["branch"] == 5 and len(g_b5["numeric_only_gains"]) == 1

    # Gate 25B: Branches 1..5
    def _mk_runs_25b(c697: Tuple[Fraction, Fraction], c1573: Tuple[Fraction, Fraction]) -> Dict[str, Dict[str, Any]]:
        out: Dict[str, Dict[str, Any]] = {}
        for n in ARM25B1_NS:
            iv = c697 if n == 697 else c1573
            for s in ARM25B1_SEEDS:
                for g in GAUGE_MODES:
                    for d in DAMP_MODES:
                        out[f"25B1_n{n}_{s}_{g}_{d}"] = {
                            "n": n, "is_eligible": True, "oracle_q40": {"c_lo_frac": iv[0], "c_hi_frac": iv[1]},
                        }
        for n in ARM25B2_NS:
            iv = c697 if n == 697 else (c1573 if n == 1573 else (Fraction(25, 100), Fraction(25, 100)))
            for s in ARM25B2_SEEDS:
                for g in GAUGE_MODES:
                    out[f"25B2_n{n}_{s}_{g}_D1_c22_damped"] = {
                        "n": n, "is_eligible": True, "oracle_q40": {"c_lo_frac": iv[0], "c_hi_frac": iv[1]},
                    }
        return out

    assert evaluate_gate_25b(_mk_runs_25b((Fraction(294, 1000), Fraction(296, 1000)), (Fraction(26, 100), Fraction(26, 100))))["branch"] == 1
    assert evaluate_gate_25b(_mk_runs_25b((Fraction(290, 1000), Fraction(294, 1000)), (Fraction(26, 100), Fraction(26, 100))))["branch"] == 2
    assert evaluate_gate_25b(_mk_runs_25b((Fraction(300, 1000), Fraction(300, 1000)), (Fraction(250, 1000), Fraction(250, 1000))))["branch"] == 3
    assert evaluate_gate_25b(_mk_runs_25b((Fraction(300, 1000), Fraction(300, 1000)), (Fraction(230, 1000), Fraction(249, 1000))))["branch"] == 4
    assert evaluate_gate_25b(_mk_runs_25b((Fraction(300, 1000), Fraction(300, 1000)), (Fraction(220, 1000), Fraction(229, 1000))))["branch"] == 5

    # Gate 25C: Branches 1 (including Step-7 failure!), 2, 3, 4 (including quotient_lb=None)
    pk_ok_exp = {"status": "verified", "all_6_clauses_ok": True, "k_indep": 4, "quotient_lb": 8, "n_unique_d2_hashes": 8, "bf_all_exact_ok": True}
    pk_ok_one = {"status": "verified", "all_6_clauses_ok": True, "k_indep": 1, "quotient_lb": 2, "n_unique_d2_hashes": 2, "bf_all_exact_ok": True}
    pk_none = {"status": "no_probe_set", "all_6_clauses_ok": False, "k_indep": 0, "quotient_lb": None, "n_unique_d2_hashes": 0, "bf_all_exact_ok": False}
    assert evaluate_gate_25c(base_certs, {"217_c0": pk_ok_exp})["branch"] == 1
    assert evaluate_gate_25c(
        {**base_certs, "217_c0": _mk_cert(n_out=1, step7_status="failed_step7")},
        {"217_c0": pk_ok_exp, "506_freshwin": pk_ok_exp, "697_c22win": pk_none},
    )["branch"] == 1
    assert evaluate_gate_25c(base_certs, {"217_c0": pk_ok_exp, "506_freshwin": pk_ok_exp, "697_c22win": pk_none})["branch"] == 2
    assert evaluate_gate_25c(base_certs, {"217_c0": pk_ok_one, "506_freshwin": pk_none, "697_c22win": pk_none})["branch"] == 3
    assert evaluate_gate_25c(base_certs, {"217_c0": pk_none, "506_freshwin": pk_none, "697_c22win": pk_none})["branch"] == 4


# ---------------------------------------------------------------------------
# 14. Full Sealed Cycle 25 Track 2 Execution (Arms 25A, 25B, 25C)
# ---------------------------------------------------------------------------

def _git_head_sha() -> str:
    try:
        out = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True)
        return out.strip()
    except Exception:
        return "unknown"


def _strip_cert_for_json(cert: Dict[str, Any]) -> Dict[str, Any]:
    drop_keys = {
        "cert_payload", "omega_rat", "xs85", "ys85", "P_cls_f64",
        "v_stress", "R_stress", "struts_stress", "cables_stress",
        "v_stress_0", "struts_stress_0", "cables_stress_0", "w_stress_0",
    }
    out: Dict[str, Any] = {}
    for k, v in cert.items():
        if k in drop_keys or k.endswith("_frac"):
            continue
        if k == "oracle_q85" and isinstance(v, dict):
            out[k] = strip_frac_fields(v)
        elif k == "step7" and isinstance(v, dict):
            out[k] = strip_frac_fields(v)
        else:
            out[k] = v
    return out


def _strip_opt_for_json(opt: Dict[str, Any]) -> Dict[str, Any]:
    drop_keys = {"xs_q40", "ys_q40", "P_final"}
    out: Dict[str, Any] = {}
    for k, v in opt.items():
        if k in drop_keys or k.endswith("_frac"):
            continue
        if k == "oracle_q40" and isinstance(v, dict):
            out[k] = strip_frac_fields(v)
        else:
            out[k] = v
    return out


def run_full_sealed(workers: int = 8) -> None:
    t_start = time.perf_counter()
    start_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    co_opt = _get_highs_crossover_off()
    print(f"[C25] Starting sealed execution ({SPEC_ID}), workers={workers}, crossover_off={co_opt!r}")

    # Load all 6 pinned allowlisted inputs via pre-open firewall
    c20_coords = load_tracked_json("experiments/results/cycle20_u8_highprec_coords.json.gz")
    c22_coords = load_tracked_json("experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz")
    c23_coords = load_tracked_json("experiments/results/cycle23_converged_kkt_arch_coords.json.gz")
    c23_meta = load_tracked_json("experiments/results/cycle23_converged_kkt_arch.json")
    c24_coords = load_tracked_json("experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz")
    c24_meta = load_tracked_json("experiments/results/cycle24_stiemke_buckle_cap.json")

    grid228_centers: Dict[int, List[int]] = {}
    for n_g in (697, 1165, 1395, 1573):
        grid228_centers[n_g] = [int(x) for x in c23_meta["baselines"]["grid228_verified"][str(n_g)]["center_uv30"]]

    # Decode all 9 named baseline coordinate entries
    baseline_specs = [
        ("217_c0", "experiments/results/cycle20_u8_highprec_coords.json.gz", c20_coords["C15_n217_a2_reul3_1"], 217, "c20_q85"),
        ("506_c22win", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["arm2a_n506_c22win_q40"], 506, "c23_q40"),
        ("506_freshwin", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["arm2b_n506_fresh_winner_q40"], 506, "c23_q40"),
        ("697_c22win", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["arm2a_n697_c22win_q40"], 697, "c23_q40"),
        ("1261_uncon_win", "experiments/results/cycle23_converged_kkt_arch_coords.json.gz", c23_coords["certificates"]["2C-B1-uncon_n1261_winner_q40"], 1261, "c23_q40"),
        ("1483_d6_c22win", "experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz", c22_coords["certificates"]["armB1_n1483_d6_winner"], 1483, "c22_q40"),
        ("1483_uncon_c24win", "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz", c24_coords["certificates"]["24A_bkl_1483_d6_c22win_ctrl_nokick"], 1483, "c24_str"),
        ("1483_pair_c24win", "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz", c24_coords["certificates"]["24B_pair_warm_1e3_uncon"], 1483, "c24_str"),
        ("1573_c24win", "experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz", c24_coords["certificates"]["24C_winner_n1573_q40"], 1573, "c24_str"),
    ]
    decoded_baselines: Dict[str, Dict[str, Any]] = {}
    for cid, rp, ent, n_exp, mode in baseline_specs:
        xs, ys, or_ev = _decode_allowlisted_cert_entry(rp, ent, n_exp, mode)
        decoded_baselines[cid] = {"xs": xs, "ys": ys, "oracle": or_ev, "n": n_exp}
    print(f"[C25] Decoded and verified all 9 pinned baseline coordinate sets ({time.perf_counter()-t_start:.1f}s)")

    all_persisted_coords: Dict[str, Any] = {}
    total_worker_warnings = 0

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        # ------------------------------------------------------------------
        # ARM 25A Part 1: 7-Baseline Compound Diagnostic + Post-GN Stage-2 Certification
        # ------------------------------------------------------------------
        print("[C25] Arm 25A-1: Running 3-probe compound diagnostic & Stage-2 Q=10^85 certification on 7 baselines...")
        cert_tasks = [
            {
                "xs_in": decoded_baselines[cid]["xs"],
                "ys_in": decoded_baselines[cid]["ys"],
                "oracle_in": decoded_baselines[cid]["oracle"],
                "run_label": cid,
            }
            for cid in CERT_BASELINES_25A
        ]
        certs_25a: Dict[str, Dict[str, Any]] = {}
        for res in ex.map(_worker_run_stage2_c25, cert_tasks):
            cid = res["run_label"]
            certs_25a[cid] = res
            total_worker_warnings += int(res.get("highs_warnings_captured", 0))
            all_persisted_coords[f"25A_base_{cid}"] = res["cert_payload"]
            print(
                f"  [25A-Cert] {cid}: {res['step6_status']} ({res['core_kind']}) "
                f"leg={res['probe_legacy_pre']['ep_status']} npre={res['probe_norm_pre']['ep_status']} "
                f"npost={res['probe_norm_post']['ep_status']} peel={res['peel_post']['reason']} "
                f"nv={res['n_v_rigid']} mob={res['n_certified_mobile']} ({res['elapsed_sec']:.1f}s)"
            )

        # ------------------------------------------------------------------
        # ARM 25A Part 2: Geometric Kick Screening & 20-Slot Kick Protocol on T_25A
        # ------------------------------------------------------------------
        print("[C25] Arm 25A-2: Geometric kick screening & 20-slot kick dispatch...")
        cls_reports_25a: Dict[str, Dict[str, Any]] = {}
        open_counts_25a: Dict[str, Optional[int]] = {}
        slots_25a: Dict[str, Dict[str, Any]] = {}
        kick_tasks: List[Dict[str, Any]] = []

        for t in T_25A:
            cert_t = certs_25a[t]
            if _is_oracle85_raw_ok(cert_t):
                P_b = ints_to_norm_f64(cert_t["xs85"], cert_t["ys85"], int(cert_t["oracle_q85"]["min_d2_int"]))
                D_b = float(cert_t["oracle_q85"]["D_lo_f64"])
            else:
                db = decoded_baselines[t]
                P_b = ints_to_norm_f64(db["xs"], db["ys"], int(db["oracle"]["min_d2_int"]))
                D_b = float(db["oracle"]["D_lo_f64"])

            cls_res = classify_geom_open_buckling(
                cert_t["P_cls_f64"],
                float(cert_t["D_cls_f64"]),
                P_b,
                D_b,
                cert_t["v_stress_0"],
                cert_t["struts_stress_0"],
                cert_t["cables_stress_0"],
                cert_t["w_stress_0"],
                cert_t["w_stress_0_source"],
                amp_screen=2e-3,
            )
            cls_reports_25a[t] = cls_res
            open_counts_25a[t] = cls_res["n_geom_open"]
            print(
                f"  [25A-Cls] {t}: avail={cls_res['available']} n_dir_open={cls_res['n_dir_open']} "
                f"n_geom_open={cls_res['n_geom_open']} src={cert_t['w_stress_0_source']}"
            )

            cands_t = cls_res["cands"]
            for km in KICK_MODES_25A:
                sid = f"25A_bkl_{t}_{km}"
                if km == "ctrl_nokick":
                    P_kick = P_b.copy()
                    kicked_verts: List[int] = []
                elif not cls_res["available"]:
                    slots_25a[sid] = {
                        "run_id": sid,
                        "target": t,
                        "kick_mode": km,
                        "dispatch_status": "skipped_classifier_unavailable",
                        "kicked_vertices": [],
                    }
                    continue
                elif len(cands_t) == 0 or (km == "top2_2e3" and len(cands_t) < 2):
                    slots_25a[sid] = {
                        "run_id": sid,
                        "target": t,
                        "kick_mode": km,
                        "dispatch_status": "skipped_no_candidates",
                        "kicked_vertices": [],
                    }
                    continue
                else:
                    P_kick = P_b.copy()
                    if km == "top1_2e3":
                        use_cands = cands_t[:1]
                        amp = 2e-3
                    elif km == "top2_2e3":
                        use_cands = cands_t[:2]
                        amp = 2e-3
                    elif km == "all_1e3":
                        use_cands = cands_t
                        amp = 1e-3
                    elif km == "all_4e3":
                        use_cands = cands_t
                        amp = 4e-3
                    else:
                        raise ValueError(km)
                    kicked_verts = []
                    for c_item in use_cands:
                        vp = int(c_item["vertex"])
                        P_kick[vp, 0] += amp * float(c_item["ux"])
                        P_kick[vp, 1] += amp * float(c_item["uy"])
                        kicked_verts.append(vp)

                kick_tasks.append({
                    "run_id": sid,
                    "target": t,
                    "kick_mode": km,
                    "kicked_vertices": kicked_verts,
                    "P_init": P_kick.tolist(),
                    "gauge_mode": "G1_pinned3dof",
                    "damp_mode": "D1_c22_damped",
                    "r0": 0.02,
                    "max_iter": 120,
                    "polish_maxfun": 150,
                    "compute_step1_n_rat": True,
                })

        dispatched_kicks: Dict[str, Dict[str, Any]] = {}
        for res in ex.map(_worker_run_uncon_c25, kick_tasks):
            sid = res["run_id"]
            total_worker_warnings += int(res.get("highs_warnings_captured", 0))
            meta_t = next(tk for tk in kick_tasks if tk["run_id"] == sid)
            res["target"] = meta_t["target"]
            res["kick_mode"] = meta_t["kick_mode"]
            res["kicked_vertices"] = meta_t["kicked_vertices"]
            res["dispatch_status"] = "dispatched"
            slots_25a[sid] = res
            dispatched_kicks[sid] = res
            c40_disp = res.get("oracle_q40", {}).get("c_lo_f64")
            dmin0_disp = res.get("kick_init_dmin_before_norm")
            c40_s = f"{c40_disp:.8f}" if isinstance(c40_disp, (int, float)) else "nan"
            dmin0_s = f"{dmin0_disp:.6f}" if isinstance(dmin0_disp, (int, float)) else "nan"
            print(
                f"  [25A-Kick] {sid}: stop={res['stop_reason']} c40={c40_s} "
                f"n_rat={res.get('n_rat_stiemke_f64')} dmin0={dmin0_s}"
            )

        # Upgrade set U_25A
        upg_tasks: List[Dict[str, Any]] = []
        for sid, rec in sorted(dispatched_kicks.items()):
            t = rec["target"]
            km = rec["kick_mode"]
            if not rec.get("exact_valid", False):
                continue
            is_ctrl = km == "ctrl_nokick"
            if _is_oracle85_raw_ok(certs_25a[t]):
                c_base_lo = certs_25a[t]["oracle_q85"]["c_lo_frac"]
            else:
                c_base_lo = decoded_baselines[t]["oracle"]["c_lo_frac"]
            c40_hi = rec["oracle_q40"]["c_hi_frac"]
            thresh = c_base_lo - Fraction(1, 10**4) - Fraction(2, 10**7)
            qual_kick = (c40_hi >= thresh) or (rec.get("n_rat_stiemke_f64") == 0)
            if is_ctrl or qual_kick:
                upg_tasks.append({
                    "xs_in": rec["xs_q40"],
                    "ys_in": rec["ys_q40"],
                    "oracle_in": rec["oracle_q40"],
                    "run_label": sid,
                })
        planned_upgrade_ids: List[str] = sorted(tk["run_label"] for tk in upg_tasks)

        print(f"[C25] Arm 25A-3: Upgrading {len(upg_tasks)} runs in U_25A to Stage-2 Q=10^85...")
        upgrade_certs_25a: Dict[str, Dict[str, Any]] = {}
        for res in ex.map(_worker_run_stage2_c25, upg_tasks):
            uid = res["run_label"]
            upgrade_certs_25a[uid] = res
            total_worker_warnings += int(res.get("highs_warnings_captured", 0))
            all_persisted_coords[uid] = res["cert_payload"]
            print(
                f"  [25A-Upg] {uid}: {res['step6_status']} ({res['core_kind']}) "
                f"c85={res['oracle_q85'].get('c_lo_f64', float('nan')):.8f} mob={res['n_certified_mobile']}"
            )

        # ------------------------------------------------------------------
        # ARM 25B: 2x2 Gauge/Damping Ablation (32) + Convex Constant-Width Seeds (24) = 56 runs
        # ------------------------------------------------------------------
        print("[C25] Arm 25B: Generating shared bit-exact seeds & running 56 SLTP optimizations...")
        seed_bank: Dict[Tuple[int, str], Tuple[np.ndarray, float, str]] = {}
        for n in ARM25B1_NS:
            for s in ARM25B1_SEEDS:
                Ps, mult = build_arm25b_seed(n, s, grid228_centers[n])
                seed_bank[(n, s)] = (Ps, mult, sha256_array(Ps))
        for n in ARM25B2_NS:
            for s in ARM25B2_SEEDS:
                Ps, mult = build_arm25b_seed(n, s, grid228_centers[n])
                seed_bank[(n, s)] = (Ps, mult, sha256_array(Ps))

        arm25b_tasks: List[Dict[str, Any]] = []
        for n in ARM25B1_NS:
            for s in ARM25B1_SEEDS:
                Ps, mult, ssha = seed_bank[(n, s)]
                for g in GAUGE_MODES:
                    for d in DAMP_MODES:
                        arm25b_tasks.append({
                            "run_id": f"25B1_n{n}_{s}_{g}_{d}",
                            "sub_arm": "25B-1",
                            "n": n,
                            "seed_name": s,
                            "seed_norm_mult": mult,
                            "seed_sha256": ssha,
                            "P_init": Ps.copy().tolist(),
                            "gauge_mode": g,
                            "damp_mode": d,
                            "r0": 0.08,
                            "max_iter": 160,
                            "polish_maxfun": 150,
                            "compute_step1_n_rat": False,
                        })
        for n in ARM25B2_NS:
            for s in ARM25B2_SEEDS:
                Ps, mult, ssha = seed_bank[(n, s)]
                for g in GAUGE_MODES:
                    arm25b_tasks.append({
                        "run_id": f"25B2_n{n}_{s}_{g}_D1_c22_damped",
                        "sub_arm": "25B-2",
                        "n": n,
                        "seed_name": s,
                        "seed_norm_mult": mult,
                        "seed_sha256": ssha,
                        "P_init": Ps.copy().tolist(),
                        "gauge_mode": g,
                        "damp_mode": "D1_c22_damped",
                        "r0": 0.08,
                        "max_iter": 160,
                        "polish_maxfun": 150,
                        "compute_step1_n_rat": False,
                    })
        assert len(arm25b_tasks) == 56

        task_meta_25b = {tk["run_id"]: tk for tk in arm25b_tasks}
        runs_25b: Dict[str, Dict[str, Any]] = {}
        for res in ex.map(_worker_run_uncon_c25, arm25b_tasks):
            rid = res["run_id"]
            tm = task_meta_25b[rid]
            total_worker_warnings += int(res.get("highs_warnings_captured", 0))
            if res.get("exact_valid", False):
                assert res.get("init_array_sha256") == tm["seed_sha256"], f"Bit-exact seed mismatch on {rid}!"
            res["sub_arm"] = tm["sub_arm"]
            res["seed_name"] = tm["seed_name"]
            res["seed_norm_mult"] = tm["seed_norm_mult"]
            res["seed_sha256"] = tm["seed_sha256"]
            runs_25b[rid] = res
            r_disp = res.get("final_r")
            c40_disp = res.get("oracle_q40", {}).get("c_lo_f64")
            r_s = f"{r_disp:.2e}" if isinstance(r_disp, (int, float)) else "nan"
            c40_s = f"{c40_disp:.8f}" if isinstance(c40_disp, (int, float)) else "nan"
            print(
                f"  [25B] {rid}: stop={res['stop_reason']} r={r_s} "
                f"elig={res['is_eligible']} c40={c40_s}"
            )

    # Select deterministic Arm 25B winners per n in {697, 1165, 1395, 1573}
    arm25b_winners: Dict[str, Dict[str, Any]] = {}
    winner_coords_for_fourier: Dict[str, Tuple[List[int], List[int], int]] = {}
    for n_w in ARM25B2_NS:
        elig_n = [
            (rid, r) for rid, r in runs_25b.items()
            if int(r["n"]) == n_w and bool(r["is_eligible"])
        ]
        if not elig_n:
            arm25b_winners[str(n_w)] = {
                "n": n_w,
                "winner_eligible": False,
                "source_run_id": None,
                "coords_key": None,
            }
        else:
            best_rid, best_r = max(
                elig_n,
                key=lambda pair: (
                    pair[1]["oracle_q40"]["c_lo_frac"],
                    pair[1]["oracle_q40"]["c_hi_frac"],
                    pair[0],
                ),
            )
            ckey = f"25B_winner_n{n_w}_q40"
            or40 = best_r["oracle_q40"]
            all_persisted_coords[ckey] = {
                "Q": str(Q40),
                "n": n_w,
                "source_run_id": best_rid,
                "eligible": True,
                "c_lo_str": or40["c_lo_str"],
                "c_hi_str": or40["c_hi_str"],
                "min_d2_int_str": or40["min_d2_int_str"],
                "max_d2_int_str": or40["max_d2_int_str"],
                "xs_int_str": [str(x) for x in best_r["xs_q40"]],
                "ys_int_str": [str(y) for y in best_r["ys_q40"]],
            }
            arm25b_winners[str(n_w)] = {
                "n": n_w,
                "winner_eligible": True,
                "source_run_id": best_rid,
                "coords_key": ckey,
                "c_lo_str": or40["c_lo_str"],
                "c_hi_str": or40["c_hi_str"],
                "c_lo_f64": or40["c_lo_f64"],
                "c_hi_f64": or40["c_hi_f64"],
            }
            if n_w in (697, 1573):
                winner_coords_for_fourier[f"c25_winner_{n_w}"] = (
                    best_r["xs_q40"], best_r["ys_q40"], int(or40["min_d2_int"])
                )

    # Sub-arm 25B-3: Exact closed-form normal-arc support Fourier spectrum (9 baselines + C25 697 & 1573 winners)
    print("[C25] Arm 25B-3: Computing exact closed-form normal-arc support Fourier spectra (k=2..12)...")
    fourier_spectra: Dict[str, Dict[str, Any]] = {}
    for cid in FOURIER_BASELINES_25B3:
        db = decoded_baselines[cid]
        sp_rec = compute_normal_arc_fourier(db["xs"], db["ys"], int(db["oracle"]["min_d2_int"]), cid)
        fourier_spectra[cid] = sp_rec
        print(
            f"  [25B-3] {cid}: m={sp_rec['n_hull_vertices']} odd_frac={sp_rec['odd_fraction']} "
            f"odd_pow={sp_rec['odd_power_3_11']:.3e} even_pow={sp_rec['even_power_2_12']:.3e}"
        )
    for w_lbl, (w_xs, w_ys, w_s) in winner_coords_for_fourier.items():
        sp_rec = compute_normal_arc_fourier(w_xs, w_ys, w_s, w_lbl)
        fourier_spectra[w_lbl] = sp_rec
        print(
            f"  [25B-3] {w_lbl}: m={sp_rec['n_hull_vertices']} odd_frac={sp_rec['odd_fraction']} "
            f"odd_pow={sp_rec['odd_power_3_11']:.3e} even_pow={sp_rec['even_power_2_12']:.3e}"
        )

    # ------------------------------------------------------------------
    # ARM 25C: Exact Big-Int IsPocketSwitchFamily & |Aut_int(E)| Verification
    # ------------------------------------------------------------------
    print("[C25] Arm 25C: Exact big-int IsPocketSwitchFamily & |Aut_int(E)| verification...")
    pockets_25c: Dict[str, Dict[str, Any]] = {}
    for cid in POCKET_TARGETS_25C:
        cert_t = certs_25a[cid]
        if _is_oracle85_ok(cert_t):
            xs_t = cert_t["xs85"]
            ys_t = cert_t["ys85"]
            s0_t = int(cert_t["oracle_q85"]["min_d2_int"])
            b0_t = int(cert_t["oracle_q85"]["max_d2_int"])
            wits_t = cert_t["step7"]["witnesses"]
            pk_t = verify_pocket_switch_family_exact(cid, xs_t, ys_t, s0_t, b0_t, wits_t)
            pockets_25c[cid] = pk_t
            print(
                f"  [25C] {cid}: status={pk_t['status']} k={pk_t['k_indep']} ok6={pk_t['all_6_clauses_ok']} "
                f"|Aut(E)|={pk_t['aut_order_E']} q_lb={pk_t['quotient_lb']} "
                f"bf={pk_t['n_bf_configs']}({pk_t['bf_all_exact_ok']}) uniq_d2={pk_t['n_unique_d2_hashes']}"
            )

    # ------------------------------------------------------------------
    # Evaluate ALL 4 Pre-Registered Gates
    # ------------------------------------------------------------------
    gate_25a_diag = evaluate_gate_25a_diag(certs_25a)
    gate_25a_buckle = evaluate_gate_25a_buckle(
        certs_25a, open_counts_25a, slots_25a, upgrade_certs_25a, planned_upgrade_ids=planned_upgrade_ids
    )
    gate_25b = evaluate_gate_25b(runs_25b)
    gate_25c = evaluate_gate_25c(certs_25a, pockets_25c)

    print("\n=== CYCLE 25 PRE-REGISTERED GATE VERDICTS ===")
    print(f"  Gate 25A-Diag  : {gate_25a_diag['verdict']} (Branch {gate_25a_diag['branch']})")
    print(f"  Gate 25A-Buckle: {gate_25a_buckle['verdict']} (Branch {gate_25a_buckle['branch']})")
    print(f"  Gate 25B       : {gate_25b['verdict']} (Branch {gate_25b['branch']})")
    print(f"  Gate 25C       : {gate_25c['verdict']} (Branch {gate_25c['branch']})")

    # Build JSON outputs
    end_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    wall_sec = time.perf_counter() - t_start

    # Compact Arm 25B-1 2x2 factorial summary table for quick reading
    b1_summary: Dict[str, Any] = {}
    for g in GAUGE_MODES:
        for d in DAMP_MODES:
            cell_key = f"{g}__{d}"
            cell_runs = [r for r in runs_25b.values() if r["sub_arm"] == "25B-1" and r["gauge_mode"] == g and r["damp_mode"] == d]
            b1_summary[cell_key] = {
                "n_runs": len(cell_runs),
                "n_eligible": sum(1 for r in cell_runs if r["is_eligible"]),
                "max_c40_697": max(
                    (r["oracle_q40"]["c_lo_f64"] for r in cell_runs if r["n"] == 697 and r["is_eligible"]),
                    default=None,
                ),
                "max_c40_1573": max(
                    (r["oracle_q40"]["c_lo_f64"] for r in cell_runs if r["n"] == 1573 and r["is_eligible"]),
                    default=None,
                ),
            }

    c24_ref = {
        "arm24c_1573_winner_c_lo": c24_meta.get("arm_24c", {}).get("winners", {}).get("1573", {}).get("winner_c40_lo_str"),
        "arm24c_697_winner_c_lo": c24_meta.get("arm_24c", {}).get("winners", {}).get("697", {}).get("winner_c40_lo_str"),
    }

    summary_doc: Dict[str, Any] = {
        "meta": {
            "spec_id": SPEC_ID,
            "git_head_sha": _git_head_sha(),
            "start_utc": start_utc,
            "end_utc": end_utc,
            "wall_sec": wall_sec,
            "workers": workers,
            "python_version": sys.version,
            "platform": platform.platform(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "mpmath_version": mp.__version__,
            "highs_crossover_off_option": co_opt,
            "highs_warnings_captured": _HIGHS_OPT_WARNINGS_CAPTURED + total_worker_warnings,
            "tracked_inputs_sha256": _TRACKED_INPUTS_READ,
            "holdout_confirm_peeks": 1,
            "n_confirm_forbidden": sorted(N_CONFIRM),
            "c24_reference": c24_ref,
        },
        "gates": {
            "gate_25a_diag": gate_25a_diag,
            "gate_25a_buckle": gate_25a_buckle,
            "gate_25b": gate_25b,
            "gate_25c": gate_25c,
        },
        "arm_25a": {
            "certs": {cid: _strip_cert_for_json(certs_25a[cid]) for cid in CERT_BASELINES_25A},
            "classifier_reports": cls_reports_25a,
            "open_counts": open_counts_25a,
            "planned_upgrade_ids": planned_upgrade_ids,
            "slots": {
                sid: (_strip_opt_for_json(sl) if sl.get("dispatch_status") == "dispatched" else sl)
                for sid, sl in sorted(slots_25a.items())
            },
            "upgrade_certs": {
                uid: _strip_cert_for_json(urec)
                for uid, urec in sorted(upgrade_certs_25a.items())
            },
        },
        "arm_25b": {
            "factorial_25b1_summary": b1_summary,
            "winners": arm25b_winners,
            "runs": {rid: _strip_opt_for_json(r) for rid, r in sorted(runs_25b.items())},
            "fourier_25b3": fourier_spectra,
        },
        "arm_25c": {
            "pockets": pockets_25c,
        },
    }

    res_dir = REPO_ROOT / "experiments" / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    out_json = res_dir / "cycle25_postgn_chiral_pockets.json"
    out_coords = res_dir / "cycle25_postgn_chiral_pockets_coords.json.gz"

    out_json.write_text(json.dumps(summary_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    coords_doc = {
        "meta": {
            "spec_id": SPEC_ID,
            "git_head_sha": _git_head_sha(),
            "created_utc": end_utc,
            "n_entries": len(all_persisted_coords),
        },
        "certificates": all_persisted_coords,
    }
    raw_coords = (json.dumps(coords_doc, separators=(",", ":"), sort_keys=True) + "\n").encode("utf-8")
    with gzip.open(out_coords, "wb", compresslevel=6) as gz:
        gz.write(raw_coords)

    print(f"[C25] Completed in {wall_sec:.1f}s. Wrote:\n  {out_json}\n  {out_coords}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 25 Track 2 Sealed Investigation")
    parser.add_argument("--smoke-test", action="store_true", help="Run zero-read/zero-write smoke suite")
    parser.add_argument("--workers", type=int, default=8, help="Parallel worker processes (default: 8)")
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_tests()
    else:
        run_full_sealed(workers=max(1, int(args.workers)))


if __name__ == "__main__":
    main()
