#!/usr/bin/env python3
"""
Phase 0 / Probe 0.4a (`Benchmark 2b-i`): GPU (`10,000`-Replica PyTorch/CUDA) vs.
Matched 18-Core CPU Primal Optimization Shootout & Layer-1 Exact Integer Witness
Certifier (`Gate P0-4`).

Project 103 (`research/103-gpu`) — Sealed Spec 007 v11 §3 (`Probe 0.4a`) & §4 (`Gate P0-4`).

Key Invariants:
  - Fixed 11 sizes: `[16, 21, 22, 29, 10, 12, 13, 14, 15, 18, 20]`
  - Deterministic base seed per size: `103400 + n`
  - Hard per-size wall-clock cap: `--cap-sec 150` (default `150.0` seconds)
  - Early stopping triggers whenever `grad_inf_norm < 1e-12` holds for `50`
    consecutive Augmented-Lagrangian KKT stationarity steps (independently of
    target attainment, per Spec 007 §3) OR upon hitting `cap_sec`.
  - ZERO GPU/float proof trust: every candidate upper bound is quantized at
    `Q = 10^12` and verified strictly in exact Python `int` / `Fraction`
    arithmetic (`min_d2 > 0`, exact `max_d2 / min_d2`), exported in
    `project103.gpu_certified.primal_witness.v11` schema (100% compatible with
    standalone `--verify-witnesses` and `benchmark0_colab_probe.py --verify-witnesses`).
  - ZERO synthetic fill (`assay I6.a`–`I6.c`): right-censored
    `time_to_first_verified_target` remains `null` (listed in `censored_sizes`
    and `unknown_fields` / `n_unknown`), and JSON enforces `allow_nan=False`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import (
    ProcessPoolExecutor,
    ThreadPoolExecutor,
    TimeoutError as FuturesTimeoutError,
    as_completed,
)
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

try:
    import numpy as np
    from scipy.optimize import least_squares, linprog, lsq_linear, minimize
    _HAS_NUMPY_SCIPY = True
except ImportError:  # Allows stdlib-only `--verify-witnesses` & `--self-test` on minimal Python installs
    np = None  # type: ignore[assignment]
    least_squares = linprog = lsq_linear = minimize = None  # type: ignore[assignment]
    _HAS_NUMPY_SCIPY = False

SCHEMA_VERSION = "project103.gpu_certified.probe04a.v1"
WITNESS_SCHEMA_VERSION = "project103.gpu_certified.primal_witness.v11"

LOCKED_SIZES: list[int] = [16, 21, 22, 29, 10, 12, 13, 14, 15, 18, 20]
BASE_SEED_OFFSET = 103400
QUANTIZATION_SCALE_Q = 10**12
MATCH_TOL = Fraction(1, 10**9)
EXPECTED_HUANG_SHA256 = (
    "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"
)

# Berthold, Kamp, Mexi, Pokutta & Polik (Jan 2026, arXiv:2601.05943, Table 1, C045 [V]):
# Upward-rounded 5-decimal bounds (true pre-ceiling value in (T - 10^-5, T]).
B1_DISPLAY_BOUNDS_STR: dict[int, str] = {
    16: "12.88924",
    21: "17.77499",
    22: "19.05398",
    29: "25.92460",
}

# Huang (Dec 2026, Zenodo v1 `ppl083_results.json`, SHA d4a1cf9a...eb8f, C029 [V]):
# Exact rational Krawczyk-certified squared diameter brackets `[num_lo / den, num_hi / den]`.
# Embedded verbatim so Google Colab runs 100% standalone even without `papers_local/`.
HUANG_C029_BRACKETS: dict[int, tuple[int, int, int]] = {
    10: (
        19283637910390504718976141566366904187177,
        19283637910390504718976141566866904187177,
        2500000000000000000000000000000000000000,
    ),
    12: (
        10580127018922193233818615853639680917357,
        10580127018922193233818615853889680917357,
        1250000000000000000000000000000000000000,
    ),
    13: (
        99300357887730309050644953807958608283421,
        99300357887730309050644953809958608283421,
        10000000000000000000000000000000000000000,
    ),
    14: (
        27486794764182559073445657626247700100897,
        27486794764182559073445657626747700100897,
        2500000000000000000000000000000000000000,
    ),
    15: (
        120384382779286752261469120371604402234400,
        120384382779286752261469120371604402234401,
        10000000000000000000000000000000000000000,
    ),
    16: (
        5155691963077602524929375533698342123487,
        5155691963077602524929375533778342123487,
        400000000000000000000000000000000000000,
    ),
    18: (
        147252760916858279265341201102201938586167,
        147252760916858279265341201104201938586167,
        10000000000000000000000000000000000000000,
    ),
    20: (
        167345255009218050022436110964715204337789,
        167345255009218050022436110966715204337789,
        10000000000000000000000000000000000000000,
    ),
}

SMOOTH_CONTINUATION_STAGES: list[tuple[float, float, int]] = [
    (4.0, 25.0, 45),
    (16.0, 120.0, 60),
    (64.0, 600.0, 75),
    (256.0, 3000.0, 85),
    (1024.0, 20000.0, 90),
    (8192.0, 200000.0, 90),
]

HOP_CONTINUATION_STAGES: list[tuple[float, float, int]] = [
    (32.0, 300.0, 55),
    (256.0, 3000.0, 75),
    (2048.0, 40000.0, 85),
    (16384.0, 300000.0, 85),
]

# Matched protocol constants shared identically across CPU and CUDA backends
ELITE_POLISH_PER_WAVE = 18
SLP_POLISH_ITERS = 35


class _DeadlineReached(Exception):
    """Internal control-flow signal raised when hard per-size wall-clock deadline triggers."""


_NATIVE_SOLVER_POOL: ThreadPoolExecutor | None = None
_NATIVE_SOLVER_PID: int | None = None


def _get_native_solver_pool() -> ThreadPoolExecutor:
    global _NATIVE_SOLVER_POOL, _NATIVE_SOLVER_PID
    cur_pid = os.getpid()
    if _NATIVE_SOLVER_POOL is None or _NATIVE_SOLVER_PID != cur_pid:
        _NATIVE_SOLVER_POOL = ThreadPoolExecutor(max_workers=1, thread_name_prefix="p04a_native")
        _NATIVE_SOLVER_PID = cur_pid
    return _NATIVE_SOLVER_POOL


def _call_native_with_deadline(
    deadline: float | None,
    min_rem_sec: float,
    fn: Any,
    *args: Any,
    **kwargs: Any,
) -> tuple[bool, Any]:
    """
    Executes a native SciPy/HiGHS call under a strict wall-clock `deadline`:
      - Refuses to start if `deadline - time.perf_counter() <= min_rem_sec`.
      - Enforces a hard wall-clock wait cap (`rem - 0.02s`) via a single-worker
        thread pool so even a slow or blocking native/mocked call returns cleanly
        before `deadline` without blocking on thread join.
    """
    global _NATIVE_SOLVER_POOL
    if deadline is None:
        return True, fn(*args, **kwargs)
    rem = deadline - time.perf_counter()
    if rem <= min_rem_sec:
        return False, None
    pool = _get_native_solver_pool()
    fut = pool.submit(fn, *args, **kwargs)
    wait_sec = max(0.01, rem - 0.08)
    try:
        return True, fut.result(timeout=wait_sec)
    except (FuturesTimeoutError, _DeadlineReached):
        try:
            pool.shutdown(wait=False, cancel_futures=True)
        except TypeError:
            pool.shutdown(wait=False)
        _NATIVE_SOLVER_POOL = None
        return False, None


def trajectory_seed(base_seed: int, traj_index: int) -> int:
    """Deterministic trajectory seed schedule shared identically by CPU and CUDA."""
    return base_seed * 1_000_000 + traj_index


def hop_count_for_size(n: int) -> int:
    """Matched per-trajectory contact-perturbation hop count shared by CPU and CUDA."""
    return 2 if n >= 16 else 1


class VerificationError(RuntimeError):
    """Raised when any exact Layer-1 integer witness check fails."""


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd_capture(cmd: list[str]) -> str | None:
    if not cmd or shutil.which(cmd[0]) is None:
        return None
    try:
        return subprocess.check_output(cmd, stderr=subprocess.DEVNULL, text=True, timeout=10.0).strip()
    except Exception:
        return None


# ---------------------------------------------------------------------------
# 1. Exact Reference Target Precedence & Layer-1 Integer Witness Certifier
# ---------------------------------------------------------------------------

def verify_non_collinear_2d_int(
    int_coords: list[list[int]] | list[tuple[int, int]],
) -> None:
    """Requires genuine 2D spread (at least one non-zero triangle signed area for n >= 3)."""
    n = len(int_coords)
    if n < 3:
        return
    x0, y0 = int_coords[0][0], int_coords[0][1]
    for j in range(1, n):
        dx1 = int_coords[j][0] - x0
        dy1 = int_coords[j][1] - y0
        for k in range(j + 1, n):
            dx2 = int_coords[k][0] - x0
            dy2 = int_coords[k][1] - y0
            if dx1 * dy2 - dy1 * dx2 != 0:
                return
    raise VerificationError(f"Degenerate collinear 1D configuration (n={n}, all triangle areas == 0)")


def _verify_a5_reference_consistency(n_val: int, ratio_frac: Fraction) -> None:
    """
    Verifies that an archived A5 reference D^2 belongs to the locked N_DEV set and is
    consistent with known verified B1 display ceilings (`<= B1_frac`) and C029 brackets.
    """
    _require(n_val in LOCKED_SIZES, f"A5 record size n={n_val} is outside locked Phase 0 sizes")
    _require(ratio_frac > Fraction(1, 1), f"A5 record n={n_val} has impossible D^2={ratio_frac} <= 1 for n >= 3")
    if n_val in B1_DISPLAY_BOUNDS_STR:
        b1_frac = Fraction(B1_DISPLAY_BOUNDS_STR[n_val])
        _require(
            ratio_frac <= b1_frac,
            f"A5 record n={n_val} D^2={float(ratio_frac):.8f} exceeds verified B1 ceiling {B1_DISPLAY_BOUNDS_STR[n_val]}",
        )
    if n_val in HUANG_C029_BRACKETS:
        _, n_hi, den = HUANG_C029_BRACKETS[n_val]
        c029_hi = Fraction(n_hi, den) + MATCH_TOL
        _require(
            ratio_frac <= c029_hi,
            f"A5 record n={n_val} D^2={float(ratio_frac):.12f} exceeds verified Huang C029 bracket",
        )


def _validate_verified_a5_entry(n_val: int, rec: dict[str, Any]) -> None:
    """Fail-closed validator for any entry in `extra_a5_records` (blocks unverified dicts)."""
    _require(isinstance(rec, dict) and rec.get("n") == n_val, f"Malformed A5 record object for n={n_val}")
    src_file = rec.get("source_file")
    src_sha = rec.get("source_sha256")
    _require(
        isinstance(src_file, str) and bool(src_file.strip()),
        f"A5 record n={n_val} missing verified source_file",
    )
    _require(
        isinstance(src_sha, str)
        and re.fullmatch(r"[0-9a-f]{64}", src_sha) is not None
        and src_sha != ("0" * 64),
        f"A5 record n={n_val} has invalid or all-zero source_sha256",
    )
    sp = Path(src_file)
    _require(sp.is_file() and sp.stat().st_size > 0, f"A5 record n={n_val} source_file missing on disk: {sp}")
    actual_sha = sha256_file(sp)
    _require(
        actual_sha == src_sha,
        f"A5 record n={n_val} live source_file SHA-256 mismatch ({actual_sha} != {src_sha})",
    )
    _require(rec.get("non_collinear_2d_verified") is True, f"A5 record n={n_val} lacks 2D non-collinearity proof")
    r_lo = rec.get("ref_lo_frac")
    r_hi = rec.get("ref_hi_frac")
    _require(
        isinstance(r_lo, Fraction) and isinstance(r_hi, Fraction) and r_lo == r_hi,
        f"A5 record n={n_val} lacks exact Fraction reference bounds",
    )
    _verify_a5_reference_consistency(n_val, r_hi)


def load_and_verify_a5_archive_receipt(receipt_path: Path) -> dict[int, dict[str, Any]]:
    """
    Loads and fail-closed Layer-1 verifies an explicit `--a5-archive-receipt` JSON:
      {
        "source_file": "...",         # REQUIRED existing external archive file on disk
        "source_sha256": "<64-hex>",  # REQUIRED non-zero 64-hex SHA-256 matching source_file live
        "records": {
          "21": {"coords_int": [[x, y], ...]}
        }
      }
    (Backward-compatible aliases `archive_path` / `archive_sha256` are accepted ONLY when they
    point to an existing external file on disk with a non-zero live-verified SHA-256; self-contained
    receipts without an on-disk `source_file` or with all-zero/mismatched digests are strictly rejected.)
    Every archived A5 record MUST pass `verify_primal_witness_exact_int`, `verify_non_collinear_2d_int`,
    and `_verify_a5_reference_consistency`.
    """
    _require(receipt_path.is_file() and receipt_path.stat().st_size > 0, f"A5 receipt missing: {receipt_path}")
    resolved_receipt = receipt_path.resolve()
    raw = json.loads(resolved_receipt.read_text(encoding="utf-8"))
    _require(isinstance(raw, dict), "A5 archive receipt must be a JSON object")

    sf_raw = raw.get("source_file")
    ap_raw = raw.get("archive_path")
    if sf_raw is not None and ap_raw is not None:
        _require(sf_raw == ap_raw, "Conflicting source_file and archive_path in A5 receipt")
    src_str = sf_raw if sf_raw is not None else ap_raw
    _require(
        isinstance(src_str, str) and bool(src_str.strip()),
        "A5 receipt requires an on-disk source_file (self-contained receipts without source_file are rejected)",
    )
    assert isinstance(src_str, str)

    src_path = Path(src_str)
    if not src_path.is_absolute():
        src_path = (resolved_receipt.parent / src_path).resolve()
    else:
        src_path = src_path.resolve()
    _require(src_path.is_file() and src_path.stat().st_size > 0, f"A5 source_file does not exist or is empty: {src_path}")
    _require(src_path != resolved_receipt, "A5 source_file cannot point to the receipt file itself")

    ss_raw = raw.get("source_sha256")
    as_raw = raw.get("archive_sha256")
    if ss_raw is not None and as_raw is not None:
        _require(ss_raw == as_raw, "Conflicting source_sha256 and archive_sha256 in A5 receipt")
    src_sha = ss_raw if ss_raw is not None else as_raw
    _require(
        isinstance(src_sha, str)
        and re.fullmatch(r"[0-9a-f]{64}", src_sha) is not None
        and src_sha != ("0" * 64),
        f"A5 receipt requires a valid non-zero 64-char lowercase hex source_sha256; got {src_sha!r}",
    )
    assert isinstance(src_sha, str)

    actual_sha = sha256_file(src_path)
    _require(
        actual_sha == src_sha,
        f"A5 source_file SHA-256 mismatch: computed {actual_sha}, expected {src_sha!r}",
    )

    records = raw.get("records")
    _require(isinstance(records, dict) and len(records) > 0, "A5 receipt must have non-empty records map")
    verified: dict[int, dict[str, Any]] = {}
    for k, rec in records.items():
        n_val = int(str(k).lstrip("n"))
        _require(isinstance(rec, dict) and "coords_int" in rec, f"A5 record n={n_val} lacks replayable coords_int")
        coords_int = rec["coords_int"]
        checked = verify_primal_witness_exact_int(coords_int)
        _require(checked["n"] == n_val, f"A5 record n={n_val} coordinate count mismatch ({checked['n']})")
        verify_non_collinear_2d_int(coords_int)
        ratio_frac: Fraction = checked["_exact_ratio_frac"]
        _verify_a5_reference_consistency(n_val, ratio_frac)
        entry = {
            "n": n_val,
            "source": f"Verified_A5_Archive_Receipt:{src_sha[:16]}",
            "source_file": str(src_path),
            "source_sha256": src_sha,
            "archive_sha256": src_sha,
            "non_collinear_2d_verified": True,
            "ref_lo_frac": ratio_frac,
            "ref_hi_frac": ratio_frac,
        }
        _validate_verified_a5_entry(n_val, entry)
        verified[n_val] = entry
    return verified


def get_size_reference_spec(
    n: int,
    extra_a5_records: dict[int, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """
    Spec 007 v11 §3 Probe 0.4a & §4 Gate P0-4 Reference Precedence:
      - `C029` (`n in 10..20`) or verified `--a5-archive-receipt` provides an archived
        replayable/exact `A5` reference (`has_archived_replayable_a5_ref = True`), unlocking
        `strict_record_improved_vs_archived_a5` (`exact_D2_ub < a5_ref_lo - 10^-9`) and
        setting precedence target `<= D_ref^2 + 10^-9`.
      - Display-only 5-decimal `B1` Table 1 entries (`n in {21, 22, 29}` without an archived
        replayable A5 receipt) set `has_archived_replayable_a5_ref = False`: they define the
        `B1` display precedence target `<= T_B1`, and `strict_record_improved_vs_b1_display`
        is tracked separately for telemetry ONLY — NEVER counted as an archived A5 improvement!
    """
    b1_str = B1_DISPLAY_BOUNDS_STR.get(n)
    b1_frac = Fraction(b1_str) if b1_str is not None else None
    b1_strict_imp_frac = (b1_frac - Fraction(1, 10**5) - MATCH_TOL) if b1_frac is not None else None
    extra_rec = extra_a5_records.get(n) if extra_a5_records is not None else None
    if extra_rec is not None:
        _validate_verified_a5_entry(n, extra_rec)

    if n in HUANG_C029_BRACKETS:
        n_lo, n_hi, den = HUANG_C029_BRACKETS[n]
        z_lo = Fraction(n_lo, den)
        z_hi = Fraction(n_hi, den)
        src = "Huang_2026_C029_Krawczyk_exact"
        if extra_rec is not None and extra_rec["ref_lo_frac"] < z_lo:
            z_lo = extra_rec["ref_lo_frac"]
            z_hi = extra_rec["ref_hi_frac"]
            src = extra_rec["source"]
        prec_target = z_hi + MATCH_TOL
        strict_imp = z_lo - MATCH_TOL
        return {
            "n": n,
            "is_b1_size": n in B1_DISPLAY_BOUNDS_STR,
            "reference_source": src,
            "has_archived_replayable_a5_ref": True,
            "a5_ref_lo_frac": z_lo,
            "a5_strict_improvement_frac": strict_imp,
            "ref_lo_frac": z_lo,
            "ref_hi_frac": z_hi,
            "precedence_target_frac": prec_target,
            "b1_display_str": b1_str,
            "b1_display_frac": b1_frac,
            "b1_display_strict_improvement_frac": b1_strict_imp_frac,
            "precedence_target_display": f"{float(prec_target):.12f}",
            "ref_D2_midpoint_display": f"{float((z_lo + z_hi) / 2):.15f}",
        }

    if extra_rec is not None:
        z_lo = extra_rec["ref_lo_frac"]
        z_hi = extra_rec["ref_hi_frac"]
        prec_target = z_hi + MATCH_TOL
        strict_imp = z_lo - MATCH_TOL
        return {
            "n": n,
            "is_b1_size": n in B1_DISPLAY_BOUNDS_STR,
            "reference_source": extra_rec["source"],
            "has_archived_replayable_a5_ref": True,
            "a5_ref_lo_frac": z_lo,
            "a5_strict_improvement_frac": strict_imp,
            "ref_lo_frac": z_lo,
            "ref_hi_frac": z_hi,
            "precedence_target_frac": prec_target,
            "b1_display_str": b1_str,
            "b1_display_frac": b1_frac,
            "b1_display_strict_improvement_frac": b1_strict_imp_frac,
            "precedence_target_display": f"{float(prec_target):.12f}",
            "ref_D2_midpoint_display": f"{float((z_lo + z_hi) / 2):.15f}",
        }

    _require(b1_frac is not None and b1_str is not None, f"Missing reference for n={n}")
    assert b1_frac is not None and b1_str is not None
    ref_lo_b1 = b1_frac - Fraction(1, 10**5)
    return {
        "n": n,
        "is_b1_size": True,
        "reference_source": "Berthold_2026_B1_Table1_ceil_5dec",
        "has_archived_replayable_a5_ref": False,
        "a5_ref_lo_frac": None,
        "a5_strict_improvement_frac": None,
        "ref_lo_frac": ref_lo_b1,
        "ref_hi_frac": b1_frac,
        "precedence_target_frac": b1_frac,
        "b1_display_str": b1_str,
        "b1_display_frac": b1_frac,
        "b1_display_strict_improvement_frac": b1_strict_imp_frac,
        "precedence_target_display": b1_str,
        "ref_D2_midpoint_display": b1_str,
    }


def verify_local_huang_archive_if_present(repo_root: Path) -> dict[str, Any]:
    p = repo_root / "papers_local" / "huang_2026" / "zenodo_v1" / "ppl083_results.json"
    if not p.exists():
        return {"present": False, "sha256_verified": None, "brackets_cross_checked": False}
    sha = sha256_file(p)
    _require(sha == EXPECTED_HUANG_SHA256, f"ppl083_results.json SHA mismatch: {sha}")
    raw = json.loads(p.read_text(encoding="utf-8"))
    by_n = {row["n"]: row for row in raw["packings"]}
    for n, (n_lo, n_hi, den) in HUANG_C029_BRACKETS.items():
        row = by_n[n]
        if n != 15:
            c_last = Fraction(row["center"][-1])
            rad = Fraction(row["radius"])
            _require(
                c_last - rad == Fraction(n_lo, den) and c_last + rad == Fraction(n_hi, den),
                f"Embedded Huang bracket mismatch at n={n}",
            )
    return {"present": True, "sha256_verified": sha, "brackets_cross_checked": True}


def quantize_coords_q12(X: np.ndarray, q_scale: int = QUANTIZATION_SCALE_Q) -> list[list[int]]:
    """Center and unit-normalize X in FP64 so |coord * Q| << 2^53, then round to literal Python ints."""
    Xc = np.asarray(X, dtype=np.float64).copy()
    Xc -= np.mean(Xc, axis=0, keepdims=True)
    n = Xc.shape[0]
    iu_i, iu_j = np.triu_indices(n, k=1)
    d2 = np.sum((Xc[iu_i] - Xc[iu_j]) ** 2, axis=1)
    dmin = float(np.sqrt(np.maximum(np.min(d2), 1e-30)))
    Xc /= dmin
    return [[int(round(float(px) * q_scale)), int(round(float(py) * q_scale))] for px, py in Xc]


def verify_primal_witness_exact_int(
    int_coords: list[list[int]] | list[tuple[int, int]],
) -> dict[str, Any]:
    """
    LAYER-1 EXACT INTEGER CERTIFIER (ZERO FLOATS, SAFE UNDER -O):
    Computes exact integer `min_d2 > 0`, `max_d2`, exact `Fraction(max_d2, min_d2)`,
    and upward-rounded 12-decimal and 5-decimal bounds.
    """
    _require(isinstance(int_coords, list) and len(int_coords) >= 2, "Need >= 2 coordinate pairs")
    n = len(int_coords)
    for idx, pair in enumerate(int_coords):
        _require(
            isinstance(pair, (list, tuple))
            and len(pair) == 2
            and _is_strict_int(pair[0])
            and _is_strict_int(pair[1]),
            f"Coordinate {idx} must be a pair of literal ints",
        )

    min_d2: int | None = None
    max_d2 = 0
    for i in range(n):
        xi, yi = int_coords[i][0], int_coords[i][1]
        for j in range(i + 1, n):
            dx = xi - int_coords[j][0]
            dy = yi - int_coords[j][1]
            d2 = dx * dx + dy * dy
            if min_d2 is None or d2 < min_d2:
                min_d2 = d2
            if d2 > max_d2:
                max_d2 = d2

    _require(min_d2 is not None and min_d2 > 0, "Degenerate coincident points (min_d2 == 0)")
    assert min_d2 is not None
    s12 = 10**12
    ub_12 = (max_d2 * s12 + min_d2 - 1) // min_d2
    s5 = 10**5
    ub_5 = (max_d2 * s5 + min_d2 - 1) // min_d2
    ratio = Fraction(max_d2, min_d2)
    return {
        "n": n,
        "min_d2_int": str(min_d2),
        "max_d2_int": str(max_d2),
        "exact_D2_upper_bound_decimal_ceil_1e12": f"{ub_12 // s12}.{ub_12 % s12:012d}",
        "exact_D2_ceil_5dec": f"{ub_5 // s5}.{ub_5 % s5:05d}",
        "exact_D2_nearest_5dec": f"{float(ratio):.5f}",
        "exact_D2_float_display": round(float(ratio), 12),
        "layer1_exact_int_verified": True,
        "_exact_ratio_frac": ratio,
    }


def verify_witness_file(witness_path: Path) -> dict[str, Any]:
    """Standalone Layer-1 verifier for exported `primal_witnesses.json`."""
    _require(witness_path.exists() and witness_path.stat().st_size > 0, "Witness file missing or empty")
    data = json.loads(witness_path.read_text(encoding="utf-8"))
    _require(
        isinstance(data, dict) and data.get("schema_version") == WITNESS_SCHEMA_VERSION,
        "Witness file schema mismatch",
    )
    witnesses = data.get("witnesses")
    _require(isinstance(witnesses, dict) and len(witnesses) > 0, "Witness map must be non-empty")
    replayed: dict[str, Any] = {}
    for key, rec in witnesses.items():
        _require(isinstance(rec, dict), f"Witness entry {key} must be an object")
        _require(_is_strict_int(rec.get("n")), f"{key}: stored n must be literal int")
        checked = verify_primal_witness_exact_int(rec.get("coords_int"))
        checked.pop("_exact_ratio_frac", None)
        _require(checked["n"] == rec["n"], f"{key}: stored n mismatch")
        _require(checked["min_d2_int"] == rec.get("min_d2_int"), f"{key}: min_d2_int mismatch")
        _require(checked["max_d2_int"] == rec.get("max_d2_int"), f"{key}: max_d2_int mismatch")
        _require(
            checked["exact_D2_upper_bound_decimal_ceil_1e12"]
            == rec.get("exact_D2_upper_bound_decimal_ceil_1e12"),
            f"{key}: exact ceiling mismatch",
        )
        replayed[key] = checked
    return {"status": "PASS", "verified_count": len(replayed), "replayed": replayed}


# ---------------------------------------------------------------------------
# 2. Matched Seed Generator, Smooth-Minimax, Contact Perturbation & KKT Polish
# ---------------------------------------------------------------------------

def _hex_lattice_patch(radius: int = 8) -> np.ndarray:
    return np.array(
        [
            (u + 0.5 * v, v * math.sqrt(3.0) / 2.0)
            for u in range(-radius, radius + 1)
            for v in range(-radius, radius + 1)
        ],
        dtype=np.float64,
    )


def _square_lattice_patch(radius: int = 8) -> np.ndarray:
    return np.array(
        [(float(u), float(v)) for u in range(-radius, radius + 1) for v in range(-radius, radius + 1)],
        dtype=np.float64,
    )


HEX_PATCH = _hex_lattice_patch(8) if _HAS_NUMPY_SCIPY else None
SQ_PATCH = _square_lattice_patch(8) if _HAS_NUMPY_SCIPY else None


def generate_initial_point_cloud(n: int, traj_seed: int) -> np.ndarray:
    """
    Deterministic multi-family geometric initializer shared identically across CPU & CUDA:
      mode 0: centered triangular-lattice cluster + isotropic jitter
      mode 1: rotated anisotropic triangular-lattice cluster (breaks hex shell ties)
      mode 2: (n - 1)-vertex triangular core + 1 off-lattice defect/rattler vertex
      mode 3: sheared rhombic/square patch + jitter
      mode 4: concentric Fermat-spiral disk + jitter
      mode 5: unconstrained Gaussian disk cluster
    """
    rng = np.random.default_rng(traj_seed)
    mode = traj_seed % 6
    if mode == 0:
        c = rng.uniform(-0.6, 0.6, size=2)
        d2 = np.sum((HEX_PATCH - c) ** 2, axis=1)
        return HEX_PATCH[np.argsort(d2)[:n]] + rng.normal(0.0, 0.16, size=(n, 2))
    if mode == 1:
        c = rng.uniform(-0.6, 0.6, size=2)
        th = rng.uniform(0.0, math.pi)
        rot = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
        asp = rng.uniform(0.76, 1.24, size=2)
        p_rot = (HEX_PATCH - c) @ rot
        d2 = np.sum((p_rot * asp) ** 2, axis=1)
        return HEX_PATCH[np.argsort(d2)[:n]] + rng.normal(0.0, 0.20, size=(n, 2))
    if mode == 2:
        c = rng.uniform(-0.5, 0.5, size=2)
        d2 = np.sum((HEX_PATCH - c) ** 2, axis=1)
        core = HEX_PATCH[np.argsort(d2)[: n - 1]] + rng.normal(0.0, 0.14, size=(n - 1, 2))
        extra = rng.uniform(-1.1, 1.1, size=(1, 2))
        return np.vstack([core, extra])
    if mode == 3:
        c = rng.uniform(-0.5, 0.5, size=2)
        shear = rng.uniform(-0.45, 0.45)
        mat = np.array([[1.0, shear], [0.0, rng.uniform(0.84, 1.08)]])
        sp = SQ_PATCH @ mat
        d2 = np.sum((sp - c) ** 2, axis=1)
        return sp[np.argsort(d2)[:n]] + rng.normal(0.0, 0.18, size=(n, 2))
    if mode == 4:
        idx = np.arange(n, dtype=np.float64)
        golden = math.pi * (3.0 - math.sqrt(5.0))
        ang = idx * golden + rng.uniform(0.0, 2.0 * math.pi)
        rad = np.sqrt((idx + 0.5) / n) * math.sqrt(n) * 0.62
        pts = np.stack([rad * np.cos(ang), rad * np.sin(ang)], axis=1)
        return pts + rng.normal(0.0, 0.20, size=(n, 2))
    return rng.normal(0.0, 0.56 * math.sqrt(n), size=(n, 2))


def eval_smooth_minimax_np(
    x_flat: np.ndarray,
    n: int,
    iu_i: np.ndarray,
    iu_j: np.ndarray,
    beta: float,
    rho: float,
    deadline: float | None = None,
) -> tuple[float, np.ndarray]:
    """
    Smooth log-sum-exp diameter + quadratic unit-separation barrier and exact gradient.
    Pairs below the `-80.0` exponent cutoff contribute identically zero to both objective
    and gradient so analytical derivatives match everywhere.
    """
    if deadline is not None and time.perf_counter() >= deadline:
        raise _DeadlineReached()
    X = x_flat.reshape(n, 2)
    diff = X[iu_i] - X[iu_j]
    d2_pairs = np.sum(diff * diff, axis=1)
    dmax = float(np.max(d2_pairs))
    arg = beta * (d2_pairs - dmax)
    e = np.where(arg > -80.0, np.exp(np.clip(arg, -80.0, 0.0)), 0.0)
    se = max(float(np.sum(e)), 1e-30)
    smax = dmax + math.log(se) / beta
    w_max = e / se

    viol = np.maximum(0.0, 1.0 - d2_pairs)
    pen = 0.5 * rho * float(np.sum(viol * viol))
    v_min = rho * viol

    W = np.zeros((n, n), dtype=np.float64)
    W[iu_i, iu_j] = w_max - v_min
    W += W.T
    grad = 2.0 * (np.sum(W, axis=1)[:, None] * X - W @ X)
    return float(smax + pen), grad.ravel()


def exact_float_ratio(X: np.ndarray, iu_i: np.ndarray, iu_j: np.ndarray) -> float:
    d2 = np.sum((X[iu_i] - X[iu_j]) ** 2, axis=1)
    dmin = float(np.min(d2))
    if not math.isfinite(dmin) or dmin <= 1e-12:
        return float("inf")
    return float(np.max(d2)) / dmin


def contact_perturbation_hop_np(
    X: np.ndarray,
    rng: np.random.Generator,
    hop_type: int,
) -> np.ndarray:
    """
    Three complementary contact-perturbation operators:
      0: Extreme diameter-cable vertex relocation into deepest interior/boundary pocket
      1: Anisotropic cable-axis compression + tangential shear
      2: Outer-shell thermal kick with stabilized inner core
    """
    n = X.shape[0]
    diff = X[:, None, :] - X[None, :, :]
    d2 = np.sum(diff * diff, axis=-1)
    iu_i, iu_j = np.triu_indices(n, k=1)
    cur_max = float(np.max(d2[iu_i, iu_j]))
    Xc = X.copy()
    center = np.mean(Xc, axis=0)

    if hop_type % 3 == 0:
        d2_off = np.where(np.eye(n, dtype=bool), 0.0, d2)
        cable_verts = np.where(np.max(d2_off, axis=1) >= cur_max - 0.06)[0]
        v = int(rng.choice(cable_verts)) if len(cable_verts) > 0 else int(rng.integers(0, n))
        others = np.delete(Xc, v, axis=0)
        rad = 0.5 * math.sqrt(max(cur_max, 1.0))
        gx = np.linspace(center[0] - rad, center[0] + rad, 23)
        gy = np.linspace(center[1] - rad, center[1] + rad, 23)
        grid = np.stack(np.meshgrid(gx, gy), axis=-1).reshape(-1, 2)
        gd2 = np.sum((grid[:, None, :] - others[None, :, :]) ** 2, axis=-1)
        valid = np.max(gd2, axis=1) <= cur_max * 0.996
        if np.any(valid):
            cand_pts = grid[valid]
            cand_min = np.min(gd2[valid], axis=1)
            top_k = np.argsort(cand_min)[-min(5, len(cand_min)) :]
            Xc[v] = cand_pts[int(rng.choice(top_k))] + rng.normal(0.0, 0.05, size=2)
        else:
            Xc += rng.normal(0.0, 0.12, size=(n, 2))
    elif hop_type % 3 == 1:
        ang = float(rng.uniform(0.0, math.pi))
        u = np.array([math.cos(ang), math.sin(ang)])
        proj = (Xc - center) @ u
        Xc = Xc - 0.09 * proj[:, None] * u[None, :] + rng.normal(0.0, 0.09, size=(n, 2))
    else:
        r_c = np.linalg.norm(Xc - center, axis=1)
        shell = r_c >= np.median(r_c)
        Xc[shell] += rng.normal(0.0, 0.22, size=(int(np.sum(shell)), 2))
        Xc[~shell] += rng.normal(0.0, 0.07, size=(int(np.sum(~shell)), 2))
    return Xc


def slp_highs_polish(
    X_in: np.ndarray,
    n_iters: int = SLP_POLISH_ITERS,
    deadline: float | None = None,
) -> tuple[float, np.ndarray]:
    """Trust-region Sequential Linear Programming (HiGHS) active-set minimax polish (~1e-14 accuracy)."""
    X = np.asarray(X_in, dtype=np.float64).copy()
    n = X.shape[0]
    iu_i, iu_j = np.triu_indices(n, k=1)
    best_r = exact_float_ratio(X, iu_i, iu_j)
    best_X = X.copy()
    if not math.isfinite(best_r):
        return best_r, best_X

    tau = 0.02
    n_vars = 2 * n + 1
    c_lp = np.zeros(n_vars, dtype=np.float64)
    c_lp[2 * n] = 1.0

    for _ in range(n_iters):
        if deadline is not None and (deadline - time.perf_counter()) <= 0.15:
            break
        X -= np.mean(X, axis=0, keepdims=True)
        diff = X[iu_i] - X[iu_j]
        d2 = np.sum(diff * diff, axis=1)
        dmin = float(np.sqrt(np.min(d2)))
        if dmin <= 1e-12:
            break
        X /= dmin
        diff = X[iu_i] - X[iu_j]
        d2 = np.sum(diff * diff, axis=1)
        cur_max = float(np.max(d2))
        if cur_max < best_r:
            best_r = cur_max
            best_X = X.copy()

        u_idx = np.where(d2 < 1.35)[0]
        d_idx = np.where(d2 > cur_max - 1.5)[0]
        A_u = np.zeros((len(u_idx), n_vars), dtype=np.float64)
        for rk, pid in enumerate(u_idx):
            i, j = int(iu_i[pid]), int(iu_j[pid])
            gx, gy = 2.0 * diff[pid, 0], 2.0 * diff[pid, 1]
            A_u[rk, 2 * i] = -gx
            A_u[rk, 2 * i + 1] = -gy
            A_u[rk, 2 * j] = gx
            A_u[rk, 2 * j + 1] = gy
        b_u = d2[u_idx] - 1.0

        A_d = np.zeros((len(d_idx), n_vars), dtype=np.float64)
        for rk, pid in enumerate(d_idx):
            i, j = int(iu_i[pid]), int(iu_j[pid])
            gx, gy = 2.0 * diff[pid, 0], 2.0 * diff[pid, 1]
            A_d[rk, 2 * i] = gx
            A_d[rk, 2 * i + 1] = gy
            A_d[rk, 2 * j] = -gx
            A_d[rk, 2 * j + 1] = -gy
            A_d[rk, 2 * n] = -1.0
        b_d = -d2[d_idx]

        bounds = [(0.0, 0.0), (0.0, 0.0)] + [(-tau, tau)] * (2 * (n - 1)) + [(None, None)]
        lp_options: dict[str, Any] | None = None
        if deadline is not None:
            rem_lp = deadline - time.perf_counter()
            if rem_lp <= 0.15:
                break
            lp_options = {"time_limit": max(0.05, rem_lp - 0.05)}
        ok_lp, res = _call_native_with_deadline(
            deadline,
            0.15,
            linprog,
            c_lp,
            A_ub=np.vstack([A_u, A_d]),
            b_ub=np.concatenate([b_u, b_d]),
            bounds=bounds,
            method="highs",
            options=lp_options,
        )
        if not ok_lp or res is None:
            break
        if not res.success or res.x is None:
            tau *= 0.4
            continue
        delta = res.x[: 2 * n].reshape(n, 2)
        step_norm = float(np.max(np.abs(delta)))
        X_cand = X + delta
        r_cand = exact_float_ratio(X_cand, iu_i, iu_j)
        if r_cand <= cur_max + 1e-15:
            X = X_cand
            if r_cand < best_r:
                best_r = r_cand
                best_X = X_cand.copy()
            tau = max(1e-15, step_norm * 0.5 if step_norm < 0.9 * tau else tau * 0.72)
        else:
            tau *= 0.38
        if tau <= 1e-14 and step_norm <= 1e-14:
            break

    return best_r, best_X


def check_kkt_stationarity_50_steps(
    X_best: np.ndarray,
    grad_tol: float = 1e-12,
    required_consecutive: int = 50,
    deadline: float | None = None,
) -> tuple[bool, int, float, np.ndarray]:
    """
    Polishes `X_best` via 65-step HiGHS SLP + Trust-Region Gauss-Newton (`least_squares('trf')`),
    solves exact nonnegative KKT / Stiemke prestress multipliers `(lambda^*, mu^*) >= 0`
    (`sum(mu^*) = 1`, `A(X^*)^T [lambda^*, mu^*] = 0`, handling both first-order and
    Connelly second-order rigid tensegrities!), and runs 55 genuine Rockafellar-Powell
    C^1 Augmented-Lagrangian gradient steps on `(X, t)` verifying `grad_inf_norm < 1e-12`
    for `50` consecutive steps. Strictly honors `deadline` when set.
    """
    if deadline is not None and (deadline - time.perf_counter()) <= 0.15:
        return False, 0, float("inf"), X_best
    pol_iters = 65
    if deadline is not None:
        rem_pol = deadline - time.perf_counter()
        if rem_pol < 1.0:
            pol_iters = min(65, max(5, int(rem_pol * 25)))
    _, X = slp_highs_polish(X_best, n_iters=pol_iters, deadline=deadline)
    if deadline is not None and (deadline - time.perf_counter()) <= 0.15:
        return False, 0, float("inf"), X
    n = X.shape[0]
    iu_i, iu_j = np.triu_indices(n, k=1)
    m = len(iu_i)
    X -= np.mean(X, axis=0, keepdims=True)
    d2_0 = np.sum((X[iu_i] - X[iu_j]) ** 2, axis=1)
    dmin_0 = float(np.sqrt(np.maximum(np.min(d2_0), 1e-30)))
    X /= dmin_0
    best_r0 = exact_float_ratio(X, iu_i, iu_j)

    def solve_kkt_nnls(X_pt: np.ndarray) -> tuple[np.ndarray, np.ndarray, float] | None:
        if deadline is not None and (deadline - time.perf_counter()) <= 0.15:
            return None
        diff = X_pt[iu_i] - X_pt[iu_j]
        d2 = np.sum(diff * diff, axis=1)
        t_cur = float(np.max(d2))
        u_act = np.where(np.abs(d2 - 1.0) < 1e-5)[0]
        d_act = np.where(np.abs(d2 - t_cur) < 1e-5)[0]
        nu, nd = len(u_act), len(d_act)
        if nd == 0:
            return None
        M = np.zeros((2 * n + 1, nu + nd), dtype=np.float64)
        for c_idx, pid in enumerate(u_act):
            i, j = int(iu_i[pid]), int(iu_j[pid])
            gx, gy = 2.0 * diff[pid, 0], 2.0 * diff[pid, 1]
            M[2 * i, c_idx] = -gx
            M[2 * i + 1, c_idx] = -gy
            M[2 * j, c_idx] = gx
            M[2 * j + 1, c_idx] = gy
        for c_idx, pid in enumerate(d_act):
            i, j = int(iu_i[pid]), int(iu_j[pid])
            gx, gy = 2.0 * diff[pid, 0], 2.0 * diff[pid, 1]
            col = nu + c_idx
            M[2 * i, col] = gx
            M[2 * i + 1, col] = gy
            M[2 * j, col] = -gx
            M[2 * j + 1, col] = -gy
            M[2 * n, col] = 1.0
        rhs = np.zeros(2 * n + 1, dtype=np.float64)
        rhs[2 * n] = 1.0
        lsq_max_iter: int | None = None
        if deadline is not None and (deadline - time.perf_counter()) < 1.0:
            lsq_max_iter = 150
        ok_nnls, sol = _call_native_with_deadline(
            deadline,
            0.15,
            lsq_linear,
            M,
            rhs,
            bounds=(0.0, np.inf),
            tol=1e-15,
            max_iter=lsq_max_iter,
        )
        if not ok_nnls or sol is None:
            return None
        if not sol.success and float(np.max(np.abs(M @ sol.x - rhs))) > 1e-10:
            return None
        lam_full = np.zeros(m, dtype=np.float64)
        mu_full = np.zeros(m, dtype=np.float64)
        lam_full[u_act] = sol.x[:nu]
        mu_full[d_act] = sol.x[nu:]
        return lam_full, mu_full, t_cur

    kkt0 = solve_kkt_nnls(X)
    if kkt0 is None:
        return False, 0, float("inf"), X
    lam0, mu0, t0_val = kkt0
    u_act = np.where(lam0 > 1e-9)[0]
    d_act = np.where(mu0 > 1e-9)[0]

    if len(u_act) + len(d_act) >= 1 and (deadline is None or (deadline - time.perf_counter()) > 0.15):
        def active_res(xt: np.ndarray) -> np.ndarray:
            if deadline is not None and time.perf_counter() >= deadline - 0.02:
                raise _DeadlineReached()
            Xp = xt[: 2 * n].reshape(n, 2)
            tv = xt[2 * n]
            d2p = np.sum((Xp[iu_i] - Xp[iu_j]) ** 2, axis=1)
            return np.concatenate([d2p[u_act] - 1.0, d2p[d_act] - tv])

        try:
            ls_max_nfev = 200
            if deadline is not None:
                rem_ls = deadline - time.perf_counter()
                if rem_ls < 1.0:
                    ls_max_nfev = min(200, max(15, int(rem_ls * 80)))
            ok_ls, ls = _call_native_with_deadline(
                deadline,
                0.15,
                least_squares,
                active_res,
                np.append(X.ravel(), t0_val),
                method="trf",
                ftol=1e-15,
                xtol=1e-15,
                gtol=1e-15,
                max_nfev=ls_max_nfev,
            )
            if ok_ls and ls is not None:
                X_cand = ls.x[: 2 * n].reshape(n, 2)
                r_cand = exact_float_ratio(X_cand, iu_i, iu_j)
                if r_cand <= best_r0 + 1e-11:
                    X = X_cand
                    X -= np.mean(X, axis=0, keepdims=True)
                    X /= float(np.sqrt(np.min(np.sum((X[iu_i] - X[iu_j]) ** 2, axis=1))))
        except Exception:
            pass

    if deadline is not None and (deadline - time.perf_counter()) <= 0.15:
        return False, 0, float("inf"), X
    kkt1 = solve_kkt_nnls(X)
    if kkt1 is None:
        return False, 0, float("inf"), X
    lam, mu, t_star = kkt1

    rho_al = 10.0
    xt = np.append(X.ravel(), t_star)
    consec = 0
    last_g_inf = float("inf")
    for _ in range(required_consecutive + 5):
        if deadline is not None and time.perf_counter() >= deadline:
            break
        Xp = xt[: 2 * n].reshape(n, 2)
        tv = float(xt[2 * n])
        d2p = np.sum((Xp[iu_i] - Xp[iu_j]) ** 2, axis=1)
        emu = np.maximum(0.0, mu + rho_al * (d2p - tv))
        elam = np.maximum(0.0, lam + rho_al * (1.0 - d2p))
        W = np.zeros((n, n), dtype=np.float64)
        W[iu_i, iu_j] = emu - elam
        W += W.T
        G_X = 2.0 * (np.sum(W, axis=1)[:, None] * Xp - W @ Xp)
        g_t = 1.0 - float(np.sum(emu))
        g_vec = np.append(G_X.ravel(), g_t)
        last_g_inf = float(np.max(np.abs(g_vec)))
        if last_g_inf < grad_tol:
            consec += 1
        else:
            consec = 0
        xt = xt - 1e-3 * g_vec
        if consec >= required_consecutive:
            break

    X_out = xt[: 2 * n].reshape(n, 2)
    r_out = exact_float_ratio(X_out, iu_i, iu_j)
    final_X = X_out if r_out <= best_r0 + 1e-14 else X
    return consec >= required_consecutive, consec, last_g_inf, final_X


# ---------------------------------------------------------------------------
# 3. Matched 18-Core CPU Multi-Start Worker & Orchestrator (`--backend cpu`)
# ---------------------------------------------------------------------------

def _cpu_warmup_noop(worker_idx: int) -> int:
    """Pre-warms spawned worker processes (imports numpy/scipy) before per-size wall-clock timers start."""
    return worker_idx


def _cpu_relax_worker(args: tuple[int, list[int], int, float, float]) -> dict[str, Any]:
    """
    Matched per-trajectory relaxation worker (shared protocol with CUDA wave):
      1. `generate_initial_point_cloud(n, seed)`
      2. `SMOOTH_CONTINUATION_STAGES`
      3. `n_hops = hop_count_for_size(n)` rounds of `contact_perturbation_hop_np`
         (`rng = default_rng(seed + 777777 + h)`) + `HOP_CONTINUATION_STAGES`
    Enforces strict hard deadline (`local_deadline`, accounting for IPC queue delay)
    inside every L-BFGS callback.
    """
    n, seeds, n_hops, budget_sec, submit_wall_epoch = args
    ipc_delay = max(0.0, time.time() - submit_wall_epoch)
    eff_budget = budget_sec - ipc_delay
    if eff_budget <= 0.002:
        return {"candidates": [], "n_nonfinite": 0, "n_degen": 0, "n_trajectories": 0}
    local_deadline = time.perf_counter() + eff_budget
    iu_i, iu_j = np.triu_indices(n, k=1)
    candidates: list[tuple[float, list[list[float]]]] = []
    n_nonfinite = 0
    n_degen = 0
    n_trajectories = 0

    for seed in seeds:
        if (local_deadline - time.perf_counter()) <= 0.15:
            break
        n_trajectories += 1
        X0 = generate_initial_point_cloud(n, seed)
        x = X0.ravel()
        valid = True
        aborted = False
        for beta, rho, maxit in SMOOTH_CONTINUATION_STAGES:
            rem_st = local_deadline - time.perf_counter()
            if rem_st <= 0.15:
                aborted = True
                break
            eff_maxit = maxit if rem_st >= 1.0 else min(maxit, max(5, int(rem_st * 40)))
            min_opts: dict[str, Any] = {"maxiter": eff_maxit, "ftol": 1e-14, "gtol": 1e-12}
            if rem_st < 1.0:
                min_opts["maxfun"] = max(20, eff_maxit * 4)
            try:
                res = minimize(
                    eval_smooth_minimax_np,
                    x,
                    args=(n, iu_i, iu_j, beta, rho, local_deadline),
                    method="L-BFGS-B",
                    jac=True,
                    options=min_opts,
                )
                Xc = res.x.reshape(n, 2)
            except _DeadlineReached:
                aborted = True
                break
            if not np.all(np.isfinite(Xc)):
                n_nonfinite += 1
                valid = False
                break
            d2 = np.sum((Xc[iu_i] - Xc[iu_j]) ** 2, axis=1)
            dmin = float(np.sqrt(np.min(d2)))
            if dmin <= 1e-12:
                n_degen += 1
                valid = False
                break
            x = (Xc / dmin).ravel()

        if aborted:
            n_trajectories -= 1
            break
        if not valid:
            continue

        X_cur = x.reshape(n, 2)
        r_cur = exact_float_ratio(X_cur, iu_i, iu_j)
        if not math.isfinite(r_cur):
            n_degen += 1
            continue

        X_best_traj = X_cur.copy()
        r_best_traj = r_cur
        X_anchor = X_cur.copy()
        r_anchor = r_cur

        for h in range(n_hops):
            if (local_deadline - time.perf_counter()) <= 0.15:
                break
            rng_hop = np.random.default_rng(seed + 777777 + h)
            Xh = contact_perturbation_hop_np(X_anchor, rng_hop, h)
            xh = Xh.ravel()
            ok_h = True
            hop_aborted = False
            for beta, rho, maxit in HOP_CONTINUATION_STAGES:
                rem_hst = local_deadline - time.perf_counter()
                if rem_hst <= 0.15:
                    hop_aborted = True
                    break
                eff_maxit_h = maxit if rem_hst >= 1.0 else min(maxit, max(5, int(rem_hst * 40)))
                hop_opts: dict[str, Any] = {"maxiter": eff_maxit_h, "ftol": 1e-14, "gtol": 1e-12}
                if rem_hst < 1.0:
                    hop_opts["maxfun"] = max(20, eff_maxit_h * 4)
                try:
                    res_h = minimize(
                        eval_smooth_minimax_np,
                        xh,
                        args=(n, iu_i, iu_j, beta, rho, local_deadline),
                        method="L-BFGS-B",
                        jac=True,
                        options=hop_opts,
                    )
                    Xc_h = res_h.x.reshape(n, 2)
                except _DeadlineReached:
                    hop_aborted = True
                    break
                if not np.all(np.isfinite(Xc_h)):
                    ok_h = False
                    break
                d2_h = np.sum((Xc_h[iu_i] - Xc_h[iu_j]) ** 2, axis=1)
                dm_h = float(np.sqrt(np.min(d2_h)))
                if dm_h <= 1e-12:
                    ok_h = False
                    break
                xh = (Xc_h / dm_h).ravel()
            if hop_aborted:
                break
            if not ok_h:
                continue
            Xh_fin = xh.reshape(n, 2)
            rh = exact_float_ratio(Xh_fin, iu_i, iu_j)
            if math.isfinite(rh):
                if rh < r_anchor:
                    r_anchor = rh
                    X_anchor = Xh_fin.copy()
                if rh < r_best_traj:
                    r_best_traj = rh
                    X_best_traj = Xh_fin.copy()

        candidates.append((r_best_traj, X_best_traj.tolist()))

    return {
        "candidates": candidates,
        "n_nonfinite": n_nonfinite,
        "n_degen": n_degen,
        "n_trajectories": n_trajectories,
    }


def _cpu_polish_worker(args: tuple[list[list[float]], int, float, float]) -> list[list[float]] | None:
    """Runs `slp_highs_polish` on one elite wave candidate under a strict local deadline."""
    X_list, n_iters, budget_sec, submit_wall_epoch = args
    eff_budget = budget_sec - max(0.0, time.time() - submit_wall_epoch)
    if eff_budget <= 0.005:
        return None
    local_deadline = time.perf_counter() + eff_budget
    r_pol, X_pol = slp_highs_polish(
        np.asarray(X_list, dtype=np.float64),
        n_iters=n_iters,
        deadline=local_deadline,
    )
    if not math.isfinite(r_pol) or time.perf_counter() >= local_deadline + 0.05:
        return None
    return X_pol.tolist()


def _build_size_summary_and_witness(
    *,
    n: int,
    base_seed: int,
    cap_sec: float,
    elapsed_sec: float,
    stopped_reason: str,
    replicas_per_wave: int,
    total_trajectories: int,
    waves_completed: int,
    total_nonfinite: int,
    total_degen: int,
    ref: dict[str, Any],
    best_cert: dict[str, Any],
    best_coords_int: list[list[int]],
    best_ratio_frac: Fraction,
    time_to_first_verified_target: float | None,
    time_to_first_b1_display: float | None,
    kkt_converged: bool,
    consec_low_grad: int,
    final_grad_inf: float | None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    target_met = bool(best_ratio_frac <= ref["precedence_target_frac"])
    has_a5_ref = bool(ref["has_archived_replayable_a5_ref"])
    a5_imp_frac = ref["a5_strict_improvement_frac"]
    strict_improved_a5 = bool(
        has_a5_ref and a5_imp_frac is not None and best_ratio_frac < a5_imp_frac
    )
    b1_imp_frac = ref["b1_display_strict_improvement_frac"]
    strict_improved_b1 = (
        bool(best_ratio_frac < b1_imp_frac) if b1_imp_frac is not None else None
    )
    b1_display_met = (
        bool(best_ratio_frac <= ref["b1_display_frac"])
        if ref["b1_display_frac"] is not None
        else None
    )

    size_summary = {
        "n": n,
        "base_seed": base_seed,
        "cap_sec": cap_sec,
        "elapsed_sec": elapsed_sec,
        "stopped_reason": stopped_reason,
        "replicas_per_wave": replicas_per_wave,
        "trajectories_evaluated": total_trajectories,
        "waves_completed": waves_completed,
        "n_nonfinite_replicas": total_nonfinite,
        "n_degenerate_replicas": total_degen,
        "reference_source": ref["reference_source"],
        "has_archived_replayable_a5_ref": has_a5_ref,
        "reference_D2_midpoint_display": ref["ref_D2_midpoint_display"],
        "precedence_target_D2_display": ref["precedence_target_display"],
        "b1_display_target_D2": ref["b1_display_str"],
        "precedence_target_verified": target_met,
        "b1_display_target_verified": b1_display_met,
        "strict_record_improved_vs_archived_a5": strict_improved_a5,
        "strict_record_improved_vs_b1_display": strict_improved_b1,
        # Kept as exact alias of `strict_record_improved_vs_archived_a5` (NEVER true on B1-display-only!)
        "strict_record_improved": strict_improved_a5,
        "time_to_first_verified_target_sec": time_to_first_verified_target if target_met else None,
        "time_to_first_b1_display_target_sec": time_to_first_b1_display,
        "kkt_grad_lt_1e12_50steps": kkt_converged,
        "consecutive_low_grad_steps": consec_low_grad,
        "final_grad_inf_norm": (
            round(final_grad_inf, 16)
            if final_grad_inf is not None and math.isfinite(final_grad_inf)
            else None
        ),
        **best_cert,
    }
    witness_entry = {
        **best_cert,
        "quantization_scale_Q": QUANTIZATION_SCALE_Q,
        "coords_int": best_coords_int,
    }
    return size_summary, witness_entry


def run_size_cpu_18core(
    n: int,
    cap_sec: float,
    max_workers: int,
    executor: ProcessPoolExecutor,
    extra_a5_records: dict[int, dict[str, Any]] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    ref = get_size_reference_spec(n, extra_a5_records)
    base_seed = BASE_SEED_OFFSET + n
    t0 = time.perf_counter()
    hard_deadline = t0 + cap_sec
    safety_margin = min(1.80, max(0.25, 0.12 * cap_sec))
    work_deadline = max(t0 + 0.05, hard_deadline - safety_margin)

    best_cert: dict[str, Any] | None = None
    best_coords_int: list[list[int]] | None = None
    best_X_float: np.ndarray | None = None
    best_ratio_frac: Fraction | None = None

    time_to_first_verified_target: float | None = None
    time_to_first_b1_display: float | None = None

    total_trajectories = 0
    total_nonfinite = 0
    total_degen = 0
    waves_completed = 0

    stopped_reason = "cap_sec_reached"
    kkt_converged = False
    consec_low_grad = 0
    final_grad_inf: float | None = None

    starts_per_task = 3
    replicas_per_wave = max_workers * starts_per_task
    n_hops = hop_count_for_size(n)
    next_seed_cursor = 0

    def _consider_candidate(X_cand: np.ndarray) -> None:
        nonlocal best_cert, best_coords_int, best_X_float, best_ratio_frac
        nonlocal time_to_first_verified_target, time_to_first_b1_display
        if time.perf_counter() >= hard_deadline and best_cert is not None:
            return
        c_int = quantize_coords_q12(X_cand)
        cert = verify_primal_witness_exact_int(c_int)
        r_frac: Fraction = cert.pop("_exact_ratio_frac")
        now_dt = time.perf_counter() - t0
        if now_dt > cap_sec and best_cert is not None:
            return
        if (
            time_to_first_verified_target is None
            and r_frac <= ref["precedence_target_frac"]
            and now_dt <= cap_sec
        ):
            time_to_first_verified_target = round(now_dt, 4)
        if (
            ref["b1_display_frac"] is not None
            and time_to_first_b1_display is None
            and r_frac <= ref["b1_display_frac"]
            and now_dt <= cap_sec
        ):
            time_to_first_b1_display = round(now_dt, 4)
        if best_ratio_frac is None or r_frac < best_ratio_frac:
            best_ratio_frac = r_frac
            best_cert = cert
            best_coords_int = c_int
            best_X_float = X_cand

    while True:
        now = time.perf_counter()
        if best_cert is not None and now >= work_deadline - 0.15:
            break
        if now >= hard_deadline:
            break

        rem_relax = work_deadline - 0.12 - now
        if rem_relax <= 0.02:
            break
        submit_ts = time.time()
        futures = []
        for _w in range(max_workers):
            seeds = [
                trajectory_seed(base_seed, next_seed_cursor + s)
                for s in range(starts_per_task)
            ]
            next_seed_cursor += starts_per_task
            futures.append(executor.submit(_cpu_relax_worker, (n, seeds, n_hops, rem_relax, submit_ts)))

        wave_candidates: list[tuple[float, list[list[float]]]] = []
        wait_cap = max(0.02, work_deadline - time.perf_counter())
        try:
            for fut in as_completed(futures, timeout=wait_cap):
                res = fut.result()
                total_trajectories += int(res["n_trajectories"])
                total_nonfinite += int(res["n_nonfinite"])
                total_degen += int(res["n_degen"])
                for r_val, x_list in res["candidates"]:
                    wave_candidates.append((float(r_val), x_list))
        except FuturesTimeoutError:
            for fut in futures:
                if fut.done():
                    try:
                        res = fut.result(timeout=0.0)
                        total_trajectories += int(res["n_trajectories"])
                        total_nonfinite += int(res["n_nonfinite"])
                        total_degen += int(res["n_degen"])
                        for r_val, x_list in res["candidates"]:
                            wave_candidates.append((float(r_val), x_list))
                    except Exception:
                        pass

        if wave_candidates:
            wave_candidates.sort(key=lambda item: item[0])
            # Guarantee at least one certified witness immediately before optional polish
            if best_cert is None:
                _consider_candidate(np.asarray(wave_candidates[0][1], dtype=np.float64))

            top_k = min(ELITE_POLISH_PER_WAVE, len(wave_candidates))
            rem_pol = work_deadline - time.perf_counter()
            if top_k > 0 and rem_pol > 0.05:
                pol_ts = time.time()
                pol_futs = [
                    executor.submit(
                        _cpu_polish_worker,
                        (
                            wave_candidates[i][1],
                            SLP_POLISH_ITERS,
                            max(0.02, work_deadline - time.perf_counter()),
                            pol_ts,
                        ),
                    )
                    for i in range(top_k)
                ]
                pol_wait = max(0.02, work_deadline - time.perf_counter())
                try:
                    for pf in as_completed(pol_futs, timeout=pol_wait):
                        pol_x = pf.result()
                        if pol_x is not None:
                            _consider_candidate(np.asarray(pol_x, dtype=np.float64))
                except FuturesTimeoutError:
                    for pf in pol_futs:
                        if pf.done():
                            try:
                                pol_x = pf.result(timeout=0.0)
                                if pol_x is not None:
                                    _consider_candidate(np.asarray(pol_x, dtype=np.float64))
                            except Exception:
                                pass

        waves_completed += 1

        # Matched independent KKT early-stop criterion (Spec 007 §3: waves_completed >= 1 on BOTH CPU and CUDA,
        # never conditioned on target attainment!)
        if (
            waves_completed >= 1
            and best_ratio_frac is not None
            and best_X_float is not None
            and (work_deadline - time.perf_counter()) > 0.20
        ):
            ok_kkt, c_steps, g_inf, X_snapped = check_kkt_stationarity_50_steps(
                best_X_float,
                deadline=work_deadline,
            )
            _consider_candidate(X_snapped)
            consec_low_grad = c_steps
            final_grad_inf = g_inf
            if ok_kkt:
                kkt_converged = True
                if best_ratio_frac <= ref["precedence_target_frac"]:
                    stopped_reason = "converged_grad_lt_1e-12_for_50_steps_and_target_verified"
                else:
                    stopped_reason = "converged_grad_lt_1e-12_for_50_steps"
                break

    # Final KKT stationarity telemetry strictly INSIDE work_deadline (before elapsed_sec is measured!)
    if (
        final_grad_inf is None
        and best_X_float is not None
        and (work_deadline - time.perf_counter()) > 0.20
    ):
        _, consec_low_grad, final_grad_inf, X_snapped_end = check_kkt_stationarity_50_steps(
            best_X_float,
            deadline=work_deadline,
        )
        _consider_candidate(X_snapped_end)

    # Fallback emergency seed if a tiny smoke-test cap (< 0.1s) finished before wave 1 returned
    if best_cert is None:
        X_em = generate_initial_point_cloud(n, trajectory_seed(base_seed, 0))
        c_em = quantize_coords_q12(X_em)
        cert_em = verify_primal_witness_exact_int(c_em)
        r_em: Fraction = cert_em.pop("_exact_ratio_frac")
        best_cert = cert_em
        best_coords_int = c_em
        best_ratio_frac = r_em

    elapsed_sec = round(time.perf_counter() - t0, 4)
    _require(
        best_cert is not None and best_coords_int is not None and best_ratio_frac is not None,
        f"No valid non-degenerate primal configuration found for n={n}",
    )
    if cap_sec >= 1.0:
        _require(
            elapsed_sec <= cap_sec,
            f"Hard per-size wall-clock cap violated on CPU n={n}: {elapsed_sec:.4f}s > {cap_sec:.4f}s",
        )
    assert best_cert is not None and best_coords_int is not None and best_ratio_frac is not None

    return _build_size_summary_and_witness(
        n=n,
        base_seed=base_seed,
        cap_sec=cap_sec,
        elapsed_sec=elapsed_sec,
        stopped_reason=stopped_reason,
        replicas_per_wave=replicas_per_wave,
        total_trajectories=total_trajectories,
        waves_completed=waves_completed,
        total_nonfinite=total_nonfinite,
        total_degen=total_degen,
        ref=ref,
        best_cert=best_cert,
        best_coords_int=best_coords_int,
        best_ratio_frac=best_ratio_frac,
        time_to_first_verified_target=time_to_first_verified_target,
        time_to_first_b1_display=time_to_first_b1_display,
        kkt_converged=kkt_converged,
        consec_low_grad=consec_low_grad,
        final_grad_inf=final_grad_inf,
    )


# ---------------------------------------------------------------------------
# 4. 10,000-Replica PyTorch/CUDA Batched Two-Loop L-BFGS + Contact-Perturbation
# ---------------------------------------------------------------------------

def _torch_batched_f_grad(X: Any, eye: Any, beta: float, rho: float) -> tuple[Any, Any]:
    import torch  # type: ignore

    diff = X.unsqueeze(2) - X.unsqueeze(1)
    d2 = (diff * diff).sum(dim=-1)
    d2_max_m = d2.masked_fill(eye, -1.0)
    dmax = d2_max_m.amax(dim=(1, 2), keepdim=True)
    arg = beta * (d2 - dmax)
    e = torch.where(
        arg > -80.0,
        torch.exp(torch.clamp(arg, min=-80.0, max=0.0)),
        torch.zeros_like(arg),
    ).masked_fill(eye, 0.0)
    se_pairs = torch.clamp(0.5 * e.sum(dim=(1, 2), keepdim=True), min=1e-30)
    smax = dmax[:, 0, 0] + torch.log(se_pairs[:, 0, 0]) / beta
    w_max = (0.5 * e) / se_pairs

    d2_min_m = d2.masked_fill(eye, 10.0)
    viol = torch.clamp(1.0 - d2_min_m, min=0.0)
    pen = 0.25 * rho * (viol * viol).sum(dim=(1, 2))
    v_min = 0.5 * rho * viol

    u_sym = 2.0 * (w_max - v_min)
    grad = 2.0 * (u_sym.sum(dim=2).unsqueeze(-1) * X - torch.bmm(u_sym, X))
    return smax + pen, grad


def _torch_batched_lbfgs_stage(
    X: Any,
    beta: float,
    rho: float,
    max_iter: int,
    m_hist: int = 8,
    deadline: float | None = None,
) -> Any:
    import torch  # type: ignore

    if deadline is not None and time.perf_counter() >= deadline:
        return X

    B, n, _ = X.shape
    D = 2 * n
    device = X.device
    dtype = X.dtype
    eye = torch.eye(n, device=device, dtype=torch.bool).unsqueeze(0)

    x = X.reshape(B, D).clone()
    f, G = _torch_batched_f_grad(x.view(B, n, 2), eye, beta, rho)
    g = G.reshape(B, D)

    S_hist = torch.zeros((m_hist, B, D), device=device, dtype=dtype)
    Y_hist = torch.zeros((m_hist, B, D), device=device, dtype=dtype)
    RHO_hist = torch.zeros((m_hist, B), device=device, dtype=dtype)
    valid_hist = torch.zeros((m_hist, B), device=device, dtype=torch.bool)
    hlen = 0

    for it in range(max_iter):
        if deadline is not None and time.perf_counter() >= deadline:
            break
        q = g.clone()
        k_cnt = min(it, m_hist)
        alphas = []
        for idx in range(k_cnt - 1, -1, -1):
            slot = (hlen - 1 - (k_cnt - 1 - idx)) % m_hist
            a = RHO_hist[slot] * (S_hist[slot] * q).sum(dim=1)
            a = torch.where(valid_hist[slot], a, torch.zeros_like(a))
            alphas.append(a)
            q = q - a.unsqueeze(1) * Y_hist[slot]
        alphas.reverse()

        if k_cnt > 0:
            last = (hlen - 1) % m_hist
            sy = (S_hist[last] * Y_hist[last]).sum(dim=1)
            yy = (Y_hist[last] * Y_hist[last]).sum(dim=1)
            gamma = torch.where(
                valid_hist[last] & (yy > 1e-24),
                sy / torch.clamp(yy, min=1e-24),
                torch.ones_like(sy),
            )
            gamma = torch.clamp(gamma, min=1e-8, max=1e4)
        else:
            gnorm = torch.linalg.norm(g, dim=1)
            gamma = 1.0 / torch.clamp(gnorm, min=1.0)

        r = gamma.unsqueeze(1) * q
        for idx in range(k_cnt):
            slot = (hlen - k_cnt + idx) % m_hist
            b_val = RHO_hist[slot] * (Y_hist[slot] * r).sum(dim=1)
            b_val = torch.where(valid_hist[slot], b_val, torch.zeros_like(b_val))
            r = r + S_hist[slot] * (alphas[idx] - b_val).unsqueeze(1)

        d = -r
        gd = (g * d).sum(dim=1)
        bad = gd >= -1e-20
        if bool(bad.any().item()):
            gn = torch.clamp(torch.linalg.norm(g, dim=1, keepdim=True), min=1.0)
            d = torch.where(bad.unsqueeze(1), -g / gn, d)
            gd = (g * d).sum(dim=1)

        d_inf = d.abs().amax(dim=1)
        step = torch.minimum(torch.ones_like(d_inf), 0.35 / torch.clamp(d_inf, min=1e-18))
        accepted = torch.zeros(B, device=device, dtype=torch.bool)
        x_new = x.clone()
        f_new = f.clone()
        g_new = g.clone()

        for ls in range(6):
            if deadline is not None and time.perf_counter() >= deadline:
                break
            active = ~accepted
            if not bool(active.any().item()):
                break
            act_idx = torch.nonzero(active, as_tuple=False).squeeze(1)
            x_try = x[act_idx] + step[act_idx].unsqueeze(1) * d[act_idx]
            f_try, G_try = _torch_batched_f_grad(x_try.view(-1, n, 2), eye, beta, rho)
            ok = f_try <= f[act_idx] + 1e-4 * step[act_idx] * gd[act_idx]
            if ls == 5:
                ok = f_try < f[act_idx]
            if bool(ok.any().item()):
                ok_idx = act_idx[ok]
                x_new[ok_idx] = x_try[ok]
                f_new[ok_idx] = f_try[ok]
                g_new[ok_idx] = G_try.reshape(-1, D)[ok]
                accepted[ok_idx] = True
            fail_idx = act_idx[~ok]
            step[fail_idx] *= 0.45

        s_vec = x_new - x
        y_vec = g_new - g
        sy = (s_vec * y_vec).sum(dim=1)
        slot = hlen % m_hist
        good = accepted & (sy > 1e-22)
        S_hist[slot] = s_vec
        Y_hist[slot] = y_vec
        RHO_hist[slot] = torch.where(good, 1.0 / torch.clamp(sy, min=1e-22), torch.zeros_like(sy))
        valid_hist[slot] = good
        hlen += 1
        x, f, g = x_new, f_new, g_new

    return x.view(B, n, 2)


def _init_gpu_population(
    n: int,
    replicas: int,
    base_seed: int,
    start_cursor: int,
    device: Any,
    dtype: Any,
    deadline: float | None = None,
) -> tuple[Any, int]:
    """
    Uses the EXACT SAME `generate_initial_point_cloud(n, trajectory_seed(base_seed, idx))`
    generator as the 18-core CPU baseline, guaranteeing bit-identical initial point clouds.
    """
    import torch  # type: ignore

    pts_list: list[np.ndarray] = []
    for b in range(replicas):
        if deadline is not None and b > 0 and (b % 256 == 0) and time.perf_counter() >= deadline:
            break
        pts_list.append(generate_initial_point_cloud(n, trajectory_seed(base_seed, start_cursor + b)))
    if not pts_list:
        pts_list.append(generate_initial_point_cloud(n, trajectory_seed(base_seed, start_cursor)))
    pts_np = np.stack(pts_list, axis=0)
    return torch.tensor(pts_np, device=device, dtype=dtype), len(pts_list)


def _torch_eval_ratios(X64: Any, eye: Any) -> tuple[Any, Any, int, int]:
    import torch  # type: ignore

    B = X64.shape[0]
    finite_mask = torch.isfinite(X64).view(B, -1).all(dim=1)
    n_nf = int((~finite_mask).sum().item())
    diff = X64.unsqueeze(2) - X64.unsqueeze(1)
    d2_all = (diff * diff).sum(dim=-1)
    min_d2 = d2_all.masked_fill(eye, 1e18).amin(dim=(1, 2))
    max_d2 = d2_all.amax(dim=(1, 2))
    valid_mask = finite_mask & (min_d2 > 1e-12)
    n_dg = int((finite_mask & ~(min_d2 > 1e-12)).sum().item())
    ratios = torch.where(valid_mask, max_d2 / min_d2, torch.full_like(max_d2, float("inf")))
    return ratios, valid_mask, n_nf, n_dg


def run_size_cuda(
    n: int,
    cap_sec: float,
    replicas: int,
    precision: str,
    extra_a5_records: dict[int, dict[str, Any]] | None = None,
    suite_deadline: float | None = None,
) -> tuple[dict[str, Any], dict[str, Any], bool]:
    import torch  # type: ignore

    device = torch.device("cuda:0")
    ref = get_size_reference_spec(n, extra_a5_records)
    base_seed = BASE_SEED_OFFSET + n
    torch.manual_seed(base_seed)
    t0 = time.perf_counter()
    per_size_hard_deadline = t0 + cap_sec
    suite_clipped = False
    if suite_deadline is not None and suite_deadline < per_size_hard_deadline:
        hard_deadline = suite_deadline
        suite_clipped = True
    else:
        hard_deadline = per_size_hard_deadline
    eff_cap = max(0.05, hard_deadline - t0)
    safety_margin = min(0.65, max(0.08, 0.08 * eff_cap))
    work_deadline = max(t0 + 0.04, hard_deadline - safety_margin)

    eye = torch.eye(n, device=device, dtype=torch.bool).unsqueeze(0)
    warm_dtype = torch.float32 if precision == "fp32_fp64" else torch.float64

    best_cert: dict[str, Any] | None = None
    best_coords_int: list[list[int]] | None = None
    best_X_float: np.ndarray | None = None
    best_ratio_frac: Fraction | None = None

    time_to_first_verified_target: float | None = None
    time_to_first_b1_display: float | None = None

    total_trajectories = 0
    total_nonfinite = 0
    total_degen = 0
    waves_completed = 0

    stopped_reason = "cap_sec_reached"
    kkt_converged = False
    consec_low_grad = 0
    final_grad_inf: float | None = None
    budget_cap_hit = False

    n_hops = hop_count_for_size(n)
    next_seed_cursor = 0

    def _consider_candidate(X_cand: np.ndarray) -> None:
        nonlocal best_cert, best_coords_int, best_X_float, best_ratio_frac
        nonlocal time_to_first_verified_target, time_to_first_b1_display
        if time.perf_counter() >= hard_deadline and best_cert is not None:
            return
        c_int = quantize_coords_q12(X_cand)
        cert = verify_primal_witness_exact_int(c_int)
        r_frac: Fraction = cert.pop("_exact_ratio_frac")
        now_dt = time.perf_counter() - t0
        if now_dt > cap_sec and best_cert is not None:
            return
        if (
            time_to_first_verified_target is None
            and r_frac <= ref["precedence_target_frac"]
            and now_dt <= cap_sec
        ):
            time_to_first_verified_target = round(now_dt, 4)
        if (
            ref["b1_display_frac"] is not None
            and time_to_first_b1_display is None
            and r_frac <= ref["b1_display_frac"]
            and now_dt <= cap_sec
        ):
            time_to_first_b1_display = round(now_dt, 4)
        if best_ratio_frac is None or r_frac < best_ratio_frac:
            best_ratio_frac = r_frac
            best_cert = cert
            best_coords_int = c_int
            best_X_float = X_cand

    while True:
        now = time.perf_counter()
        if best_cert is not None and now >= work_deadline - 0.15:
            break
        if now >= hard_deadline:
            break

        wave_start_cursor = next_seed_cursor
        X, b_actual = _init_gpu_population(
            n, replicas, base_seed, wave_start_cursor, device, warm_dtype, deadline=work_deadline
        )
        next_seed_cursor += b_actual

        for st_idx, (beta, rho, iters) in enumerate(SMOOTH_CONTINUATION_STAGES):
            if time.perf_counter() >= work_deadline:
                break
            if precision == "fp32_fp64" and st_idx == 2:
                X = X.to(dtype=torch.float64)
            X = _torch_batched_lbfgs_stage(X, beta, rho, max_iter=iters, m_hist=8, deadline=work_deadline)
            diff = X.unsqueeze(2) - X.unsqueeze(1)
            d2 = (diff * diff).sum(dim=-1).masked_fill(eye, 1e18)
            dmin = torch.sqrt(torch.clamp(d2.amin(dim=(1, 2), keepdim=True), min=1e-12))
            X = X / dmin

        X64_best = X.to(dtype=torch.float64)
        torch.cuda.synchronize()
        total_trajectories += b_actual
        best_wave_ratios, valid_mask, n_nf, n_dg = _torch_eval_ratios(X64_best, eye)
        total_nonfinite += n_nf
        total_degen += n_dg

        # Matched per-trajectory perturbation hops (`contact_perturbation_hop_np` + `HOP_CONTINUATION_STAGES`)
        X_anchor_np = X64_best.detach().cpu().numpy()
        r_anchor_np = best_wave_ratios.detach().cpu().numpy().copy()
        for h in range(n_hops):
            if time.perf_counter() >= work_deadline - 0.25:
                break
            hop_np = np.empty_like(X_anchor_np)
            aborted_hop_init = False
            for b in range(b_actual):
                if (b % 256 == 0) and time.perf_counter() >= work_deadline - 0.15:
                    aborted_hop_init = True
                    break
                seed_b = trajectory_seed(base_seed, wave_start_cursor + b)
                rng_hop = np.random.default_rng(seed_b + 777777 + h)
                if math.isfinite(r_anchor_np[b]):
                    hop_np[b] = contact_perturbation_hop_np(X_anchor_np[b], rng_hop, h)
                else:
                    hop_np[b] = generate_initial_point_cloud(n, seed_b)
            if aborted_hop_init:
                break
            Xh = torch.tensor(hop_np, device=device, dtype=torch.float64)
            for beta, rho, iters in HOP_CONTINUATION_STAGES:
                if time.perf_counter() >= work_deadline:
                    break
                Xh = _torch_batched_lbfgs_stage(Xh, beta, rho, max_iter=iters, m_hist=8, deadline=work_deadline)
                diff_h = Xh.unsqueeze(2) - Xh.unsqueeze(1)
                d2_h = (diff_h * diff_h).sum(dim=-1).masked_fill(eye, 1e18)
                dm_h = torch.sqrt(torch.clamp(d2_h.amin(dim=(1, 2), keepdim=True), min=1e-12))
                Xh = Xh / dm_h
            torch.cuda.synchronize()
            hop_ratios, hop_valid, _, _ = _torch_eval_ratios(Xh, eye)
            improved = hop_valid & (hop_ratios < best_wave_ratios)
            if bool(improved.any().item()):
                X64_best = torch.where(improved.view(-1, 1, 1), Xh, X64_best)
                best_wave_ratios = torch.where(improved, hop_ratios, best_wave_ratios)
                valid_mask = valid_mask | hop_valid
                imp_cpu = improved.detach().cpu().numpy()
                xh_cpu = Xh.detach().cpu().numpy()
                hr_cpu = hop_ratios.detach().cpu().numpy()
                X_anchor_np[imp_cpu] = xh_cpu[imp_cpu]
                r_anchor_np[imp_cpu] = hr_cpu[imp_cpu]

        top_k = min(ELITE_POLISH_PER_WAVE, int(valid_mask.sum().item()))
        if top_k > 0:
            top_idx = torch.topk(best_wave_ratios, k=top_k, largest=False).indices
            elites_np = X64_best[top_idx].detach().cpu().numpy()
            if best_cert is None:
                _consider_candidate(elites_np[0])
            for e_idx in range(top_k):
                if time.perf_counter() >= work_deadline and best_cert is not None:
                    break
                _, X_pol = slp_highs_polish(
                    elites_np[e_idx],
                    n_iters=SLP_POLISH_ITERS,
                    deadline=work_deadline,
                )
                _consider_candidate(X_pol)

        waves_completed += 1

        # Matched independent KKT early-stop criterion (Spec 007 §3: waves_completed >= 1 on BOTH CPU and CUDA,
        # never conditioned on target attainment!)
        if (
            waves_completed >= 1
            and best_ratio_frac is not None
            and best_X_float is not None
            and (work_deadline - time.perf_counter()) > 0.20
        ):
            ok_kkt, c_steps, g_inf, X_snapped = check_kkt_stationarity_50_steps(
                best_X_float,
                deadline=work_deadline,
            )
            _consider_candidate(X_snapped)
            consec_low_grad = c_steps
            final_grad_inf = g_inf
            if ok_kkt:
                kkt_converged = True
                if best_ratio_frac <= ref["precedence_target_frac"]:
                    stopped_reason = "converged_grad_lt_1e-12_for_50_steps_and_target_verified"
                else:
                    stopped_reason = "converged_grad_lt_1e-12_for_50_steps"
                break

    if (
        final_grad_inf is None
        and best_X_float is not None
        and (work_deadline - time.perf_counter()) > 0.20
    ):
        _, consec_low_grad, final_grad_inf, X_snapped_end = check_kkt_stationarity_50_steps(
            best_X_float,
            deadline=work_deadline,
        )
        _consider_candidate(X_snapped_end)

    if best_cert is None:
        X_em = generate_initial_point_cloud(n, trajectory_seed(base_seed, 0))
        c_em = quantize_coords_q12(X_em)
        cert_em = verify_primal_witness_exact_int(c_em)
        r_em: Fraction = cert_em.pop("_exact_ratio_frac")
        best_cert = cert_em
        best_coords_int = c_em
        best_ratio_frac = r_em

    if suite_clipped and not kkt_converged:
        budget_cap_hit = True
        stopped_reason = "suite_wall_or_cu_budget_cap_reached"

    elapsed_sec = round(time.perf_counter() - t0, 4)
    _require(
        best_cert is not None and best_coords_int is not None and best_ratio_frac is not None,
        f"No valid non-degenerate GPU primal configuration found for n={n}",
    )
    if cap_sec >= 1.0:
        _require(
            elapsed_sec <= cap_sec,
            f"Hard per-size wall-clock cap violated on CUDA n={n}: {elapsed_sec:.4f}s > {cap_sec:.4f}s",
        )
    assert best_cert is not None and best_coords_int is not None and best_ratio_frac is not None

    size_summary, witness_entry = _build_size_summary_and_witness(
        n=n,
        base_seed=base_seed,
        cap_sec=cap_sec,
        elapsed_sec=elapsed_sec,
        stopped_reason=stopped_reason,
        replicas_per_wave=replicas,
        total_trajectories=total_trajectories,
        waves_completed=waves_completed,
        total_nonfinite=total_nonfinite,
        total_degen=total_degen,
        ref=ref,
        best_cert=best_cert,
        best_coords_int=best_coords_int,
        best_ratio_frac=best_ratio_frac,
        time_to_first_verified_target=time_to_first_verified_target,
        time_to_first_b1_display=time_to_first_b1_display,
        kkt_converged=kkt_converged,
        consec_low_grad=consec_low_grad,
        final_grad_inf=final_grad_inf,
    )
    return size_summary, witness_entry, budget_cap_hit


# ---------------------------------------------------------------------------
# 5. Gate P0-4 Evaluation, Self-Test & Main Entry Point
# ---------------------------------------------------------------------------

def evaluate_gate_p0_4(
    results_by_n: dict[str, Any],
    backend: str,
    total_wall_sec: float,
    estimated_cu: float | None,
    *,
    per_size_cap_sec: float = 150.0,
    max_total_wall_sec: float = 1800.0,
    max_cu: float = 2.5,
    budget_cap_triggered: bool = False,
    extra_a5_records: dict[int, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """
    Spec 007 v11 §4 Gate P0-4 (strictly top-to-bottom):
      Priority 1 (Rule 0): missing sizes, per-size or 1800s wall cap exceeded,
                           budget_cap_triggered, or estimated_cu is null / non-finite / > 2.5 (on CUDA)
                           -> BLOCKED / [U]
      Priority 2: Within <= 2.5 CUs: every B1 size (16, 21, 22, 29) meets precedence target
                  AND >= 1 archived replayable A5 record (`C029` or verified `--a5-archive-receipt`
                  with exact integer coordinates — NEVER rounded 5-decimal `B1` display bounds!)
                  is strictly improved (`exact_D2_ub < a5_ref_lo - 10^-9`, Layer-1 integer verified)
                  -> PASS (Track 3)
      Priority 3: Otherwise -> HARD KILL
    """
    all_11_present = all(f"n{n}" in results_by_n for n in LOCKED_SIZES)
    if (
        budget_cap_triggered
        or not all_11_present
        or total_wall_sec is None
        or not math.isfinite(float(total_wall_sec))
        or float(total_wall_sec) > max_total_wall_sec
    ):
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": (
                f"Rule 0: budget_cap_triggered={budget_cap_triggered}, "
                f"all_11_present={all_11_present}, total_wall_sec={total_wall_sec!r} (max {max_total_wall_sec}s)"
            ),
        }

    for n in LOCKED_SIZES:
        rec = results_by_n[f"n{n}"]
        el = rec.get("elapsed_sec")
        if el is None or not math.isfinite(float(el)) or float(el) > per_size_cap_sec:
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0: size n={n} elapsed_sec={el!r} exceeds per_size_cap_sec={per_size_cap_sec}s",
            }

    if backend != "cuda":
        return {
            "priority_matched": 1,
            "verdict": "CPU_BASELINE_ONLY",
            "reason": "Local 18-core CPU baseline completed (0 Colab CUs; Gate P0-4 awaits Colab GPU run)",
        }

    if (
        estimated_cu is None
        or isinstance(estimated_cu, bool)
        or not isinstance(estimated_cu, (int, float))
        or not math.isfinite(float(estimated_cu))
        or float(estimated_cu) < 0.0
        or float(estimated_cu) > max_cu
    ):
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": f"Rule 0: estimated_cu={estimated_cu!r} (requires finite 0 <= estimated_cu <= {max_cu} CUs)",
        }

    b1_all_met = True
    archived_a5_strictly_improved_sizes: list[int] = []
    b1_display_strictly_improved_sizes: list[int] = []

    for n in LOCKED_SIZES:
        rec = results_by_n[f"n{n}"]
        try:
            ref = get_size_reference_spec(n, extra_a5_records)
        except VerificationError as exc:
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0: invalid or unverified archived A5 reference on n={n}: {exc}",
            }
        if rec.get("layer1_exact_int_verified") is not True:
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0: missing Layer-1 exact integer verification on n={n}",
            }
        min_d2_s = rec.get("min_d2_int")
        max_d2_s = rec.get("max_d2_int")
        if not isinstance(min_d2_s, str) or not isinstance(max_d2_s, str):
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0: missing exact min_d2_int / max_d2_int strings on n={n}",
            }
        min_d2_v = int(min_d2_s)
        max_d2_v = int(max_d2_s)
        if min_d2_v <= 0 or max_d2_v <= 0:
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0: invalid non-positive exact distance integers on n={n}",
            }
        exact_ratio = Fraction(max_d2_v, min_d2_v)

        if n in (16, 21, 22, 29):
            if not (rec.get("precedence_target_verified") is True and exact_ratio <= ref["precedence_target_frac"]):
                b1_all_met = False

        if ref["b1_display_strict_improvement_frac"] is not None:
            if exact_ratio < ref["b1_display_strict_improvement_frac"]:
                b1_display_strictly_improved_sizes.append(n)

        # STRICT BLOCKER-3 ENFORCEMENT: ONLY count sizes with archived replayable A5 coordinates/brackets!
        if (
            ref["has_archived_replayable_a5_ref"]
            and ref["a5_strict_improvement_frac"] is not None
            and exact_ratio < ref["a5_strict_improvement_frac"]
        ):
            archived_a5_strictly_improved_sizes.append(n)

    if b1_all_met and len(archived_a5_strictly_improved_sizes) >= 1:
        return {
            "priority_matched": 2,
            "verdict": "PASS",
            "reason": (
                f"All 4 B1 targets met within {float(estimated_cu):.6f} CUs and archived A5 strict "
                f"improvements certified on {archived_a5_strictly_improved_sizes}"
            ),
            "archived_a5_strictly_improved_sizes": archived_a5_strictly_improved_sizes,
            "b1_display_strictly_improved_sizes": b1_display_strictly_improved_sizes,
            "strictly_improved_sizes": archived_a5_strictly_improved_sizes,
        }
    return {
        "priority_matched": 3,
        "verdict": "HARD KILL",
        "reason": (
            f"b1_all_met={b1_all_met}, archived_a5_strictly_improved_sizes={archived_a5_strictly_improved_sizes} "
            f"(b1_display_only_improvements={b1_display_strictly_improved_sizes} do not qualify without A5 archive)"
        ),
        "archived_a5_strictly_improved_sizes": archived_a5_strictly_improved_sizes,
        "b1_display_strictly_improved_sizes": b1_display_strictly_improved_sizes,
        "strictly_improved_sizes": archived_a5_strictly_improved_sizes,
    }


def run_probe04a_self_test() -> dict[str, Any]:
    """
    Isolated self-test verifying Blocker 2 (`-80` clamp gradient match + seed parity)
    and Blocker 3 (`Gate P0-4` rejects B1-display-only improvements without archived A5 coordinates).
    """
    # 1. Verify exact objective vs finite-difference gradient across the `-80.0` clamp boundary
    pts_test = [[0.0, 0.0], [5.0, 0.0], [0.8, 0.1], [1.9, 0.2], [2.4, -0.3], [3.6, 0.4]]
    n_t = len(pts_test)
    if _HAS_NUMPY_SCIPY:
        iu_i, iu_j = np.triu_indices(n_t, k=1)
        X_test = np.array(pts_test, dtype=np.float64)
        x_flat = X_test.ravel()
        f0, g_ana = eval_smooth_minimax_np(x_flat, n_t, iu_i, iu_j, beta=64.0, rho=120.0)
        eps = 1e-7
        g_fd = np.zeros_like(g_ana)
        for k in range(len(x_flat)):
            xp = x_flat.copy()
            xm = x_flat.copy()
            xp[k] += eps
            xm[k] -= eps
            fp, _ = eval_smooth_minimax_np(xp, n_t, iu_i, iu_j, beta=64.0, rho=120.0)
            fm, _ = eval_smooth_minimax_np(xm, n_t, iu_i, iu_j, beta=64.0, rho=120.0)
            g_fd[k] = (fp - fm) / (2.0 * eps)
        max_grad_err_np = float(np.max(np.abs(g_ana - g_fd)))
    else:
        # Pure-stdlib verification of the identical `-80.0` clamp smooth-minimax formula
        def _stdlib_f_grad(coords: list[float], beta: float = 64.0, rho: float = 120.0) -> tuple[float, list[float]]:
            pts = [(coords[2 * i], coords[2 * i + 1]) for i in range(n_t)]
            pairs = [(i, j) for i in range(n_t) for j in range(i + 1, n_t)]
            d2s = [(pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2 for i, j in pairs]
            dmax = max(d2s)
            es = [math.exp(max(-80.0, min(0.0, beta * (d - dmax)))) if beta * (d - dmax) > -80.0 else 0.0 for d in d2s]
            se = max(sum(es), 1e-30)
            smax = dmax + math.log(se) / beta
            viols = [max(0.0, 1.0 - d) for d in d2s]
            pen = 0.5 * rho * sum(v * v for v in viols)
            g = [0.0] * (2 * n_t)
            for (i, j), e_v, v_v in zip(pairs, es, viols):
                w = (e_v / se) - (rho * v_v)
                dx = pts[i][0] - pts[j][0]
                dy = pts[i][1] - pts[j][1]
                g[2 * i] += 2.0 * w * dx
                g[2 * i + 1] += 2.0 * w * dy
                g[2 * j] -= 2.0 * w * dx
                g[2 * j + 1] -= 2.0 * w * dy
            return smax + pen, g

        flat0 = [c for p in pts_test for c in p]
        f0, g_ana_l = _stdlib_f_grad(flat0)
        eps = 1e-7
        errs = []
        for k in range(len(flat0)):
            xp = list(flat0)
            xm = list(flat0)
            xp[k] += eps
            xm[k] -= eps
            fp, _ = _stdlib_f_grad(xp)
            fm, _ = _stdlib_f_grad(xm)
            errs.append(abs(g_ana_l[k] - (fp - fm) / (2.0 * eps)))
        max_grad_err_np = max(errs)
    _require(max_grad_err_np < 1e-6, f"Smooth-minimax gradient mismatch at -80 clamp: {max_grad_err_np}")

    torch_grad_err: float | None = None
    try:
        import torch  # type: ignore

        Xt = torch.tensor(X_test[None, :, :], dtype=torch.float64)
        eyet = torch.eye(n_t, dtype=torch.bool).unsqueeze(0)
        ft, Gt = _torch_batched_f_grad(Xt, eyet, beta=64.0, rho=120.0)
        _require(abs(float(ft.item()) - f0) < 1e-12, "Torch vs NumPy objective mismatch")
        torch_grad_err = float(np.max(np.abs(Gt.numpy().ravel() - g_fd)))
        _require(torch_grad_err < 1e-6, f"Torch smooth-minimax gradient mismatch at -80 clamp: {torch_grad_err}")
    except ImportError:
        pass

    # 2. Construct synthetic 11-size results dictionary meeting all 11 precedence targets
    def _mk_results(improve_b1_only: bool, improve_a5: bool) -> dict[str, Any]:
        out: dict[str, Any] = {}
        scale = 10**18
        for n in LOCKED_SIZES:
            ref = get_size_reference_spec(n)
            # Default: exact ratio sits right inside precedence target (without A5 strict improvement)
            target_r: Fraction = ref["ref_hi_frac"]
            if improve_b1_only and n == 21:
                # Beats B1 5-decimal display bound (17.77499 - 1e-5 - 1e-9 = 17.774979999), e.g. 17.77000
                target_r = Fraction(1777, 100)
            if improve_a5 and n == 20:
                # Strictly beats archived Huang C029 A5 lower bracket z_lo - 10^-9
                target_r = ref["a5_strict_improvement_frac"] - Fraction(1, 10**6)
            num_i = int((target_r * scale).__floor__())
            out[f"n{n}"] = {
                "n": n,
                "elapsed_sec": 12.5,
                "layer1_exact_int_verified": True,
                "min_d2_int": str(scale),
                "max_d2_int": str(num_i),
                "precedence_target_verified": True,
                # Even if a buggy caller injected `strict_record_improved=True` on B1-only size 21:
                "strict_record_improved": bool(improve_b1_only and n == 21) or bool(improve_a5 and n == 20),
                "strict_record_improved_vs_archived_a5": bool(improve_a5 and n == 20),
                "strict_record_improved_vs_b1_display": bool(improve_b1_only and n == 21),
            }
        return out

    # (a) All targets met + ONLY B1 display improvement -> MUST return HARD KILL (Priority 3)
    res_b1_only = evaluate_gate_p0_4(
        _mk_results(improve_b1_only=True, improve_a5=False),
        backend="cuda",
        total_wall_sec=300.0,
        estimated_cu=1.2,
    )
    _require(
        res_b1_only["verdict"] == "HARD KILL" and res_b1_only["priority_matched"] == 3,
        f"Expected HARD KILL on B1-only improvement, got {res_b1_only}",
    )

    # (b) All targets met + archived A5 strict improvement + estimated_cu <= 2.5 -> MUST return PASS (Priority 2)
    res_a5_pass = evaluate_gate_p0_4(
        _mk_results(improve_b1_only=True, improve_a5=True),
        backend="cuda",
        total_wall_sec=300.0,
        estimated_cu=2.5,
    )
    _require(
        res_a5_pass["verdict"] == "PASS" and res_a5_pass["priority_matched"] == 2,
        f"Expected PASS on archived A5 improvement, got {res_a5_pass}",
    )

    # (c) estimated_cu = None or > 2.5 or per-size elapsed > 150.0 -> MUST return BLOCKED / [U] (Priority 1)
    res_cu_none = evaluate_gate_p0_4(
        _mk_results(improve_b1_only=False, improve_a5=True),
        backend="cuda",
        total_wall_sec=300.0,
        estimated_cu=None,
    )
    _require(res_cu_none["verdict"] == "BLOCKED / [U]" and res_cu_none["priority_matched"] == 1, "None CU must BLOCK")

    res_cu_over = evaluate_gate_p0_4(
        _mk_results(improve_b1_only=False, improve_a5=True),
        backend="cuda",
        total_wall_sec=300.0,
        estimated_cu=2.51,
    )
    _require(res_cu_over["verdict"] == "BLOCKED / [U]" and res_cu_over["priority_matched"] == 1, ">2.5 CU must BLOCK")

    overrun_results = _mk_results(improve_b1_only=False, improve_a5=True)
    overrun_results["n22"]["elapsed_sec"] = 150.01
    res_overrun = evaluate_gate_p0_4(
        overrun_results,
        backend="cuda",
        total_wall_sec=300.0,
        estimated_cu=1.0,
    )
    _require(
        res_overrun["verdict"] == "BLOCKED / [U]" and res_overrun["priority_matched"] == 1,
        ">150s per-size overrun must BLOCK",
    )

    # 3. Fail-closed `--a5-archive-receipt` tests (Audit 020 Item 3):
    #    Self-contained receipt, all-zero digest, missing source_file, mismatched SHA-256,
    #    collinear dummy points, and inflated (> B1) reference MUST all be strictly rejected!
    a5_rejections_verified = 0
    selftest_base = Path(__file__).resolve().parents[2] / "scratch" / "phase0_l3_final4"
    selftest_base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="p04a_selftest_", dir=str(selftest_base)) as td:
        td_path = Path(td)
        src_archive = td_path / "a5_vault_fixture.txt"
        src_archive.write_text("Archived A5 coordinate fixture v1\n", encoding="utf-8")
        real_sha = sha256_file(src_archive)

        collinear_21 = [[k * QUANTIZATION_SCALE_Q, 0] for k in range(21)]
        # Non-collinear 21-point hex patch (D^2 = 21.0 > B1 17.77499 -> must reject ceiling check)
        hex_21_inflated = [
            [int(round((u + 0.5 * v) * QUANTIZATION_SCALE_Q)), int(round((v * math.sqrt(3.0) / 2.0) * QUANTIZATION_SCALE_Q))]
            for u in range(-2, 3)
            for v in range(-2, 3)
        ][:21]

        bad_receipt_payloads = [
            (
                "self_contained_all_zero_sha_collinear",
                {
                    "archive_sha256": "0" * 64,
                    "records": {"21": {"coords_int": collinear_21}},
                },
            ),
            (
                "missing_source_file_on_disk",
                {
                    "source_file": str(td_path / "nonexistent_source.json"),
                    "source_sha256": real_sha,
                    "records": {"21": {"coords_int": hex_21_inflated}},
                },
            ),
            (
                "all_zero_source_sha256_with_file",
                {
                    "source_file": str(src_archive),
                    "source_sha256": "0" * 64,
                    "records": {"21": {"coords_int": hex_21_inflated}},
                },
            ),
            (
                "mismatched_source_sha256",
                {
                    "source_file": str(src_archive),
                    "source_sha256": ("a" * 64) if real_sha != ("a" * 64) else ("b" * 64),
                    "records": {"21": {"coords_int": hex_21_inflated}},
                },
            ),
            (
                "collinear_points_with_valid_sha",
                {
                    "source_file": str(src_archive),
                    "source_sha256": real_sha,
                    "records": {"21": {"coords_int": collinear_21}},
                },
            ),
            (
                "inflated_d2_above_b1_ceiling",
                {
                    "source_file": str(src_archive),
                    "source_sha256": real_sha,
                    "records": {"21": {"coords_int": hex_21_inflated}},
                },
            ),
        ]

        for case_name, payload in bad_receipt_payloads:
            rp = td_path / f"bad_{case_name}.json"
            rp.write_text(json.dumps(payload), encoding="utf-8")
            rejected = False
            try:
                load_and_verify_a5_archive_receipt(rp)
            except VerificationError:
                rejected = True
            _require(rejected, f"A5 receipt loader failed to reject invalid case: {case_name}")
            a5_rejections_verified += 1

        # Also verify direct gate call with unverified extra_a5_records dict fails closed (BLOCKED / [U], never PASS!)
        fake_extra = {
            21: {
                "n": 21,
                "source": "FakeSelfContained",
                "archive_sha256": "0" * 64,
                "ref_lo_frac": Fraction(400, 1),
                "ref_hi_frac": Fraction(400, 1),
            }
        }
        res_fake_extra = evaluate_gate_p0_4(
            _mk_results(improve_b1_only=True, improve_a5=False),
            backend="cuda",
            total_wall_sec=300.0,
            estimated_cu=1.2,
            extra_a5_records=fake_extra,
        )
        _require(
            res_fake_extra["verdict"] == "BLOCKED / [U]" and res_fake_extra["priority_matched"] == 1,
            f"Unverified extra_a5_records dict must BLOCK in Gate P0-4, got {res_fake_extra}",
        )

        # Positive valid receipt test on n=10 (known exact equilateral-lattice 10-point witness within C029 / B1):
        repo_wit = Path(__file__).resolve().parents[1] / "results" / "probe04a_cpu_witnesses.json"
        if repo_wit.is_file():
            wit_doc = json.loads(repo_wit.read_text(encoding="utf-8"))
            n21_coords = wit_doc["witnesses"]["n21"]["coords_int"]
            valid_rp = td_path / "valid_a5_n21.json"
            valid_rp.write_text(
                json.dumps(
                    {
                        "source_file": str(src_archive),
                        "source_sha256": real_sha,
                        "records": {"21": {"coords_int": n21_coords}},
                    }
                ),
                encoding="utf-8",
            )
            loaded_ok = load_and_verify_a5_archive_receipt(valid_rp)
            _require(21 in loaded_ok and loaded_ok[21]["source_sha256"] == real_sha, "Valid A5 receipt load failed")

    # 4. Simulated slow native solver inside `slp_highs_polish` MUST honor hard deadline (Audit 020 Item 2)
    slow_polish_elapsed_sec: float | None = None
    if _HAS_NUMPY_SCIPY:
        global linprog
        orig_linprog = linprog
        seen_time_limits: list[float] = []

        def _simulated_slow_linprog(*a: Any, **kw: Any) -> Any:
            opts = kw.get("options") or {}
            if "time_limit" in opts:
                seen_time_limits.append(float(opts["time_limit"]))
            # Deliberately ignore `time_limit` and sleep 1.20s to test hard deadline enforcement!
            time.sleep(1.20)
            return orig_linprog(*a, **kw)

        try:
            linprog = _simulated_slow_linprog
            X_init = generate_initial_point_cloud(10, trajectory_seed(BASE_SEED_OFFSET + 10, 0))
            t_pol_0 = time.perf_counter()
            deadline_budget = 0.45
            slp_highs_polish(X_init, n_iters=10, deadline=t_pol_0 + deadline_budget)
            slow_polish_elapsed_sec = round(time.perf_counter() - t_pol_0, 4)
            _require(
                len(seen_time_limits) >= 1 and seen_time_limits[0] <= deadline_budget,
                f"Expected slp_highs_polish to pass HiGHS options['time_limit'], got {seen_time_limits}",
            )
            _require(
                slow_polish_elapsed_sec <= deadline_budget,
                f"slp_highs_polish overran deadline {deadline_budget}s under slow native call: {slow_polish_elapsed_sec}s",
            )

            # Also verify short remaining budget (<= 0.15s) skips native call immediately (< 0.05s)
            seen_time_limits.clear()
            t_short_0 = time.perf_counter()
            slp_highs_polish(X_init, n_iters=10, deadline=t_short_0 + 0.10)
            short_el = time.perf_counter() - t_short_0
            _require(
                len(seen_time_limits) == 0 and short_el < 0.08,
                f"slp_highs_polish should skip linprog when rem <= 0.15s (calls={len(seen_time_limits)}, el={short_el:.4f}s)",
            )
        finally:
            linprog = orig_linprog

    # 5. Verify independent KKT convergence summary label when target is NOT met (`converged_grad_lt_1e-12_for_50_steps`)
    ref22 = get_size_reference_spec(22)
    dummy_cert = verify_primal_witness_exact_int([[0, 0], [QUANTIZATION_SCALE_Q, 0], [0, 5 * QUANTIZATION_SCALE_Q]])
    dummy_r = dummy_cert.pop("_exact_ratio_frac")
    indep_sum, _ = _build_size_summary_and_witness(
        n=22,
        base_seed=BASE_SEED_OFFSET + 22,
        cap_sec=150.0,
        elapsed_sec=1.5,
        stopped_reason="converged_grad_lt_1e-12_for_50_steps",
        replicas_per_wave=54,
        total_trajectories=54,
        waves_completed=1,
        total_nonfinite=0,
        total_degen=0,
        ref=ref22,
        best_cert=dummy_cert,
        best_coords_int=[[0, 0], [QUANTIZATION_SCALE_Q, 0], [0, 5 * QUANTIZATION_SCALE_Q]],
        best_ratio_frac=dummy_r,
        time_to_first_verified_target=None,
        time_to_first_b1_display=None,
        kkt_converged=True,
        consec_low_grad=50,
        final_grad_inf=1e-14,
    )
    _require(
        indep_sum["kkt_grad_lt_1e12_50steps"] is True
        and indep_sum["precedence_target_verified"] is False
        and indep_sum["stopped_reason"] == "converged_grad_lt_1e-12_for_50_steps",
        "Independent KKT convergence summary check failed",
    )

    return {
        "status": "PASS",
        "gate": "Gate P0-4",
        "max_grad_fd_err_np": max_grad_err_np,
        "max_grad_fd_err_torch": torch_grad_err,
        "a5_invalid_receipts_rejected": a5_rejections_verified,
        "simulated_slow_polish_elapsed_sec": slow_polish_elapsed_sec,
        "cases": {
            "all_targets_met_b1_display_only_improvement": res_b1_only["verdict"],
            "all_targets_met_archived_a5_strict_improvement": res_a5_pass["verdict"],
            "estimated_cu_null": res_cu_none["verdict"],
            "estimated_cu_gt_2_5": res_cu_over["verdict"],
            "per_size_elapsed_gt_150s": res_overrun["verdict"],
            "fake_self_contained_a5_extra_dict": res_fake_extra["verdict"],
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Project 103 Phase 0 / Probe 0.4a Primal Optimization Shootout (Gate P0-4)"
    )
    parser.add_argument("--backend", choices=["cpu", "cuda"], default=None)
    parser.add_argument("--cap-sec", type=float, default=150.0)
    parser.add_argument("--max-total-wall-sec", type=float, default=1800.0)
    parser.add_argument("--max-cu", type=float, default=2.5)
    parser.add_argument("--replicas", type=int, default=10000)
    parser.add_argument("--threads", type=int, default=None)
    parser.add_argument("--precision", choices=["fp64", "fp32_fp64"], default="fp64")
    parser.add_argument(
        "--sizes",
        type=str,
        default=None,
        help="Optional comma-separated subset of sizes for smoke testing; omit for locked 11 sizes.",
    )
    parser.add_argument("--output", type=Path, default=None)
    parser.add_argument("--witness-output", type=Path, default=None)
    parser.add_argument("--cpu-baseline-json", type=Path, default=None)
    parser.add_argument("--a5-archive-receipt", type=Path, default=None)
    parser.add_argument("--cu-per-hour", type=float, default=None)
    parser.add_argument("--verify-witnesses", type=Path, default=None)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        st = run_probe04a_self_test()
        print(json.dumps(st, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.verify_witnesses is not None:
        res = verify_witness_file(args.verify_witnesses)
        print(json.dumps(res, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.backend is None:
        parser.error("--backend {cpu,cuda} is required unless --verify-witnesses or --self-test is used")
    _require(
        _HAS_NUMPY_SCIPY,
        "Running --backend {cpu,cuda} requires numpy and scipy (e.g. /usr/bin/python3)",
    )
    _require(args.cap_sec > 0.0 and math.isfinite(args.cap_sec), "--cap-sec must be finite > 0")
    _require(
        args.max_total_wall_sec > 0.0 and math.isfinite(args.max_total_wall_sec),
        "--max-total-wall-sec must be finite > 0",
    )
    _require(args.max_cu > 0.0 and math.isfinite(args.max_cu), "--max-cu must be finite > 0")
    if args.cu_per_hour is not None:
        _require(
            args.cu_per_hour > 0.0 and math.isfinite(args.cu_per_hour),
            "--cu-per-hour must be finite > 0 when provided",
        )

    extra_a5_records = (
        load_and_verify_a5_archive_receipt(args.a5_archive_receipt)
        if args.a5_archive_receipt is not None
        else None
    )

    repo_root = Path(__file__).resolve().parents[2]
    sizes = (
        [int(x.strip()) for x in args.sizes.split(",") if x.strip()]
        if args.sizes is not None
        else list(LOCKED_SIZES)
    )
    for n in sizes:
        _require(n in LOCKED_SIZES, f"Size n={n} is outside locked Probe 0.4a N_DEV set")

    default_cpu_out = repo_root / "gpu_certified" / "results" / "probe04a_cpu_baseline.json"
    default_cpu_wit = repo_root / "gpu_certified" / "results" / "probe04a_cpu_witnesses.json"
    scratch_dir = repo_root / "scratch" / "phase0_l3_final4" / "probe04a"

    out_path = (
        args.output
        if args.output is not None
        else (
            default_cpu_out
            if args.backend == "cpu"
            else (scratch_dir / "probe04a_cuda_results.json")
        )
    )
    wit_path = (
        args.witness_output
        if args.witness_output is not None
        else (
            default_cpu_wit
            if args.backend == "cpu"
            else (scratch_dir / "probe04a_cuda_witnesses.json")
        )
    )

    huang_check = verify_local_huang_archive_if_present(repo_root)
    started_utc = utc_now_iso()
    t_all_0 = time.perf_counter()
    git_sha = run_cmd_capture(["git", "-C", str(repo_root), "rev-parse", "HEAD"])
    git_branch = run_cmd_capture(["git", "-C", str(repo_root), "branch", "--show-current"])

    results_by_n: dict[str, Any] = {}
    witnesses_by_n: dict[str, Any] = {}
    censored_sizes: list[int] = []
    unknown_fields: list[str] = []
    budget_cap_triggered = False

    # Binding suite deadline (enforces 1800s wall-clock cap AND 2.5 CU cap before each size & inside CUDA waves)
    binding_suite_wall_sec = float(args.max_total_wall_sec)
    if args.backend == "cuda" and args.cu_per_hour is not None:
        binding_suite_wall_sec = min(
            binding_suite_wall_sec,
            (float(args.max_cu) / float(args.cu_per_hour)) * 3600.0,
        )
    suite_deadline = t_all_0 + binding_suite_wall_sec

    gpu_telemetry: dict[str, Any] = {
        "gpu_sku": None,
        "compute_capability": None,
        "sm_count": None,
        "vram_gib": None,
        "cuda_version": None,
        "tf32_disabled": None,
        "matmul_precision": None,
        "gpu_peak_memory_mib": None,
    }

    if args.backend == "cpu":
        workers = args.threads if args.threads is not None else (os.cpu_count() or 18)
        backend_label = f"cpu_multiproc_{workers}core_matched_lbfgs_hops_slp"
        with ProcessPoolExecutor(max_workers=workers) as executor:
            # Pre-warm worker pool before starting timed per-size benchmarks
            list(executor.map(_cpu_warmup_noop, range(workers)))
            t_all_0 = time.perf_counter()
            suite_deadline = t_all_0 + binding_suite_wall_sec
            for idx, n in enumerate(sizes, start=1):
                rem_suite = suite_deadline - time.perf_counter()
                if rem_suite <= 0.5:
                    budget_cap_triggered = True
                    for rem_n in sizes[idx - 1 :]:
                        unknown_fields.append(f"results_by_n.n{rem_n}")
                    print(
                        f"[Probe 0.4a CPU] Halting before n={n}: total wall cap ({binding_suite_wall_sec:.1f}s) reached.",
                        flush=True,
                    )
                    break
                eff_size_cap = min(float(args.cap_sec), rem_suite)
                print(
                    f"[Probe 0.4a CPU {idx}/{len(sizes)}] Running n={n} "
                    f"(seed={BASE_SEED_OFFSET + n}, cap={eff_size_cap:.1f}s, workers={workers})...",
                    flush=True,
                )
                s_sum, w_ent = run_size_cpu_18core(
                    n, eff_size_cap, workers, executor, extra_a5_records=extra_a5_records
                )
                if eff_size_cap < float(args.cap_sec) and not s_sum["kkt_grad_lt_1e12_50steps"]:
                    budget_cap_triggered = True
                results_by_n[f"n{n}"] = s_sum
                witnesses_by_n[f"n{n}"] = w_ent
                if s_sum["time_to_first_verified_target_sec"] is None:
                    censored_sizes.append(n)
                    unknown_fields.append(f"time_to_first_verified_target_n{n}")
                print(
                    f"  -> n={n}: exact_D2_ceil_1e12={s_sum['exact_D2_upper_bound_decimal_ceil_1e12']} "
                    f"(target={s_sum['precedence_target_D2_display']}, met={s_sum['precedence_target_verified']}, "
                    f"t_first={s_sum['time_to_first_verified_target_sec']}, "
                    f"elapsed={s_sum['elapsed_sec']:.2f}s, trajs={s_sum['trajectories_evaluated']}, "
                    f"reason={s_sum['stopped_reason']})",
                    flush=True,
                )
        for k in (
            "gpu_sku",
            "compute_capability",
            "sm_count",
            "vram_gib",
            "cuda_version",
            "tf32_disabled",
            "matmul_precision",
            "gpu_peak_memory_mib",
            "estimated_cu",
        ):
            unknown_fields.append(k)
    else:
        import torch  # type: ignore

        _require(torch.cuda.is_available(), "--backend cuda requires torch.cuda.is_available()")
        device = torch.device("cuda:0")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        if hasattr(torch, "set_float32_matmul_precision"):
            torch.set_float32_matmul_precision("highest")
        torch.cuda.reset_peak_memory_stats(device)
        props = torch.cuda.get_device_properties(0)
        backend_label = f"torch_cuda_{args.precision}_matched_lbfgs_hops_slp"

        for idx, n in enumerate(sizes, start=1):
            rem_suite = suite_deadline - time.perf_counter()
            if rem_suite <= 0.5:
                budget_cap_triggered = True
                for rem_n in sizes[idx - 1 :]:
                    unknown_fields.append(f"results_by_n.n{rem_n}")
                print(
                    f"[Probe 0.4a CUDA] Halting before n={n}: binding wall/CU budget ({binding_suite_wall_sec:.1f}s) reached.",
                    flush=True,
                )
                break
            print(
                f"[Probe 0.4a CUDA {idx}/{len(sizes)}] Running n={n} "
                f"(seed={BASE_SEED_OFFSET + n}, cap={args.cap_sec:.1f}s, replicas={args.replicas})...",
                flush=True,
            )
            s_sum, w_ent, hit_suite_cap = run_size_cuda(
                n,
                args.cap_sec,
                args.replicas,
                args.precision,
                extra_a5_records=extra_a5_records,
                suite_deadline=suite_deadline,
            )
            if hit_suite_cap:
                budget_cap_triggered = True
            results_by_n[f"n{n}"] = s_sum
            witnesses_by_n[f"n{n}"] = w_ent
            if s_sum["time_to_first_verified_target_sec"] is None:
                censored_sizes.append(n)
                unknown_fields.append(f"time_to_first_verified_target_n{n}")
            print(
                f"  -> n={n}: exact_D2_ceil_1e12={s_sum['exact_D2_upper_bound_decimal_ceil_1e12']} "
                f"(target={s_sum['precedence_target_D2_display']}, met={s_sum['precedence_target_verified']}, "
                f"t_first={s_sum['time_to_first_verified_target_sec']}, "
                f"elapsed={s_sum['elapsed_sec']:.2f}s, trajs={s_sum['trajectories_evaluated']})",
                flush=True,
            )

        peak_mib = round(torch.cuda.max_memory_allocated(device) / (1024.0**2), 3)
        gpu_telemetry = {
            "gpu_sku": props.name,
            "compute_capability": f"{props.major}.{props.minor}",
            "sm_count": int(props.multi_processor_count),
            "vram_gib": round(props.total_memory / (1024.0**3), 3),
            "cuda_version": str(torch.version.cuda),
            "tf32_disabled": True,
            "matmul_precision": f"ieee_{args.precision}",
            "gpu_peak_memory_mib": peak_mib,
        }

    total_wall_sec = round(time.perf_counter() - t_all_0, 4)
    if total_wall_sec > binding_suite_wall_sec:
        budget_cap_triggered = True
    estimated_cu = (
        round((total_wall_sec / 3600.0) * args.cu_per_hour, 6)
        if (args.backend == "cuda" and args.cu_per_hour is not None)
        else None
    )
    if args.backend == "cuda" and estimated_cu is None:
        unknown_fields.append("estimated_cu")
    if not huang_check["present"]:
        unknown_fields.append("local_ppl083_sha256_verified")

    # Optional speed comparison against local 18-core CPU baseline when running on CUDA
    cpu_speed_comparison: dict[str, Any] | None = None
    cpu_ref_path = args.cpu_baseline_json if args.cpu_baseline_json is not None else default_cpu_out
    if args.backend == "cuda" and cpu_ref_path.exists():
        cpu_ref = json.loads(cpu_ref_path.read_text(encoding="utf-8"))
        per_n_cmp: dict[str, Any] = {}
        for n in sizes:
            k = f"n{n}"
            if k not in results_by_n:
                continue
            c_rec = cpu_ref.get("results_by_n", {}).get(k, {})
            g_rec = results_by_n[k]
            t_cpu = c_rec.get("time_to_first_verified_target_sec")
            t_gpu = g_rec.get("time_to_first_verified_target_sec")
            per_n_cmp[k] = {
                "cpu_18core_time_to_target_sec": t_cpu,
                "gpu_time_to_target_sec": t_gpu,
                "speedup_cpu_over_gpu": (
                    round(float(t_cpu) / max(float(t_gpu), 1e-6), 4)
                    if (t_cpu is not None and t_gpu is not None)
                    else None
                ),
            }
        cpu_speed_comparison = {
            "cpu_baseline_sha256": sha256_file(cpu_ref_path),
            "per_size": per_n_cmp,
        }

    verif_replay_count = 0
    wit_sha: str | None = None
    if witnesses_by_n:
        witness_doc = {
            "schema_version": WITNESS_SCHEMA_VERSION,
            "backend": backend_label,
            "seed": BASE_SEED_OFFSET,
            "quantization_scale_Q": QUANTIZATION_SCALE_Q,
            "created_at_utc": utc_now_iso(),
            "witnesses": witnesses_by_n,
        }
        wit_path.parent.mkdir(parents=True, exist_ok=True)
        wit_path.write_text(
            json.dumps(witness_doc, indent=2, sort_keys=True, allow_nan=False) + "\n",
            encoding="utf-8",
        )
        verif_replay = verify_witness_file(wit_path)
        _require(verif_replay["status"] == "PASS", "Self-replay of exported primal witnesses failed")
        verif_replay_count = verif_replay["verified_count"]
        wit_sha = sha256_file(wit_path)

    gate_p0_4 = evaluate_gate_p0_4(
        results_by_n,
        args.backend,
        total_wall_sec,
        estimated_cu,
        per_size_cap_sec=args.cap_sec,
        max_total_wall_sec=args.max_total_wall_sec,
        max_cu=args.max_cu,
        budget_cap_triggered=budget_cap_triggered,
        extra_a5_records=extra_a5_records,
    )

    evaluated_done = [n for n in sizes if f"n{n}" in results_by_n]
    archived_a5_imp = [
        n
        for n in evaluated_done
        if results_by_n[f"n{n}"]["strict_record_improved_vs_archived_a5"]
    ]
    b1_display_imp = [
        n
        for n in evaluated_done
        if results_by_n[f"n{n}"]["strict_record_improved_vs_b1_display"]
    ]

    report_doc = {
        "schema_version": SCHEMA_VERSION,
        "status": "BLOCKED" if budget_cap_triggered else "PASS",
        "backend": args.backend,
        "backend_detail": backend_label,
        "matched_protocol": {
            "seed_function": "trajectory_seed(103400 + n, traj_index) = (103400 + n) * 1000000 + traj_index",
            "continuation_stages": SMOOTH_CONTINUATION_STAGES,
            "hop_continuation_stages": HOP_CONTINUATION_STAGES,
            "hops_per_trajectory_ge16": 2,
            "hops_per_trajectory_lt16": 1,
            "elite_slp_polish_per_wave": ELITE_POLISH_PER_WAVE,
            "slp_polish_iters": SLP_POLISH_ITERS,
            "earliest_kkt_stop_wave": 1,
            "kkt_grad_inf_tol": 1e-12,
            "kkt_required_consecutive_steps": 50,
        },
        "started_at_utc": started_utc,
        "finished_at_utc": utc_now_iso(),
        "elapsed_total_sec": total_wall_sec,
        "max_total_wall_sec": args.max_total_wall_sec,
        "max_cu": args.max_cu,
        "budget_cap_triggered": budget_cap_triggered,
        "git_sha": git_sha,
        "git_branch": git_branch,
        "host_telemetry": {
            "os_platform": platform.system(),
            "machine_arch": platform.machine(),
            "cpu_logical_cores": os.cpu_count(),
            "python_version": platform.python_version(),
        },
        "gpu_telemetry": gpu_telemetry,
        "per_size_cap_sec": args.cap_sec,
        "quantization_scale_Q": QUANTIZATION_SCALE_Q,
        "estimated_cu": estimated_cu,
        "huang_c029_local_archive_check": huang_check,
        "a5_archive_receipt_used": str(args.a5_archive_receipt) if args.a5_archive_receipt else None,
        "sizes_evaluated": evaluated_done,
        "n_targets_verified": sum(
            1 for n in evaluated_done if results_by_n[f"n{n}"]["precedence_target_verified"]
        ),
        "b1_targets_verified_sizes": [
            n
            for n in (16, 21, 22, 29)
            if f"n{n}" in results_by_n and results_by_n[f"n{n}"]["precedence_target_verified"]
        ],
        "b1_display_verified_sizes": [
            n
            for n in (16, 21, 22, 29)
            if f"n{n}" in results_by_n and results_by_n[f"n{n}"]["b1_display_target_verified"]
        ],
        "archived_a5_strictly_improved_sizes": archived_a5_imp,
        "b1_display_strictly_improved_sizes": b1_display_imp,
        "strictly_improved_sizes": archived_a5_imp,
        "censored_sizes": censored_sizes,
        "results_by_n": results_by_n,
        "cpu_speed_comparison": cpu_speed_comparison,
        "gate_p0_4_evaluation": gate_p0_4,
        "witness_file": wit_path.name if witnesses_by_n else None,
        "witness_sha256": wit_sha,
        "witness_layer1_self_replay_count": verif_replay_count,
        "n_unknown": len(unknown_fields),
        "unknown_fields": unknown_fields,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(report_doc, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    print(f"Wrote Probe 0.4a {args.backend.upper()} report -> {out_path}")
    if witnesses_by_n:
        print(f"Wrote Layer-1 verified witnesses ({verif_replay_count} sizes) -> {wit_path}")
    return 2 if budget_cap_triggered else 0


if __name__ == "__main__":
    sys.exit(main())
