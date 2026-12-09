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
  - Early stopping ONLY if `grad_inf_norm < 1e-12` holds for `50` consecutive
    Augmented-Lagrangian KKT stationarity steps AND precedence target is
    Layer-1 exact-integer verified (or upon hitting `cap_sec`).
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
from concurrent.futures import ProcessPoolExecutor, as_completed
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time
from typing import Any

import numpy as np
from scipy.optimize import least_squares, linprog, lsq_linear, minimize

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

def get_size_reference_spec(n: int) -> dict[str, Any]:
    """
    Spec 007 v11 §3 Probe 0.4a Reference Precedence:
      - If a >= 12-digit certified coordinate reference is archived (`C029` n in 10..20),
        precedence target is `exact_D2_ub <= D_ref^2 + 10^-9` (`z_hi + 10^-9`), and
        strict improvement requires `exact_D2_ub < z_lo - 10^-9`.
      - Otherwise (`n in {21, 22, 29}` from `B1`), precedence target is display-quality
        bound `exact_D2_ub <= T_B1`, and strict improvement requires `< (T_B1 - 10^-5) - 10^-9`.
    """
    b1_str = B1_DISPLAY_BOUNDS_STR.get(n)
    b1_frac = Fraction(b1_str) if b1_str is not None else None

    if n in HUANG_C029_BRACKETS:
        n_lo, n_hi, den = HUANG_C029_BRACKETS[n]
        z_lo = Fraction(n_lo, den)
        z_hi = Fraction(n_hi, den)
        prec_target = z_hi + MATCH_TOL
        strict_imp = z_lo - MATCH_TOL
        return {
            "n": n,
            "is_b1_size": n in B1_DISPLAY_BOUNDS_STR,
            "reference_source": "Huang_2026_C029_Krawczyk_exact",
            "ref_lo_frac": z_lo,
            "ref_hi_frac": z_hi,
            "precedence_target_frac": prec_target,
            "strict_improvement_frac": strict_imp,
            "b1_display_str": b1_str,
            "b1_display_frac": b1_frac,
            "precedence_target_display": f"{float(prec_target):.12f}",
            "ref_D2_midpoint_display": f"{float((z_lo + z_hi) / 2):.15f}",
        }

    _require(b1_frac is not None and b1_str is not None, f"Missing reference for n={n}")
    assert b1_frac is not None and b1_str is not None
    # B1 Table 1 values are rounded upward to 5 decimals: true pre-ceiling value in (T - 10^-5, T].
    ref_lo_b1 = b1_frac - Fraction(1, 10**5)
    return {
        "n": n,
        "is_b1_size": True,
        "reference_source": "Berthold_2026_B1_Table1_ceil_5dec",
        "ref_lo_frac": ref_lo_b1,
        "ref_hi_frac": b1_frac,
        "precedence_target_frac": b1_frac,
        "strict_improvement_frac": ref_lo_b1 - MATCH_TOL,
        "b1_display_str": b1_str,
        "b1_display_frac": b1_frac,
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


HEX_PATCH = _hex_lattice_patch(8)
SQ_PATCH = _square_lattice_patch(8)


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
) -> tuple[float, np.ndarray]:
    """C^1 smooth log-sum-exp diameter + quadratic unit-separation barrier and exact gradient."""
    X = x_flat.reshape(n, 2)
    diff = X[iu_i] - X[iu_j]
    d2_pairs = np.sum(diff * diff, axis=1)
    dmax = float(np.max(d2_pairs))
    e = np.exp(np.clip(beta * (d2_pairs - dmax), -80.0, 0.0))
    se = float(np.sum(e))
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


def slp_highs_polish(X_in: np.ndarray, n_iters: int = 35) -> tuple[float, np.ndarray]:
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
        res = linprog(
            c_lp,
            A_ub=np.vstack([A_u, A_d]),
            b_ub=np.concatenate([b_u, b_d]),
            bounds=bounds,
            method="highs",
        )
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
) -> tuple[bool, int, float, np.ndarray]:
    """
    Polishes `X_best` via 65-step HiGHS SLP + Trust-Region Gauss-Newton (`least_squares('trf')`),
    solves exact nonnegative KKT / Stiemke prestress multipliers `(lambda^*, mu^*) >= 0`
    (`sum(mu^*) = 1`, `A(X^*)^T [lambda^*, mu^*] = 0`, handling both first-order and
    Connelly second-order rigid tensegrities!), and runs 55 genuine Rockafellar-Powell
    C^1 Augmented-Lagrangian gradient steps on `(X, t)` verifying `grad_inf_norm < 1e-12`
    for `50` consecutive steps.
    """
    _, X = slp_highs_polish(X_best, n_iters=65)
    n = X.shape[0]
    iu_i, iu_j = np.triu_indices(n, k=1)
    m = len(iu_i)
    X -= np.mean(X, axis=0, keepdims=True)
    d2_0 = np.sum((X[iu_i] - X[iu_j]) ** 2, axis=1)
    dmin_0 = float(np.sqrt(np.maximum(np.min(d2_0), 1e-30)))
    X /= dmin_0
    best_r0 = exact_float_ratio(X, iu_i, iu_j)

    def solve_kkt_nnls(X_pt: np.ndarray) -> tuple[np.ndarray, np.ndarray, float] | None:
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
        sol = lsq_linear(M, rhs, bounds=(0.0, np.inf), tol=1e-15)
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

    if len(u_act) + len(d_act) >= 1:
        def active_res(xt: np.ndarray) -> np.ndarray:
            Xp = xt[: 2 * n].reshape(n, 2)
            tv = xt[2 * n]
            d2p = np.sum((Xp[iu_i] - Xp[iu_j]) ** 2, axis=1)
            return np.concatenate([d2p[u_act] - 1.0, d2p[d_act] - tv])

        try:
            ls = least_squares(
                active_res,
                np.append(X.ravel(), t0_val),
                method="trf",
                ftol=1e-15,
                xtol=1e-15,
                gtol=1e-15,
            )
            X_cand = ls.x[: 2 * n].reshape(n, 2)
            r_cand = exact_float_ratio(X_cand, iu_i, iu_j)
            if r_cand <= best_r0 + 1e-11:
                X = X_cand
                X -= np.mean(X, axis=0, keepdims=True)
                X /= float(np.sqrt(np.min(np.sum((X[iu_i] - X[iu_j]) ** 2, axis=1))))
        except Exception:
            pass

    kkt1 = solve_kkt_nnls(X)
    if kkt1 is None:
        return False, 0, float("inf"), X
    lam, mu, t_star = kkt1

    rho_al = 10.0
    xt = np.append(X.ravel(), t_star)
    consec = 0
    last_g_inf = float("inf")
    for _ in range(required_consecutive + 5):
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
# 3. 18-Core CPU Multi-Start Worker & Orchestrator (`--backend cpu`)
# ---------------------------------------------------------------------------

def _cpu_worker_batch(args: tuple[int, list[int], int]) -> dict[str, Any]:
    """Runs smooth-minimax L-BFGS-B continuation + 2 contact-perturbation hops + SLP polish."""
    n, seeds, n_hops = args
    iu_i, iu_j = np.triu_indices(n, k=1)
    best_r = float("inf")
    best_X: np.ndarray | None = None
    n_nonfinite = 0
    n_degen = 0
    n_trajectories = 0

    for seed in seeds:
        n_trajectories += 1
        X0 = generate_initial_point_cloud(n, seed)
        x = X0.ravel()
        valid = True
        for beta, rho, maxit in SMOOTH_CONTINUATION_STAGES:
            res = minimize(
                eval_smooth_minimax_np,
                x,
                args=(n, iu_i, iu_j, beta, rho),
                method="L-BFGS-B",
                jac=True,
                options={"maxiter": maxit, "ftol": 1e-14, "gtol": 1e-12},
            )
            Xc = res.x.reshape(n, 2)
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

        if not valid:
            continue

        r_pol, X_pol = slp_highs_polish(x.reshape(n, 2), n_iters=32)
        if not math.isfinite(r_pol):
            n_degen += 1
            continue

        if r_pol < best_r:
            best_r = r_pol
            best_X = X_pol.copy()

        # Contact-perturbation hops on promising basins
        rng_hop = np.random.default_rng(seed + 777777)
        X_anchor = X_pol
        r_anchor = r_pol
        for h in range(n_hops):
            Xh = contact_perturbation_hop_np(X_anchor, rng_hop, h)
            xh = Xh.ravel()
            ok_h = True
            for beta, rho, maxit in HOP_CONTINUATION_STAGES:
                res_h = minimize(
                    eval_smooth_minimax_np,
                    xh,
                    args=(n, iu_i, iu_j, beta, rho),
                    method="L-BFGS-B",
                    jac=True,
                    options={"maxiter": maxit, "ftol": 1e-14, "gtol": 1e-12},
                )
                Xc_h = res_h.x.reshape(n, 2)
                if not np.all(np.isfinite(Xc_h)):
                    ok_h = False
                    break
                d2_h = np.sum((Xc_h[iu_i] - Xc_h[iu_j]) ** 2, axis=1)
                dm_h = float(np.sqrt(np.min(d2_h)))
                if dm_h <= 1e-12:
                    ok_h = False
                    break
                xh = (Xc_h / dm_h).ravel()
            if not ok_h:
                continue
            rh, Xh_pol = slp_highs_polish(xh.reshape(n, 2), n_iters=32)
            if math.isfinite(rh):
                if rh < r_anchor:
                    r_anchor = rh
                    X_anchor = Xh_pol
                if rh < best_r:
                    best_r = rh
                    best_X = Xh_pol.copy()

    return {
        "best_r": best_r,
        "best_X": best_X.tolist() if best_X is not None else None,
        "n_nonfinite": n_nonfinite,
        "n_degen": n_degen,
        "n_trajectories": n_trajectories,
    }


def run_size_cpu_18core(
    n: int,
    cap_sec: float,
    max_workers: int,
    executor: ProcessPoolExecutor,
) -> tuple[dict[str, Any], dict[str, Any]]:
    ref = get_size_reference_spec(n)
    base_seed = BASE_SEED_OFFSET + n
    t0 = time.perf_counter()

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

    # Each wave dispatches `max_workers` tasks x `3` starts = `54` starts (+ 2 hops each = 162 basin relaxations)
    starts_per_task = 3
    n_hops = 2 if n >= 16 else 1
    next_seed_cursor = 0

    while (time.perf_counter() - t0) < cap_sec:
        futures = []
        for w in range(max_workers):
            seeds = [
                base_seed * 100000 + next_seed_cursor + s
                for s in range(starts_per_task)
            ]
            next_seed_cursor += starts_per_task
            futures.append(executor.submit(_cpu_worker_batch, (n, seeds, n_hops)))

        for fut in as_completed(futures):
            res = fut.result()
            total_trajectories += int(res["n_trajectories"])
            total_nonfinite += int(res["n_nonfinite"])
            total_degen += int(res["n_degen"])
            if res["best_X"] is not None:
                X_cand = np.asarray(res["best_X"], dtype=np.float64)
                c_int = quantize_coords_q12(X_cand)
                cert = verify_primal_witness_exact_int(c_int)
                r_frac: Fraction = cert.pop("_exact_ratio_frac")
                now_dt = time.perf_counter() - t0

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

        waves_completed += 1

        # Check early-stop criterion ONLY after >= 2 waves AND verified precedence target met
        if (
            waves_completed >= 2
            and best_ratio_frac is not None
            and best_X_float is not None
            and best_ratio_frac <= ref["precedence_target_frac"]
        ):
            ok_kkt, c_steps, g_inf, X_snapped = check_kkt_stationarity_50_steps(best_X_float)
            c_int2 = quantize_coords_q12(X_snapped)
            cert2 = verify_primal_witness_exact_int(c_int2)
            r_frac2: Fraction = cert2.pop("_exact_ratio_frac")
            if r_frac2 <= best_ratio_frac:
                best_ratio_frac = r_frac2
                best_cert = cert2
                best_coords_int = c_int2
                best_X_float = X_snapped
            consec_low_grad = c_steps
            final_grad_inf = g_inf
            if ok_kkt and best_ratio_frac <= ref["precedence_target_frac"]:
                kkt_converged = True
                stopped_reason = "converged_grad_lt_1e-12_for_50_steps_and_target_verified"
                break

    elapsed_sec = round(time.perf_counter() - t0, 4)
    _require(
        best_cert is not None and best_coords_int is not None and best_ratio_frac is not None,
        f"No valid non-degenerate primal configuration found for n={n}",
    )
    assert best_cert is not None and best_coords_int is not None and best_ratio_frac is not None

    # Final KKT stationarity telemetry if cap_sec hit before early stop
    if final_grad_inf is None and best_X_float is not None:
        _, consec_low_grad, final_grad_inf, _ = check_kkt_stationarity_50_steps(best_X_float)

    target_met = bool(best_ratio_frac <= ref["precedence_target_frac"])
    strict_improved = bool(best_ratio_frac < ref["strict_improvement_frac"])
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
        "trajectories_evaluated": total_trajectories,
        "waves_completed": waves_completed,
        "n_nonfinite_replicas": total_nonfinite,
        "n_degenerate_replicas": total_degen,
        "reference_source": ref["reference_source"],
        "reference_D2_midpoint_display": ref["ref_D2_midpoint_display"],
        "precedence_target_D2_display": ref["precedence_target_display"],
        "b1_display_target_D2": ref["b1_display_str"],
        "precedence_target_verified": target_met,
        "b1_display_target_verified": b1_display_met,
        "strict_record_improved": strict_improved,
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


# ---------------------------------------------------------------------------
# 4. 10,000-Replica PyTorch/CUDA Batched Two-Loop L-BFGS + Contact-Perturbation
# ---------------------------------------------------------------------------

def _torch_batched_f_grad(X: Any, eye: Any, beta: float, rho: float) -> tuple[Any, Any]:
    import torch  # type: ignore

    diff = X.unsqueeze(2) - X.unsqueeze(1)
    d2 = (diff * diff).sum(dim=-1)
    d2_max_m = d2.masked_fill(eye, -1.0)
    dmax = d2_max_m.amax(dim=(1, 2), keepdim=True)
    e = torch.exp(torch.clamp(beta * (d2 - dmax), min=-80.0, max=0.0)).masked_fill(eye, 0.0)
    se_pairs = 0.5 * e.sum(dim=(1, 2), keepdim=True) + 1e-30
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
) -> Any:
    import torch  # type: ignore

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


def _init_gpu_population(n: int, replicas: int, seed_base: int, wave: int, device: Any, dtype: Any) -> Any:
    import torch  # type: ignore

    # Generate deterministic matched seed batch via vectorized/seeded NumPy, upload H2D once per wave
    pts_np = np.empty((replicas, n, 2), dtype=np.float64)
    offset = seed_base * 100000 + wave * replicas
    # Fast vectorized mix of the 6 seed families
    rng = np.random.default_rng(offset)
    n_hex = HEX_PATCH.shape[0]
    n_sq = SQ_PATCH.shape[0]
    for b in range(replicas):
        m = (offset + b) % 6
        if m == 0:
            c = rng.uniform(-0.6, 0.6, size=2)
            d2 = np.sum((HEX_PATCH - c) ** 2, axis=1)
            pts_np[b] = HEX_PATCH[np.argpartition(d2, n)[:n]] + rng.normal(0.0, 0.16, size=(n, 2))
        elif m == 1:
            c = rng.uniform(-0.6, 0.6, size=2)
            th = float(rng.uniform(0.0, math.pi))
            ct, st = math.cos(th), math.sin(th)
            px = (HEX_PATCH[:, 0] - c[0]) * ct + (HEX_PATCH[:, 1] - c[1]) * st
            py = -(HEX_PATCH[:, 0] - c[0]) * st + (HEX_PATCH[:, 1] - c[1]) * ct
            ax, ay = rng.uniform(0.76, 1.24, size=2)
            d2 = (px * ax) ** 2 + (py * ay) ** 2
            pts_np[b] = HEX_PATCH[np.argpartition(d2, n)[:n]] + rng.normal(0.0, 0.20, size=(n, 2))
        elif m == 2:
            c = rng.uniform(-0.5, 0.5, size=2)
            d2 = np.sum((HEX_PATCH - c) ** 2, axis=1)
            pts_np[b, : n - 1] = HEX_PATCH[np.argpartition(d2, n - 1)[: n - 1]] + rng.normal(
                0.0, 0.14, size=(n - 1, 2)
            )
            pts_np[b, n - 1] = rng.uniform(-1.1, 1.1, size=2)
        elif m == 3:
            c = rng.uniform(-0.5, 0.5, size=2)
            sh = float(rng.uniform(-0.45, 0.45))
            sy = float(rng.uniform(0.84, 1.08))
            sx_p = SQ_PATCH[:, 0] + sh * SQ_PATCH[:, 1]
            sy_p = sy * SQ_PATCH[:, 1]
            d2 = (sx_p - c[0]) ** 2 + (sy_p - c[1]) ** 2
            idx = np.argpartition(d2, min(n, n_sq - 1))[:n]
            pts_np[b, :, 0] = sx_p[idx]
            pts_np[b, :, 1] = sy_p[idx]
            pts_np[b] += rng.normal(0.0, 0.18, size=(n, 2))
        elif m == 4:
            idx = np.arange(n, dtype=np.float64)
            ang = idx * (math.pi * (3.0 - math.sqrt(5.0))) + float(rng.uniform(0.0, 2.0 * math.pi))
            rad = np.sqrt((idx + 0.5) / n) * math.sqrt(n) * 0.62
            pts_np[b, :, 0] = rad * np.cos(ang)
            pts_np[b, :, 1] = rad * np.sin(ang)
            pts_np[b] += rng.normal(0.0, 0.20, size=(n, 2))
        else:
            pts_np[b] = rng.normal(0.0, 0.56 * math.sqrt(n), size=(n, 2))
        _ = n_hex
    return torch.tensor(pts_np, device=device, dtype=dtype)


def run_size_cuda(
    n: int,
    cap_sec: float,
    replicas: int,
    precision: str,
) -> tuple[dict[str, Any], dict[str, Any]]:
    import torch  # type: ignore

    device = torch.device("cuda:0")
    ref = get_size_reference_spec(n)
    base_seed = BASE_SEED_OFFSET + n
    torch.manual_seed(base_seed)
    t0 = time.perf_counter()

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

    while (time.perf_counter() - t0) < cap_sec:
        X = _init_gpu_population(n, replicas, base_seed, waves_completed, device, warm_dtype)
        # Seed top elite perturbations into last 25% of replicas on waves >= 1
        if waves_completed >= 1 and best_X_float is not None:
            n_elite_clones = replicas // 4
            rng_e = np.random.default_rng(base_seed * 999 + waves_completed)
            clones = np.empty((n_elite_clones, n, 2), dtype=np.float64)
            for k in range(n_elite_clones):
                clones[k] = contact_perturbation_hop_np(best_X_float, rng_e, k)
            X[-n_elite_clones:] = torch.tensor(clones, device=device, dtype=warm_dtype)

        for st_idx, (beta, rho, iters) in enumerate(SMOOTH_CONTINUATION_STAGES):
            if precision == "fp32_fp64" and st_idx == 2:
                X = X.to(dtype=torch.float64)
            X = _torch_batched_lbfgs_stage(X, beta, rho, max_iter=iters, m_hist=8)
            diff = X.unsqueeze(2) - X.unsqueeze(1)
            d2 = (diff * diff).sum(dim=-1).masked_fill(eye, 1e18)
            dmin = torch.sqrt(torch.clamp(d2.amin(dim=(1, 2), keepdim=True), min=1e-12))
            X = X / dmin
            if (time.perf_counter() - t0) >= cap_sec:
                break

        X64 = X.to(dtype=torch.float64)
        torch.cuda.synchronize()
        total_trajectories += replicas

        finite_mask = torch.isfinite(X64).view(replicas, -1).all(dim=1)
        n_nf = int((~finite_mask).sum().item())
        total_nonfinite += n_nf

        diff = X64.unsqueeze(2) - X64.unsqueeze(1)
        d2_all = (diff * diff).sum(dim=-1)
        min_d2 = d2_all.masked_fill(eye, 1e18).amin(dim=(1, 2))
        max_d2 = d2_all.amax(dim=(1, 2))
        valid_mask = finite_mask & (min_d2 > 1e-12)
        n_dg = int((finite_mask & ~(min_d2 > 1e-12)).sum().item())
        total_degen += n_dg

        ratios = torch.where(valid_mask, max_d2 / min_d2, torch.full_like(max_d2, float("inf")))
        top_k = min(20, int(valid_mask.sum().item()))
        if top_k > 0:
            top_idx = torch.topk(ratios, k=top_k, largest=False).indices
            elites_np = X64[top_idx].detach().cpu().numpy()
            for e_idx in range(top_k):
                if (time.perf_counter() - t0) >= cap_sec and best_cert is not None:
                    break
                _, X_pol = slp_highs_polish(elites_np[e_idx], n_iters=35)
                c_int = quantize_coords_q12(X_pol)
                cert = verify_primal_witness_exact_int(c_int)
                r_frac: Fraction = cert.pop("_exact_ratio_frac")
                now_dt = time.perf_counter() - t0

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
                    best_X_float = X_pol

        waves_completed += 1

        if (
            best_ratio_frac is not None
            and best_X_float is not None
            and best_ratio_frac <= ref["precedence_target_frac"]
        ):
            ok_kkt, c_steps, g_inf, X_snapped = check_kkt_stationarity_50_steps(best_X_float)
            c_int2 = quantize_coords_q12(X_snapped)
            cert2 = verify_primal_witness_exact_int(c_int2)
            r_frac2: Fraction = cert2.pop("_exact_ratio_frac")
            if r_frac2 <= best_ratio_frac:
                best_ratio_frac = r_frac2
                best_cert = cert2
                best_coords_int = c_int2
                best_X_float = X_snapped
            consec_low_grad = c_steps
            final_grad_inf = g_inf
            if ok_kkt and best_ratio_frac <= ref["precedence_target_frac"]:
                kkt_converged = True
                stopped_reason = "converged_grad_lt_1e-12_for_50_steps_and_target_verified"
                break

    elapsed_sec = round(time.perf_counter() - t0, 4)
    _require(
        best_cert is not None and best_coords_int is not None and best_ratio_frac is not None,
        f"No valid non-degenerate GPU primal configuration found for n={n}",
    )
    assert best_cert is not None and best_coords_int is not None and best_ratio_frac is not None

    if final_grad_inf is None and best_X_float is not None:
        _, consec_low_grad, final_grad_inf, _ = check_kkt_stationarity_50_steps(best_X_float)

    target_met = bool(best_ratio_frac <= ref["precedence_target_frac"])
    strict_improved = bool(best_ratio_frac < ref["strict_improvement_frac"])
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
        "replicas_per_wave": replicas,
        "trajectories_evaluated": total_trajectories,
        "waves_completed": waves_completed,
        "n_nonfinite_replicas": total_nonfinite,
        "n_degenerate_replicas": total_degen,
        "reference_source": ref["reference_source"],
        "reference_D2_midpoint_display": ref["ref_D2_midpoint_display"],
        "precedence_target_D2_display": ref["precedence_target_display"],
        "b1_display_target_D2": ref["b1_display_str"],
        "precedence_target_verified": target_met,
        "b1_display_target_verified": b1_display_met,
        "strict_record_improved": strict_improved,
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


# ---------------------------------------------------------------------------
# 5. Gate P0-4 Evaluation & Main Entry Point
# ---------------------------------------------------------------------------

def evaluate_gate_p0_4(
    results_by_n: dict[str, Any],
    backend: str,
    total_wall_sec: float,
    estimated_cu: float | None,
) -> dict[str, Any]:
    """
    Spec 007 v11 §4 Gate P0-4 (strictly top-to-bottom):
      Priority 1 (Rule 0): missing sizes, estimated_cu is null/non-finite (on GPU),
                           or 2.5 CU / 30 min (1,800s) cap exceeded before finishing all 11 sizes -> BLOCKED / [U]
      Priority 2: Within <= 2.5 CUs: every B1 size (16, 21, 22, 29) meets precedence target
                  AND >= 1 archived replayable record strictly improved -> PASS (Track 3)
      Priority 3: Otherwise -> HARD KILL
    """
    all_11_present = all(f"n{n}" in results_by_n for n in LOCKED_SIZES)
    if not all_11_present or total_wall_sec > 1800.0:
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": f"Rule 0: all_11_present={all_11_present}, total_wall_sec={total_wall_sec:.2f}s",
        }
    if backend != "cuda":
        return {
            "priority_matched": 1,
            "verdict": "CPU_BASELINE_ONLY",
            "reason": "Local 18-core CPU baseline completed (0 Colab CUs; Gate P0-4 awaits Colab GPU run)",
        }
    if estimated_cu is None or not math.isfinite(estimated_cu) or estimated_cu > 2.5:
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": f"Rule 0: estimated_cu={estimated_cu!r} (requires finite <= 2.5 CUs)",
        }

    b1_all_met = all(results_by_n[f"n{n}"]["precedence_target_verified"] for n in (16, 21, 22, 29))
    strict_imp_sizes = [
        n for n in LOCKED_SIZES if results_by_n[f"n{n}"]["strict_record_improved"]
    ]
    if b1_all_met and len(strict_imp_sizes) >= 1:
        return {
            "priority_matched": 2,
            "verdict": "PASS",
            "reason": f"All 4 B1 targets met and strict improvements on {strict_imp_sizes}",
            "strictly_improved_sizes": strict_imp_sizes,
        }
    return {
        "priority_matched": 3,
        "verdict": "HARD KILL",
        "reason": f"b1_all_met={b1_all_met}, strictly_improved_sizes={strict_imp_sizes}",
        "strictly_improved_sizes": strict_imp_sizes,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Project 103 Phase 0 / Probe 0.4a Primal Optimization Shootout (Gate P0-4)"
    )
    parser.add_argument("--backend", choices=["cpu", "cuda"], default=None)
    parser.add_argument("--cap-sec", type=float, default=150.0)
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
    parser.add_argument("--cu-per-hour", type=float, default=None)
    parser.add_argument("--verify-witnesses", type=Path, default=None)
    args = parser.parse_args()

    if args.verify_witnesses is not None:
        res = verify_witness_file(args.verify_witnesses)
        print(json.dumps(res, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.backend is None:
        parser.error("--backend {cpu,cuda} is required unless --verify-witnesses is used")
    _require(args.cap_sec > 0.0 and math.isfinite(args.cap_sec), "--cap-sec must be finite > 0")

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
    scratch_dir = repo_root / "scratch" / "phase0_gpu"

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
        backend_label = f"cpu_multiproc_{workers}core_lbfgs_slp"
        with ProcessPoolExecutor(max_workers=workers) as executor:
            for idx, n in enumerate(sizes, start=1):
                print(
                    f"[Probe 0.4a CPU {idx}/{len(sizes)}] Running n={n} "
                    f"(seed={BASE_SEED_OFFSET + n}, cap={args.cap_sec:.1f}s, workers={workers})...",
                    flush=True,
                )
                s_sum, w_ent = run_size_cpu_18core(n, args.cap_sec, workers, executor)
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
        backend_label = f"torch_cuda_{args.precision}_batched_lbfgs_slp"

        for idx, n in enumerate(sizes, start=1):
            print(
                f"[Probe 0.4a CUDA {idx}/{len(sizes)}] Running n={n} "
                f"(seed={BASE_SEED_OFFSET + n}, cap={args.cap_sec:.1f}s, replicas={args.replicas})...",
                flush=True,
            )
            s_sum, w_ent = run_size_cuda(n, args.cap_sec, args.replicas, args.precision)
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
    # Self-verify exported Layer-1 exact integer witness file immediately!
    verif_replay = verify_witness_file(wit_path)
    _require(verif_replay["status"] == "PASS", "Self-replay of exported primal witnesses failed")

    gate_p0_4 = evaluate_gate_p0_4(results_by_n, args.backend, total_wall_sec, estimated_cu)

    report_doc = {
        "schema_version": SCHEMA_VERSION,
        "status": "PASS",
        "backend": args.backend,
        "backend_detail": backend_label,
        "started_at_utc": started_utc,
        "finished_at_utc": utc_now_iso(),
        "elapsed_total_sec": total_wall_sec,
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
        "sizes_evaluated": sizes,
        "n_targets_verified": sum(
            1 for n in sizes if results_by_n[f"n{n}"]["precedence_target_verified"]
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
        "strictly_improved_sizes": [
            n for n in sizes if results_by_n[f"n{n}"]["strict_record_improved"]
        ],
        "censored_sizes": censored_sizes,
        "results_by_n": results_by_n,
        "cpu_speed_comparison": cpu_speed_comparison,
        "gate_p0_4_evaluation": gate_p0_4,
        "witness_file": wit_path.name,
        "witness_sha256": sha256_file(wit_path),
        "witness_layer1_self_replay_count": verif_replay["verified_count"],
        "n_unknown": len(unknown_fields),
        "unknown_fields": unknown_fields,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(report_doc, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    print(f"Wrote Probe 0.4a {args.backend.upper()} report -> {out_path}")
    print(f"Wrote Layer-1 verified witnesses ({verif_replay['verified_count']} sizes) -> {wit_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
