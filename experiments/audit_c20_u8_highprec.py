#!/usr/bin/env python3
"""
Cycle 20 Track 2 — Surgical 100-Digit High-Precision Active-Set Closure of [U] #8
(C15 n=217 a2_reul3_1 & C16 n=697 a2_disk_02).

Authoritative co-sealed implementation of:
  docs/specs/cycle20_u8_highprec_spec.md (`cycle20-u8-highprec-v2.1`)

Strict Exposure & Hygiene Guarantees:
  - ZERO reads or runs on Cycle 19 N_confirm = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}.
  - `--smoke-test` runs ONLY on non-target `experiments/results/cycle10_n127_crossover.json` (`hop_b0_5`, n=127)
    for pre-seal verification; NEVER touches `217` or `697` prior to the git seal commit.
  - Every deciding float64 routine (Motzkin, Stage 1, Stage 2 box=1.0 tau_sigma=1e-8, Stage 3 SVD,
    second-order bounded-a LP) receives the EXPLICIT 100-digit-determined `1e-60`-active core graph
    `(A_s, A_c)` and core set `S1` (Opus Pins R1, R2, R3, R4.1–R4.6).
  - Exact rational (`10^-85` integer) brute-force all-pairs verification for Gate 6, linear release
    certificates (Outcome 2), and quadratic-arc ladders `t in {10^-2..10^-15}` (Outcome 5).
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import pathlib
import sys
import time
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import mpmath as mp
import numpy as np
from scipy import sparse

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
EXP_DIR = REPO_ROOT / "experiments"
RES_DIR = EXP_DIR / "results"
SPEC_PATH = REPO_ROOT / "docs" / "specs" / "cycle20_u8_highprec_spec.md"

if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from audit_c19_peak_cliff_jamming_u8 import (  # noqa: E402
    build_active_graph,
    build_neg_G_sparse,
    extract_full_n_lifted_witness,
    extract_subframework,
    run_stage1_v4,
    run_stage2_raw_and_robust,
    select_exact_canonical_anchor,
    sha256_file,
    sha256_vec,
    solve_lp_fallback,
)

# ---------------------------------------------------------------------------
# Constants pinned by `cycle20-u8-highprec-v2.1`
# ---------------------------------------------------------------------------
SPEC_ID = "cycle20-u8-highprec-v2.1"
MP_DPS = 100
mp.mp.dps = MP_DPS

RAT_EXP = 85
RAT_Q = 10**RAT_EXP
RAT_Q2 = RAT_Q * RAT_Q

MAX_OUTER_ITERS = 25
MAX_INNER_ITERS = 40
INNER_STOP_TOL = mp.mpf("1e-75")
ACTIVE_GAP_TOL = mp.mpf("1e-60")
INACTIVE_GAP_MIN = mp.mpf("1e-30")
RATTLER_CLEARANCE_MIN = mp.mpf("1e-45")
STRESS_HP_RES_MAX = mp.mpf("1e-50")
NULLSPACE_HP_RES_MAX = mp.mpf("1e-55")

STAGE2_DECIDING_BOX = 1.0
STAGE2_DECIDING_TAU = 1e-8  # Opus Pin R1
STAGE2_ROBUST_MIN = 1e-3
STAGE3_SV_REL_TOL = 1e-10
STAGE3_SPECTRAL_GAP_MIN = 1e6  # Opus Pin R4.2 (enforced for all cases incl. nullity=0)

QUAD_A_BOUND = 2.0
QUAD_N_DRAWS = 100
MASTER_SEED_QUAD = 20261202
QUAD_T_EXPONENTS = list(range(2, 16))  # 10^-2 .. 10^-15
LIN_EPS_EXPONENTS = list(range(2, 16))  # 10^-2 .. 10^-15
KAPPA_RIGID_THRESH = 1e-12

# Target 2 (n=697) four Phase-1-verified 4.44e-8 core-core struts (Opus Pin R4.6)
H7_697_STRUTS: List[Tuple[int, int]] = [
    (340, 392),
    (361, 411),
    (395, 439),
    (432, 470),
]

N_CONFIRM_FORBIDDEN = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}


# ---------------------------------------------------------------------------
# Exact mpmath & integer arithmetic helpers
# ---------------------------------------------------------------------------

def float_to_mpf_exact(x: float) -> mp.mpf:
    """Bit-exact promotion of an IEEE-754 float64 to 100-digit mpmath via dyadic Fraction."""
    fr = Fraction(float(x))
    return mp.mpf(fr.numerator) / mp.mpf(fr.denominator)


def pts_f64_to_hp(pts: np.ndarray) -> List[Tuple[mp.mpf, mp.mpf]]:
    return [(float_to_mpf_exact(float(row[0])), float_to_mpf_exact(float(row[1]))) for row in pts]


def pts_hp_to_f64(pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]]) -> np.ndarray:
    return np.array([[float(x), float(y)] for x, y in pts_hp], dtype=np.float64)


def pts_hp_to_str(pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]]) -> List[List[str]]:
    return [[mp.nstr(x, MP_DPS), mp.nstr(y, MP_DPS)] for x, y in pts_hp]


def c_n_hp(n: int, D_hp: mp.mpf) -> mp.mpf:
    return mp.sqrt((mp.mpf(2) * mp.sqrt(3) / mp.pi) * mp.mpf(n)) - D_hp


def rigid_gauge_transform_hp(
    pts_hp: List[Tuple[mp.mpf, mp.mpf]], a: int, b: int
) -> Tuple[List[Tuple[mp.mpf, mp.mpf]], mp.mpf]:
    """
    Exact 100-digit rigid planar isometry mapping p_a -> (0, 0) and p_b -> (D_ab, 0),
    applied to ALL n vertices (both core S1 and rattlers R) per T2-B1.
    """
    ax, ay = pts_hp[a]
    bx, by = pts_hp[b]
    dx = bx - ax
    dy = by - ay
    L = mp.hypot(dx, dy)
    c = dx / L
    s = dy / L
    out: List[Tuple[mp.mpf, mp.mpf]] = []
    for x, y in pts_hp:
        tx = x - ax
        ty = y - ay
        rx = c * tx + s * ty
        ry = -s * tx + c * ty
        out.append((rx, ry))
    out[a] = (mp.mpf(0), mp.mpf(0))
    out[b] = (L, mp.mpf(0))
    return out, L


def rationalize_pts_hp_exact(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
) -> Tuple[List[int], List[int], int, int, int, bool]:
    """
    Gate 6: Truncate/round 100-digit coordinates to `10^-85` exact integers,
    applying a `(1 + 10^-75)` uniform scaling if exact `min_d2 < Q^2`.
    Returns `(xs, ys, Q, min_d2, max_d2, scaled_up)`.
    """
    def _round_and_check(scale: mp.mpf) -> Tuple[List[int], List[int], int, int]:
        xs = [int(mp.nint(x * scale * RAT_Q)) for x, _ in pts_hp]
        ys = [int(mp.nint(y * scale * RAT_Q)) for _, y in pts_hp]
        min_d2, max_d2 = exact_min_max_d2_all_pairs(xs, ys)
        return xs, ys, min_d2, max_d2

    xs, ys, min_d2, max_d2 = _round_and_check(mp.mpf(1))
    scaled_up = False
    if min_d2 < RAT_Q2 and min_d2 > 0:
        exact_scale = (mp.mpf(RAT_Q) / mp.sqrt(mp.mpf(min_d2))) * (mp.mpf(1) + mp.mpf("1e-75"))
        xs, ys, min_d2, max_d2 = _round_and_check(exact_scale)
        scaled_up = True
    return xs, ys, RAT_Q, min_d2, max_d2, scaled_up


def exact_min_max_d2_all_pairs(xs: Sequence[int], ys: Sequence[int]) -> Tuple[int, int]:
    """Exact brute-force all-pairs integer squared min/max distance (0.075s at n=697)."""
    n = len(xs)
    min_d2: Optional[int] = None
    max_d2 = 0
    for i in range(n - 1):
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
    return (0 if min_d2 is None else min_d2), max_d2


def exact_sqsum_int_On(xs: Sequence[int], ys: Sequence[int]) -> int:
    """Exact O(n) sum of all pairwise squared distances: n * sum(x^2+y^2) - (sum x)^2 - (sum y)^2."""
    n = len(xs)
    sx = 0
    sy = 0
    s2 = 0
    for i in range(n):
        xi = xs[i]
        yi = ys[i]
        sx += xi
        sy += yi
        s2 += xi * xi + yi * yi
    return n * s2 - (sx * sx + sy * sy)


# ---------------------------------------------------------------------------
# Explicit HP graph construction & float64-LP wrappers (Opus Pin R2)
# ---------------------------------------------------------------------------

def build_explicit_hp_graph(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
) -> Dict[str, Any]:
    """
    Constructs a C19-compatible `graph` dictionary DIRECTLY from the explicit hp-determined
    active lists `(A_s, A_c)` without ever re-deriving edges from float64 distances (Pin R2).
    """
    n = len(pts_hp)
    struts: List[Tuple[int, int, float, float, float]] = []
    for i, j in A_s:
        dx = pts_hp[i][0] - pts_hp[j][0]
        dy = pts_hp[i][1] - pts_hp[j][1]
        d = mp.hypot(dx, dy)
        struts.append((int(i), int(j), float(dx / d), float(dy / d), float(d)))
    cables: List[Tuple[int, int, float, float, float]] = []
    for i, j in A_c:
        dx = pts_hp[i][0] - pts_hp[j][0]
        dy = pts_hp[i][1] - pts_hp[j][1]
        d = mp.hypot(dx, dy)
        cables.append((int(i), int(j), float(dx / d), float(dy / d), float(d)))
    return {
        "n": n,
        "min_d": 1.0,
        "max_d": float(D_hp),
        "struts": struts,
        "cables": cables,
    }


def solve_explicit_kkt_and_motzkin(
    pts_f64: np.ndarray,
    s1_verts: Sequence[int],
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
) -> Dict[str, Any]:
    """
    Exact `certify_kkt_c19` sign convention (`-dx` on struts, `+dx` on cables,
    `sum_{cables} omega = 1`, `omega >= 0`) solved DIRECTLY on the explicit active core lists
    `(A_s, A_c)` (Opus Pin R2 — never calls float64 `build_active_graph`).
    """
    k = len(s1_verts)
    loc = {v: idx for idx, v in enumerate(s1_verts)}
    ns = len(A_s)
    nc = len(A_c)
    m_e = ns + nc
    if nc == 0 or k == 0:
        return {
            "stress_status": "no_cables",
            "stress_inf_res": float("inf"),
            "omega": None,
            "motzkin_status": "no_cables",
            "motzkin_delta": float("inf"),
            "ok": False,
        }

    m_rows: List[int] = []
    m_cols: List[int] = []
    m_vals: List[float] = []
    r_rows: List[int] = []
    r_cols: List[int] = []
    r_vals: List[float] = []

    for ke, (i, j) in enumerate(A_s):
        li, lj = loc[i], loc[j]
        dx = float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = float(pts_f64[i, 1] - pts_f64[j, 1])
        m_rows.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1])
        m_cols.extend([ke, ke, ke, ke])
        m_vals.extend([-dx, -dy, dx, dy])
        r_rows.extend([ke, ke, ke, ke])
        r_cols.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1])
        r_vals.extend([-dx, -dy, dx, dy])

    for ke, (i, j) in enumerate(A_c):
        row = ns + ke
        li, lj = loc[i], loc[j]
        dx = float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = float(pts_f64[i, 1] - pts_f64[j, 1])
        m_rows.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1])
        m_cols.extend([row, row, row, row])
        m_vals.extend([dx, dy, -dx, -dy])
        r_rows.extend([row, row, row, row, row])
        r_cols.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1, 2 * k])
        r_vals.extend([dx, dy, -dx, -dy, -1.0])

    # 1. Equilibrium stress LP
    M = sparse.csc_matrix((m_vals, (m_rows, m_cols)), shape=(2 * k, m_e))
    neg_one = sparse.csc_matrix(-np.ones((2 * k, 1), dtype=np.float64))
    A_ub = sparse.vstack(
        [
            sparse.hstack([M, neg_one], format="csc"),
            sparse.hstack([-M, neg_one], format="csc"),
        ],
        format="csc",
    )
    b_ub = np.zeros(4 * k, dtype=np.float64)
    A_eq = sparse.csc_matrix(
        (
            np.ones(nc, dtype=np.float64),
            (np.zeros(nc, dtype=np.int32), np.arange(ns, m_e, dtype=np.int32)),
        ),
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
    omega: Optional[np.ndarray] = None
    stress_inf_res = float("inf")
    if stress_status == "ok":
        omega = np.maximum(lp1["res"].x[:m_e].copy(), 0.0)
        stress_inf_res = float(np.max(np.abs(M @ omega)))

    # 2. Motzkin LP (exact C19 formulation)
    A_m = sparse.csc_matrix((r_vals, (r_rows, r_cols)), shape=(m_e, 2 * k + 1))
    b_m = np.zeros(m_e, dtype=np.float64)
    c_m = np.zeros(2 * k + 1, dtype=np.float64)
    c_m[2 * k] = 1.0
    lp2 = solve_lp_fallback(
        c_m,
        A_ub=A_m,
        b_ub=b_m,
        bounds=[(-1.0, 1.0)] * (2 * k) + [(None, 0.0)],
        extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
    )
    motzkin_status = lp2["outcome"]
    motzkin_delta = float("inf")
    if motzkin_status == "ok":
        motzkin_delta = float(-lp2["res"].x[2 * k])

    ok = (
        stress_status == "ok"
        and motzkin_status == "ok"
        and stress_inf_res <= 1e-10
        and motzkin_delta <= 1e-10
    )
    return {
        "stress_status": stress_status,
        "stress_inf_res": stress_inf_res,
        "omega": omega,
        "motzkin_status": motzkin_status,
        "motzkin_delta": motzkin_delta,
        "ok": ok,
    }


def check_float64_graph_matches_hp(
    pts_f64: np.ndarray,
    s1_set: set,
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
    tol: float = 1e-9,
) -> Dict[str, Any]:
    """Diagnostic check (Pin R2): does float64 `build_active_graph(tol=1e-9)` on S1 match HP `(A_s, A_c)`?"""
    g = build_active_graph(pts_f64, tol=tol)
    f_s = sorted((min(i, j), max(i, j)) for i, j, _, _, _ in g["struts"] if i in s1_set and j in s1_set)
    f_c = sorted((min(i, j), max(i, j)) for i, j, _, _, _ in g["cables"] if i in s1_set and j in s1_set)
    hp_s = sorted((min(i, j), max(i, j)) for i, j in A_s)
    hp_c = sorted((min(i, j), max(i, j)) for i, j in A_c)
    extra_s = sorted(set(f_s) - set(hp_s))
    miss_s = sorted(set(hp_s) - set(f_s))
    extra_c = sorted(set(f_c) - set(hp_c))
    miss_c = sorted(set(hp_c) - set(f_c))
    matches = (not extra_s) and (not miss_s) and (not extra_c) and (not miss_c)
    return {
        "matches": matches,
        "n_extra_struts_f64": len(extra_s),
        "n_missing_struts_f64": len(miss_s),
        "n_extra_cables_f64": len(extra_c),
        "n_missing_cables_f64": len(miss_c),
        "extra_struts_f64": [list(e) for e in extra_s[:20]],
        "missing_struts_f64": [list(e) for e in miss_s[:20]],
    }


# ---------------------------------------------------------------------------
# 100-digit Preconditioned Gauss-Newton & Stress Refinement
# ---------------------------------------------------------------------------

def build_core_var_map(s1_verts: Sequence[int], a: int, b: int) -> Tuple[Dict[int, Tuple[Optional[int], Optional[int]]], int]:
    """
    Maps each core vertex v in S1 to its variable index `(ix, iy)` in the reduced gauge vector `u`:
      - p_a = (0, 0) -> (None, None)
      - p_b = (D, 0) -> (d_idx, None), where `d_idx = 2*|S1| - 3` is the D variable!
      - other core v -> (c, c+1)
    Total variables: `n_var = 2*|S1| - 2`.
    """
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
    assert n_var == 2 * len(s1_verts) - 3
    return vmap, d_idx


def eval_F_hp(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
) -> List[mp.mpf]:
    """Exact 100-digit active residual vector F_e: ||p_i - p_j||^2 - 1 (struts), ||p_i - p_j||^2 - D^2 (cables)."""
    one = mp.mpf(1)
    D2 = D_hp * D_hp
    F: List[mp.mpf] = []
    for i, j in A_s:
        dx = pts_hp[i][0] - pts_hp[j][0]
        dy = pts_hp[i][1] - pts_hp[j][1]
        F.append(dx * dx + dy * dy - one)
    for i, j in A_c:
        dx = pts_hp[i][0] - pts_hp[j][0]
        dy = pts_hp[i][1] - pts_hp[j][1]
        F.append(dx * dx + dy * dy - D2)
    return F


def build_J_pinv_f64(
    pts_f64: np.ndarray,
    D_f64: float,
    vmap: Dict[int, Tuple[Optional[int], Optional[int]]],
    d_idx: int,
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
    rcond: float = 1e-11,
) -> np.ndarray:
    """Truncated-SVD pseudoinverse `J_0^+` (`sv >= rcond * sv_max`) in float64."""
    ns = len(A_s)
    nc = len(A_c)
    m = ns + nc
    n_var = d_idx + 1
    J = np.zeros((m, n_var), dtype=np.float64)
    for row, (i, j) in enumerate(A_s):
        dx = 2.0 * float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = 2.0 * float(pts_f64[i, 1] - pts_f64[j, 1])
        ix, iy = vmap[i]
        jx, jy = vmap[j]
        if ix is not None:
            J[row, ix] += dx
        if iy is not None:
            J[row, iy] += dy
        if jx is not None:
            J[row, jx] -= dx
        if jy is not None:
            J[row, jy] -= dy
    for ke, (i, j) in enumerate(A_c):
        row = ns + ke
        dx = 2.0 * float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = 2.0 * float(pts_f64[i, 1] - pts_f64[j, 1])
        ix, iy = vmap[i]
        jx, jy = vmap[j]
        if ix is not None:
            J[row, ix] += dx
        if iy is not None:
            J[row, iy] += dy
        if jx is not None:
            J[row, jx] -= dx
        if jy is not None:
            J[row, jy] -= dy
        J[row, d_idx] -= 2.0 * D_f64
    U, S, Vt = np.linalg.svd(J, full_matrices=False)
    if len(S) == 0 or S[0] == 0.0:
        return np.zeros((n_var, m), dtype=np.float64)
    cutoff = rcond * float(S[0])
    S_inv = np.where(S >= cutoff, 1.0 / np.maximum(S, 1e-300), 0.0)
    return (Vt.T * S_inv) @ U.T


def apply_core_step_hp(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    s1_verts: Sequence[int],
    vmap: Dict[int, Tuple[Optional[int], Optional[int]]],
    d_idx: int,
    a: int,
    b: int,
    du_f64: np.ndarray,
    scale_mp: mp.mpf,
    alpha: mp.mpf,
) -> Tuple[List[Tuple[mp.mpf, mp.mpf]], mp.mpf]:
    new_pts = list(pts_hp)
    fac = scale_mp * alpha
    new_D = D_hp + mp.mpf(float(du_f64[d_idx])) * fac
    for v in s1_verts:
        if v == a:
            new_pts[v] = (mp.mpf(0), mp.mpf(0))
        elif v == b:
            new_pts[v] = (new_D, mp.mpf(0))
        else:
            ix, iy = vmap[v]
            assert ix is not None and iy is not None
            new_pts[v] = (
                pts_hp[v][0] + mp.mpf(float(du_f64[ix])) * fac,
                pts_hp[v][1] + mp.mpf(float(du_f64[iy])) * fac,
            )
    return new_pts, new_D


def gauss_newton_inner_hp(
    pts_hp: List[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    s1_verts: Sequence[int],
    vmap: Dict[int, Tuple[Optional[int], Optional[int]]],
    d_idx: int,
    a: int,
    b: int,
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
    max_inner: int = MAX_INNER_ITERS,
) -> Tuple[List[Tuple[mp.mpf, mp.mpf]], mp.mpf, mp.mpf, List[mp.mpf], int]:
    """
    Inner 100-digit preconditioned Gauss-Newton projection (Spec §1.2.2):
    Minimizes ||F(x, D)||_2^2 using scaled float64 `J_0^+` preconditioner on 100-digit residuals
    with exact Armijo backtracking on ||F||_2^2 (refreshing `J_0^+` whenever reduction > 0.1).
    """
    F = eval_F_hp(pts_hp, D_hp, A_s, A_c)
    f_inf = max((abs(v) for v in F), default=mp.mpf(0))
    f_sq = sum((v * v for v in F), mp.mpf(0))
    if f_inf < INNER_STOP_TOL:
        return pts_hp, D_hp, f_inf, F, 0

    J_pinv: Optional[np.ndarray] = None
    need_refresh = True
    iters_done = 0

    for it in range(max_inner):
        if f_inf < INNER_STOP_TOL or f_inf == 0:
            break
        if need_refresh or J_pinv is None:
            pts_f64 = pts_hp_to_f64(pts_hp)
            J_pinv = build_J_pinv_f64(pts_f64, float(D_hp), vmap, d_idx, A_s, A_c, rcond=1e-11)
            need_refresh = False

        scale = f_inf
        f_scaled = np.array([float(v / scale) for v in F], dtype=np.float64)
        du_scaled = -(J_pinv @ f_scaled)
        du_norm = float(np.max(np.abs(du_scaled)))
        if du_norm == 0.0 or not np.isfinite(du_norm):
            break

        # Cap raw step so coordinates never explode
        step_cap = mp.mpf("0.1")
        alpha = mp.mpf(1)
        if mp.mpf(du_norm) * scale > step_cap:
            alpha = step_cap / (mp.mpf(du_norm) * scale)

        accepted = False
        best_state = None
        for _ in range(18):
            cand_pts, cand_D = apply_core_step_hp(
                pts_hp, D_hp, s1_verts, vmap, d_idx, a, b, du_scaled, scale, alpha
            )
            cand_F = eval_F_hp(cand_pts, cand_D, A_s, A_c)
            cand_sq = sum((v * v for v in cand_F), mp.mpf(0))
            if cand_sq < f_sq * (mp.mpf(1) - mp.mpf("1e-12")):
                cand_inf = max((abs(v) for v in cand_F), default=mp.mpf(0))
                best_state = (cand_pts, cand_D, cand_F, cand_inf, cand_sq)
                accepted = True
                break
            alpha *= mp.mpf("0.5")

        if not accepted:
            if not need_refresh:
                # Try one fresh Jacobian before declaring stagnation (inconsistent hyperstatic system)
                pts_f64 = pts_hp_to_f64(pts_hp)
                J_pinv = build_J_pinv_f64(pts_f64, float(D_hp), vmap, d_idx, A_s, A_c, rcond=1e-11)
                du_scaled = -(J_pinv @ f_scaled)
                alpha = mp.mpf(1)
                for _ in range(12):
                    cand_pts, cand_D = apply_core_step_hp(
                        pts_hp, D_hp, s1_verts, vmap, d_idx, a, b, du_scaled, scale, alpha
                    )
                    cand_F = eval_F_hp(cand_pts, cand_D, A_s, A_c)
                    cand_sq = sum((v * v for v in cand_F), mp.mpf(0))
                    if cand_sq < f_sq * (mp.mpf(1) - mp.mpf("1e-12")):
                        cand_inf = max((abs(v) for v in cand_F), default=mp.mpf(0))
                        best_state = (cand_pts, cand_D, cand_F, cand_inf, cand_sq)
                        accepted = True
                        break
                    alpha *= mp.mpf("0.5")
            if not accepted:
                break

        assert best_state is not None
        prev_inf = f_inf
        prev_sq = f_sq
        pts_hp, D_hp, F, f_inf, f_sq = best_state
        iters_done = it + 1

        # Refresh preconditioner whenever reduction factor > 0.1
        if f_inf > prev_inf * mp.mpf("0.1"):
            need_refresh = True
        # Stop early if clearly stalling at an inconsistent least-squares floor
        if f_inf >= ACTIVE_GAP_TOL and f_sq > prev_sq * mp.mpf("0.9999") and it >= 5:
            break

    return pts_hp, D_hp, f_inf, F, iters_done


def find_core_violations_hp(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    s1_verts: Sequence[int],
    A_s_set: set,
    A_c_set: set,
    viol_tol: mp.mpf = ACTIVE_GAP_TOL,
) -> Tuple[List[Tuple[mp.mpf, Tuple[int, int]]], List[Tuple[mp.mpf, Tuple[int, int]]]]:
    """
    Finds all inactive core-core pairs violating unit separation (`d < 1 - viol_tol`)
    or diameter (`d > D + viol_tol`) in 100-digit arithmetic (using exact-safe float64 prefilter
    with wide 1e-3 margin so zero violations can ever be missed).
    """
    pts_f64 = pts_hp_to_f64(pts_hp)
    D_f64 = float(D_hp)
    s1_arr = np.array(s1_verts, dtype=np.int32)
    P_s1 = pts_f64[s1_arr]
    k = len(s1_verts)
    iu, ju = np.triu_indices(k, k=1)
    diff = P_s1[iu] - P_s1[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])

    one = mp.mpf(1)
    s_viols: List[Tuple[mp.mpf, Tuple[int, int]]] = []
    c_viols: List[Tuple[mp.mpf, Tuple[int, int]]] = []

    cand_s = np.flatnonzero(d < 1.0 + 1e-3)
    for idx in cand_s:
        vi = int(s1_arr[iu[idx]])
        vj = int(s1_arr[ju[idx]])
        e = (vi, vj) if vi < vj else (vj, vi)
        if e in A_s_set:
            continue
        dx = pts_hp[e[0]][0] - pts_hp[e[1]][0]
        dy = pts_hp[e[0]][1] - pts_hp[e[1]][1]
        dij = mp.hypot(dx, dy)
        if dij < one - viol_tol:
            s_viols.append((one - dij, e))

    cand_c = np.flatnonzero(d > D_f64 - 1e-3)
    for idx in cand_c:
        vi = int(s1_arr[iu[idx]])
        vj = int(s1_arr[ju[idx]])
        e = (vi, vj) if vi < vj else (vj, vi)
        if e in A_c_set:
            continue
        dx = pts_hp[e[0]][0] - pts_hp[e[1]][0]
        dy = pts_hp[e[0]][1] - pts_hp[e[1]][1]
        dij = mp.hypot(dx, dy)
        if dij > D_hp + viol_tol:
            c_viols.append((dij - D_hp, e))

    s_viols.sort(key=lambda t: (-t[0], t[1]))
    c_viols.sort(key=lambda t: (-t[0], t[1]))
    return s_viols, c_viols


def step_b_drop_inconsistent_strut(
    pts_f64: np.ndarray,
    D_f64: float,
    s1_verts: Sequence[int],
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
    F_hp: Sequence[mp.mpf],
) -> Optional[Tuple[int, int]]:
    """
    Opus Pin R4.4:
      - Primary rule: solve float64 LP `min dD` subject to linearized unit-sep and cable constraints
        on all current core active edges; drop the single active strut in `A_s` with strictly largest
        positive LP slack (`> 1e-12`, ties by lexicographically smallest `(i, j)`).
      - Fallback rule: if no active strut has positive LP slack `> 1e-12` (or LP fails), drop the
        single active strut with strictly largest positive residual `F_e > 1e-60` in `A_s`
        (ties by lexicographically smallest `(i, j)`).
    """
    k = len(s1_verts)
    ns = len(A_s)
    nc = len(A_c)
    if ns == 0:
        return None
    loc = {v: idx for idx, v in enumerate(s1_verts)}

    # Linearized inequalities at current point:
    # Strut e=(i,j): (p_i - p_j).(v_i - v_j) >= -0.5 * F_e  => -(p_i-p_j).(v_i-v_j) <= 0.5 * F_e
    # Cable e=(i,j): (p_i - p_j).(v_i - v_j) - D * dD <= -0.5 * F_e
    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    b_ub = np.empty(ns + nc, dtype=np.float64)
    for idx_e, (i, j) in enumerate(A_s):
        li, lj = loc[i], loc[j]
        dx = float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = float(pts_f64[i, 1] - pts_f64[j, 1])
        rows.extend([idx_e, idx_e, idx_e, idx_e])
        cols.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1])
        vals.extend([-dx, -dy, dx, dy])
        b_ub[idx_e] = 0.5 * float(F_hp[idx_e])
    for idx_c, (i, j) in enumerate(A_c):
        row = ns + idx_c
        li, lj = loc[i], loc[j]
        dx = float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = float(pts_f64[i, 1] - pts_f64[j, 1])
        rows.extend([row, row, row, row, row])
        cols.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1, 2 * k])
        vals.extend([dx, dy, -dx, -dy, -D_f64])
        b_ub[row] = -0.5 * float(F_hp[row])

    A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(ns + nc, 2 * k + 1))
    c_lp = np.zeros(2 * k + 1, dtype=np.float64)
    c_lp[2 * k] = 1.0  # minimize dD
    bounds = [(-1e-3, 1e-3)] * (2 * k) + [(-1e-2, 1e-2)]
    lp = solve_lp_fallback(
        c_lp,
        A_ub=A_ub,
        b_ub=b_ub,
        bounds=bounds,
        extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
    )
    if lp["outcome"] == "ok":
        x = lp["res"].x
        # Strut slack = b_ub - (A_ub @ x) >= 0
        slacks = b_ub[:ns] - (A_ub[:ns] @ x)
        best_e: Optional[Tuple[int, int]] = None
        best_s = 1e-12
        for idx_e, e in enumerate(A_s):
            s_val = float(slacks[idx_e])
            if s_val > best_s + 1e-15 or (abs(s_val - best_s) <= 1e-15 and s_val > 1e-12 and (best_e is None or e < best_e)):
                best_s = s_val
                best_e = e
        if best_e is not None:
            return best_e

    # Fallback rule (R4.4): largest positive residual F_e > 1e-60 in A_s
    best_e = None
    best_f = ACTIVE_GAP_TOL
    for idx_e, e in enumerate(A_s):
        fv = F_hp[idx_e]
        if fv > best_f or (fv == best_f and fv > ACTIVE_GAP_TOL and (best_e is None or e < best_e)):
            best_f = fv
            best_e = e
    return best_e


def step_b_descent_step_hp(
    pts_hp: List[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    s1_verts: Sequence[int],
    a: int,
    b: int,
    A_s: List[Tuple[int, int]],
    A_c: List[Tuple[int, int]],
) -> Tuple[List[Tuple[mp.mpf, mp.mpf]], mp.mpf, List[Tuple[int, int]], List[Tuple[int, int]], bool]:
    """
    Consistent active set with `stress_inf_res > 1e-10`: solve float64 primal LP maximizing `-dD`
    (`box = 1e-3`) along the tangent cone, take a damped 100-digit step decreasing D until either
    a new core-core contact hits or the `1e-2` trust cap is reached, drop edges that opened > 1e-30.
    """
    pts_f64 = pts_hp_to_f64(pts_hp)
    D_f64 = float(D_hp)
    k = len(s1_verts)
    loc = {v: idx for idx, v in enumerate(s1_verts)}
    ns = len(A_s)
    nc = len(A_c)

    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    for idx_e, (i, j) in enumerate(A_s):
        li, lj = loc[i], loc[j]
        dx = float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = float(pts_f64[i, 1] - pts_f64[j, 1])
        rows.extend([idx_e, idx_e, idx_e, idx_e])
        cols.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1])
        vals.extend([-dx, -dy, dx, dy])
    for idx_c, (i, j) in enumerate(A_c):
        row = ns + idx_c
        li, lj = loc[i], loc[j]
        dx = float(pts_f64[i, 0] - pts_f64[j, 0])
        dy = float(pts_f64[i, 1] - pts_f64[j, 1])
        rows.extend([row, row, row, row, row])
        cols.extend([2 * li, 2 * li + 1, 2 * lj, 2 * lj + 1, 2 * k])
        vals.extend([dx, dy, -dx, -dy, -D_f64])

    A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(ns + nc, 2 * k + 1))
    b_ub = np.zeros(ns + nc, dtype=np.float64)
    c_lp = np.zeros(2 * k + 1, dtype=np.float64)
    c_lp[2 * k] = 1.0  # minimize dD
    bounds = [(-1e-3, 1e-3)] * (2 * k) + [(None, 0.0)]
    la, lb = loc[a], loc[b]
    bounds[2 * la] = (0.0, 0.0)
    bounds[2 * la + 1] = (0.0, 0.0)
    bounds[2 * lb + 1] = (0.0, 0.0)

    lp = solve_lp_fallback(
        c_lp,
        A_ub=A_ub,
        b_ub=b_ub,
        bounds=bounds,
        extra_opts={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
    )
    if lp["outcome"] != "ok":
        return pts_hp, D_hp, A_s, A_c, False

    x = lp["res"].x
    dD_lp = float(x[2 * k])
    v_s1 = x[: 2 * k].reshape((k, 2))
    v_max = float(np.max(np.abs(v_s1)))
    if dD_lp >= -1e-14 or v_max <= 1e-15:
        return pts_hp, D_hp, A_s, A_c, False

    # Normalize direction so max |v| = 1
    v_dir = v_s1 / v_max
    # Backtracking line search starting from 1e-2 down to 1e-10 to strictly decrease max_d / min_d on core
    best_step: Optional[Tuple[List[Tuple[mp.mpf, mp.mpf]], mp.mpf, List[Tuple[int, int]], List[Tuple[int, int]]]] = None
    step_t = mp.mpf("1e-2")
    for _ in range(30):
        cand_pts = list(pts_hp)
        for idx_v, v in enumerate(s1_verts):
            cand_pts[v] = (
                pts_hp[v][0] + mp.mpf(float(v_dir[idx_v, 0])) * step_t,
                pts_hp[v][1] + mp.mpf(float(v_dir[idx_v, 1])) * step_t,
            )
        # Re-normalize core scale by exact core min distance & gauge
        c_f64 = pts_hp_to_f64(cand_pts)
        s1_arr = np.array(s1_verts, dtype=np.int32)
        P_s1 = c_f64[s1_arr]
        iu, ju = np.triu_indices(k, k=1)
        diff = P_s1[iu] - P_s1[ju]
        d = np.hypot(diff[:, 0], diff[:, 1])
        min_idx = int(np.argmin(d))
        max_idx = int(np.argmax(d))
        # Exact 100-digit min/max on the extreme candidates
        vi_min, vj_min = int(s1_arr[iu[min_idx]]), int(s1_arr[ju[min_idx]])
        vi_max, vj_max = int(s1_arr[iu[max_idx]]), int(s1_arr[ju[max_idx]])
        dmin_hp = mp.hypot(cand_pts[vi_min][0] - cand_pts[vj_min][0], cand_pts[vi_min][1] - cand_pts[vj_min][1])
        dmax_hp = mp.hypot(cand_pts[vi_max][0] - cand_pts[vj_max][0], cand_pts[vi_max][1] - cand_pts[vj_max][1])
        ratio_hp = dmax_hp / dmin_hp
        if ratio_hp < D_hp - mp.mpf("1e-20"):
            # Scale ALL points by 1/dmin_hp and re-gauge on (a, b) (or new max cable if b changed)
            inv_min = mp.mpf(1) / dmin_hp
            scaled_pts = [(x * inv_min, y * inv_min) for x, y in cand_pts]
            scaled_pts, new_D_ab = rigid_gauge_transform_hp(scaled_pts, a, b)
            new_D = max(ratio_hp, new_D_ab)
            # Drop active edges that opened by > 1e-30; keep tight ones
            new_As = []
            for e in A_s:
                dij = mp.hypot(scaled_pts[e[0]][0] - scaled_pts[e[1]][0], scaled_pts[e[0]][1] - scaled_pts[e[1]][1])
                if abs(dij - mp.mpf(1)) <= INACTIVE_GAP_MIN:
                    new_As.append(e)
            new_Ac = []
            for e in A_c:
                dij = mp.hypot(scaled_pts[e[0]][0] - scaled_pts[e[1]][0], scaled_pts[e[0]][1] - scaled_pts[e[1]][1])
                if abs(new_D - dij) <= INACTIVE_GAP_MIN:
                    new_Ac.append(e)
            if (a, b) not in new_Ac and (b, a) not in new_Ac:
                new_Ac.append((min(a, b), max(a, b)))
            best_step = (scaled_pts, new_D, sorted(set(new_As)), sorted(set(new_Ac)))
            break
        step_t *= mp.mpf("0.5")

    if best_step is None:
        return pts_hp, D_hp, A_s, A_c, False
    return best_step[0], best_step[1], best_step[2], best_step[3], True


def refine_stress_hp(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    s1_verts: Sequence[int],
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
    omega_f64: np.ndarray,
) -> Dict[str, Any]:
    """
    100-digit nonnegative equilibrium self-stress refinement (Spec §1.2.2 Step C & §2.1.4):
    Exact C19 sign convention (`-dx` on struts, `+dx` on cables, `sum_{cables} omega = 1`).
    Iteratively refines `omega` on its positive support `E_supp = {e : omega_e > 1e-11}`
    using scaled float64 SVD pseudoinverse of `[M_supp; cable_sum_row]`.
    """
    k = len(s1_verts)
    loc = {v: idx for idx, v in enumerate(s1_verts)}
    ns = len(A_s)
    nc = len(A_c)
    m_e = ns + nc
    all_edges: List[Tuple[str, int, int]] = [("strut", i, j) for i, j in A_s] + [("cable", i, j) for i, j in A_c]

    supp = [idx for idx in range(m_e) if float(omega_f64[idx]) > 1e-11]
    if not supp:
        return {"ok": False, "reason": "empty_support", "stress_inf_res_hp": float("inf")}

    w_cur = [float_to_mpf_exact(float(omega_f64[idx])) for idx in supp]

    for _prune in range(6):
        ms = len(supp)
        has_cable = any(all_edges[idx][0] == "cable" for idx in supp)
        if ms == 0 or not has_cable:
            return {"ok": False, "reason": "no_cable_in_support", "stress_inf_res_hp": float("inf")}

        # Precompute 100-digit dx, dy for support edges
        dx_hp: List[mp.mpf] = []
        dy_hp: List[mp.mpf] = []
        li_arr: List[int] = []
        lj_arr: List[int] = []
        sgn_arr: List[int] = []  # -1 for strut, +1 for cable
        is_cab: List[bool] = []
        for idx in supp:
            kind, i, j = all_edges[idx]
            dx_hp.append(pts_hp[i][0] - pts_hp[j][0])
            dy_hp.append(pts_hp[i][1] - pts_hp[j][1])
            li_arr.append(loc[i])
            lj_arr.append(loc[j])
            sgn_arr.append(-1 if kind == "strut" else 1)
            is_cab.append(kind == "cable")

        # Build float64 matrix A_mat of shape (2*k + 1, ms) and its SVD pseudoinverse
        A_mat = np.zeros((2 * k + 1, ms), dtype=np.float64)
        for col in range(ms):
            s = float(sgn_arr[col])
            fx = s * float(dx_hp[col])
            fy = s * float(dy_hp[col])
            li, lj = li_arr[col], lj_arr[col]
            A_mat[2 * li, col] += fx
            A_mat[2 * li + 1, col] += fy
            A_mat[2 * lj, col] -= fx
            A_mat[2 * lj + 1, col] -= fy
            if is_cab[col]:
                A_mat[2 * k, col] = 1.0
        U, S, Vt = np.linalg.svd(A_mat, full_matrices=False)
        cutoff = 1e-12 * float(S[0]) if len(S) > 0 and S[0] > 0 else 0.0
        S_inv = np.where(S >= cutoff, 1.0 / np.maximum(S, 1e-300), 0.0)
        A_pinv = (Vt.T * S_inv) @ U.T

        def _eval_res(w_vec: Sequence[mp.mpf]) -> Tuple[List[mp.mpf], mp.mpf, mp.mpf]:
            r = [mp.mpf(0)] * (2 * k + 1)
            csum = mp.mpf(0)
            for col in range(ms):
                wc = w_vec[col]
                s = sgn_arr[col]
                fx = (dx_hp[col] * wc) if s == 1 else -(dx_hp[col] * wc)
                fy = (dy_hp[col] * wc) if s == 1 else -(dy_hp[col] * wc)
                li, lj = li_arr[col], lj_arr[col]
                r[2 * li] += fx
                r[2 * li + 1] += fy
                r[2 * lj] -= fx
                r[2 * lj + 1] -= fy
                if is_cab[col]:
                    csum += wc
            r[2 * k] = csum - mp.mpf(1)
            eq_inf = max((abs(v) for v in r[: 2 * k]), default=mp.mpf(0))
            tot_inf = max(eq_inf, abs(r[2 * k]))
            return r, eq_inf, tot_inf

        r_vec, eq_inf, tot_inf = _eval_res(w_cur)
        for _it in range(15):
            if tot_inf < mp.mpf("1e-80") or tot_inf == 0:
                break
            sc = tot_inf
            r_sc = np.array([float(v / sc) for v in r_vec], dtype=np.float64)
            dw_sc = -(A_pinv @ r_sc)
            w_new = [w_cur[col] + mp.mpf(float(dw_sc[col])) * sc for col in range(ms)]
            r_new, eq_new, tot_new = _eval_res(w_new)
            if tot_new < tot_inf:
                w_cur, r_vec, eq_inf, tot_inf = w_new, r_new, eq_new, tot_new
            else:
                break

        # Prune any non-positive support entries and re-refine if needed
        neg_cols = [col for col in range(ms) if w_cur[col] <= 0]
        if not neg_cols:
            # Re-normalize exact cable sum = 1
            csum = sum((w_cur[col] for col in range(ms) if is_cab[col]), mp.mpf(0))
            if csum <= 0:
                return {"ok": False, "reason": "nonpositive_cable_sum", "stress_inf_res_hp": float(eq_inf)}
            w_cur = [wc / csum for wc in w_cur]
            _, eq_inf, _ = _eval_res(w_cur)
            min_w = min(w_cur)
            w_full = [mp.mpf(0)] * m_e
            for col, idx in enumerate(supp):
                w_full[idx] = w_cur[col]
            ok = (min_w > 0) and (eq_inf < STRESS_HP_RES_MAX)
            return {
                "ok": ok,
                "n_support": ms,
                "n_support_struts": sum(1 for c in is_cab if not c),
                "n_support_cables": sum(1 for c in is_cab if c),
                "min_omega_supp_hp": float(min_w),
                "min_omega_supp_str": mp.nstr(min_w, 30),
                "stress_inf_res_hp": float(eq_inf),
                "stress_inf_res_hp_str": mp.nstr(eq_inf, 30),
                "omega_full_hp": w_full,
                "support_indices": supp,
            }
        # Drop non-positive entries
        keep = [col for col in range(ms) if w_cur[col] > 0]
        supp = [supp[col] for col in keep]
        w_cur = [w_cur[col] for col in keep]

    return {"ok": False, "reason": "prune_exhausted", "stress_inf_res_hp": float("inf")}


# ---------------------------------------------------------------------------
# Deterministic Rattler Re-Centering (Spec §1.2.3, Opus T2-B1)
# ---------------------------------------------------------------------------

def recenter_rattlers_hp(
    pts_hp: List[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    s1_verts: Sequence[int],
) -> Tuple[List[Tuple[mp.mpf, mp.mpf]], Dict[str, Any]]:
    """
    Holding converged core S1 fixed, re-centers each rattler v in R in ascending vertex order
    whenever its 100-digit clearance mu_v < 1e-5 using a 3-variable LP `(dx, dy, delta)` +
    100-digit halving backtracking.
    """
    n = len(pts_hp)
    s1_set = set(s1_verts)
    rattlers = [v for v in range(n) if v not in s1_set]
    out = list(pts_hp)
    one = mp.mpf(1)
    moved_meta: List[Dict[str, Any]] = []

    def _clearance(v: int, vx: mp.mpf, vy: mp.mpf, pts_cur: Sequence[Tuple[mp.mpf, mp.mpf]]) -> mp.mpf:
        mu = mp.mpf("1e9")
        for u in range(n):
            if u == v:
                continue
            dij = mp.hypot(vx - pts_cur[u][0], vy - pts_cur[u][1])
            g1 = dij - one
            g2 = D_hp - dij
            g = g1 if g1 < g2 else g2
            if g < mu:
                mu = g
        return mu

    placed = set(s1_verts)
    for v in rattlers:
        vx, vy = out[v]
        mu0 = _clearance(v, vx, vy, out)
        mu_cur = mu0
        moved = False
        if mu_cur < mp.mpf("1e-5"):
            for _step in range(5):
                if mu_cur >= mp.mpf("1e-5"):
                    break
                # Linearize all neighbors (placed vertices, plus any other rattlers within band 0.1)
                # Against ALL u != v within band 0.1 so we never collide with another rattler!
                A_rows: List[List[float]] = []
                b_vals: List[float] = []
                D_f = float(D_hp)
                for u in range(n):
                    if u == v:
                        continue
                    dx_m = vx - out[u][0]
                    dy_m = vy - out[u][1]
                    d_m = mp.hypot(dx_m, dy_m)
                    d_f = float(d_m)
                    if d_f <= 1.0 + 0.1:
                        ux = float(dx_m / d_m)
                        uy = float(dy_m / d_m)
                        # d_m + ux*dx + uy*dy - 1 >= delta  => -ux*dx - uy*dy + delta <= d_m - 1
                        A_rows.append([-ux, -uy, 1.0])
                        b_vals.append(float(d_m - one))
                    if d_f >= D_f - 0.1:
                        ux = float(dx_m / d_m)
                        uy = float(dy_m / d_m)
                        # D - (d_m + ux*dx + uy*dy) >= delta => ux*dx + uy*dy + delta <= D - d_m
                        A_rows.append([ux, uy, 1.0])
                        b_vals.append(float(D_hp - d_m))
                if not A_rows:
                    break
                A_ub = np.array(A_rows, dtype=np.float64)
                b_ub = np.array(b_vals, dtype=np.float64)
                c_lp = np.array([0.0, 0.0, -1.0], dtype=np.float64)
                bounds = [(-0.05, 0.05), (-0.05, 0.05), (-1.0, 0.5)]
                lp = solve_lp_fallback(c_lp, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
                if lp["outcome"] != "ok":
                    break
                dx_lp, dy_lp = float(lp["res"].x[0]), float(lp["res"].x[1])
                if math.hypot(dx_lp, dy_lp) <= 1e-16:
                    break
                # 100-digit halving backtracking
                alpha = mp.mpf(1)
                improved = False
                for _bt in range(30):
                    nx = vx + mp.mpf(dx_lp) * alpha
                    ny = vy + mp.mpf(dy_lp) * alpha
                    mu_try = _clearance(v, nx, ny, out)
                    if mu_try > mu_cur:
                        vx, vy = nx, ny
                        out[v] = (vx, vy)
                        mu_cur = mu_try
                        moved = True
                        improved = True
                        break
                    alpha *= mp.mpf("0.5")
                if not improved:
                    break
        placed.add(v)
        moved_meta.append({
            "vertex": v,
            "clearance_before": float(mu0),
            "clearance_after": float(mu_cur),
            "moved": moved,
        })

    # Re-verify ALL rattler clearances simultaneously on final `out`
    min_rat_clear = mp.mpf("1e9")
    for v in rattlers:
        mu_f = _clearance(v, out[v][0], out[v][1], out)
        if mu_f < min_rat_clear:
            min_rat_clear = mu_f

    return out, {
        "n_rattlers": len(rattlers),
        "rattlers": rattlers,
        "min_rattler_clearance_hp": float(min_rat_clear) if rattlers else None,
        "min_rattler_clearance_str": mp.nstr(min_rat_clear, 25) if rattlers else None,
        "strict_rattler_feasible": (min_rat_clear > RATTLER_CLEARANCE_MIN) if rattlers else True,
        "details": moved_meta,
    }


# ---------------------------------------------------------------------------
# Full Gap Spectrum & Qualification Gate (§2.1)
# ---------------------------------------------------------------------------

def evaluate_qualification_hp(
    pts_hp: List[Tuple[mp.mpf, mp.mpf]],
    D_hp: mp.mpf,
    s1_verts: Sequence[int],
    A_s: Sequence[Tuple[int, int]],
    A_c: Sequence[Tuple[int, int]],
    stress_info: Dict[str, Any],
    rattler_info: Dict[str, Any],
    track_h7_struts: Optional[Sequence[Tuple[int, int]]] = None,
) -> Dict[str, Any]:
    """
    Evaluates all 6 Qualification Criteria (§2.1) using exact all-pairs 100-digit / 10^-85 integer arithmetic.
    """
    n = len(pts_hp)
    s1_set = set(s1_verts)
    one = mp.mpf(1)

    # Gate 6: exact 10^-85 integer rationalization across ALL C(n,2) pairs!
    xs, ys, Q, min_d2_int, max_d2_int, scaled_up = rationalize_pts_hp_exact(pts_hp)
    exact_unit_sep = (min_d2_int >= RAT_Q2)
    D_exact_hp = mp.sqrt(mp.mpf(max_d2_int)) / mp.mpf(RAT_Q)
    D_ratio_exact_hp = mp.sqrt(mp.mpf(max_d2_int) / mp.mpf(min_d2_int))
    c_exact_hp = c_n_hp(n, D_ratio_exact_hp)

    # Re-center pts_hp to the exact rationalized coordinates so ALL gates (1..6) and Stage 2/3
    # evaluate the EXACT SAME rationalized 100-digit configuration!
    pts_rat_hp = [(mp.mpf(xs[i]) / mp.mpf(RAT_Q), mp.mpf(ys[i]) / mp.mpf(RAT_Q)) for i in range(n)]
    D_use = D_exact_hp

    # Recompute exact active closure error on (A_s, A_c) on pts_rat_hp
    max_active_err = mp.mpf(0)
    for i, j in A_s:
        dij = mp.hypot(pts_rat_hp[i][0] - pts_rat_hp[j][0], pts_rat_hp[i][1] - pts_rat_hp[j][1])
        err = abs(dij - one)
        if err > max_active_err:
            max_active_err = err
    for i, j in A_c:
        dij = mp.hypot(pts_rat_hp[i][0] - pts_rat_hp[j][0], pts_rat_hp[i][1] - pts_rat_hp[j][1])
        err = abs(D_use - dij)
        if err > max_active_err:
            max_active_err = err

    # Re-evaluate 100-digit stress residual on pts_rat_hp (will shift by <= 1e-75 << 1e-50)
    stress_inf_res_rat = mp.mpf("1e9")
    if stress_info.get("ok") and stress_info.get("omega_full_hp") is not None:
        loc = {v: idx for idx, v in enumerate(s1_verts)}
        k = len(s1_verts)
        w_full = stress_info["omega_full_hp"]
        eq = [mp.mpf(0)] * (2 * k)
        for ke, (i, j) in enumerate(A_s):
            wc = w_full[ke]
            if wc == 0:
                continue
            dx = pts_rat_hp[i][0] - pts_rat_hp[j][0]
            dy = pts_rat_hp[i][1] - pts_rat_hp[j][1]
            li, lj = loc[i], loc[j]
            eq[2 * li] -= dx * wc
            eq[2 * li + 1] -= dy * wc
            eq[2 * lj] += dx * wc
            eq[2 * lj + 1] += dy * wc
        ns = len(A_s)
        for ke, (i, j) in enumerate(A_c):
            wc = w_full[ns + ke]
            if wc == 0:
                continue
            dx = pts_rat_hp[i][0] - pts_rat_hp[j][0]
            dy = pts_rat_hp[i][1] - pts_rat_hp[j][1]
            li, lj = loc[i], loc[j]
            eq[2 * li] += dx * wc
            eq[2 * li + 1] += dy * wc
            eq[2 * lj] -= dx * wc
            eq[2 * lj + 1] -= dy * wc
        stress_inf_res_rat = max((abs(v) for v in eq), default=mp.mpf(0))

    # Gate 2 & Gate 3: EXACT all-pairs gap scan on integer squared distances (0.075s at n=697!)
    # Thresholds in integer d2:
    #   active strut: |d - 1| < 1e-60  (exact check via mp.hypot for any pair within 1e-3)
    #   inactive: gap > 1e-30
    core_active_s: List[Tuple[int, int]] = []
    core_active_c: List[Tuple[int, int]] = []
    core_ambig: List[Dict[str, Any]] = []
    core_viols: List[Dict[str, Any]] = []
    core_small_inactive: List[Dict[str, Any]] = []  # inactive core gaps in (1e-30, 1e-4)
    min_core_inactive_strut_gap: Optional[mp.mpf] = None
    min_core_inactive_cable_gap: Optional[mp.mpf] = None
    min_rat_gap: Optional[mp.mpf] = None
    rat_small: List[Dict[str, Any]] = []

    pts_f64 = pts_hp_to_f64(pts_rat_hp)
    D_f64 = float(D_use)
    iu, ju = np.triu_indices(n, k=1)
    diff = pts_f64[iu] - pts_f64[ju]
    d_f64 = np.hypot(diff[:, 0], diff[:, 1])

    # Any pair with d_f64 <= 1 + 1e-3 or d_f64 >= D_f64 - 1e-3 gets exact 100-digit distance;
    # all other pairs are strictly interior by > 9e-4 >> 1e-30!
    near_mask = (d_f64 <= 1.0 + 1e-3) | (d_f64 >= D_f64 - 1e-3)
    near_idxs = np.flatnonzero(near_mask)

    for idx in near_idxs:
        i = int(iu[idx])
        j = int(ju[idx])
        dx = pts_rat_hp[i][0] - pts_rat_hp[j][0]
        dy = pts_rat_hp[i][1] - pts_rat_hp[j][1]
        dij = mp.hypot(dx, dy)
        gs = dij - one
        gc = D_use - dij
        both_core = (i in s1_set) and (j in s1_set)
        if both_core:
            if gs < -ACTIVE_GAP_TOL:
                core_viols.append({"kind": "strut", "edge": [i, j], "gap": float(gs)})
            elif abs(gs) < ACTIVE_GAP_TOL:
                core_active_s.append((i, j))
            elif gs <= INACTIVE_GAP_MIN:
                core_ambig.append({"kind": "strut", "edge": [i, j], "gap": float(gs)})
            else:
                if min_core_inactive_strut_gap is None or gs < min_core_inactive_strut_gap:
                    min_core_inactive_strut_gap = gs
                if gs < mp.mpf("1e-4"):
                    core_small_inactive.append({"kind": "strut", "edge": [i, j], "gap": float(gs)})

            if gc < -ACTIVE_GAP_TOL:
                core_viols.append({"kind": "cable", "edge": [i, j], "gap": float(gc)})
            elif abs(gc) < ACTIVE_GAP_TOL:
                core_active_c.append((i, j))
            elif gc <= INACTIVE_GAP_MIN:
                core_ambig.append({"kind": "cable", "edge": [i, j], "gap": float(gc)})
            else:
                if min_core_inactive_cable_gap is None or gc < min_core_inactive_cable_gap:
                    min_core_inactive_cable_gap = gc
                if gc < mp.mpf("1e-4"):
                    core_small_inactive.append({"kind": "cable", "edge": [i, j], "gap": float(gc)})
        else:
            gmin = gs if gs < gc else gc
            if min_rat_gap is None or gmin < min_rat_gap:
                min_rat_gap = gmin
            if gmin < mp.mpf("1e-4"):
                rat_small.append({"edge": [i, j], "gap": float(gmin), "gs": float(gs), "gc": float(gc)})

    # Track specific H7 struts (Target 2: 697)
    h7_gaps: Optional[List[Dict[str, Any]]] = None
    if track_h7_struts is not None:
        h7_gaps = []
        for i, j in track_h7_struts:
            dx = pts_rat_hp[i][0] - pts_rat_hp[j][0]
            dy = pts_rat_hp[i][1] - pts_rat_hp[j][1]
            dij = mp.hypot(dx, dy)
            gs = dij - one
            h7_gaps.append({
                "edge": [i, j],
                "gap": float(gs),
                "gap_str": mp.nstr(gs, 25),
                "closed_lt_1e60": bool(abs(gs) < ACTIVE_GAP_TOL),
                "in_genuine_small_band": bool(INACTIVE_GAP_MIN < gs < mp.mpf("1e-6")),
            })

    core_active_s.sort()
    core_active_c.sort()

    # Gate 5: Motzkin check directly on the explicit 1e-60-active core graph (Pin R2)
    kkt_explicit = solve_explicit_kkt_and_motzkin(pts_f64, s1_verts, core_active_s, core_active_c)
    f64_match = check_float64_graph_matches_hp(pts_f64, s1_set, core_active_s, core_active_c, tol=1e-9)

    gate1_active_closure = bool(max_active_err < ACTIVE_GAP_TOL) and (sorted(A_s) == core_active_s) and (sorted(A_c) == core_active_c)
    gate2_resolution = (len(core_ambig) == 0) and (len(core_viols) == 0)
    gate3_rattler = bool((min_rat_gap is None) or (min_rat_gap > RATTLER_CLEARANCE_MIN))
    gate4_stress = bool(stress_info.get("ok")) and bool(stress_inf_res_rat < STRESS_HP_RES_MAX)
    gate5_motzkin = (kkt_explicit["motzkin_status"] == "ok") and (kkt_explicit["motzkin_delta"] <= 1e-10)
    gate6_exact_unit = bool(exact_unit_sep)

    qualified = bool(
        gate1_active_closure
        and gate2_resolution
        and gate3_rattler
        and gate4_stress
        and gate5_motzkin
        and gate6_exact_unit
    )

    return {
        "qualified": qualified,
        "gates": {
            "gate1_active_closure_lt_1e60": gate1_active_closure,
            "gate2_resolution_zero_ambig_zero_viol": gate2_resolution,
            "gate3_rattler_strict_gt_1e45": gate3_rattler,
            "gate4_stress_hp_nonneg_lt_1e50": gate4_stress,
            "gate5_motzkin_explicit_le_1e10": gate5_motzkin,
            "gate6_exact_rational_unit_sep": gate6_exact_unit,
        },
        "max_active_err_hp": float(max_active_err),
        "max_active_err_str": mp.nstr(max_active_err, 25),
        "D_exact_hp": float(D_use),
        "D_exact_hp_str": mp.nstr(D_use, 40),
        "D_ratio_exact_hp": float(D_ratio_exact_hp),
        "c_n_exact_hp": float(c_exact_hp),
        "c_n_exact_hp_str": mp.nstr(c_exact_hp, 30),
        "rationalized_scaled_up": scaled_up,
        "n_core_active_struts": len(core_active_s),
        "n_core_active_cables": len(core_active_c),
        "n_core_ambiguous_gaps": len(core_ambig),
        "n_core_violations": len(core_viols),
        "core_ambiguous_gaps": core_ambig[:20],
        "core_violations": core_viols[:20],
        "min_core_inactive_strut_gap": float(min_core_inactive_strut_gap) if min_core_inactive_strut_gap is not None else None,
        "min_core_inactive_cable_gap": float(min_core_inactive_cable_gap) if min_core_inactive_cable_gap is not None else None,
        "core_small_inactive_lt_1e4": sorted(core_small_inactive, key=lambda d: d["gap"])[:30],
        "min_rattler_gap": float(min_rat_gap) if min_rat_gap is not None else None,
        "rattler_small_gaps_lt_1e4": sorted(rat_small, key=lambda d: d["gap"])[:20],
        "stress_inf_res_rat_hp": float(stress_inf_res_rat),
        "stress_inf_res_rat_str": mp.nstr(stress_inf_res_rat, 25),
        "motzkin_explicit": {
            "status": kkt_explicit["motzkin_status"],
            "delta": kkt_explicit["motzkin_delta"],
            "stress_status_f64": kkt_explicit["stress_status"],
            "stress_inf_res_f64": kkt_explicit["stress_inf_res"],
        },
        "float64_graph_matches_hp": f64_match,
        "h7_697_strut_gaps": h7_gaps,
        # Payloads kept for Stage 2/3 & persistence
        "_pts_rat_hp": pts_rat_hp,
        "_pts_f64": pts_f64,
        "_D_use": D_use,
        "_xs": xs,
        "_ys": ys,
        "_min_d2_int": min_d2_int,
        "_max_d2_int": max_d2_int,
        "_core_active_s": core_active_s,
        "_core_active_c": core_active_c,
    }


# ---------------------------------------------------------------------------
# Stage 2, Stage 3 SVD (R4.2 + 100-digit nullspace), Linear Release & Second-Order Audit (R1, R2, R3)
# ---------------------------------------------------------------------------

def project_nullspace_hp(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    s1_verts: Sequence[int],
    tight_edges: Sequence[Dict[str, Any]],
    v_f64: np.ndarray,
    R_pinv: np.ndarray,
) -> Tuple[List[mp.mpf], mp.mpf]:
    """
    100-digit nullspace projection of a float64 bilateral flex vector `v_f64` onto `ker(R_hp)`:
    drives `||R_hp v||_inf < 1e-70 << 1e-55` in ~5 scaled float64 pseudoinverse iterations.
    """
    k = len(s1_verts)
    m_t = len(tight_edges)
    v_hp = [float_to_mpf_exact(float(x)) for x in v_f64]
    if m_t == 0:
        return v_hp, mp.mpf(0)

    dx_hp = [pts_hp[e["orig_i"]][0] - pts_hp[e["orig_j"]][0] for e in tight_edges]
    dy_hp = [pts_hp[e["orig_i"]][1] - pts_hp[e["orig_j"]][1] for e in tight_edges]
    d_hp = [mp.hypot(dx_hp[r], dy_hp[r]) for r in range(m_t)]
    ux_hp = [dx_hp[r] / d_hp[r] for r in range(m_t)]
    uy_hp = [dy_hp[r] / d_hp[r] for r in range(m_t)]
    li_arr = [e["loc_i"] for e in tight_edges]
    lj_arr = [e["loc_j"] for e in tight_edges]

    def _res(vv: Sequence[mp.mpf]) -> Tuple[List[mp.mpf], mp.mpf]:
        out = []
        mx = mp.mpf(0)
        for r in range(m_t):
            li, lj = li_arr[r], lj_arr[r]
            val = ux_hp[r] * (vv[2 * li] - vv[2 * lj]) + uy_hp[r] * (vv[2 * li + 1] - vv[2 * lj + 1])
            out.append(val)
            av = abs(val)
            if av > mx:
                mx = av
        return out, mx

    res, r_inf = _res(v_hp)
    for _ in range(10):
        if r_inf < mp.mpf("1e-75") or r_inf == 0:
            break
        sc = r_inf
        r_sc = np.array([float(x / sc) for x in res], dtype=np.float64)
        dv_sc = -(R_pinv @ r_sc)
        v_new = [v_hp[i] + mp.mpf(float(dv_sc[i])) * sc for i in range(2 * k)]
        res_new, r_new = _res(v_new)
        if r_new < r_inf:
            v_hp, res, r_inf = v_new, res_new, r_new
        else:
            break

    # Normalize v_hp to unit L2 norm
    nrm = mp.sqrt(sum((x * x for x in v_hp), mp.mpf(0)))
    if nrm > 0:
        v_hp = [x / nrm for x in v_hp]
        _, r_inf = _res(v_hp)
    return v_hp, r_inf


def run_stage3_svd_c20(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    pts_f64: np.ndarray,
    subfw: Dict[str, Any],
    E_plus: Sequence[int],
) -> Dict[str, Any]:
    """
    Spec §2.2 Stage 3 SVD (Opus Pin R4.2):
      - Rank threshold: `sigma > 1e-10 * sigma_max`.
      - Spectral gap `S[rank - 1] / S[rank] >= 1e6` enforced in ALL cases including `nullity == 0`
        (measuring smallest retained singular value over largest discarded singular value,
        including the 3 trivial SE(2) modes; `inf` if `S[rank] == 0`).
      - When `nullity > 0`, projects every flex basis vector in 100-digit arithmetic and requires
        `||R_hp v||_inf < 1e-55`.
    """
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    E_plus_set = set(E_plus)
    tight_edges = [e for e_idx, e in enumerate(edges) if e_idx not in E_plus_set]
    m_tight = len(tight_edges)

    if k <= 1 or m_tight == 0:
        return {
            "status": "ok",
            "n_S1": k,
            "m_tight": m_tight,
            "rank": 0,
            "nullity_bilateral": max(0, 2 * k - 3),
            "d_eff": 0,
            "sigma_max": 0.0,
            "sigma_rank": 0.0,
            "sigma_next": 0.0,
            "spectral_gap": float("inf"),
            "spectral_gap_ok": False,
            "hp_nullspace_ok": False,
            "max_hp_nullspace_res": float("inf"),
            "B_flex": np.zeros((2 * k, 0), dtype=np.float64),
            "B_flex_hp": [],
        }

    R = np.zeros((m_tight, 2 * k), dtype=np.float64)
    for row_idx, e in enumerate(tight_edges):
        li, lj = e["loc_i"], e["loc_j"]
        R[row_idx, 2 * li] = e["ux"]
        R[row_idx, 2 * li + 1] = e["uy"]
        R[row_idx, 2 * lj] = -e["ux"]
        R[row_idx, 2 * lj + 1] = -e["uy"]

    U, S, Vt = np.linalg.svd(R, full_matrices=True)
    sigma_max = float(S[0]) if len(S) > 0 else 0.0
    rank = int(np.sum(S > STAGE3_SV_REL_TOL * sigma_max)) if sigma_max > 0.0 else 0
    nullity = max(0, 2 * k - 3 - rank)

    sigma_rank = float(S[rank - 1]) if rank > 0 else 0.0
    if rank < len(S):
        sigma_next = float(S[rank])
    else:
        sigma_next = 0.0

    if sigma_rank <= 0.0:
        spectral_gap = 0.0
    elif sigma_next == 0.0:
        spectral_gap = float("inf")
    else:
        spectral_gap = sigma_rank / sigma_next
    spectral_gap_ok = bool(spectral_gap >= STAGE3_SPECTRAL_GAP_MIN)

    # Record singular values around the boundary for audit transparency
    lo_sv = max(0, rank - 5)
    hi_sv = min(len(S), rank + 6)
    boundary_svs = [float(S[i]) for i in range(lo_sv, hi_sv)]

    if nullity == 0:
        return {
            "status": "ok",
            "n_S1": k,
            "m_tight": m_tight,
            "rank": rank,
            "nullity_bilateral": 0,
            "d_eff": 0,
            "sigma_max": sigma_max,
            "sigma_rank": sigma_rank,
            "sigma_next": sigma_next,
            "spectral_gap": spectral_gap,
            "spectral_gap_ok": spectral_gap_ok,
            "boundary_svs": boundary_svs,
            "hp_nullspace_ok": True,
            "max_hp_nullspace_res": 0.0,
            "B_flex": np.zeros((2 * k, 0), dtype=np.float64),
            "B_flex_hp": [],
        }

    # Project out 3 trivial SE(2) modes
    pts_s1 = pts_f64[s1]
    centroid = np.mean(pts_s1, axis=0)
    shifted = pts_s1 - centroid
    B_se2 = np.zeros((2 * k, 3), dtype=np.float64)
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

    # Build truncated SVD pseudoinverse of R for 100-digit nullspace projection
    S_inv = np.zeros(len(S), dtype=np.float64)
    S_inv[:rank] = 1.0 / S[:rank]
    # R = U[:, :len(S)] @ diag(S) @ Vt[:len(S), :] => R^+ = Vt[:len(S), :].T @ diag(S_inv) @ U[:, :len(S)].T
    R_pinv = (Vt[: len(S), :].T * S_inv) @ U[:, : len(S)].T

    B_flex_hp: List[List[mp.mpf]] = []
    max_hp_res = mp.mpf(0)
    for j in range(d_eff):
        v_hp, r_inf = project_nullspace_hp(pts_hp, s1, tight_edges, B_flex[:, j], R_pinv)
        B_flex_hp.append(v_hp)
        if r_inf > max_hp_res:
            max_hp_res = r_inf

    hp_ns_ok = bool(max_hp_res < NULLSPACE_HP_RES_MAX) and (d_eff == nullity)
    return {
        "status": "ok",
        "n_S1": k,
        "m_tight": m_tight,
        "rank": rank,
        "nullity_bilateral": nullity,
        "d_eff": d_eff,
        "sigma_max": sigma_max,
        "sigma_rank": sigma_rank,
        "sigma_next": sigma_next,
        "spectral_gap": spectral_gap,
        "spectral_gap_ok": spectral_gap_ok,
        "boundary_svs": boundary_svs,
        "hp_nullspace_ok": hp_ns_ok,
        "max_hp_nullspace_res": float(max_hp_res),
        "max_hp_nullspace_res_str": mp.nstr(max_hp_res, 25),
        "B_flex": B_flex,
        "B_flex_hp": B_flex_hp,
    }


def certify_linear_release_exact_hp(
    xs0: Sequence[int],
    ys0: Sequence[int],
    min0: int,
    max0: int,
    v_full: Optional[np.ndarray],
) -> Dict[str, Any]:
    """
    Exact rational (`10^-85` integer) all-pairs non-congruent linear release certificate
    for Outcome 2 (`converted_to_first_order_flex [V]`), checking `eps = 10^-k` for `k = 2..15`.
    """
    if v_full is None:
        return {"certified": False, "eps_cert_max_str": None}
    n = len(xs0)
    norms = np.linalg.norm(v_full, axis=1)
    max_norm = float(np.max(norms)) if n > 0 else 0.0
    if max_norm <= 0.0:
        return {"certified": False, "eps_cert_max_str": None}
    v_norm = (v_full / max_norm).astype(np.float64)
    # Rationalize v_norm at 10^20 exactly
    V_Q = 10**20
    vxs = [int(round(float(v_norm[i, 0]) * V_Q)) for i in range(n)]
    vys = [int(round(float(v_norm[i, 1]) * V_Q)) for i in range(n)]
    sq0 = exact_sqsum_int_On(xs0, ys0)

    for k_exp in LIN_EPS_EXPONENTS:
        # pts_e = xs0/10^85 + (1/10^k) * vxs/10^20 -> common denom 10^(85+k) if k >= 0:
        # multiply xs0 by 10^k, vxs by 10^65!
        scale_x = 10**k_exp
        scale_v = 10 ** (RAT_EXP - 20)
        xse = [xs0[i] * scale_x + vxs[i] * scale_v for i in range(n)]
        yse = [ys0[i] * scale_x + vys[i] * scale_v for i in range(n)]
        min_e, max_e = exact_min_max_d2_all_pairs(xse, yse)
        sq_e = exact_sqsum_int_On(xse, yse)
        ratio_noninc = (min_e > 0) and (max_e * min0 <= max0 * min_e)
        strict_dec = (min_e > 0) and (max_e * min0 < max0 * min_e)
        non_cong = (min_e > 0) and (sq_e * min0 != sq0 * min_e)
        if ratio_noninc and non_cong:
            return {
                "certified": True,
                "eps_cert_max_str": f"1/10^{k_exp}",
                "k_exp": k_exp,
                "strict_diameter_decrease": strict_dec,
                "v_norm_sha256": sha256_vec(v_norm),
                "v_int_denom": V_Q,
                "v_int_coords": [[vxs[i], vys[i]] for i in range(n)],
            }
    return {"certified": False, "eps_cert_max_str": None}


def run_decoupled_second_order_audit_c20(
    pts_hp: Sequence[Tuple[mp.mpf, mp.mpf]],
    pts_f64: np.ndarray,
    D_use: mp.mpf,
    xs0: Sequence[int],
    ys0: Sequence[int],
    min0: int,
    max0: int,
    subfw: Dict[str, Any],
    E_plus_deciding: Sequence[int],
    s3_res: Dict[str, Any],
    a_bound: float = QUAD_A_BOUND,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """
    Opus Pin R3: Reuses ONLY C19 `run_f3_second_order_audit`'s second-order bounded-`a` LP
    formulation (`|a| <= 2`, 3-DOF gauge on canonical anchor, `d_eff` basis + 100 draws
    `default_rng(20261202)`, `q / (kappa*(1 + 1/D^2))`), fed DIRECTLY with §2.2's explicit hp
    active graph (`subfw`), `E_plus_deciding` (box=1.0, tau_sigma=1e-8), and `B_flex` from §2.2 SVD!
    Evaluates the quadratic arc `(v_lift_hp, a_lift)` in exact integer arithmetic across `t = 10^-2..10^-15`.
    """
    n = len(pts_hp)
    s1_verts = subfw["s1"]
    loc_of = subfw["loc_of"]
    edges = subfw["edges"]
    k = len(s1_verts)
    B_flex = s3_res["B_flex"]
    B_flex_hp = s3_res["B_flex_hp"]
    d_eff = s3_res["d_eff"]
    D_f64 = float(D_use)

    anchor_orig = select_exact_canonical_anchor(pts_f64, subfw, list(E_plus_deciding))
    gauge_pair = anchor_orig if anchor_orig is not None else ((s1_verts[0], s1_verts[1]) if k >= 2 else None)

    res_out: Dict[str, Any] = {
        "status": "ok",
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

    # Candidate directions as exact combinations `coeffs` of `B_flex` (so we also get exact 100-digit `v_hp`!)
    cand_coeffs: List[np.ndarray] = []
    for j in range(d_eff):
        ej = np.zeros(d_eff, dtype=np.float64)
        ej[j] = 1.0
        cand_coeffs.append(ej)
    if d_eff >= 2:
        rng = np.random.default_rng(MASTER_SEED_QUAD)
        Z = rng.standard_normal((QUAD_N_DRAWS, d_eff))
        Z = Z / np.maximum(np.linalg.norm(Z, axis=1, keepdims=True), 1e-15)
        for row in Z:
            cand_coeffs.append(row.copy())

    n_vars = 2 * k + 1
    if gauge_pair is not None:
        a_loc = loc_of[gauge_pair[0]]
        b_loc = loc_of[gauge_pair[1]]
        dp_ab = pts_f64[gauge_pair[1]] - pts_f64[gauge_pair[0]]
        A_eq = sparse.csc_matrix(
            (
                np.array([1.0, 1.0, -float(dp_ab[1]), float(dp_ab[0])], dtype=np.float64),
                (
                    np.array([0, 1, 2, 2], dtype=np.int32),
                    np.array([2 * a_loc, 2 * a_loc + 1, 2 * b_loc, 2 * b_loc + 1], dtype=np.int32),
                ),
            ),
            shape=(3, n_vars),
        )
        b_eq = np.zeros(3, dtype=np.float64)
    else:
        A_eq = None
        b_eq = None

    c_lp = np.zeros(n_vars, dtype=np.float64)
    c_lp[2 * k] = -1.0
    bounds_a = [(-a_bound, a_bound)] * (2 * k) + [(0.0, 10.0)]

    m_all = len(edges)
    rows = np.empty(5 * m_all, dtype=np.int32)
    cols = np.empty(5 * m_all, dtype=np.int32)
    vals = np.empty(5 * m_all, dtype=np.float64)
    for r_i, e in enumerate(edges):
        li, lj = e["loc_i"], e["loc_j"]
        oi, oj = e["orig_i"], e["orig_j"]
        dp = pts_f64[oi] - pts_f64[oj]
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
    best_coeff: Optional[np.ndarray] = None
    best_w: Optional[np.ndarray] = None
    best_a: Optional[np.ndarray] = None
    best_lp_method: Optional[str] = None

    for coeff in cand_coeffs:
        w = B_flex @ coeff
        w_mat = w.reshape((k, 2))
        b_ub = np.empty(m_all, dtype=np.float64)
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
                best_coeff = coeff.copy()
                best_w = w.copy()
                best_a = lp["res"].x[: 2 * k].copy()
                best_lp_method = lp["method"]

    res_out["kappa_best"] = max(0.0, best_kappa)
    res_out["best_lp_method"] = best_lp_method
    q_expected = max(0.0, best_kappa) * (1.0 + 1.0 / (D_f64 * D_f64))
    res_out["q_expected"] = q_expected

    if best_w is None or best_a is None or best_coeff is None or best_kappa <= KAPPA_RIGID_THRESH:
        return res_out, payload_out

    # Form the EXACT 100-digit nullspace velocity `v_lift_hp` from `B_flex_hp @ best_coeff`!
    # All rattlers are strictly interior (> 1e-45) so v_rattler = 0, a_rattler = 0 is valid!
    v_s1_hp = [mp.mpf(0)] * (2 * k)
    for j in range(d_eff):
        cj = float_to_mpf_exact(float(best_coeff[j]))
        bj = B_flex_hp[j]
        for idx_c in range(2 * k):
            v_s1_hp[idx_c] += cj * bj[idx_c]

    v_lift_hp = [(mp.mpf(0), mp.mpf(0)) for _ in range(n)]
    a_lift_f64 = np.zeros((n, 2), dtype=np.float64)
    a_s1_mat = best_a.reshape((k, 2))
    for loc_i, orig in enumerate(s1_verts):
        v_lift_hp[orig] = (v_s1_hp[2 * loc_i], v_s1_hp[2 * loc_i + 1])
        a_lift_f64[orig] = a_s1_mat[loc_i]

    # Exact integer coordinates for v_lift (at 10^85) and a_lift (at 10^20)
    vxs = [int(mp.nint(v_lift_hp[i][0] * RAT_Q)) for i in range(n)]
    vys = [int(mp.nint(v_lift_hp[i][1] * RAT_Q)) for i in range(n)]
    A_Q = 10**20
    axs = [int(round(float(a_lift_f64[i, 0]) * A_Q)) for i in range(n)]
    ays = [int(round(float(a_lift_f64[i, 1]) * A_Q)) for i in range(n)]

    payload_out = {
        "best_coeff": best_coeff.tolist(),
        "w_best_s1": best_w.tolist(),
        "a_best_s1": best_a.tolist(),
        "v_lift_hp_str": pts_hp_to_str(v_lift_hp),
        "a_lift_f64": a_lift_f64.tolist(),
        "v_lift_f64_sha256": sha256_vec(pts_hp_to_f64(v_lift_hp)),
        "a_lift_sha256": sha256_vec(a_lift_f64),
    }

    # Exact integer all-pairs quadratic ladder across t = 10^-2 .. 10^-15!
    # P(t) = xs0/10^85 + (1/10^k) * vxs/10^85 + (1/2) * (1/10^(2k)) * axs/10^20
    # Multiply by `2 * 10^(85 + 2k)`:
    #   X(t) = 2 * 10^(2k) * xs0 + 2 * 10^k * vxs + 10^(85 - 20) * axs
    # Exact with ZERO rounding error!
    rho0_sq = Fraction(max0, min0)
    scale_a = 10 ** (RAT_EXP - 20)
    q_ladder: List[Dict[str, Any]] = []
    for k_exp in QUAD_T_EXPONENTS:
        t_frac = Fraction(1, 10**k_exp)
        s2 = 2 * (10 ** (2 * k_exp))
        s1 = 2 * (10**k_exp)
        xst = [s2 * xs0[i] + s1 * vxs[i] + scale_a * axs[i] for i in range(n)]
        yst = [s2 * ys0[i] + s1 * vys[i] + scale_a * ays[i] for i in range(n)]
        min_t, max_t = exact_min_max_d2_all_pairs(xst, yst)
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
            "rel_delta_rho2": rel_delta,
            "q_normalized_curvature": q_val,
        })

    res_out["exact_quadratic_ladder"] = q_ladder

    # Outcome 5 consecutive pair criterion (Spec §3.5: k in {2..14}, NO 1e-8 floor per §0.4!)
    qual_pair = None
    for idx_p in range(len(q_ladder) - 1):
        r_hi = q_ladder[idx_p]
        r_lo = q_ladder[idx_p + 1]
        if (
            r_hi["strict_rho2_decrease"]
            and r_lo["strict_rho2_decrease"]
            and (0.5 * q_expected <= r_hi["q_normalized_curvature"] <= 2.0 * q_expected)
            and (0.5 * q_expected <= r_lo["q_normalized_curvature"] <= 2.0 * q_expected)
        ):
            qual_pair = {
                "t_hi_str": r_hi["t_str"],
                "t_lo_str": r_lo["t_str"],
                "rel_delta_t_hi": r_hi["rel_delta_rho2"],
                "rel_delta_t_lo": r_lo["rel_delta_rho2"],
                "q_hi": r_hi["q_normalized_curvature"],
                "q_lo": r_lo["q_normalized_curvature"],
                "q_expected": q_expected,
            }
            break
    res_out["qualifying_pair"] = qual_pair
    return res_out, payload_out


# ---------------------------------------------------------------------------
# Single-Candidate Pipeline (§1.2 + §2.1)
# ---------------------------------------------------------------------------

def run_single_candidate(
    cand_id: str,
    P0: np.ndarray,
    tol_init: float,
    track_h7_struts: Optional[Sequence[Tuple[int, int]]] = None,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    t0 = time.time()
    n = P0.shape[0]
    assert n not in N_CONFIRM_FORBIDDEN, f"Forbidden N_confirm integer n={n}!"

    # Step 1.2.1: Stage-1 LP core on P0 at tol_init & exact 100-digit rigid gauge on ALL n vertices
    g0 = build_active_graph(P0, tol=tol_init)
    s1_0 = run_stage1_v4(g0)
    if s1_0["status"] != "ok" or len(s1_0["S1"]) < 3:
        return {"cand_id": cand_id, "tol_init": tol_init, "qualified": False, "error": "stage1_init_failed"}, {}

    s1_verts: List[int] = list(s1_0["S1"])
    s1_set = set(s1_verts)
    sub0 = extract_subframework(g0, s1_verts)
    anchor = select_exact_canonical_anchor(P0, sub0, [])
    if anchor is None:
        return {"cand_id": cand_id, "tol_init": tol_init, "qualified": False, "error": "no_cable_anchor"}, {}
    a, b = anchor

    pts_hp = pts_f64_to_hp(P0)
    # Normalize exact initial unit scale on core before gauging
    pts_hp, D_hp = rigid_gauge_transform_hp(pts_hp, a, b)

    # Initial core active sets A_s, A_c from g0 restricted to S1
    A_s: List[Tuple[int, int]] = sorted(
        (min(i, j), max(i, j)) for i, j, _, _, _ in g0["struts"] if i in s1_set and j in s1_set
    )
    A_c: List[Tuple[int, int]] = sorted(
        (min(i, j), max(i, j)) for i, j, _, _, _ in g0["cables"] if i in s1_set and j in s1_set
    )
    if (min(a, b), max(a, b)) not in A_c:
        A_c.append((min(a, b), max(a, b)))
        A_c.sort()

    vmap, d_idx = build_core_var_map(s1_verts, a, b)
    outer_trace: List[Dict[str, Any]] = []
    stress_info: Dict[str, Any] = {"ok": False}
    reached_step_c = False

    # Step 1.2.2: Outer primal-dual active-set loop (`outer = 0..24`)
    for outer in range(MAX_OUTER_ITERS):
        pts_hp, D_hp, f_inf, F_hp, inner_its = gauss_newton_inner_hp(
            pts_hp, D_hp, s1_verts, vmap, d_idx, a, b, A_s, A_c, max_inner=MAX_INNER_ITERS
        )
        A_s_set = set(A_s)
        A_c_set = set(A_c)
        s_viols, c_viols = find_core_violations_hp(pts_hp, D_hp, s1_verts, A_s_set, A_c_set, viol_tol=ACTIVE_GAP_TOL)

        trace_rec: Dict[str, Any] = {
            "outer": outer,
            "n_As": len(A_s),
            "n_Ac": len(A_c),
            "inner_iters": inner_its,
            "F_inf": float(f_inf),
            "n_s_viols": len(s_viols),
            "n_c_viols": len(c_viols),
            "D": float(D_hp),
        }

        # Step A: Add violated core-core pairs (up to 4 most violated per outer step)
        if s_viols or c_viols:
            added_s = [e for _, e in s_viols[:4]]
            added_c = [e for _, e in c_viols[:4]]
            A_s = sorted(A_s_set.union(added_s))
            A_c = sorted(A_c_set.union(added_c))
            trace_rec["action"] = f"stepA_add_s{len(added_s)}_c{len(added_c)}"
            outer_trace.append(trace_rec)
            continue

        # Step B1: Inconsistent hyperstatic active set (`||F||_inf >= 1e-60`)
        if f_inf >= ACTIVE_GAP_TOL:
            pts_f64 = pts_hp_to_f64(pts_hp)
            drop_e = step_b_drop_inconsistent_strut(pts_f64, float(D_hp), s1_verts, A_s, A_c, F_hp)
            if drop_e is None:
                trace_rec["action"] = "stepB1_no_droppable_strut"
                outer_trace.append(trace_rec)
                break
            A_s = [e for e in A_s if e != drop_e]
            trace_rec["action"] = f"stepB1_drop_strut_{drop_e[0]}_{drop_e[1]}"
            outer_trace.append(trace_rec)
            continue

        # Consistent active set (`||F||_inf < 1e-60`) with zero core-core violations: check explicit KKT!
        pts_f64 = pts_hp_to_f64(pts_hp)
        kkt = solve_explicit_kkt_and_motzkin(pts_f64, s1_verts, A_s, A_c)
        trace_rec["stress_inf_f64"] = kkt["stress_inf_res"]
        trace_rec["motzkin_delta"] = kkt["motzkin_delta"]

        # Step C: Terminate at 100-digit KKT
        if kkt["ok"] and kkt["omega"] is not None:
            stress_info = refine_stress_hp(pts_hp, s1_verts, A_s, A_c, kkt["omega"])
            trace_rec["action"] = f"stepC_kkt_hp_ok_{stress_info.get('ok')}"
            trace_rec["stress_inf_hp"] = stress_info.get("stress_inf_res_hp")
            outer_trace.append(trace_rec)
            reached_step_c = True
            break

        # Step B2: First-order descent direction exists on S1 -> take damped 100-digit descent step
        pts_new, D_new, As_new, Ac_new, moved = step_b_descent_step_hp(pts_hp, D_hp, s1_verts, a, b, A_s, A_c)
        if not moved:
            trace_rec["action"] = "stepB2_descent_stalled"
            outer_trace.append(trace_rec)
            break
        pts_hp, D_hp, A_s, A_c = pts_new, D_new, As_new, Ac_new
        trace_rec["action"] = f"stepB2_descent_D_{float(D_hp):.12f}"
        outer_trace.append(trace_rec)

    # Step 1.2.3: Deterministic Rattler Re-Centering (holding converged core S1 fixed)
    pts_hp, rattler_info = recenter_rattlers_hp(pts_hp, D_hp, s1_verts)

    # Step 2.1: Qualification evaluation (including Gate 6 exact 10^-85 integer rationalization)
    qual = evaluate_qualification_hp(
        pts_hp, D_hp, s1_verts, A_s, A_c, stress_info, rattler_info, track_h7_struts=track_h7_struts
    )

    summary = {
        "cand_id": cand_id,
        "tol_init": tol_init,
        "n": n,
        "n_S1_init": len(s1_verts),
        "n_rattlers_init": n - len(s1_verts),
        "anchor_orig": [a, b],
        "reached_step_c": reached_step_c,
        "n_outer_iters": len(outer_trace),
        "outer_trace": outer_trace,
        "stress_hp": {k: v for k, v in stress_info.items() if k != "omega_full_hp"},
        "rattler_recentering": rattler_info,
        "qualification": {k: v for k, v in qual.items() if not k.startswith("_")},
        "qualified": qual["qualified"],
        "c_n_exact_hp": qual["c_n_exact_hp"],
        "elapsed_sec": round(time.time() - t0, 3),
    }

    payload = {
        "cand_id": cand_id,
        "s1_verts": s1_verts,
        "pts_rat_hp": qual["_pts_rat_hp"],
        "pts_f64": qual["_pts_f64"],
        "D_use": qual["_D_use"],
        "xs": qual["_xs"],
        "ys": qual["_ys"],
        "min_d2_int": qual["_min_d2_int"],
        "max_d2_int": qual["_max_d2_int"],
        "core_active_s": qual["_core_active_s"],
        "core_active_c": qual["_core_active_c"],
        "omega_full_hp": stress_info.get("omega_full_hp"),
    }
    return summary, payload


# ---------------------------------------------------------------------------
# Post-Qualification Stage 1/2/3 & 6-Way Classification (§2.2 & §3)
# ---------------------------------------------------------------------------

def classify_selected_candidate(
    target_name: str,
    sel_summary: Dict[str, Any],
    sel_payload: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    pts_hp = sel_payload["pts_rat_hp"]
    pts_f64 = sel_payload["pts_f64"]
    D_use = sel_payload["D_use"]
    xs0 = sel_payload["xs"]
    ys0 = sel_payload["ys"]
    min0 = sel_payload["min_d2_int"]
    max0 = sel_payload["max_d2_int"]
    A_s = sel_payload["core_active_s"]
    A_c = sel_payload["core_active_c"]

    # Explicit HP graph dict (Pin R2: NEVER rebuild from float64)
    graph_hp = build_explicit_hp_graph(pts_hp, D_use, A_s, A_c)

    # Stage 1 on explicit HP graph
    s1_post = run_stage1_v4(graph_hp)
    if s1_post["status"] != "ok":
        return {
            "classification": "inconclusive_sub_threshold_or_higher_order",
            "epistemic_tag": "[U]",
            "reason": f"stage1_post_failed:{s1_post['status']}",
            "stage1_post": s1_post,
        }, {}

    subfw = extract_subframework(graph_hp, s1_post["S1"])

    # Stage 2 DECIDING: box=1.0, tau_sigma=1e-8 (Opus Pin R1)
    s2_dec = run_stage2_raw_and_robust(
        subfw, box_B=STAGE2_DECIDING_BOX, tau_sigma=STAGE2_DECIDING_TAU, robust_min=STAGE2_ROBUST_MIN
    )
    # Stage 2 DESCRIPTIVE: box=10.0, tau_sigma=1e-6 (never decides)
    s2_desc = run_stage2_raw_and_robust(subfw, box_B=10.0, tau_sigma=1e-6, robust_min=STAGE2_ROBUST_MIN)

    s2_dec_clean = {k: v for k, v in s2_dec.items() if k not in ("E_plus_raw", "E_plus_robust")}
    s2_desc_clean = {k: v for k, v in s2_desc.items() if k not in ("E_plus_raw", "E_plus_robust")}

    if s2_dec["status"] != "ok":
        return {
            "classification": "inconclusive_sub_threshold_or_higher_order",
            "epistemic_tag": "[U]",
            "reason": f"stage2_box1_failed:{s2_dec['status']}",
            "stage1_post": {"status": s1_post["status"], "n_S1": s1_post["n_S1"], "n_rattlers": s1_post["n_stage1_rattlers"]},
            "stage2_deciding_box1": s2_dec_clean,
            "stage2_descriptive_box10": s2_desc_clean,
        }, {}

    E_plus_dec = list(s2_dec["E_plus_raw"])

    # Stage 3 SVD on E(S1^post) \ E_plus_dec (Opus Pin R4.2 + 100-digit nullspace check)
    s3 = run_stage3_svd_c20(pts_hp, pts_f64, subfw, E_plus_dec)
    s3_clean = {k: v for k, v in s3.items() if k not in ("B_flex", "B_flex_hp")}

    result_base: Dict[str, Any] = {
        "stage1_post": {
            "status": s1_post["status"],
            "n_S1": s1_post["n_S1"],
            "n_stage1_rattlers": s1_post["n_stage1_rattlers"],
            "matches_S1_init": (s1_post["S1"] == sel_payload["s1_verts"]),
        },
        "stage2_deciding_box1": s2_dec_clean,
        "stage2_descriptive_box10": s2_desc_clean,
        "stage3_svd": s3_clean,
    }
    witness_payload: Dict[str, Any] = {}

    # Outcome 2: `converted_to_first_order_flex ([V])`
    if len(E_plus_dec) > 0:
        lift = extract_full_n_lifted_witness(pts_f64, graph_hp, subfw, E_plus_dec)
        cert = certify_linear_release_exact_hp(xs0, ys0, min0, max0, lift.get("v_full"))
        result_base["linear_release_lift"] = {k: v for k, v in lift.items() if k != "v_full"}
        result_base["linear_release_exact_cert"] = {k: v for k, v in cert.items() if k != "v_int_coords"}
        if cert.get("certified"):
            witness_payload["linear_release"] = {
                "v_int_denom": cert["v_int_denom"],
                "v_int_coords": cert["v_int_coords"],
                "eps_cert_max_str": cert["eps_cert_max_str"],
            }
            result_base["classification"] = "converted_to_first_order_flex"
            result_base["epistemic_tag"] = "[V]"
            return result_base, witness_payload
        result_base["classification"] = "inconclusive_sub_threshold_or_higher_order"
        result_base["epistemic_tag"] = "[U]"
        result_base["reason"] = "E_plus_nonempty_without_exact_release_cert"
        return result_base, witness_payload

    # Here Stage-2 is `ok` AND `|E+| == 0`. Enforce spectral gap >= 1e6 in ALL cases (Opus Pin R4.2)!
    if not s3["spectral_gap_ok"]:
        result_base["classification"] = "inconclusive_sub_threshold_or_higher_order"
        result_base["epistemic_tag"] = "[U]"
        result_base["reason"] = f"spectral_gap_below_1e6:{s3['spectral_gap']}"
        return result_base, witness_payload

    # Outcome 3: `true_local_min_first_order_rigid_core ([E-hp])`
    if s3["nullity_bilateral"] == 0:
        result_base["classification"] = "true_local_min_first_order_rigid_core"
        result_base["epistemic_tag"] = "[E-hp]"
        return result_base, witness_payload

    # Nullity > 0: enforce verified 100-digit nullspace
    if not s3["hp_nullspace_ok"]:
        result_base["classification"] = "inconclusive_sub_threshold_or_higher_order"
        result_base["epistemic_tag"] = "[U]"
        result_base["reason"] = f"hp_nullspace_check_failed:{s3['max_hp_nullspace_res']}"
        return result_base, witness_payload

    # Decoupled second-order bounded-a LP + exact 10^-85 integer quadratic ladder (Opus Pin R3)
    quad_res, quad_payload = run_decoupled_second_order_audit_c20(
        pts_hp, pts_f64, D_use, xs0, ys0, min0, max0, subfw, E_plus_dec, s3, a_bound=QUAD_A_BOUND
    )
    result_base["second_order_audit"] = quad_res
    if quad_payload:
        witness_payload["second_order"] = quad_payload

    # Outcome 4: `true_local_min_second_order_rigid_core ([E-hp])`
    if quad_res["kappa_best"] <= KAPPA_RIGID_THRESH:
        result_base["classification"] = "true_local_min_second_order_rigid_core"
        result_base["epistemic_tag"] = "[E-hp]"
        return result_base, witness_payload

    # Outcome 5: `genuine_second_order_saddle_persists ([V] ladder / [E-hp] kappa*)`
    if quad_res["qualifying_pair"] is not None:
        result_base["classification"] = "genuine_second_order_saddle_persists"
        result_base["epistemic_tag"] = "[V] ladder / [E-hp] kappa*"
        return result_base, witness_payload

    # Outcome 6: `inconclusive_sub_threshold_or_higher_order ([U])`
    result_base["classification"] = "inconclusive_sub_threshold_or_higher_order"
    result_base["epistemic_tag"] = "[U]"
    result_base["reason"] = "kappa_gt_1e12_without_qualifying_exact_pair"
    return result_base, witness_payload


def evaluate_target(
    target_name: str,
    candidates: Sequence[Tuple[str, np.ndarray, float]],
    track_h7_struts: Optional[Sequence[Tuple[int, int]]] = None,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    cand_summaries: List[Dict[str, Any]] = []
    cand_payloads: Dict[str, Dict[str, Any]] = {}

    for cid, P0, tol_init in candidates:
        print(f"  [{target_name}] running candidate {cid} (n={len(P0)}, tol_init={tol_init})...", flush=True)
        csum, cpay = run_single_candidate(cid, P0, tol_init, track_h7_struts=track_h7_struts)
        cand_summaries.append(csum)
        cand_payloads[cid] = cpay
        q = csum["qualification"]
        print(
            f"    -> qualified={csum['qualified']} c_n={csum['c_n_exact_hp']:.9f} "
            f"max_act={q['max_active_err_hp']:.2e} ambig={q['n_core_ambiguous_gaps']} "
            f"stress_hp={q['stress_inf_res_rat_hp']:.2e} ({csum['elapsed_sec']}s)",
            flush=True,
        )

    qualifying = [c for c in cand_summaries if c["qualified"]]
    if not qualifying:
        h7_status = (
            "not_applicable_rattler_artifact"
            if track_h7_struts is None
            else "inconclusive_or_opened"
        )
        return {
            "target": target_name,
            "selected_candidate": None,
            "classification": "hp_polish_failed_target",
            "epistemic_tag": "[U]",
            "H7_status": h7_status,
            "candidates": cand_summaries,
        }, {}

    # Select qualifying candidate maximizing 100-digit c_n, breaking ties by lowest index (Spec §3)
    best_idx = 0
    best_c = mp.mpf(qualifying[0]["qualification"]["c_n_exact_hp_str"])
    for idx_q in range(1, len(qualifying)):
        cq = mp.mpf(qualifying[idx_q]["qualification"]["c_n_exact_hp_str"])
        if cq > best_c:
            best_c = cq
            best_idx = idx_q
    sel_sum = qualifying[best_idx]
    sel_cid = sel_sum["cand_id"]
    sel_pay = cand_payloads[sel_cid]

    cls_res, wit_pay = classify_selected_candidate(target_name, sel_sum, sel_pay)

    # Pre-registered H7 mapping (Spec §3, Opus Pin R4.6)
    if track_h7_struts is None:
        h7_status = "not_applicable_rattler_artifact"
    else:
        gaps = sel_sum["qualification"]["h7_697_strut_gaps"]
        if gaps and all(g["closed_lt_1e60"] for g in gaps):
            h7_status = "supported_float64_horizon_confirmed"
        elif gaps and any(g["in_genuine_small_band"] for g in gaps):
            h7_status = "refuted_genuine_small_core_gap"
        else:
            h7_status = "inconclusive_or_opened"

    target_summary = {
        "target": target_name,
        "selected_candidate": sel_cid,
        "selected_c_n_exact_hp": sel_sum["c_n_exact_hp"],
        "selected_c_n_exact_hp_str": sel_sum["qualification"]["c_n_exact_hp_str"],
        "selected_D_exact_hp_str": sel_sum["qualification"]["D_exact_hp_str"],
        "classification": cls_res["classification"],
        "epistemic_tag": cls_res["epistemic_tag"],
        "H7_status": h7_status,
        "post_polish_analysis": cls_res,
        "candidates": cand_summaries,
    }

    target_persist = {
        "selected_candidate": sel_cid,
        "s1_verts": sel_pay["s1_verts"],
        "pts_hp_str": pts_hp_to_str(sel_pay["pts_rat_hp"]),
        "rat_denom_pow10": RAT_EXP,
        "xs_int_str": [str(x) for x in sel_pay["xs"]],
        "ys_int_str": [str(y) for y in sel_pay["ys"]],
        "core_active_struts": [list(e) for e in sel_pay["core_active_s"]],
        "core_active_cables": [list(e) for e in sel_pay["core_active_c"]],
        "omega_hp_str": (
            [mp.nstr(w, MP_DPS) for w in sel_pay["omega_full_hp"]]
            if sel_pay["omega_full_hp"] is not None
            else None
        ),
        "witnesses": wit_pay,
    }
    return target_summary, target_persist


# ---------------------------------------------------------------------------
# Entrypoints: --smoke-test (non-target n=127 ONLY) and full sealed run
# ---------------------------------------------------------------------------

def run_smoke_test_127() -> None:
    """
    Pre-seal smoke test strictly on non-target `cycle10_n127_crossover.json` (`hop_b0_5`, n=127).
    NEVER reads or touches 217, 697, or N_confirm. Writes nothing to results/.
    """
    print("[SMOKE TEST] Running non-target n=127 hop_b0_5 (ZERO touch on 217, 697, N_confirm)...", flush=True)
    c10_path = RES_DIR / "cycle10_n127_crossover.json"
    c10 = json.load(open(c10_path))
    entry = c10["top_distinct_certified"][0]
    assert entry["name"] == "hop_b0_5"
    P0 = np.array(entry["coords"], dtype=np.float64)
    assert P0.shape == (127, 2)
    summary, _ = evaluate_target("smoke_n127_hop_b0_5", [("c0", P0, 1e-9)], track_h7_struts=None)
    print(
        f"[SMOKE TEST RESULT] selected={summary['selected_candidate']} "
        f"class={summary['classification']} ({summary['epistemic_tag']}) "
        f"c_127={summary.get('selected_c_n_exact_hp')}",
        flush=True,
    )
    if summary["selected_candidate"] is None:
        raise RuntimeError(f"Smoke test failed to qualify n=127 hop_b0_5: {json.dumps(summary, indent=2)}")
    print("[SMOKE TEST PASSED]", flush=True)


def run_full_sealed_audit() -> None:
    t_start = time.time()
    c19_gz = RES_DIR / "cycle19_witnesses_and_coords.json.gz"
    c16_json = RES_DIR / "cycle16_h5_scaling.json"

    with gzip.open(c19_gz, "rt", encoding="utf-8") as f:
        c19_coords = json.load(f)
    with open(c16_json, "r", encoding="utf-8") as f:
        c16_data = json.load(f)

    # Target 1 (C15 n=217 a2_reul3_1): c0, c1, c2 per Spec §1.1
    b2_217 = c19_coords["part_b_step_b2"]["b2_2_217_coords"]
    P217_005 = np.array(b2_217["t_0.005"]["pts_final"], dtype=np.float64)
    P217_001 = np.array(b2_217["t_0.001"]["pts_final"], dtype=np.float64)
    assert P217_005.shape == (217, 2) and P217_001.shape == (217, 2)

    # Target 2 (C16 n=697 a2_disk_02): c0, c1, c2, c3 per Spec §1.1
    r697 = [r for r in c16_data["runs"] if r.get("n") == 697 and r.get("seed_label") == "a2_disk_02"]
    assert len(r697) == 1
    P697_t0 = np.array(r697[0]["pts"], dtype=np.float64)
    b2_697 = c19_coords["part_b_step_b2"]["b2_2_697_coords"]
    P697_1e5 = np.array(b2_697["t_1e-05"]["pts_final"], dtype=np.float64)
    assert P697_t0.shape == (697, 2) and P697_1e5.shape == (697, 2)

    print("=== Cycle 20 Track 2: 100-Digit High-Precision Closure of [U] #8 ===", flush=True)
    t1_sum, t1_pay = evaluate_target(
        "C15_n217_a2_reul3_1",
        [
            ("c0", P217_005, 1e-9),
            ("c1", P217_005, 1e-6),
            ("c2", P217_001, 1e-9),
        ],
        track_h7_struts=None,
    )
    t2_sum, t2_pay = evaluate_target(
        "C16_n697_a2_disk_02",
        [
            ("c0", P697_t0, 1e-9),
            ("c1", P697_t0, 1e-6),
            ("c2", P697_1e5, 1e-9),
            ("c3", P697_1e5, 1e-6),
        ],
        track_h7_struts=H7_697_STRUTS,
    )

    coords_out = RES_DIR / "cycle20_u8_highprec_coords.json.gz"
    coords_payload = {
        "spec_id": SPEC_ID,
        "C15_n217_a2_reul3_1": t1_pay,
        "C16_n697_a2_disk_02": t2_pay,
    }
    with gzip.open(coords_out, "wt", encoding="utf-8", compresslevel=6) as f:
        json.dump(coords_payload, f)
    coords_sha = sha256_file(coords_out)

    summary_out = RES_DIR / "cycle20_u8_highprec.json"
    summary_payload = {
        "meta": {
            "spec_id": SPEC_ID,
            "mp_dps": MP_DPS,
            "rat_denom_pow10": RAT_EXP,
            "spec_sha256": sha256_file(SPEC_PATH),
            "script_sha256": sha256_file(pathlib.Path(__file__).resolve()),
            "input_c19_coords_gz_sha256": sha256_file(c19_gz),
            "input_c16_json_sha256": sha256_file(c16_json),
            "coords_gz_path": "experiments/results/cycle20_u8_highprec_coords.json.gz",
            "coords_gz_sha256": coords_sha,
            "n_confirm_touched": False,
            "elapsed_sec": round(time.time() - t_start, 3),
        },
        "targets": {
            "C15_n217_a2_reul3_1": t1_sum,
            "C16_n697_a2_disk_02": t2_sum,
        },
    }
    with open(summary_out, "w", encoding="utf-8") as f:
        json.dump(summary_payload, f, indent=2)

    print("\n=== FINAL SUMMARY ===", flush=True)
    for name, tsum in summary_payload["targets"].items():
        print(
            f"  {name}: selected={tsum['selected_candidate']} "
            f"class={tsum['classification']} ({tsum['epistemic_tag']}) "
            f"H7={tsum['H7_status']}",
            flush=True,
        )
    print(f"Saved: {summary_out} & {coords_out} (total {summary_payload['meta']['elapsed_sec']}s)", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 20 Track 2: 100-digit [U] #8 audit")
    parser.add_argument(
        "--smoke-test",
        action="store_true",
        help="Run pre-seal smoke test ONLY on non-target n=127 hop_b0_5 (zero target touch)",
    )
    args = parser.parse_args()
    if args.smoke_test:
        run_smoke_test_127()
    else:
        run_full_sealed_audit()


if __name__ == "__main__":
    main()
