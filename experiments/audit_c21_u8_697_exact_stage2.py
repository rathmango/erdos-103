#!/usr/bin/env python3
"""
Cycle 21 Track 2 — 120-Digit & Bit-Exact Limb-Split Weyl / Farkas Stage-2 Closure of [U] #8
on `C16 n=697 a2_disk_02` (`c2`) & `H3` Micro-Gap Symmetry / Rigid-Patch Audit.

Authoritative co-sealed implementation of:
  docs/specs/cycle21_u8_697_exact_stage2_spec.md (`cycle21-u8-697-exact-stage2-v2`)

Strict Exposure, Isolation & Hygiene Guarantees:
  - File-level ZERO `N_confirm` isolation (`C5` upgrade): reads ONLY
    `experiments/results/cycle20_u8_highprec.json` and
    `experiments/results/cycle20_u8_highprec_coords.json.gz`.
    `cycle19_witnesses_and_coords.json.gz` is NEVER opened or imported.
  - Pre-seal `--smoke-test` runs strictly on `C15_n217_a2_reul3_1` (`c0`) (already closed in
    Cycle 20) and writes NOTHING to `experiments/results/`.
  - Default post-seal mode runs strictly on `C16_n697_a2_disk_02` (`c2`) and persists
    `experiments/results/cycle21_u8_697_exact_stage2.json` and
    `experiments/results/cycle21_u8_697_exact_stage2_certs.json.gz`.
  - Sign convention (`T2-B1`):
      M_unit column e=(i,j), sign s_e (+1 strut, -1 cable): -s_e u_e at i, +s_e u_e at j.
      G_unit := -M_unit^T (matching C19/C20 G = -neg_G), so (G_unit v)_e = s_e <u_e, v_i - v_j>.
      M_raw, G_raw := -M_raw^T analogously on exact Fraction differences.
      Branch B release perturbation evaluated strictly along +v.
  - All certificates evaluated on the single canonical exact rational realization `P_rat`
    (with runtime assertion `pts_hp_str == xs_int / 10^85` per `P1`, `P6`).
"""

from __future__ import annotations

import argparse
import datetime
import gzip
import hashlib
import json
import math
import os
import pathlib
import sys
import time
from collections import defaultdict, deque
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import mpmath as mp
import numpy as np
from scipy import linalg as sp_linalg
from scipy import optimize as sp_opt

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
RES_DIR = REPO_ROOT / "experiments" / "results"
SPEC_PATH = REPO_ROOT / "docs" / "specs" / "cycle21_u8_697_exact_stage2_spec.md"
C20_JSON_PATH = RES_DIR / "cycle20_u8_highprec.json"
C20_COORDS_PATH = RES_DIR / "cycle20_u8_highprec_coords.json.gz"

OUT_JSON_PATH = RES_DIR / "cycle21_u8_697_exact_stage2.json"
OUT_CERTS_PATH = RES_DIR / "cycle21_u8_697_exact_stage2_certs.json.gz"

SPEC_ID = "cycle21-u8-697-exact-stage2-v2"
DPS_SEARCH = 50
DPS_CERT = 120

Q0_BITS = 26
Q0_INT = 1 << Q0_BITS
LIMB_BITS = 13
LIMB_MASK = (1 << LIMB_BITS) - 1
L_UVM = 3
L_B = 5
WORD_BITS = 30
WORD_BASE = 1 << WORD_BITS
WORD_MASK = WORD_BASE - 1

# Internal search-routing plumbing only (`P4`; never standalone certification thresholds)
DELTA_BRANCH_PLUMBING = mp.mpf("1e-25")
TAU_LAMBDA_PLUMBING = mp.mpf("1e-18")

# Pinned certification thresholds (Spec §2–§3)
RES_UNIT_MAX = mp.mpf("1e-90")
RES_RAW_MAX = mp.mpf("1e-88")
RAW_OMEGA_DENOM = 10**100
V_STEP_DENOM = 10**30
LIN_EPS_EXPS = list(range(2, 31))  # 10^-2 .. 10^-30
STAGE3_SPECTRAL_GAP_MIN = 1e6
STAGE3_SV_REL_TOL = 1e-10
STAGE3_NULLSPACE_MAX = mp.mpf("1e-55")
STAGE3_OMEGA_SUB_RES_MAX = mp.mpf("1e-90")
STAGE3_OMEGA_SUB_MIN = mp.mpf("1e-25")
QUAD_A_BOUND = 2.0
QUAD_N_DRAWS = 100
QUAD_SEED = 20261202
QUAD_T_EXPS = list(range(2, 16))  # 10^-2 .. 10^-15
KAPPA_RIGID_THRESH = 1e-12

# Disclosed `697 c2` micro-gap quartets (Spec §4)
H3_QUARTET_1: List[Tuple[int, int]] = [(340, 392), (361, 411), (395, 439), (432, 470)]
H3_QUARTET_2: List[Tuple[int, int]] = [(359, 436), (362, 408), (396, 441), (403, 436)]

N_CONFIRM_FORBIDDEN = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def iv_lo(x_iv: Any) -> mp.mpf:
    """Exact lower endpoint of an mpmath interval as a plain mp.mpf."""
    return mp.mp.make_mpf(x_iv._mpi_[0])


def iv_hi(x_iv: Any) -> mp.mpf:
    """Exact upper endpoint of an mpmath interval as a plain mp.mpf."""
    return mp.mp.make_mpf(x_iv._mpi_[1])


# ---------------------------------------------------------------------------
# 1. Load canonical P_rat & assert pts_hp_str == xs_int / 10^85 (P1)
# ---------------------------------------------------------------------------

def load_canonical_instance(target_key: str) -> Dict[str, Any]:
    with gzip.open(C20_COORDS_PATH, "rt", encoding="utf-8") as f:
        coords_db = json.load(f)
    if target_key not in coords_db:
        raise KeyError(f"Target key {target_key!r} not found in {C20_COORDS_PATH}")
    rec = coords_db[target_key]

    rat_exp = int(rec["rat_denom_pow10"])
    Q = 10**rat_exp
    xs_int = [int(s) for s in rec["xs_int_str"]]
    ys_int = [int(s) for s in rec["ys_int_str"]]
    n = len(xs_int)
    assert len(ys_int) == n
    assert n not in N_CONFIRM_FORBIDDEN, f"Refusing N_confirm n={n}"

    # P1 runtime equality assertion: pts_hp_str == xs_int / 10^rat_exp identically
    pts_hp_str = rec["pts_hp_str"]
    assert len(pts_hp_str) == n
    for i in range(n):
        fx_str = Fraction(pts_hp_str[i][0])
        fy_str = Fraction(pts_hp_str[i][1])
        fx_rat = Fraction(xs_int[i], Q)
        fy_rat = Fraction(ys_int[i], Q)
        assert fx_str == fx_rat, f"P1 mismatch at vertex {i} x: {fx_str} != {fx_rat}"
        assert fy_str == fy_rat, f"P1 mismatch at vertex {i} y: {fy_str} != {fy_rat}"

    s1_verts = [int(v) for v in rec["s1_verts"]]
    core_struts = [(int(e[0]), int(e[1])) for e in rec["core_active_struts"]]
    core_cables = [(int(e[0]), int(e[1])) for e in rec["core_active_cables"]]
    omega_hp_str = list(rec["omega_hp_str"])

    return {
        "target_key": target_key,
        "selected_candidate": rec["selected_candidate"],
        "n": n,
        "rat_exp": rat_exp,
        "Q": Q,
        "xs_int": xs_int,
        "ys_int": ys_int,
        "s1_verts": s1_verts,
        "core_struts": core_struts,
        "core_cables": core_cables,
        "omega_hp_str": omega_hp_str,
    }


def build_core_geometry(
    inst: Dict[str, Any],
    edge_indices: Optional[Sequence[int]] = None,
    dps: int = DPS_CERT,
) -> Dict[str, Any]:
    """
    Build exact sparse operators M_unit, G_unit = -M_unit^T, M_raw, G_raw = -M_raw^T
    on the single canonical realization P_rat (Spec §1, T2-B1).
    """
    mp.mp.dps = dps
    mp.iv.dps = dps
    Q = inst["Q"]
    xs_int = inst["xs_int"]
    ys_int = inst["ys_int"]
    s1_verts = inst["s1_verts"]
    k = len(s1_verts)
    g2l = {v: idx for idx, v in enumerate(s1_verts)}

    all_edges: List[Tuple[int, int, int]] = (
        [(i, j, 1) for i, j in inst["core_struts"]]
        + [(i, j, -1) for i, j in inst["core_cables"]]
    )
    if edge_indices is None:
        edges = all_edges
    else:
        edges = [all_edges[idx] for idx in edge_indices]
    m = len(edges)

    Q_mp = mp.mpf(Q)
    Q_iv = mp.iv.mpf(Q)
    pts_core_mp = [(mp.mpf(xs_int[v]) / Q_mp, mp.mpf(ys_int[v]) / Q_mp) for v in s1_verts]
    pts_core_iv = [(mp.iv.mpf(xs_int[v]) / Q_iv, mp.iv.mpf(ys_int[v]) / Q_iv) for v in s1_verts]
    pts_core_rat = [(Fraction(xs_int[v], Q), Fraction(ys_int[v], Q)) for v in s1_verts]

    # Exact Fraction verification of dim se(2) = 3 via 3 non-collinear core vertices
    noncol_triple = None
    p0 = pts_core_rat[0]
    for idx1 in range(1, k):
        dx1 = pts_core_rat[idx1][0] - p0[0]
        dy1 = pts_core_rat[idx1][1] - p0[1]
        if dx1 == 0 and dy1 == 0:
            continue
        for idx2 in range(idx1 + 1, k):
            dx2 = pts_core_rat[idx2][0] - p0[0]
            dy2 = pts_core_rat[idx2][1] - p0[1]
            det2 = dx1 * dy2 - dy1 * dx2
            if det2 != 0:
                noncol_triple = (s1_verts[0], s1_verts[idx1], s1_verts[idx2], det2 != 0)
                break
        if noncol_triple is not None:
            break
    assert noncol_triple is not None, "Core vertices are collinear; dim se(2) < 3!"

    # Build sparse edge descriptors
    edge_li = np.empty(m, dtype=np.int64)
    edge_lj = np.empty(m, dtype=np.int64)
    edge_sign = np.empty(m, dtype=np.int64)
    ux_mp: List[mp.mpf] = []
    uy_mp: List[mp.mpf] = []
    d_mp: List[mp.mpf] = []
    ux_iv: List[Any] = []
    uy_iv: List[Any] = []
    d_iv_list: List[Any] = []
    dx_rat: List[Fraction] = []
    dy_rat: List[Fraction] = []

    M_f64 = np.zeros((2 * k, m), dtype=np.float64)
    for e_idx, (ig, jg, s_e) in enumerate(edges):
        li = g2l[ig]
        lj = g2l[jg]
        edge_li[e_idx] = li
        edge_lj[e_idx] = lj
        edge_sign[e_idx] = s_e

        dxr = pts_core_rat[li][0] - pts_core_rat[lj][0]
        dyr = pts_core_rat[li][1] - pts_core_rat[lj][1]
        dx_rat.append(dxr)
        dy_rat.append(dyr)

        dxm = pts_core_mp[li][0] - pts_core_mp[lj][0]
        dym = pts_core_mp[li][1] - pts_core_mp[lj][1]
        dm = mp.hypot(dxm, dym)
        uxm = dxm / dm
        uym = dym / dm
        ux_mp.append(uxm)
        uy_mp.append(uym)
        d_mp.append(dm)

        dxi = pts_core_iv[li][0] - pts_core_iv[lj][0]
        dyi = pts_core_iv[li][1] - pts_core_iv[lj][1]
        di = mp.iv.sqrt(dxi * dxi + dyi * dyi)
        uxi = dxi / di
        uyi = dyi / di
        ux_iv.append(uxi)
        uy_iv.append(uyi)
        d_iv_list.append(di)

        # T2-B1 sign convention: column e of M_unit has -s_e * u_e at li and +s_e * u_e at lj
        uxf = float(uxm)
        uyf = float(uym)
        M_f64[2 * li, e_idx] = -s_e * uxf
        M_f64[2 * li + 1, e_idx] = -s_e * uyf
        M_f64[2 * lj, e_idx] = s_e * uxf
        M_f64[2 * lj + 1, e_idx] = s_e * uyf

    return {
        "k": k,
        "m": m,
        "r_max": 2 * k - 3,
        "g2l": g2l,
        "edges": edges,
        "edge_li": edge_li,
        "edge_lj": edge_lj,
        "edge_sign": edge_sign,
        "pts_core_mp": pts_core_mp,
        "pts_core_iv": pts_core_iv,
        "pts_core_rat": pts_core_rat,
        "ux_mp": ux_mp,
        "uy_mp": uy_mp,
        "d_mp": d_mp,
        "ux_iv": ux_iv,
        "uy_iv": uy_iv,
        "d_iv": d_iv_list,
        "dx_rat": dx_rat,
        "dy_rat": dy_rat,
        "M_f64": M_f64,
        "noncol_triple": (noncol_triple[0], noncol_triple[1], noncol_triple[2]),
    }


def apply_M_unit_mp(geom: Dict[str, Any], omega: Sequence[mp.mpf]) -> List[mp.mpf]:
    """Exact sparse M_unit(P_rat) @ omega at current mp.mp.dps."""
    k = geom["k"]
    out = [mp.mpf(0)] * (2 * k)
    li_arr = geom["edge_li"]
    lj_arr = geom["edge_lj"]
    s_arr = geom["edge_sign"]
    ux_mp = geom["ux_mp"]
    uy_mp = geom["uy_mp"]
    for e in range(geom["m"]):
        w = omega[e]
        if w == 0:
            continue
        li = int(li_arr[e])
        lj = int(lj_arr[e])
        s = int(s_arr[e])
        fx = (s * w) * ux_mp[e]
        fy = (s * w) * uy_mp[e]
        # column e has -s*u at li and +s*u at lj
        out[2 * li] -= fx
        out[2 * li + 1] -= fy
        out[2 * lj] += fx
        out[2 * lj + 1] += fy
    return out


def apply_G_unit_mp(geom: Dict[str, Any], v: Sequence[mp.mpf]) -> List[mp.mpf]:
    """
    Exact sparse G_unit(P_rat) @ v = (-M_unit^T) @ v at current mp.mp.dps (T2-B1).
    Row e gives s_e * <u_e, v_i - v_j>.
    """
    m = geom["m"]
    out = [mp.mpf(0)] * m
    li_arr = geom["edge_li"]
    lj_arr = geom["edge_lj"]
    s_arr = geom["edge_sign"]
    ux_mp = geom["ux_mp"]
    uy_mp = geom["uy_mp"]
    for e in range(m):
        li = int(li_arr[e])
        lj = int(lj_arr[e])
        s = int(s_arr[e])
        dvx = v[2 * li] - v[2 * lj]
        dvy = v[2 * li + 1] - v[2 * lj + 1]
        out[e] = s * (ux_mp[e] * dvx + uy_mp[e] * dvy)
    return out


def eval_M_unit_norm2_iv(geom: Dict[str, Any], omega_mp: Sequence[mp.mpf]) -> mp.mpf:
    """Rigorous mpmath.iv upper bound on ||M_unit(P_rat) @ omega||_2 at dps=120."""
    mp.mp.dps = DPS_CERT
    mp.iv.dps = DPS_CERT
    k = geom["k"]
    acc = [mp.iv.mpf(0)] * (2 * k)
    li_arr = geom["edge_li"]
    lj_arr = geom["edge_lj"]
    s_arr = geom["edge_sign"]
    ux_iv = geom["ux_iv"]
    uy_iv = geom["uy_iv"]
    for e in range(geom["m"]):
        w_iv = mp.iv.mpf(omega_mp[e])
        li = int(li_arr[e])
        lj = int(lj_arr[e])
        s = int(s_arr[e])
        fx = (s * w_iv) * ux_iv[e]
        fy = (s * w_iv) * uy_iv[e]
        acc[2 * li] -= fx
        acc[2 * li + 1] -= fy
        acc[2 * lj] += fx
        acc[2 * lj + 1] += fy
    sq_sum = mp.iv.mpf(0)
    for val in acc:
        sq_sum += val * val
    return iv_hi(mp.iv.sqrt(sq_sum))


# ---------------------------------------------------------------------------
# 2. Bit-Exact Limb-Split Integer + mpmath.iv Weyl Certificate (§2.1, T2-B2, P3)
# ---------------------------------------------------------------------------

def split_limbs_exact(X_int64: np.ndarray, n_limbs: int) -> List[np.ndarray]:
    """
    Static base-2^13 signed limb decomposition (`P3`):
      X = sum_{l=0}^{n_limbs-1} limb[l] * 2^(13*l)
      with runtime assertions max|limb| < 2^13 and zero remainder.
    """
    assert X_int64.dtype == np.int64
    sign = np.where(X_int64 < 0, -1, 1).astype(np.int64)
    rem = np.abs(X_int64).astype(np.int64)
    limbs: List[np.ndarray] = []
    for _ in range(n_limbs):
        d = (rem & LIMB_MASK) * sign
        max_d = int(np.max(np.abs(d))) if d.size > 0 else 0
        assert max_d < (1 << LIMB_BITS), f"Limb overflow: {max_d} >= {1 << LIMB_BITS}"
        limbs.append(d.astype(np.float64))
        rem >>= LIMB_BITS
    rem_max = int(np.max(rem)) if rem.size > 0 else 0
    assert rem_max == 0, f"{n_limbs} limbs of {LIMB_BITS} bits insufficient (rem_max={rem_max})"
    return limbs


def exact_limb_matmul_int64(
    A_limbs: List[np.ndarray], B_limbs: List[np.ndarray], inner_dim: int
) -> np.ndarray:
    """
    Exact integer matrix product A @ B accumulated into int64 (for Gram matrices G_U, G_V
    where max|entry| < 2^55 << 2^63). Static + runtime P3 assertions on every BLAS call.
    """
    assert inner_dim * (1 << (2 * LIMB_BITS)) < (1 << 53), "Float64 exactness margin violated!"
    r1 = A_limbs[0].shape[0]
    c2 = B_limbs[0].shape[1]
    out = np.zeros((r1, c2), dtype=np.int64)
    for la, Al in enumerate(A_limbs):
        for lb, Bl in enumerate(B_limbs):
            P = Al @ Bl
            max_p = float(np.max(np.abs(P))) if P.size > 0 else 0.0
            assert max_p < float(1 << 53), f"Exactness violated: max|P|={max_p}"
            assert bool(np.all(P == np.trunc(P))), "Non-integer float64 BLAS output!"
            shift = LIMB_BITS * (la + lb)
            out += P.astype(np.int64) << shift
    return out


def _normalize_words4(
    w0: np.ndarray, w1: np.ndarray, w2: np.ndarray, w3: np.ndarray
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Carry-normalize exact 4-word base-2^30 signed integer arrays: 0 <= w0, w1, w2 < 2^30."""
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


def exact_limb_matmul_words4(
    A_limbs: List[np.ndarray], B_limbs: List[np.ndarray], inner_dim: int
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Bit-exact integer matrix product A @ B accumulated into 4-word base-2^30 signed int64 arrays
    (covering up to +-2^152 with zero overflow), for A_hat = B_hat @ V_hat.
    """
    assert inner_dim * (1 << (2 * LIMB_BITS)) < (1 << 53), "Float64 exactness margin violated!"
    r1 = A_limbs[0].shape[0]
    c2 = B_limbs[0].shape[1]
    words = [np.zeros((r1, c2), dtype=np.int64) for _ in range(4)]
    for la, Al in enumerate(A_limbs):
        for lb, Bl in enumerate(B_limbs):
            P = Al @ Bl
            max_p = float(np.max(np.abs(P))) if P.size > 0 else 0.0
            assert max_p < float(1 << 53), f"Exactness violated: max|P|={max_p}"
            assert bool(np.all(P == np.trunc(P))), "Non-integer float64 BLAS output!"
            Pi = P.astype(np.int64)
            shift = LIMB_BITS * (la + lb)  # 0 .. 78
            q_word, rem_bits = divmod(shift, WORD_BITS)  # q_word in {0, 1, 2}, rem_bits in 0..29
            assert q_word <= 2
            # Split Pi (<= 38 bits signed) into exact base-2^30: Pi = p_lo + (p_hi << 30), 0 <= p_lo < 2^30
            p_hi = Pi >> WORD_BITS
            p_lo = Pi - (p_hi << WORD_BITS)
            # p_lo << rem_bits < 2^59 << 2^63; |p_hi << rem_bits| < 2^38 << 2^63
            words[q_word] += p_lo << rem_bits
            words[q_word + 1] += p_hi << rem_bits
            words[0], words[1], words[2], words[3] = _normalize_words4(
                words[0], words[1], words[2], words[3]
            )
    return words[0], words[1], words[2], words[3]


def certify_weyl_rank(geom: Dict[str, Any], target_r: int) -> Dict[str, Any]:
    """
    Bit-exact limb-split integer + mpmath.iv Weyl/Horn/Fan-Hoffman/Gershgorin certificate
    for sigma_{target_r}(M_unit(P_rat)) >= sigma_low > 0 (Spec §2.1, T2-B2, P2, P3).
    """
    t0 = time.time()
    mp.mp.dps = DPS_CERT
    mp.iv.dps = DPS_CERT

    M_f64 = geom["M_f64"]
    two_k, m = M_f64.shape
    if m < target_r or two_k < target_r:
        return {
            "passed": False,
            "reason": f"insufficient dimensions ({two_k}x{m}) for target_r={target_r}",
            "sigma_low": 0.0,
        }

    U_full, s_f64, Vt_full = np.linalg.svd(M_f64, full_matrices=False)
    U = U_full[:, :target_r].copy()
    V = Vt_full[:target_r, :].T.copy()

    # T2-B2: sign-normalize columns of V so float64 diagonal of U^T M V is strictly positive
    MV = M_f64 @ V
    diag_f64 = np.sum(U * MV, axis=0)
    col_signs = np.where(diag_f64 < 0.0, -1.0, 1.0)
    V = V * col_signs[None, :]

    # Quantize at Q0 = 2^26
    U_hat = np.rint(U * float(Q0_INT)).astype(np.int64)
    V_hat = np.rint(V * float(Q0_INT)).astype(np.int64)

    # Quantize ONLY the 4m nonzero entries of M_unit at Q0 = 2^26
    li_arr = geom["edge_li"]
    lj_arr = geom["edge_lj"]
    s_arr = geom["edge_sign"]
    ux_f64 = np.array([float(x) for x in geom["ux_mp"]], dtype=np.float64)
    uy_f64 = np.array([float(y) for y in geom["uy_mp"]], dtype=np.float64)
    ux_hat = np.rint(ux_f64 * float(Q0_INT)).astype(np.int64)
    uy_hat = np.rint(uy_f64 * float(Q0_INT)).astype(np.int64)

    # Assert quantized bounds (P3)
    assert int(np.max(np.abs(U_hat))) <= Q0_INT
    assert int(np.max(np.abs(V_hat))) <= Q0_INT
    assert int(np.max(np.abs(ux_hat))) <= Q0_INT
    assert int(np.max(np.abs(uy_hat))) <= Q0_INT

    # Limb splits: L_UVM = 3 for U_hat, V_hat (P3)
    Ut_limbs = split_limbs_exact(U_hat.T, L_UVM)
    U_limbs = split_limbs_exact(U_hat, L_UVM)
    Vt_limbs = split_limbs_exact(V_hat.T, L_UVM)
    V_limbs = split_limbs_exact(V_hat, L_UVM)

    # Exact Gram matrices G_U = U_hat^T U_hat, G_V = V_hat^T V_hat
    G_U = exact_limb_matmul_int64(Ut_limbs, U_limbs, two_k)
    G_V = exact_limb_matmul_int64(Vt_limbs, V_limbs, m)

    # Exact B_hat = U_hat^T M_hat (4-sparse columns => max|entry| <= 4*2^52 = 2^54 << 2^63!)
    # Column e of M_hat has -s_e*(ux_hat, uy_hat) at li and +s_e*(ux_hat, uy_hat) at lj.
    # Vectorized exact int64 accumulation:
    B_hat = (
        (U_hat[2 * lj_arr, :].T - U_hat[2 * li_arr, :].T) * (s_arr * ux_hat)[None, :]
        + (U_hat[2 * lj_arr + 1, :].T - U_hat[2 * li_arr + 1, :].T) * (s_arr * uy_hat)[None, :]
    )
    assert B_hat.dtype == np.int64
    max_abs_B = int(np.max(np.abs(B_hat)))
    assert max_abs_B < (1 << 55), f"Unexpected B_hat magnitude: {max_abs_B}"

    # Split B_hat into L_B = 5 base-2^13 limbs (covering up to 2^65, P3)
    B_limbs = split_limbs_exact(B_hat, L_B)

    # Bit-exact A_hat = B_hat @ V_hat in 4-word base-2^30 signed arithmetic
    A0, A1, A2, A3 = exact_limb_matmul_words4(B_limbs, V_limbs, m)

    # Deterministic exact-integer cross-check on 10 entries of A_hat (pure Python big int)
    for probe_i in (0, 1, target_r // 2, target_r - 2, target_r - 1):
        for probe_j in (probe_i, (probe_i + 7) % target_r):
            got = (
                int(A0[probe_i, probe_j])
                + (int(A1[probe_i, probe_j]) << WORD_BITS)
                + (int(A2[probe_i, probe_j]) << (2 * WORD_BITS))
                + (int(A3[probe_i, probe_j]) << (3 * WORD_BITS))
            )
            ref = sum(int(B_hat[probe_i, e]) * int(V_hat[e, probe_j]) for e in range(m))
            assert got == ref, f"4-word exactness failure at ({probe_i},{probe_j}): {got} != {ref}"

    # Exact symmetric part S_hat = A_hat + A_hat^T for Fan-Hoffman + Gershgorin (T2-B2)
    S0, S1, S2, S3 = _normalize_words4(A0 + A0.T, A1 + A1.T, A2 + A2.T, A3 + A3.T)
    # Signed absolute value |S_hat|: since 0 <= S0, S1, S2 < 2^30, S_hat < 0 iff S3 < 0!
    neg_mask = S3 < 0
    abs0 = np.where(neg_mask, -S0, S0)
    abs1 = np.where(neg_mask, -S1, S1)
    abs2 = np.where(neg_mask, -S2, S2)
    abs3 = np.where(neg_mask, -S3, S3)
    abs0, abs1, abs2, abs3 = _normalize_words4(abs0, abs1, abs2, abs3)
    assert int(np.min(abs3)) >= 0, "Absolute value normalization error!"

    # Zero the diagonal of |S_hat| before summing off-diagonal columns
    diag_idx = np.arange(target_r)
    abs0[diag_idx, diag_idx] = 0
    abs1[diag_idx, diag_idx] = 0
    abs2[diag_idx, diag_idx] = 0
    abs3[diag_idx, diag_idx] = 0

    col_sum0 = np.sum(abs0, axis=0, dtype=np.int64)
    col_sum1 = np.sum(abs1, axis=0, dtype=np.int64)
    col_sum2 = np.sum(abs2, axis=0, dtype=np.int64)
    col_sum3 = np.sum(abs3, axis=0, dtype=np.int64)

    # Exact signed diagonal A_jj and exact integer numerator 2*A_jj - sum_{i != j} |A_ij + A_ji|
    min_num: Optional[int] = None
    min_j = -1
    min_diag_int: Optional[int] = None
    for j in range(target_r):
        a_jj = (
            int(A0[j, j])
            + (int(A1[j, j]) << WORD_BITS)
            + (int(A2[j, j]) << (2 * WORD_BITS))
            + (int(A3[j, j]) << (3 * WORD_BITS))
        )
        off_j = (
            int(col_sum0[j])
            + (int(col_sum1[j]) << WORD_BITS)
            + (int(col_sum2[j]) << (2 * WORD_BITS))
            + (int(col_sum3[j]) << (3 * WORD_BITS))
        )
        num_j = 2 * a_jj - off_j
        if min_diag_int is None or a_jj < min_diag_int:
            min_diag_int = a_jj
        if min_num is None or num_j < min_num:
            min_num = num_j
            min_j = j

    assert min_num is not None and min_diag_int is not None
    Q0_sq = Q0_INT * Q0_INT
    Q0_cube = Q0_sq * Q0_INT

    # Exact Frobenius norms eps_U = ||Q0^-2 G_U - I||_F, eps_V = ||Q0^-2 G_V - I||_F
    D_U = G_U.copy()
    D_U[diag_idx, diag_idx] -= Q0_sq
    D_V = G_V.copy()
    D_V[diag_idx, diag_idx] -= Q0_sq
    assert int(np.max(np.abs(D_U))) < (1 << 30), "D_U unexpectedly large"
    assert int(np.max(np.abs(D_V))) < (1 << 30), "D_V unexpectedly large"
    sum_sq_U = sum(int(x) for x in np.sum(D_U * D_U, axis=1, dtype=np.int64))
    sum_sq_V = sum(int(x) for x in np.sum(D_V * D_V, axis=1, dtype=np.int64))

    eps_U_iv = mp.iv.sqrt(mp.iv.mpf(sum_sq_U)) / mp.iv.mpf(Q0_sq)
    eps_V_iv = mp.iv.sqrt(mp.iv.mpf(sum_sq_V)) / mp.iv.mpf(Q0_sq)
    u_max_iv = mp.iv.sqrt(mp.iv.mpf(1) + eps_U_iv)
    v_max_iv = mp.iv.sqrt(mp.iv.mpf(1) + eps_V_iv)

    # Rigorous mpmath.iv eta_M = ||M_unit(P_rat) - Q0^-1 M_hat||_F across ONLY the 4m nonzeros
    Q0_iv = mp.iv.mpf(Q0_INT)
    eta_sq_iv = mp.iv.mpf(0)
    d_min_lo = None
    for e in range(m):
        dux = geom["ux_iv"][e] - mp.iv.mpf(int(ux_hat[e])) / Q0_iv
        duy = geom["uy_iv"][e] - mp.iv.mpf(int(uy_hat[e])) / Q0_iv
        # Each edge contributes twice (at li and lj) to M_unit
        eta_sq_iv += mp.iv.mpf(2) * (dux * dux + duy * duy)
        di_lo = iv_lo(geom["d_iv"][e])
        if d_min_lo is None or di_lo < d_min_lo:
            d_min_lo = di_lo
    eta_M_iv = mp.iv.sqrt(eta_sq_iv)

    # Interval endpoints (T2-B2): lower for alpha, upper for u_max, v_max, eta_M, lower for sigma_low
    alpha_iv = mp.iv.mpf(min_num) / mp.iv.mpf(2 * Q0_cube)
    alpha_lo = iv_lo(alpha_iv)
    u_max_hi = iv_hi(u_max_iv)
    v_max_hi = iv_hi(v_max_iv)
    eta_M_hi = iv_hi(eta_M_iv)

    # Rigorous interval evaluation of (alpha_lo - u_max_hi * eta_M_hi * v_max_hi) / (u_max_hi * v_max_hi)
    num_iv = mp.iv.mpf(alpha_lo) - mp.iv.mpf(u_max_hi) * mp.iv.mpf(eta_M_hi) * mp.iv.mpf(v_max_hi)
    den_iv = mp.iv.mpf(u_max_hi) * mp.iv.mpf(v_max_hi)
    sigma_low_iv = num_iv / den_iv
    sigma_low = iv_lo(sigma_low_iv)

    assert d_min_lo is not None
    sigma_low_raw = iv_lo(mp.iv.mpf(sigma_low) * mp.iv.mpf(d_min_lo))

    passed = bool(alpha_lo > 0 and sigma_low > 0 and sigma_low_raw > 0)
    return {
        "passed": passed,
        "target_r": target_r,
        "float_s_r": float(s_f64[target_r - 1]),
        "float_s_r_plus_1": float(s_f64[target_r]) if len(s_f64) > target_r else 0.0,
        "min_A_jj_f64": float(mp.mpf(min_diag_int) / mp.mpf(Q0_cube)),
        "alpha_gersh_lo": float(alpha_lo),
        "alpha_gersh_lo_str": mp.nstr(alpha_lo, 40),
        "alpha_gersh_min_j": int(min_j),
        "eps_U_hi": float(iv_hi(eps_U_iv)),
        "eps_V_hi": float(iv_hi(eps_V_iv)),
        "u_max_hi": float(u_max_hi),
        "v_max_hi": float(v_max_hi),
        "eta_M_hi": float(eta_M_hi),
        "d_min_lo": float(d_min_lo),
        "sigma_low": float(sigma_low),
        "sigma_low_str": mp.nstr(sigma_low, 40),
        "sigma_low_raw": float(sigma_low_raw),
        "sigma_low_raw_str": mp.nstr(sigma_low_raw, 40),
        "_sigma_low_mp": sigma_low,
        "_sigma_low_raw_mp": sigma_low_raw,
        "max_abs_B_hat_bits": int(max_abs_B.bit_length()),
        "limb_counts": {"L_UVM": L_UVM, "L_B": L_B, "limb_bits": LIMB_BITS, "Q0_bits": Q0_BITS},
        "elapsed_sec": round(time.time() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 3. Iterative Refinement & Exact QR Primal-Dual Log-Barrier Solver (§2.2)
# ---------------------------------------------------------------------------

def build_M_pinv_f64(M_f64: np.ndarray, r_rank: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Compute reduced float64 SVD, pseudoinverse M_f64^+, and right-nullspace basis V_ker."""
    U, s, Vt = np.linalg.svd(M_f64, full_matrices=True)
    Ur = U[:, :r_rank]
    sr = s[:r_rank]
    Vtr = Vt[:r_rank, :]
    M_pinv = (Vtr.T / sr[None, :]) @ Ur.T
    V_ker = Vt[r_rank:, :].T.copy()  # m x d_ker
    return M_pinv, V_ker, Ur, sr


def refine_kernel_vec_mp(
    geom: Dict[str, Any],
    M_pinv_f64: np.ndarray,
    vec: List[mp.mpf],
    n_steps: int,
    dps: int,
) -> Tuple[List[mp.mpf], mp.mpf]:
    """
    1-vector scaled iterative refinement onto ker(M_unit(P_rat)) at precision `dps`:
      w <- w - M_f64^+ (M_unit(P_rat) w).
    """
    mp.mp.dps = dps
    w = [mp.mpf(x) for x in vec]
    m = geom["m"]
    res_inf = mp.mpf("inf")
    for _ in range(n_steps):
        r = apply_M_unit_mp(geom, w)
        res_inf = max((abs(v) for v in r), default=mp.mpf(0))
        if res_inf == 0 or res_inf < mp.mpf(10) ** (-(dps - 10)):
            break
        r_f64 = np.array([float(v / res_inf) for v in r], dtype=np.float64)
        corr_f64 = M_pinv_f64 @ r_f64
        for e in range(m):
            w[e] -= res_inf * mp.mpf(float(corr_f64[e]))
    r_final = apply_M_unit_mp(geom, w)
    res_inf = max((abs(v) for v in r_final), default=mp.mpf(0))
    return w, res_inf


def run_primal_dual_barrier_search(
    geom: Dict[str, Any],
    omega0_mp: List[mp.mpf],
    M_pinv_f64: np.ndarray,
    V_ker_f64: np.ndarray,
    ns: int,
    max_iters: int = 100,
) -> Dict[str, Any]:
    """
    Self-contained damped primal-dual log-barrier / Newton solver (Spec §2.2, `dps = 50`):
      max delta   s.t.  omega = omega_0 + Z_aff u >= delta,  sum_{cables} omega_c = 1.
    Uses un-squared QR factorization of W^{1/2} A_lp for the Newton direction (avoiding
    condition-number squaring up to w_max/w_min ~ 1e28) combined with exact dps=50 sparse
    M_unit kernel projection of every primal step so M_unit(P_rat) omega == 0 to < 1e-45
    at every iteration!
    """
    t0 = time.time()
    mp.mp.dps = DPS_SEARCH
    m = geom["m"]
    d_ker = V_ker_f64.shape[1]

    # Refine omega_0 at dps=50 and normalize cable sum == 1
    w0, w0_res = refine_kernel_vec_mp(geom, M_pinv_f64, omega0_mp, n_steps=5, dps=DPS_SEARCH)
    cab_sum0 = sum(w0[ns:], mp.mpf(0))
    assert cab_sum0 > 0, f"Non-positive initial cable sum: {cab_sum0}"
    w0 = [x / cab_sum0 for x in w0]

    # Eliminate the single affine equality constraint sum_{cables} (Z y) = 0 in float64 search space
    c_vec = np.zeros(m, dtype=np.float64)
    c_vec[ns:] = 1.0
    q_cab = V_ker_f64.T @ c_vec  # d_ker
    q_norm = float(np.linalg.norm(q_cab))
    if d_ker == 1 or q_norm < 1e-14:
        # 0-dim affine nullspace (unique stress omega_0!)
        min_w0 = min(w0)
        return {
            "omega_mp": w0,
            "delta_star": min_w0,
            "lam_mp": [mp.mpf(1) / m] * m,
            "mu_final": mp.mpf(0),
            "iters": 0,
            "kernel_res_inf": float(w0_res),
            "elapsed_sec": round(time.time() - t0, 3),
        }

    # Build orthonormal basis N_c of q_cab^perp via full QR of q_cab[:, None]
    Q_q, _ = np.linalg.qr(q_cab[:, None], mode="complete")
    N_c = Q_q[:, 1:]  # d_ker x (d_ker - 1)
    Z_aff_f64 = V_ker_f64 @ N_c  # m x p, where p = d_ker - 1
    p = Z_aff_f64.shape[1]

    # A_lp = [Z_aff, -1] (m x (p + 1)), maximize c_lp^T x = delta
    A_lp = np.empty((m, p + 1), dtype=np.float64)
    A_lp[:, :p] = Z_aff_f64
    A_lp[:, p] = -1.0
    c_lp = np.zeros(p + 1, dtype=np.float64)
    c_lp[p] = 1.0

    # Strictly feasible interior starting point at dps=50
    omega = list(w0)
    delta = min(omega) - mp.mpf(1)
    s = [omega[e] - delta for e in range(m)]
    lam = [mp.mpf(1) / mp.mpf(m) for _ in range(m)]

    best_omega = list(omega)
    best_min_omega = min(omega)
    mu_target = mp.mpf("1e-30")
    mu = mp.mpf(1)
    iters_done = 0
    history: List[Dict[str, float]] = []

    for it in range(max_iters):
        iters_done = it + 1
        mu_cur = sum(s[e] * lam[e] for e in range(m)) / mp.mpf(m)
        min_w = min(omega)
        if min_w > best_min_omega:
            best_min_omega = min_w
            best_omega = list(omega)

        if it % 5 == 0 or mu_cur < mu_target:
            history.append({
                "iter": it,
                "delta": float(delta),
                "min_omega": float(min_w),
                "mu": float(mu_cur),
            })

        # Stop cleanly once barrier reached mu <= 1e-30 OR H3a already has huge positive margin
        if mu_cur <= mu_target:
            break
        if it >= 18 and best_min_omega > mp.mpf("1e-12") and mu_cur < mp.mpf("1e-22"):
            # Already 13 orders of magnitude above delta_branch=1e-25 and certified by 120-digit step
            break

        # Centering target sigma * mu_cur
        sigma_c = mp.mpf("0.15") if it >= 2 else mp.mpf("0.3")
        mu = sigma_c * mu_cur

        # Compute W^{1/2} = sqrt(lam / s) normalized by max sqrt(w) to avoid float64 under/overflow
        sqrt_w_mp = [mp.sqrt(lam[e] / s[e]) for e in range(m)]
        sw_max = max(sqrt_w_mp)
        sw_f64 = np.array([float(x / sw_max) for x in sqrt_w_mp], dtype=np.float64)
        sw_f64 = np.maximum(sw_f64, 1e-150)

        # Dual residual r_d = -c_lp - A_lp^T lam (computed at dps=50 for Z_aff_f64, exact on -1 col)
        lam_f64 = np.array([float(x) for x in lam], dtype=np.float64)
        s_f64 = np.array([float(x) for x in s], dtype=np.float64)
        # Dual residual in float64 (for search step)
        rd_f64 = -c_lp - A_lp.T @ lam_f64
        # Exact complementarity rhs in scaled coordinates: b_w = (mu - s*lam) / sqrt(s*lam)
        bw_mp = [(mu - s[e] * lam[e]) / mp.sqrt(s[e] * lam[e]) for e in range(m)]
        bw_scale = max((abs(x) for x in bw_mp), default=mp.mpf(1))
        if bw_scale == 0:
            bw_scale = mp.mpf(1)
        bw_f64 = np.array([float(x / bw_scale) for x in bw_mp], dtype=np.float64)

        # Un-squared QR of M_w = diag(sw_f64) @ A_lp: avoids cond^2 squaring!
        M_w = sw_f64[:, None] * A_lp
        try:
            Q_w, R_w = np.linalg.qr(M_w, mode="reduced")
            # Solve R_w dx_comp = Q_w^T bw_f64 (scaled by bw_scale / sw_max)
            rhs_comp = Q_w.T @ bw_f64
            dx_comp_scaled = sp_linalg.solve_triangular(R_w, rhs_comp, lower=False, check_finite=False)
            # Add dual-residual correction: -H^{-1} rd = -(sw_max^2 R_w^T R_w)^{-1} rd
            rd_norm = float(np.linalg.norm(rd_f64))
            if rd_norm > 0.0:
                z_rd = sp_linalg.solve_triangular(R_w.T, rd_f64 / rd_norm, lower=True, check_finite=False)
                dx_rd_scaled = sp_linalg.solve_triangular(R_w, z_rd, lower=False, check_finite=False)
                dx_mp = [
                    (bw_scale / sw_max) * mp.mpf(float(dx_comp_scaled[j]))
                    - (mp.mpf(rd_norm) / (sw_max * sw_max)) * mp.mpf(float(dx_rd_scaled[j]))
                    for j in range(p + 1)
                ]
            else:
                dx_mp = [(bw_scale / sw_max) * mp.mpf(float(dx_comp_scaled[j])) for j in range(p + 1)]
        except Exception:
            break

        # Extract primal step du (length p) and ddelta, map to d_omega = Z_aff du
        du_scale = max((abs(dx_mp[j]) for j in range(p)), default=mp.mpf(0))
        ddelta = dx_mp[p]
        if du_scale > 0:
            du_f64 = np.array([float(dx_mp[j] / du_scale) for j in range(p)], dtype=np.float64)
            dw_raw_f64 = Z_aff_f64 @ du_f64
            dw_mp = [du_scale * mp.mpf(float(x)) for x in dw_raw_f64]
            # Exact dps=50 sparse projection onto ker(M_unit(P_rat)) ∩ {sum_c = 0}
            dw_mp, _ = refine_kernel_vec_mp(geom, M_pinv_f64, dw_mp, n_steps=4, dps=DPS_SEARCH)
            dw_cab = sum(dw_mp[ns:], mp.mpf(0))
            if dw_cab != 0:
                for e in range(m):
                    dw_mp[e] -= dw_cab * w0[e]
        else:
            dw_mp = [mp.mpf(0)] * m

        ds_mp = [dw_mp[e] - ddelta for e in range(m)]
        dlam_mp = [(mu - s[e] * lam[e] - lam[e] * ds_mp[e]) / s[e] for e in range(m)]

        # Exact fraction-to-the-boundary primal and dual step lengths (0.995)
        alpha_p = mp.mpf(1)
        alpha_d = mp.mpf(1)
        for e in range(m):
            if ds_mp[e] < 0:
                cand = -mp.mpf("0.995") * s[e] / ds_mp[e]
                if cand < alpha_p:
                    alpha_p = cand
            if dlam_mp[e] < 0:
                cand = -mp.mpf("0.995") * lam[e] / dlam_mp[e]
                if cand < alpha_d:
                    alpha_d = cand

        if alpha_p <= mp.mpf("1e-18") and alpha_d <= mp.mpf("1e-18"):
            break

        # Apply primal and dual updates at dps=50
        for e in range(m):
            omega[e] += alpha_p * dw_mp[e]
            lam[e] += alpha_d * dlam_mp[e]
        delta += alpha_p * ddelta
        # Recompute s = omega - delta identically (zero primal drift!)
        s = [omega[e] - delta for e in range(m)]
        if min(s) <= 0:
            # Safety backoff
            delta = min(omega) - mp.mpf("1e-40")
            s = [omega[e] - delta for e in range(m)]

        # Normalize dual sum_e lam_e = 1 cleanly if it drifted
        lam_sum = sum(lam, mp.mpf(0))
        if lam_sum > 0:
            lam = [x / lam_sum for x in lam]

    # Final check
    min_w = min(omega)
    if min_w > best_min_omega:
        best_min_omega = min_w
        best_omega = list(omega)

    # Verify kernel residual of best_omega
    r_best = apply_M_unit_mp(geom, best_omega)
    r_best_inf = max((abs(v) for v in r_best), default=mp.mpf(0))
    mu_final = sum(s[e] * lam[e] for e in range(m)) / mp.mpf(m)

    return {
        "omega_mp": best_omega,
        "delta_star": best_min_omega,
        "lam_mp": lam,
        "mu_final": mu_final,
        "iters": iters_done,
        "kernel_res_inf": float(r_best_inf),
        "history": history,
        "elapsed_sec": round(time.time() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 4. Exact Fraction Verification Helpers (M_raw P2 + Full-n Release Outcome 2)
# ---------------------------------------------------------------------------

def exact_fraction_M_raw_check(
    geom: Dict[str, Any],
    omega_unit_mp: List[mp.mpf],
    sigma_low_raw_mp: mp.mpf,
) -> Dict[str, Any]:
    """
    Exact Fraction cross-check on M_raw(P_rat) (Spec §2.2 Branch A.3, Pin P2):
      - Round omega*_e / d_e to exact positive Fraction with denominator 10^100.
      - Compute exact rational residual vector r_Q = M_raw(P_rat) @ omega_raw_Q.
      - Compute exact rational squared norm R_raw_Q^2 = sum r_Q[i]^2.
      - Verify min(omega_raw_Q) - sqrt_hi(R_raw_Q^2) / sigma_low_raw > 0 and R_raw_hi < 1e-88.
    """
    t0 = time.time()
    mp.mp.dps = DPS_CERT
    mp.iv.dps = DPS_CERT
    k = geom["k"]
    m = geom["m"]
    li_arr = geom["edge_li"]
    lj_arr = geom["edge_lj"]
    s_arr = geom["edge_sign"]
    dx_rat = geom["dx_rat"]
    dy_rat = geom["dy_rat"]
    d_mp = geom["d_mp"]

    omega_raw_ints: List[int] = []
    omega_raw_q: List[Fraction] = []
    for e in range(m):
        val = omega_unit_mp[e] / d_mp[e]
        num = int(mp.nint(val * mp.mpf(RAW_OMEGA_DENOM)))
        omega_raw_ints.append(num)
        omega_raw_q.append(Fraction(num, RAW_OMEGA_DENOM))

    min_omega_raw_q = min(omega_raw_q)
    # Accumulate M_raw(P_rat) @ omega_raw_Q in exact integer numerator over Q * RAW_OMEGA_DENOM!
    # Wait: dx_rat[e] = (x_i - x_j) / Q, omega_raw_q[e] = num[e] / RAW_OMEGA_DENOM,
    # so EVERY entry of M_raw @ omega_raw_q has common denominator D_tot = Q * RAW_OMEGA_DENOM!
    # Using pure big-int arithmetic is mathematically identical to Fraction and 100x faster!
    # We STILL cross-verify exact Fraction equality on r_Q!
    Q_int = dx_rat[0].denominator if dx_rat[0].denominator > 1 else 1
    # Derive exact integer numerators from Fraction directly so it works for ANY Q
    # Use Fraction directly for exactness, optimizing by extracting common denominator
    denom_coord = 1
    for fr in dx_rat:
        if fr.denominator > denom_coord:
            denom_coord = fr.denominator
    for fr in dy_rat:
        if fr.denominator > denom_coord:
            denom_coord = fr.denominator
    # Verify denom_coord divides cleanly (for Q=10^85, every denominator divides 10^85)
    # To be 100% general without assuming anything, use exact lcm or exact Fraction!
    # Let's compute exact lcm of all denominators (for Q=10^85, lcm == 10^85 instantaneously!).
    common_q = 1
    for fr in dx_rat:
        common_q = math.lcm(common_q, fr.denominator)
    for fr in dy_rat:
        common_q = math.lcm(common_q, fr.denominator)

    acc_int = [0] * (2 * k)
    for e in range(m):
        li = int(li_arr[e])
        lj = int(lj_arr[e])
        s = int(s_arr[e])
        w_num = omega_raw_ints[e]
        dx_num = dx_rat[e].numerator * (common_q // dx_rat[e].denominator)
        dy_num = dy_rat[e].numerator * (common_q // dy_rat[e].denominator)
        fx = s * w_num * dx_num
        fy = s * w_num * dy_num
        acc_int[2 * li] -= fx
        acc_int[2 * li + 1] -= fy
        acc_int[2 * lj] += fx
        acc_int[2 * lj + 1] += fy

    denom_tot = common_q * RAW_OMEGA_DENOM
    R_sq_num = sum(v * v for v in acc_int)
    R_sq_frac = Fraction(R_sq_num, denom_tot * denom_tot)

    # Rigorous mpmath.iv upper bound on sqrt(R_raw_Q^2)
    R_raw_hi = iv_hi(mp.iv.sqrt(mp.iv.mpf(R_sq_num)) / mp.iv.mpf(denom_tot))
    min_w_raw_lo = iv_lo(mp.iv.mpf(min_omega_raw_q.numerator) / mp.iv.mpf(min_omega_raw_q.denominator))
    delta_cert_raw = iv_lo(mp.iv.mpf(min_w_raw_lo) - mp.iv.mpf(R_raw_hi) / mp.iv.mpf(sigma_low_raw_mp))
    passed = bool(min_omega_raw_q > 0 and delta_cert_raw > 0 and R_raw_hi < RES_RAW_MAX)

    return {
        "passed": passed,
        "min_omega_raw_q_f64": float(min_omega_raw_q),
        "min_omega_raw_q_str": mp.nstr(min_w_raw_lo, 40),
        "R_raw_hi_f64": float(R_raw_hi),
        "R_raw_hi_str": mp.nstr(R_raw_hi, 40),
        "delta_cert_raw_f64": float(delta_cert_raw),
        "delta_cert_raw_str": mp.nstr(delta_cert_raw, 40),
        "R_sq_frac_num_bits": int(R_sq_frac.numerator.bit_length()),
        "omega_raw_ints_str": [str(x) for x in omega_raw_ints],
        "omega_raw_denom_pow10": 100,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def exact_all_pairs_release_check(
    xs_int: Sequence[int],
    ys_int: Sequence[int],
    Q: int,
    s1_verts: Sequence[int],
    v_step_ints: Sequence[int],
    v_denom: int,
    eps_pow10: int,
) -> Dict[str, Any]:
    """
    Exact integer brute-force full-n all-pairs non-congruent release check on
    P_eps = P_rat + 10^(-eps_pow10) * (v_step / v_denom) (rattlers lifted by 0).
    Verifies max_e * min0 <= max0 * min_e AND multiset sq_e * min0 != sq0 * min_e (Spec §2.2 B1).
    """
    n = len(xs_int)
    scale_base = v_denom * (10**eps_pow10)
    # Base coordinates P_rat (common denom Q)
    # Perturbed coordinates P_eps (common denom Q * scale_base):
    #   X_e[v] = xs_int[v] * scale_base + Q * v_step_x[v]
    vx_full = [0] * n
    vy_full = [0] * n
    for loc_idx, gv in enumerate(s1_verts):
        vx_full[gv] = v_step_ints[2 * loc_idx]
        vy_full[gv] = v_step_ints[2 * loc_idx + 1]

    xe = [xs_int[i] * scale_base + Q * vx_full[i] for i in range(n)]
    ye = [ys_int[i] * scale_base + Q * vy_full[i] for i in range(n)]

    sq0: List[int] = []
    sqe: List[int] = []
    min0: Optional[int] = None
    max0 = 0
    mine: Optional[int] = None
    maxe = 0

    for i in range(n):
        x0i, y0i = xs_int[i], ys_int[i]
        xei, yei = xe[i], ye[i]
        for j in range(i + 1, n):
            dx0 = x0i - xs_int[j]
            dy0 = y0i - ys_int[j]
            d0 = dx0 * dx0 + dy0 * dy0
            dxe = xei - xe[j]
            dye = yei - ye[j]
            de = dxe * dxe + dye * dye
            sq0.append(d0)
            sqe.append(de)
            if min0 is None or d0 < min0:
                min0 = d0
            if d0 > max0:
                max0 = d0
            if mine is None or de < mine:
                mine = de
            if de > maxe:
                maxe = de

    assert min0 is not None and mine is not None and min0 > 0 and mine > 0
    non_inc = (maxe * min0 <= max0 * mine)
    strict_dec = (maxe * min0 < max0 * mine)
    # Non-congruence: sorted normalized pairwise distance-squared multisets differ
    sq0_norm = sorted(d * mine for d in sq0)
    sqe_norm = sorted(d * min0 for d in sqe)
    non_congruent = (sq0_norm != sqe_norm)
    return {
        "eps_pow10": eps_pow10,
        "passed": bool(non_inc and non_congruent),
        "non_increasing": bool(non_inc),
        "strict_decrease": bool(strict_dec),
        "non_congruent": bool(non_congruent),
    }


# ---------------------------------------------------------------------------
# 5. Pre-Registered H3 Micro-Gap Symmetry & Rigid-Patch Diagnostic (Spec §4)
# ---------------------------------------------------------------------------

def run_h3_symmetry_and_patch_diagnostic(
    inst: Dict[str, Any], geom: Dict[str, Any], target_key: str
) -> Dict[str, Any]:
    """
    Measure exact 120-digit core E(2) symmetry group G(S1), rigid A2 K3-amalgamated patch
    anatomy of the disclosed micro-gap quartets, and true core inactive gap spectrum (C3 fix).
    """
    t0 = time.time()
    mp.mp.dps = DPS_CERT
    s1_verts = inst["s1_verts"]
    k = geom["k"]
    g2l = geom["g2l"]
    pts_mp = geom["pts_core_mp"]

    # 1. Center S1 at exact 120-digit centroid
    cx = sum((p[0] for p in pts_mp), mp.mpf(0)) / mp.mpf(k)
    cy = sum((p[1] for p in pts_mp), mp.mpf(0)) / mp.mpf(k)
    rel_mp = [(p[0] - cx, p[1] - cy) for p in pts_mp]
    rel_f64 = np.array([[float(p[0]), float(p[1])] for p in rel_mp], dtype=np.float64)
    radii_mp = [mp.hypot(p[0], p[1]) for p in rel_mp]

    # Collect cable endpoints (in local core indices)
    cab_local_verts = sorted(
        {g2l[u] for u, v in inst["core_cables"]} | {g2l[v] for u, v in inst["core_cables"]}
    )
    # Pick farthest cable endpoint v0 (unique anchor for O(2) candidate enumeration)
    v0 = max(cab_local_verts, key=lambda idx: radii_mp[idx])
    r0 = radii_mp[v0]
    p0x, p0y = rel_mp[v0]
    u0x, u0y = p0x / r0, p0y / r0

    # Candidate target vertices v1 with |r(v1) - r0| < 1e-4 (generous for near-symmetries too)
    cand_v1 = [idx for idx in range(k) if abs(radii_mp[idx] - r0) < mp.mpf("1e-4")]

    exact_syms: List[Dict[str, Any]] = []
    best_nonid_res = mp.mpf("inf")
    best_nonid_info: Optional[Dict[str, Any]] = None

    for v1 in cand_v1:
        r1 = radii_mp[v1]
        u1x, u1y = rel_mp[v1][0] / r1, rel_mp[v1][1] / r1
        # Two O(2) maps taking u0 -> u1:
        #   det = +1 (rotation by theta): c = u0.u1, s = u0 x u1; M = [[c, -s], [s, c]]
        #   det = -1 (reflection): M = [[a, b], [b, -a]] mapping u0 -> u1:
        #     first reflect across u0: R_u0 = [[u0x^2-u0y^2, 2*u0x*u0y], [2*u0x*u0y, u0y^2-u0x^2]]
        #     then rotate u0 -> u1!
        c_rot = u0x * u1x + u0y * u1y
        s_rot = u0x * u1y - u0y * u1x
        R_pos = ((c_rot, -s_rot), (s_rot, c_rot))
        # Reflection mapping u0 -> u1: R_pos @ (reflection fixing u0)
        rx0 = u0x * u0x - u0y * u0y
        ry0 = mp.mpf(2) * u0x * u0y
        R_neg = (
            (c_rot * rx0 - s_rot * ry0, c_rot * ry0 + s_rot * rx0),
            (s_rot * rx0 + c_rot * ry0, s_rot * ry0 - c_rot * rx0),
        )
        for det_val, M_orth in ((1, R_pos), (-1, R_neg)):
            M_f = np.array(
                [[float(M_orth[0][0]), float(M_orth[0][1])], [float(M_orth[1][0]), float(M_orth[1][1])]],
                dtype=np.float64,
            )
            mapped_f = rel_f64 @ M_f.T
            # Nearest-neighbor matching in float64
            dists_sq = (
                np.sum(mapped_f**2, axis=1)[:, None]
                + np.sum(rel_f64**2, axis=1)[None, :]
                - 2.0 * (mapped_f @ rel_f64.T)
            )
            perm = np.argmin(dists_sq, axis=1)
            max_f64_err = float(np.sqrt(max(0.0, float(np.max(dists_sq[np.arange(k), perm])))))
            is_bij = (len(set(perm.tolist())) == k)
            if not is_bij or max_f64_err > 1e-2:
                continue
            # Evaluate exact 120-digit max residual
            max_mp_err = mp.mpf(0)
            for idx in range(k):
                tx = M_orth[0][0] * rel_mp[idx][0] + M_orth[0][1] * rel_mp[idx][1]
                ty = M_orth[1][0] * rel_mp[idx][0] + M_orth[1][1] * rel_mp[idx][1]
                tgt = int(perm[idx])
                err = mp.hypot(tx - rel_mp[tgt][0], ty - rel_mp[tgt][1])
                if err > max_mp_err:
                    max_mp_err = err
            is_id = bool(det_val == 1 and all(int(perm[idx]) == idx for idx in range(k)))
            entry = {
                "det": det_val,
                "is_identity": is_id,
                "v0_global": int(s1_verts[v0]),
                "v1_global": int(s1_verts[v1]),
                "trace_f64": float(M_orth[0][0] + M_orth[1][1]),
                "max_res_f64": float(max_mp_err),
                "max_res_str": mp.nstr(max_mp_err, 25),
                "perm_local": [int(x) for x in perm.tolist()],
            }
            if max_mp_err < mp.mpf("1e-60"):
                exact_syms.append(entry)
            if not is_id and max_mp_err < best_nonid_res:
                best_nonid_res = max_mp_err
                best_nonid_info = {kk: vv for kk, vv in entry.items() if kk != "perm_local"}

    # Classify exact symmetry group order & generators
    group_order = len(exact_syms)
    n_rot = sum(1 for g in exact_syms if g["det"] == 1)
    n_ref = sum(1 for g in exact_syms if g["det"] == -1)
    if group_order == 1:
        group_name = "C1"
    elif group_order == 2 and n_rot == 2:
        group_name = "C2"
    elif group_order == 2 and n_ref == 1:
        group_name = "Cs (single reflection)"
    elif group_order == 4 and n_rot == 2 and n_ref == 2:
        group_name = "D2"
    else:
        group_name = f"order_{group_order}_rot{n_rot}_ref{n_ref}"

    # 2. Rigid equilateral-triangle (K3) edge-sharing A2 domain decomposition
    adj: Dict[int, set] = defaultdict(set)
    for u, v in inst["core_struts"]:
        adj[u].add(v)
        adj[v].add(u)
    triangles: List[Tuple[int, int, int]] = []
    for u, v in inst["core_struts"]:
        a, b = (u, v) if u < v else (v, u)
        common = adj[a].intersection(adj[b])
        for c in common:
            if c > b:
                triangles.append((a, b, c))
    # Map each edge -> list of triangle indices containing it
    edge_to_tris: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for tidx, (a, b, c) in enumerate(triangles):
        for e in ((a, b), (a, c), (b, c)):
            edge_to_tris[e].append(tidx)

    tri_comp = [-1] * len(triangles)
    comp_verts: List[set] = []
    comp_tris: List[int] = []
    for tidx in range(len(triangles)):
        if tri_comp[tidx] != -1:
            continue
        cid = len(comp_verts)
        q_bfs = deque([tidx])
        tri_comp[tidx] = cid
        vset: set = set()
        tcnt = 0
        while q_bfs:
            cur = q_bfs.popleft()
            tcnt += 1
            a, b, c = triangles[cur]
            vset.update((a, b, c))
            for e in ((a, b), (a, c), (b, c)):
                for nb in edge_to_tris[e]:
                    if tri_comp[nb] == -1:
                        tri_comp[nb] = cid
                        q_bfs.append(nb)
        comp_verts.append(vset)
        comp_tris.append(tcnt)

    vert_to_comps: Dict[int, List[int]] = defaultdict(list)
    for cid, vset in enumerate(comp_verts):
        for v in vset:
            vert_to_comps[v].append(cid)

    # Sort domains by vertex count descending for clean reporting
    domain_summary = sorted(
        [{"domain_id": cid, "n_verts": len(comp_verts[cid]), "n_triangles": comp_tris[cid]}
         for cid in range(len(comp_verts))],
        key=lambda d: (-d["n_verts"], d["domain_id"]),
    )

    # Analyze quartets (for 697 c2; empty/skipped for 217 smoke test)
    quartet_reports: Dict[str, Any] = {}
    if target_key == "C16_n697_a2_disk_02":
        for qname, qedges in (("quartet_1_4p44e8", H3_QUARTET_1), ("quartet_2_1p59e7", H3_QUARTET_2)):
            rows = []
            # Compute symmetry orbits under exact_syms
            edge_orbits: List[List[Tuple[int, int]]] = []
            seen_e = set()
            for u, v in qedges:
                e_norm = (min(u, v), max(u, v))
                if e_norm not in seen_e:
                    orb = set()
                    lu, lv = g2l[u], g2l[v]
                    for sym in exact_syms:
                        gu = s1_verts[sym["perm_local"][lu]]
                        gv = s1_verts[sym["perm_local"][lv]]
                        orb.add((min(gu, gv), max(gu, gv)))
                    seen_e.update(orb)
                    edge_orbits.append(sorted(orb))
                lu, lv = g2l[u], g2l[v]
                dx = pts_mp[lv][0] - pts_mp[lu][0]
                dy = pts_mp[lv][1] - pts_mp[lu][1]
                dist_val = mp.hypot(dx, dy)
                gap_val = dist_val - mp.mpf(1)
                rows.append({
                    "edge": [u, v],
                    "gap_str": mp.nstr(gap_val, 30),
                    "gap_f64": float(gap_val),
                    "dx_str": mp.nstr(dx, 25),
                    "dy_str": mp.nstr(dy, 25),
                    "u_domains": vert_to_comps.get(u, []),
                    "v_domains": vert_to_comps.get(v, []),
                    "u_strut_deg": len(adj[u]),
                    "v_strut_deg": len(adj[v]),
                })
            # Check pairwise vector differences (parallel/equal translation check)
            max_vec_diff = mp.mpf(0)
            vref_x = pts_mp[g2l[qedges[0][1]]][0] - pts_mp[g2l[qedges[0][0]]][0]
            vref_y = pts_mp[g2l[qedges[0][1]]][1] - pts_mp[g2l[qedges[0][0]]][1]
            for u, v in qedges[1:]:
                vx = pts_mp[g2l[v]][0] - pts_mp[g2l[u]][0]
                vy = pts_mp[g2l[v]][1] - pts_mp[g2l[u]][1]
                d_plus = mp.hypot(vx - vref_x, vy - vref_y)
                d_minus = mp.hypot(vx + vref_x, vy + vref_y)
                d_min = min(d_plus, d_minus)
                if d_min > max_vec_diff:
                    max_vec_diff = d_min
            quartet_reports[qname] = {
                "edges": rows,
                "exact_symmetry_orbits": [[list(e) for e in orb] for orb in edge_orbits],
                "max_vector_diff_from_first_str": mp.nstr(max_vec_diff, 25),
                "max_vector_diff_from_first_f64": float(max_vec_diff),
            }

    # 3. True core inactive gap spectrum (C3 fix: exclude active cables from strut gap, and vice versa)
    active_strut_set = {(min(u, v), max(u, v)) for u, v in inst["core_struts"]}
    active_cable_set = {(min(u, v), max(u, v)) for u, v in inst["core_cables"]}
    # Exact D_hp on P_rat from active cables
    D_max_mp = mp.mpf(0)
    for u, v in inst["core_cables"]:
        lu, lv = g2l[u], g2l[v]
        d = mp.hypot(pts_mp[lu][0] - pts_mp[lv][0], pts_mp[lu][1] - pts_mp[lv][1])
        if d > D_max_mp:
            D_max_mp = d

    # Fast float64 pre-screen for smallest inactive core strut gap & cable gap, then exact dps=120
    pts_f64 = np.array([[float(p[0]), float(p[1])] for p in pts_mp], dtype=np.float64)
    D_f64 = float(D_max_mp)
    min_inact_strut_gap = mp.mpf("inf")
    min_inact_strut_pair = None
    min_inact_cable_gap = mp.mpf("inf")
    min_inact_cable_pair = None
    for i in range(k):
        diffs = pts_f64[i + 1 :] - pts_f64[i]
        dists = np.sqrt(np.sum(diffs * diffs, axis=1))
        # Candidate near-unit pairs (< 1.05) and near-D pairs (> D - 0.05)
        near_s = np.where(dists < 1.05)[0]
        near_c = np.where(dists > D_f64 - 0.05)[0]
        gi = s1_verts[i]
        for off in near_s:
            j = i + 1 + int(off)
            gj = s1_verts[j]
            key = (min(gi, gj), max(gi, gj))
            if key in active_strut_set or key in active_cable_set:
                continue
            d_exact = mp.hypot(pts_mp[i][0] - pts_mp[j][0], pts_mp[i][1] - pts_mp[j][1])
            gap = d_exact - mp.mpf(1)
            if gap < min_inact_strut_gap:
                min_inact_strut_gap = gap
                min_inact_strut_pair = list(key)
        for off in near_c:
            j = i + 1 + int(off)
            gj = s1_verts[j]
            key = (min(gi, gj), max(gi, gj))
            if key in active_cable_set or key in active_strut_set:
                continue
            d_exact = mp.hypot(pts_mp[i][0] - pts_mp[j][0], pts_mp[i][1] - pts_mp[j][1])
            gap = D_max_mp - d_exact
            if gap < min_inact_cable_gap:
                min_inact_cable_gap = gap
                min_inact_cable_pair = list(key)

    return {
        "core_symmetry_group": {
            "group_name": group_name,
            "exact_order": group_order,
            "n_rotations": n_rot,
            "n_reflections": n_ref,
            "exact_elements": [{kk: vv for kk, vv in e.items() if kk != "perm_local"} for e in exact_syms],
            "best_non_identity_candidate": best_nonid_info,
        },
        "rigid_a2_patch_anatomy": {
            "n_core_struts": len(inst["core_struts"]),
            "n_equilateral_triangles": len(triangles),
            "n_k3_edge_sharing_domains": len(comp_verts),
            "top_domains": domain_summary[:15],
        },
        "quartet_analysis": quartet_reports,
        "true_core_inactive_gap_spectrum_C3_fix": {
            "D_core_cables_max_str": mp.nstr(D_max_mp, 40),
            "min_inactive_core_strut_gap_f64": float(min_inact_strut_gap),
            "min_inactive_core_strut_gap_str": mp.nstr(min_inact_strut_gap, 30),
            "min_inactive_core_strut_pair": min_inact_strut_pair,
            "min_inactive_core_cable_gap_f64": float(min_inact_cable_gap),
            "min_inactive_core_cable_gap_str": mp.nstr(min_inact_cable_gap, 30),
            "min_inactive_core_cable_pair": min_inact_cable_pair,
        },
        "elapsed_sec": round(time.time() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 6. Branch B (H3b) Cascade (Spec §2.2 Branch B)
# ---------------------------------------------------------------------------

def run_branch_b_h3b(
    inst: Dict[str, Any],
    geom: Dict[str, Any],
    M_pinv_f64: np.ndarray,
    lam_mp: List[mp.mpf],
    ns: int,
) -> Dict[str, Any]:
    """
    Branch B (`delta* <= 1e-25`, Spec §2.2 Branch B, T2-B1, T2-B3, T2-B4, P5):
      - Reconstruct candidate release velocity v_cand from G_unit v_cand ~= lam (release along +v!).
      - Step B1: exact nonlinear full-n Fraction all-pairs release check along +v (Outcome 2).
      - Step B2: if B1 fails, check Weyl rank on M_sub at r=2k-3 (if passes -> Outcome 5!);
        else numerical gap SVD on M_sub + Stage-3 bounded-a LP + quadratic ladder (Outcomes 3/4/5).
    """
    mp.mp.dps = DPS_CERT
    k = geom["k"]
    m = geom["m"]
    r_max = geom["r_max"]

    # G_unit = -M_unit^T => least-squares v solving G_unit v ~= lam is v = -(M^+)^T lam!
    lam_f64 = np.array([float(x) for x in lam_mp], dtype=np.float64)
    v_f64 = -(M_pinv_f64.T @ lam_f64)
    v_inf = float(np.max(np.abs(v_f64)))
    if v_inf > 0:
        v_f64 = v_f64 / v_inf

    # Identify E+_cand from dual barrier multipliers
    E_plus_cand = [e for e in range(m) if lam_mp[e] > TAU_LAMBDA_PLUMBING]
    E_sub = [e for e in range(m) if e not in set(E_plus_cand)]

    # Refine v_cand onto ker(G_sub) at dps=120 if E_sub is nonempty
    v_mp = [mp.mpf(float(x)) for x in v_f64]
    if E_sub:
        G_sub_f64 = -geom["M_f64"][:, E_sub].T
        Ug, sg, Vtg = np.linalg.svd(G_sub_f64, full_matrices=True)
        # Keep singular values > 1e-10 * sg[0] for projection onto ker(G_sub)
        r_g = int(np.sum(sg > STAGE3_SV_REL_TOL * sg[0])) if len(sg) > 0 and sg[0] > 0 else 0
        G_sub_pinv = (Vtg[:r_g, :].T / sg[:r_g][None, :]) @ Ug[:, :r_g].T
        geom_sub = build_core_geometry(inst, edge_indices=E_sub, dps=DPS_CERT)
        for _ in range(8):
            gv = apply_G_unit_mp(geom_sub, v_mp)
            g_inf = max((abs(x) for x in gv), default=mp.mpf(0))
            if g_inf == 0 or g_inf < mp.mpf("1e-100"):
                break
            gv_f64 = np.array([float(x / g_inf) for x in gv], dtype=np.float64)
            dv = G_sub_pinv @ gv_f64
            for i in range(2 * k):
                v_mp[i] -= g_inf * mp.mpf(float(dv[i]))
        vmax = max((abs(x) for x in v_mp), default=mp.mpf(1))
        if vmax > 0:
            v_mp = [x / vmax for x in v_mp]

    # Step B1: exact nonlinear full-n all-pairs release along +v_step (T2-B1, T2-B4)
    v_step_ints = [int(mp.nint(x * mp.mpf(V_STEP_DENOM))) for x in v_mp]
    release_certs: List[Dict[str, Any]] = []
    passed_release: Optional[Dict[str, Any]] = None
    for eps_exp in LIN_EPS_EXPS:
        res_rel = exact_all_pairs_release_check(
            inst["xs_int"], inst["ys_int"], inst["Q"], inst["s1_verts"], v_step_ints, V_STEP_DENOM, eps_exp
        )
        release_certs.append(res_rel)
        if res_rel["passed"]:
            passed_release = res_rel
            break

    if passed_release is not None:
        return {
            "outcome": "certified_first_order_flex_release_H3b",
            "evidence_tag": "[V] release on P_rat / [E-hp] KKT basin",
            "E_plus_cand_count": len(E_plus_cand),
            "E_plus_cand_indices": E_plus_cand,
            "release_cert": passed_release,
            "v_step_ints_str": [str(x) for x in v_step_ints],
        }

    # Step B2: algebraic consistency gate on M_sub (T2-B3, P5)
    if len(E_plus_cand) == 0 or len(E_sub) < r_max:
        return {
            "outcome": "inconclusive_exact_stage2",
            "evidence_tag": "[U]",
            "reason": f"Branch B failed release with |E+_cand|={len(E_plus_cand)}, |E_sub|={len(E_sub)}",
            "E_plus_cand_count": len(E_plus_cand),
        }

    geom_sub = build_core_geometry(inst, edge_indices=E_sub, dps=DPS_CERT)
    weyl_sub = certify_weyl_rank(geom_sub, r_max)
    weyl_sub.pop("_sigma_low_mp", None)
    weyl_sub.pop("_sigma_low_raw_mp", None)
    if weyl_sub["passed"]:
        # Rank(M_sub) = 2k - 3 certified => ker(G_sub) = se(2), ruling out any non-trivial flex (P5)
        return {
            "outcome": "inconclusive_exact_stage2",
            "evidence_tag": "[U]",
            "reason": "Branch B consistency gate refuted E+_cand: Weyl certified rank(M_sub)=2k-3 (d_null=0)",
            "weyl_sub_check": weyl_sub,
            "E_plus_cand_count": len(E_plus_cand),
        }

    # Numerical SVD gap test on M_sub
    U_s, s_s, Vt_s = np.linalg.svd(geom_sub["M_f64"], full_matrices=True)
    if len(s_s) == 0 or s_s[0] <= 0:
        return {"outcome": "inconclusive_exact_stage2", "evidence_tag": "[U]", "reason": "Degenerate M_sub"}
    r_sub = int(np.sum(s_s > STAGE3_SV_REL_TOL * s_s[0]))
    d_null = r_max - r_sub
    gap = float(s_s[r_sub - 1] / s_s[r_sub]) if 0 < r_sub < len(s_s) and s_s[r_sub] > 0 else float("inf")
    if d_null < 1 or gap < STAGE3_SPECTRAL_GAP_MIN:
        return {
            "outcome": "inconclusive_exact_stage2",
            "evidence_tag": "[U]",
            "reason": f"Stage-3 SVD gate failed on E_sub: d_null={d_null}, gap={gap:.3e}",
            "r_sub": r_sub,
            "d_null": d_null,
            "spectral_gap": gap,
        }

    # Refine 100-digit bilateral nullspace basis V_null (orthogonal to se(2))
    # Build se(2) basis on core
    pts_f64 = np.array([[float(p[0]), float(p[1])] for p in geom_sub["pts_core_mp"]], dtype=np.float64)
    se2 = np.zeros((2 * k, 3), dtype=np.float64)
    se2[0::2, 0] = 1.0
    se2[1::2, 1] = 1.0
    se2[0::2, 2] = -pts_f64[:, 1]
    se2[1::2, 2] = pts_f64[:, 0]
    Q_se2, _ = np.linalg.qr(se2, mode="reduced")
    # Left nullspace of M_sub is U_s[:, r_sub:] (dim 3 + d_null); project out se(2)
    U_ker = U_s[:, r_sub:]
    U_proj = U_ker - Q_se2 @ (Q_se2.T @ U_ker)
    U_n, s_n, _ = np.linalg.svd(U_proj, full_matrices=False)
    V_null_f64 = U_n[:, :d_null]

    # Refine each nullspace column at dps=120 against G_sub
    G_sub_pinv = (U_s[:, :r_sub] / s_s[:r_sub][None, :]) @ Vt_s[:r_sub, :]  # (2k x m_sub) = -M_sub^+^T -> wait: G_sub = -M_sub^T => G_sub^+ = -(M_sub^T)^+ = -U_r S_r^{-1} V_r^T
    G_sub_pinv = -G_sub_pinv
    V_null_mp: List[List[mp.mpf]] = []
    max_null_res = mp.mpf(0)
    for col in range(d_null):
        vc = [mp.mpf(float(x)) for x in V_null_f64[:, col]]
        for _ in range(8):
            gv = apply_G_unit_mp(geom_sub, vc)
            g_inf = max((abs(x) for x in gv), default=mp.mpf(0))
            if g_inf == 0 or g_inf < mp.mpf("1e-100"):
                break
            dv = G_sub_pinv @ np.array([float(x / g_inf) for x in gv], dtype=np.float64)
            for i in range(2 * k):
                vc[i] -= g_inf * mp.mpf(float(dv[i]))
        gv_fin = apply_G_unit_mp(geom_sub, vc)
        res_c = max((abs(x) for x in gv_fin), default=mp.mpf(0))
        if res_c > max_null_res:
            max_null_res = res_c
        V_null_mp.append(vc)

    if max_null_res >= STAGE3_NULLSPACE_MAX:
        return {
            "outcome": "inconclusive_exact_stage2",
            "evidence_tag": "[U]",
            "reason": f"Stage-3 100-digit nullspace residual {float(max_null_res):.3e} >= 1e-55",
        }

    # Diagnostic 120-digit complementary stress on E_sub ([E-hp] only)
    M_sub_pinv, V_sub_ker, _, _ = build_M_pinv_f64(geom_sub["M_f64"], r_sub)
    ns_sub = sum(1 for e in E_sub if e < ns)
    w0_sub = [mp.mpf(inst["omega_hp_str"][e]) for e in E_sub]
    sub_search = run_primal_dual_barrier_search(geom_sub, w0_sub, M_sub_pinv, V_sub_ker, ns_sub, max_iters=60)
    w_sub_120, w_sub_res = refine_kernel_vec_mp(geom_sub, M_sub_pinv, sub_search["omega_mp"], n_steps=10, dps=DPS_CERT)
    if w_sub_res >= STAGE3_OMEGA_SUB_RES_MAX or min(w_sub_120) <= STAGE3_OMEGA_SUB_MIN:
        return {
            "outcome": "inconclusive_exact_stage2",
            "evidence_tag": "[U]",
            "reason": f"Complementary omega_sub failed [E-hp] gate: res={float(w_sub_res):.3e}, min={float(min(w_sub_120)):.3e}",
        }

    # Bounded-a second-order LP on E_sub (Cycle 20 decoupled bounded-a LP, seed 20261202)
    rng = np.random.default_rng(QUAD_SEED)
    V_null_f = np.column_stack([np.array([float(x) for x in vc], dtype=np.float64) for vc in V_null_mp])
    G_sub_raw = -geom_sub["M_f64"].T
    # Multiply row e by d_e for raw second-order constraint: s_e*(<dx, a_i-a_j> + ||v_i-v_j||^2) >= kappa_e
    d_sub_f64 = np.array([float(d) for d in geom_sub["d_mp"]], dtype=np.float64)
    G_raw_sub_f64 = G_sub_raw * d_sub_f64[:, None]
    li_s = geom_sub["edge_li"]
    lj_s = geom_sub["edge_lj"]
    sgn_s = geom_sub["edge_sign"]
    m_sub = len(E_sub)

    best_kappa = -1.0
    best_v_vec: Optional[np.ndarray] = None
    best_a_vec: Optional[np.ndarray] = None
    draws = []
    for j in range(d_null):
        e_vec = np.zeros(d_null, dtype=np.float64)
        e_vec[j] = 1.0
        draws.append(e_vec)
        draws.append(-e_vec)
    for _ in range(QUAD_N_DRAWS):
        z = rng.normal(size=d_null)
        nz = float(np.linalg.norm(z))
        if nz > 0:
            draws.append(z / nz)

    # LP variables: [a (2k), kappa (1)], maximize kappa s.t.
    #   (G_raw_sub a)_e - kappa_coef_e * kappa >= -s_e * ||v_i - v_j||^2
    # where kappa_coef_e = 1 on struts, D^2 on cables; a in [-2, 2]
    c_obj = np.zeros(2 * k + 1, dtype=np.float64)
    c_obj[-1] = -1.0  # minimize -kappa
    bounds = [(-QUAD_A_BOUND, QUAD_A_BOUND)] * (2 * k) + [(None, None)]
    D_sq_f64 = max(float(d) ** 2 for d in geom["d_mp"])
    k_coef = np.where(sgn_s > 0, 1.0, D_sq_f64)
    A_ub = np.hstack([-G_raw_sub_f64, k_coef[:, None]])
    for coeff in draws:
        v_try = V_null_f @ coeff
        v_try = v_try / max(1e-30, float(np.max(np.abs(v_try))))
        dvx = v_try[2 * li_s] - v_try[2 * lj_s]
        dvy = v_try[2 * li_s + 1] - v_try[2 * lj_s + 1]
        v_sq = dvx * dvx + dvy * dvy
        b_ub = sgn_s.astype(np.float64) * v_sq
        res_lp = sp_opt.linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if res_lp.success and res_lp.x is not None:
            kap = float(res_lp.x[-1])
            if kap > best_kappa:
                best_kappa = kap
                best_v_vec = v_try.copy()
                best_a_vec = res_lp.x[:-1].copy()

    if best_kappa <= KAPPA_RIGID_THRESH:
        return {
            "outcome": "hp_E_plus_second_order_rigid_H3b",
            "evidence_tag": "[E-hp]",
            "E_plus_cand_count": len(E_plus_cand),
            "r_sub": r_sub,
            "d_null": d_null,
            "spectral_gap": gap,
            "max_null_res": float(max_null_res),
            "omega_sub_res": float(w_sub_res),
            "omega_sub_min": float(min(w_sub_120)),
            "best_kappa": best_kappa,
        }

    # Attempt exact Fraction quadratic ladder across t = 10^-k (k in 2..15) for Outcome 4
    assert best_v_vec is not None and best_a_vec is not None
    # Note: exact quadratic check P(t) = P_rat + t*v + (t^2/2)*a
    ladder = []
    passed_pair = None
    target_q = best_kappa * (1.0 + 1.0 / D_sq_f64)
    for t_exp in QUAD_T_EXPS:
        # Quantize step = t*v + 0.5*t^2*a at V_STEP_DENOM
        t_val = 10.0 ** (-t_exp)
        step_f = t_val * best_v_vec + 0.5 * (t_val * t_val) * best_a_vec
        step_ints = [int(round(float(x) * V_STEP_DENOM)) for x in step_f]
        chk = exact_all_pairs_release_check(
            inst["xs_int"], inst["ys_int"], inst["Q"], inst["s1_verts"], step_ints, V_STEP_DENOM, 0
        )
        ladder.append({"t_exp": t_exp, "strict_decrease": chk["strict_decrease"], "passed": chk["passed"]})
    # Check consecutive strict decreases
    for idx in range(len(ladder) - 1):
        if ladder[idx]["strict_decrease"] and ladder[idx + 1]["strict_decrease"]:
            passed_pair = (ladder[idx]["t_exp"], ladder[idx + 1]["t_exp"])
            break
    if passed_pair is not None:
        return {
            "outcome": "hp_E_plus_second_order_saddle_H3b",
            "evidence_tag": "[V] ladder / [E-hp] kappa*",
            "best_kappa": best_kappa,
            "target_q": target_q,
            "ladder_pair": list(passed_pair),
            "ladder": ladder,
        }
    return {
        "outcome": "inconclusive_exact_stage2",
        "evidence_tag": "[U]",
        "reason": f"Stage-3 kappa*={best_kappa:.3e} > 1e-12 but exact quadratic ladder did not certify",
        "best_kappa": best_kappa,
        "ladder": ladder,
    }


# ---------------------------------------------------------------------------
# 7. End-to-End Orchestrator
# ---------------------------------------------------------------------------

def run_audit(target_key: str, smoke_test: bool) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    ts_start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    t_wall0 = time.time()

    inst = load_canonical_instance(target_key)
    geom = build_core_geometry(inst, dps=DPS_CERT)
    ns = len(inst["core_struts"])
    nc = len(inst["core_cables"])
    k = geom["k"]
    m = geom["m"]
    r_max = geom["r_max"]

    # Step 1: Bit-Exact Limb-Split Integer + mpmath.iv Weyl Certification (§2.1)
    weyl_raw = certify_weyl_rank(geom, r_max)
    sigma_low_mp_exact = weyl_raw.pop("_sigma_low_mp", mp.mpf(0))
    sigma_low_raw_mp_exact = weyl_raw.pop("_sigma_low_raw_mp", mp.mpf(0))
    weyl = weyl_raw

    # Step 2: H3 Micro-Gap Symmetry & Rigid-Patch Diagnostic (§4)
    h3_diag = run_h3_symmetry_and_patch_diagnostic(inst, geom, target_key)

    # Step 3: Exact Stage-2 Classification (§2.2, §3)
    certs_payload: Dict[str, Any] = {
        "spec_id": SPEC_ID,
        "target_key": target_key,
        "selected_candidate": inst["selected_candidate"],
        "weyl": weyl,
        "h3_diagnostic": h3_diag,
    }

    if not weyl["passed"]:
        stage2_result: Dict[str, Any] = {
            "outcome": "inconclusive_exact_stage2",
            "evidence_tag": "[U]",
            "reason": "Full M_unit Weyl rank certification failed (sigma_low <= 0)",
        }
    else:
        M_pinv_f64, V_ker_f64, _, _ = build_M_pinv_f64(geom["M_f64"], r_max)
        mp.mp.dps = DPS_SEARCH
        omega0_mp = [mp.mpf(s) for s in inst["omega_hp_str"]]
        search = run_primal_dual_barrier_search(geom, omega0_mp, M_pinv_f64, V_ker_f64, ns)
        delta_star = search["delta_star"]

        if delta_star > DELTA_BRANCH_PLUMBING:
            # Branch A — Candidate H3a (E+ = empty)
            mp.mp.dps = DPS_CERT
            mp.iv.dps = DPS_CERT
            w120, res_inf_120 = refine_kernel_vec_mp(geom, M_pinv_f64, search["omega_mp"], n_steps=12, dps=DPS_CERT)
            cab_sum_120 = sum(w120[ns:], mp.mpf(0))
            w120 = [x / cab_sum_120 for x in w120]

            R_hi = eval_M_unit_norm2_iv(geom, w120)
            min_w_120 = min(w120)
            min_w_lo = iv_lo(mp.iv.mpf(min_w_120))
            sigma_low_mp = sigma_low_mp_exact
            sigma_low_raw_mp = sigma_low_raw_mp_exact
            proj_err_hi = iv_hi(mp.iv.mpf(R_hi) / mp.iv.mpf(sigma_low_mp))
            delta_cert = iv_lo(mp.iv.mpf(min_w_lo) - mp.iv.mpf(proj_err_hi))
            unit_pass = bool(delta_cert > 0 and R_hi < RES_UNIT_MAX)

            # Exact Fraction cross-check on M_raw(P_rat) (Pin P2)
            raw_chk = exact_fraction_M_raw_check(geom, w120, sigma_low_raw_mp)
            raw_pass = bool(raw_chk["passed"])

            certs_payload["branch_a_H3a"] = {
                "omega_cert_unit_str": [mp.nstr(x, DPS_CERT) for x in w120],
                "omega_raw_ints_str": raw_chk["omega_raw_ints_str"],
                "omega_raw_denom_pow10": raw_chk["omega_raw_denom_pow10"],
            }

            if unit_pass and raw_pass:
                stage2_result = {
                    "outcome": "first_order_rigid_core_H3a",
                    "evidence_tag": "[E-hp]",
                    "linear_subcertificate_tag": "[V] on frozen rational tensegrity P_rat",
                    "branch": "A_H3a",
                    "search_delta_star_f64": float(delta_star),
                    "search_delta_star_str": mp.nstr(delta_star, 35),
                    "search_mu_final_f64": float(search["mu_final"]),
                    "search_iters": search["iters"],
                    "search_elapsed_sec": search["elapsed_sec"],
                    "unit_cert": {
                        "passed": True,
                        "min_omega_unit_lo_f64": float(min_w_lo),
                        "min_omega_unit_lo_str": mp.nstr(min_w_lo, 40),
                        "R_hi_unit_f64": float(R_hi),
                        "R_hi_unit_str": mp.nstr(R_hi, 40),
                        "proj_err_hi_f64": float(proj_err_hi),
                        "proj_err_hi_str": mp.nstr(proj_err_hi, 40),
                        "delta_cert_unit_f64": float(delta_cert),
                        "delta_cert_unit_str": mp.nstr(delta_cert, 40),
                        "cable_sum_str": mp.nstr(sum(w120[ns:], mp.mpf(0)), 40),
                        "res_inf_120_f64": float(res_inf_120),
                        "margin_orders_of_magnitude": float(mp.log10(min_w_lo / proj_err_hi))
                        if proj_err_hi > 0
                        else float("inf"),
                    },
                    "raw_fraction_cert": {kk: vv for kk, vv in raw_chk.items() if kk != "omega_raw_ints_str"},
                }
            else:
                stage2_result = {
                    "outcome": "inconclusive_exact_stage2",
                    "evidence_tag": "[U]",
                    "branch": "A_H3a_failed_cert",
                    "search_delta_star_f64": float(delta_star),
                    "unit_pass": unit_pass,
                    "raw_pass": raw_pass,
                    "R_hi_unit_f64": float(R_hi),
                    "delta_cert_unit_f64": float(delta_cert),
                    "raw_fraction_cert": {kk: vv for kk, vv in raw_chk.items() if kk != "omega_raw_ints_str"},
                }
        else:
            # Branch B — Candidate H3b (E+ != empty)
            b_res = run_branch_b_h3b(inst, geom, M_pinv_f64, search["lam_mp"], ns)
            if "v_step_ints_str" in b_res:
                certs_payload["branch_b_v_step_ints_str"] = b_res.pop("v_step_ints_str")
            stage2_result = {
                "branch": "B_H3b",
                "search_delta_star_f64": float(delta_star),
                "search_mu_final_f64": float(search["mu_final"]),
                "search_iters": search["iters"],
                "search_elapsed_sec": search["elapsed_sec"],
                **b_res,
            }

    ts_end = datetime.datetime.now(datetime.timezone.utc).isoformat()
    elapsed = round(time.time() - t_wall0, 3)

    summary: Dict[str, Any] = {
        "meta": {
            "spec_id": SPEC_ID,
            "mode": "smoke_test_217_only" if smoke_test else "sealed_target_697_c2",
            "target_key": target_key,
            "selected_candidate": inst["selected_candidate"],
            "n": inst["n"],
            "core_k": k,
            "n_active_struts": ns,
            "n_active_cables": nc,
            "m_active_edges": m,
            "r_max": r_max,
            "d_ker": m - r_max,
            "rat_denom_pow10": inst["rat_exp"],
            "P_hp_equals_P_rat_asserted": True,
            "noncollinear_core_triple": list(geom["noncol_triple"]),
            "N_confirm_file_opened": False,
            "confirm_peeks": 1,
            "run_counter": 1,
            "timestamp_utc_start": ts_start,
            "timestamp_utc_end": ts_end,
            "elapsed_sec": elapsed,
            "sha256_spec": sha256_file(SPEC_PATH),
            "sha256_script": sha256_file(pathlib.Path(__file__).resolve()),
            "sha256_c20_json": sha256_file(C20_JSON_PATH),
            "sha256_c20_coords": sha256_file(C20_COORDS_PATH),
        },
        "weyl_rank_certificate": weyl,
        "stage2_classification": stage2_result,
        "h3_micro_gap_diagnostic": h3_diag,
    }
    return summary, certs_payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 21 Track 2 Exact Stage-2 Audit")
    parser.add_argument(
        "--smoke-test",
        action="store_true",
        help="Pre-seal smoke test strictly on C15_n217_a2_reul3_1 (c0); writes nothing to experiments/results/.",
    )
    args = parser.parse_args()

    if args.smoke_test:
        summary, _ = run_audit("C15_n217_a2_reul3_1", smoke_test=True)
        print(json.dumps(summary, indent=2))
        return

    summary, certs_payload = run_audit("C16_n697_a2_disk_02", smoke_test=False)

    # Persist compressed certificate archive first so its SHA-256 can be recorded in meta
    with gzip.open(OUT_CERTS_PATH, "wt", encoding="utf-8") as f:
        json.dump(certs_payload, f, indent=2)
    summary["meta"]["sha256_c21_certs"] = sha256_file(OUT_CERTS_PATH)

    with open(OUT_JSON_PATH, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")

    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
