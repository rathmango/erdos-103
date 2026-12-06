#!/usr/bin/env python3
"""
Cycle 28 Track 28-2 — Sealed Empirical & Exact Q=10^85 Audit (N_DEV Only)
Spec: research/specs/002-cycle28-empirical.spec.md
Seal: research/seals/002-cycle28-empirical.seal.json

Strictly zero N_CONFIRM exposure:
  - N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928} is blocked at runtime.
  - experiments/results/cycle19_witnesses_and_coords.json.gz is strictly forbidden.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import gzip
import hashlib
import json
import math
import subprocess
import sys
import time
import warnings
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import mpmath as mp
import numpy as np
import scipy
from scipy import sparse, spatial

# Ensure experiments/ is importable
EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import audit_c27_stiemke_buckling_deconfounded_pockets as c27  # noqa: E402

SPEC_ID = "002-cycle28-empirical-v1"
N_CONFIRM_FORBIDDEN: Set[int] = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}
FORBIDDEN_FILES: Set[str] = {"cycle19_witnesses_and_coords.json.gz"}
Q85 = 10**85
Q40 = 1 << 40
SQRT3 = math.sqrt(3.0)
SQRT3_HALF = 0.5 * SQRT3

RESULTS_DIR = EXP_DIR / "results"
OUT_JSON = RESULTS_DIR / "cycle28_pocket_jamming_bragg.json"
OUT_COORDS_GZ = RESULTS_DIR / "cycle28_pocket_jamming_bragg_coords.json.gz"

SEALED_INPUTS = [
    "experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json",
    "experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz",
    "experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz",
]

N_BRAGG_GRID = [546, 561, 577, 593, 609, 626, 643, 660, 677, 697, 713]


def guard_not_confirm(n: int, ctx: str = "") -> None:
    if int(n) in N_CONFIRM_FORBIDDEN:
        raise RuntimeError(f"HOLDOUT VIOLATION: n={n} in N_CONFIRM ({ctx})")
    c27.guard_not_confirm(int(n), ctx)


def load_sealed_json(rel_path: str) -> Tuple[Any, str]:
    p = REPO_ROOT / rel_path
    if p.name in FORBIDDEN_FILES:
        raise RuntimeError(f"HOLDOUT VIOLATION: forbidden file {p.name}")
    raw = p.read_bytes()
    h = hashlib.sha256(raw).hexdigest()
    if rel_path.endswith(".gz"):
        data = json.loads(gzip.decompress(raw).decode("utf-8"))
    else:
        data = json.loads(raw.decode("utf-8"))
    return data, h


def _git_head_sha() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True
        ).strip()
    except Exception:
        return "unknown"


def load_cert_ints(cert: Dict[str, Any]) -> Tuple[List[int], List[int], int]:
    xs = [int(s) for s in cert["xs_int_str"]]
    ys = [int(s) for s in cert["ys_int_str"]]
    Q = c27.parse_exact_int_scale(cert["Q"])
    guard_not_confirm(len(xs), "load_cert_ints")
    return xs, ys, Q


def ints_to_f64_raw_Q(xs: List[int], ys: List[int], Q: int) -> np.ndarray:
    """Convert integer grid coordinates directly by dividing by Q (preserving core frame)."""
    with mp.workdps(50):
        q_mp = mp.mpf(Q)
        arr = np.empty((len(xs), 2), dtype=np.float64)
        for i in range(len(xs)):
            arr[i, 0] = float(mp.mpf(xs[i]) / q_mp)
            arr[i, 1] = float(mp.mpf(ys[i]) / q_mp)
    return arr


def count_exact_1e60_unit_triangles(
    xs: List[int], ys: List[int], s_base: int, subset_idxs: Sequence[int]
) -> Dict[str, Any]:
    """Use c27's exact integer rooted-grain counter on subset_idxs."""
    return c27.compute_approx_relative_grain_quotient(
        xs, ys, s_base, list(subset_idxs), len(xs), k_cert=0
    )


def exact_pair_dist_stats(
    xs: List[int], ys: List[int], Q: int, v_core_set: Set[int]
) -> Dict[str, Any]:
    """Compute exact min/max squared distance overall, inside core, and involving non-core."""
    n = len(xs)
    q2 = Q * Q
    min_all = None
    max_all = 0
    min_core = None
    max_core = 0
    min_noncore = None
    max_noncore = 0
    worst_noncore_pair = None
    for i in range(n):
        xi, yi = xs[i], ys[i]
        ic = i in v_core_set
        for j in range(i + 1, n):
            dx = xi - xs[j]
            dy = yi - ys[j]
            d2 = dx * dx + dy * dy
            if min_all is None or d2 < min_all:
                min_all = d2
            if d2 > max_all:
                max_all = d2
            jc = j in v_core_set
            if ic and jc:
                if min_core is None or d2 < min_core:
                    min_core = d2
                if d2 > max_core:
                    max_core = d2
            else:
                if min_noncore is None or d2 < min_noncore:
                    min_noncore = d2
                    worst_noncore_pair = [i, j]
                if d2 > max_noncore:
                    max_noncore = d2

    with mp.workdps(80):
        def to_dist(d2: Optional[int]) -> Optional[float]:
            if d2 is None:
                return None
            return float(mp.sqrt(mp.mpf(d2)) / mp.mpf(Q))

        def to_gap_from_one(d2: Optional[int]) -> Optional[float]:
            if d2 is None:
                return None
            return float(mp.sqrt(mp.mpf(d2)) / mp.mpf(Q) - mp.mpf(1))

        return {
            "min_all_d2": min_all,
            "max_all_d2": max_all,
            "min_core_d2": min_core,
            "max_core_d2": max_core,
            "min_noncore_d2": min_noncore,
            "max_noncore_d2": max_noncore,
            "min_all_gap_from_1": to_gap_from_one(min_all),
            "min_core_gap_from_1": to_gap_from_one(min_core),
            "min_noncore_gap_from_1": to_gap_from_one(min_noncore),
            "D_all": to_dist(max_all),
            "D_core": to_dist(max_core),
            "D_noncore": to_dist(max_noncore),
            "worst_noncore_pair": worst_noncore_pair,
            "min_all_ge_q2_minus_1e60": bool(
                min_all is not None and (q2 - min_all) * (10**60) <= q2
            ),
        }


# ---------------------------------------------------------------------------
# ARM 28A-1: Chebyshev Max-Clearance Rattler Re-Centering (Frozen V_core)
# ---------------------------------------------------------------------------


def chebyshev_recenter_rattlers(
    xs85_in: List[int],
    ys85_in: List[int],
    v_core_frozen: Sequence[int],
    Q: int = Q85,
    max_iters: int = 45,
) -> Dict[str, Any]:
    """
    Keep all coordinates of v_core_frozen BIT-FOR-BIT IDENTICAL in integer grid Q,
    and solve iterated Chebyshev max-clearance SLP for R = {0..n-1} \\ v_core_frozen
    inside {min ||x_r - x_u|| >= 1 + delta, max ||x_r - x_u|| <= D_core - delta}.
    """
    n = len(xs85_in)
    guard_not_confirm(n, "chebyshev_recenter_rattlers")
    core_set = set(int(v) for v in v_core_frozen)
    R = sorted(i for i in range(n) if i not in core_set)
    xs_out = list(xs85_in)
    ys_out = list(ys85_in)

    if not R:
        return {
            "n_rattlers": 0,
            "slp_iters": 0,
            "clearance_before": None,
            "clearance_after": None,
            "xs85": xs_out,
            "ys85": ys_out,
            "v_core_bit_identical": True,
        }

    P = ints_to_f64_raw_Q(xs85_in, ys85_in, Q)
    # Exact D_core from frozen core coordinates
    stats_pre = exact_pair_dist_stats(xs85_in, ys85_in, Q, core_set)
    D_core = float(stats_pre["D_core"]) if stats_pre["D_core"] is not None else float(
        np.max(spatial.distance.pdist(P))
    )

    rmap = {r: idx for idx, r in enumerate(R)}
    nr = len(R)

    def eval_rattler_clearance(P_cur: np.ndarray) -> Tuple[float, float, float]:
        min_sep = float("inf")
        max_diam = 0.0
        for r in R:
            diffs = P_cur - P_cur[r]
            dists = np.hypot(diffs[:, 0], diffs[:, 1])
            dists[r] = float("inf")
            ms = float(np.min(dists))
            dists[r] = 0.0
            md = float(np.max(dists))
            if ms < min_sep:
                min_sep = ms
            if md > max_diam:
                max_diam = md
        return min(min_sep - 1.0, D_core - max_diam), min_sep, max_diam

    clr_before, min_sep_before, max_diam_before = eval_rattler_clearance(P)
    clr_cur = clr_before
    step_r = 0.02
    iters_done = 0

    for it in range(max_iters):
        iters_done = it + 1
        # Build linearized Chebyshev LP: vars = [dx_0, dy_0, ..., dx_{nr-1}, dy_{nr-1}, delta]
        # maximize delta <=> minimize -delta
        rows: List[int] = []
        cols: List[int] = []
        vals: List[float] = []
        b_ub: List[float] = []
        rid = 0

        for r in R:
            ir = rmap[r]
            diffs = P[r] - P  # P[r] - P[u]
            dists = np.hypot(diffs[:, 0], diffs[:, 1])
            dists[r] = 1e9
            # Lower-bound separation pairs: dist < 1.0 + max(0.35, 3*step_r)
            s_cut = 1.0 + max(0.35, 4.0 * step_r)
            near_us = np.nonzero(dists < s_cut)[0]
            for u_raw in near_us:
                u = int(u_raw)
                if (u in rmap) and u < r:
                    continue  # add each R-R pair once
                d = float(dists[u])
                if d < 1e-12:
                    continue
                ux = float(diffs[u, 0]) / d
                uy = float(diffs[u, 1]) / d
                # -(ux*(dx_r - dx_u) + uy*(dy_r - dy_u)) + delta <= d - 1.0
                rows.extend([rid, rid, rid])
                cols.extend([2 * ir, 2 * ir + 1, 2 * nr])
                vals.extend([-ux, -uy, 1.0])
                if u in rmap:
                    iu = rmap[u]
                    rows.extend([rid, rid])
                    cols.extend([2 * iu, 2 * iu + 1])
                    vals.extend([ux, uy])
                b_ub.append(d - 1.0)
                rid += 1

            # Upper-bound diameter pairs: dist > D_core - max(0.35, 4*step_r)
            dists[r] = 0.0
            c_cut = D_core - max(0.35, 4.0 * step_r)
            far_us = np.nonzero(dists > c_cut)[0]
            for u_raw in far_us:
                u = int(u_raw)
                if (u in rmap) and u < r:
                    continue
                d = float(dists[u])
                if d < 1e-12:
                    continue
                ux = float(diffs[u, 0]) / d
                uy = float(diffs[u, 1]) / d
                # (ux*(dx_r - dx_u) + uy*(dy_r - dy_u)) + delta <= D_core - d
                rows.extend([rid, rid, rid])
                cols.extend([2 * ir, 2 * ir + 1, 2 * nr])
                vals.extend([ux, uy, 1.0])
                if u in rmap:
                    iu = rmap[u]
                    rows.extend([rid, rid])
                    cols.extend([2 * iu, 2 * iu + 1])
                    vals.extend([-ux, -uy])
                b_ub.append(D_core - d)
                rid += 1

        if rid == 0:
            break

        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(rid, 2 * nr + 1), dtype=np.float64)
        c_obj = np.zeros(2 * nr + 1, dtype=np.float64)
        c_obj[2 * nr] = -1.0
        bounds: List[Tuple[Optional[float], Optional[float]]] = [(-step_r, step_r)] * (2 * nr) + [
            (-1.0, 0.25)
        ]

        res = c27.linprog_highs(
            c=c_obj, A_ub=A_ub, b_ub=np.array(b_ub, dtype=np.float64), bounds=bounds, method="highs-ds", presolve=True
        )
        if not res.success or res.x is None or not np.all(np.isfinite(res.x)):
            step_r *= 0.5
            if step_r < 1e-12:
                break
            continue

        pred_clr = float(res.x[2 * nr])
        if pred_clr <= clr_cur + 1e-13:
            step_r *= 0.5
            if step_r < 1e-12:
                break
            continue

        dx_vec = res.x[: 2 * nr].reshape((nr, 2))
        accepted = False
        alpha = 1.0
        for _ in range(10):
            P_try = P.copy()
            for ir, r in enumerate(R):
                P_try[r, 0] += alpha * dx_vec[ir, 0]
                P_try[r, 1] += alpha * dx_vec[ir, 1]
            clr_try, _, _ = eval_rattler_clearance(P_try)
            if clr_try > clr_cur + 1e-14:
                P = P_try
                clr_cur = clr_try
                accepted = True
                break
            alpha *= 0.5

        if accepted:
            if alpha == 1.0:
                step_r = min(0.05, step_r * 1.4)
        else:
            step_r *= 0.5
            if step_r < 1e-12:
                break

    clr_after, min_sep_after, max_diam_after = eval_rattler_clearance(P)

    # Re-quantize ONLY rattlers to Q=10^85; core stays BIT-FOR-BIT identical!
    with mp.workdps(100):
        q_mp = mp.mpf(Q)
        for r in R:
            xs_out[r] = int(mp.nint(mp.mpf(float(P[r, 0])) * q_mp))
            ys_out[r] = int(mp.nint(mp.mpf(float(P[r, 1])) * q_mp))

    bit_id = all(xs_out[v] == xs85_in[v] and ys_out[v] == ys85_in[v] for v in core_set)
    return {
        "n_rattlers": nr,
        "slp_iters": iters_done,
        "clearance_before": float(clr_before),
        "clearance_after": float(clr_after),
        "min_sep_before": float(min_sep_before),
        "min_sep_after": float(min_sep_after),
        "max_diam_before": float(max_diam_before),
        "max_diam_after": float(max_diam_after),
        "xs85": xs_out,
        "ys85": ys_out,
        "v_core_bit_identical": bool(bit_id),
    }


def run_arm_28a1(c27_certs: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    targets = [
        ("217_c0", "27A_gn85_217_c0", True),
        ("506_c22win", "27A_gn85_506_c22win", False),
        ("c25_winner_697", "27A_gn85_c25_winner_697", False),
        ("1483_uncon_c24win", "27A_gn85_1483_uncon_c24win", False),
        ("c25_winner_1573", "27A_gn85_c25_winner_1573", False),
    ]
    rows: List[Dict[str, Any]] = []
    out_certs: Dict[str, Any] = {}

    for cid, cert_key, is_ctrl in targets:
        t0 = time.perf_counter()
        cert = c27_certs[cert_key]
        xs_in, ys_in, Q = load_cert_ints(cert)
        n = len(xs_in)
        v_core_gn = [int(v) for v in cert["V_core_gn"]]
        v_core_ids = [int(v) for v in cert["V_core_ids"]]
        core_set = set(v_core_gn)

        or_pre = c27.eval_exact_oracle_from_ints(xs_in, ys_in, Q)
        stats_pre = exact_pair_dist_stats(xs_in, ys_in, Q, core_set)
        grain_pre = count_exact_1e60_unit_triangles(xs_in, ys_in, int(or_pre["min_d2_int"]), v_core_ids)

        rec = chebyshev_recenter_rattlers(xs_in, ys_in, v_core_gn, Q=Q)
        xs_new, ys_new = rec["xs85"], rec["ys85"]
        or_post = c27.eval_exact_oracle_from_ints(xs_new, ys_new, Q)
        stats_post = exact_pair_dist_stats(xs_new, ys_new, Q, core_set)
        grain_post = count_exact_1e60_unit_triangles(xs_new, ys_new, int(or_post["min_d2_int"]), v_core_ids)

        # Verify core strut/cable residual after re-centering
        s_post = int(or_post["min_d2_int"])
        b_post = int(or_post["max_d2_int"])
        with mp.workdps(100):
            s_mp = mp.mpf(s_post)
            D2_mp = mp.mpf(b_post) / s_mp
            mr_post = mp.mpf(0)
            for i, j in cert["struts_core"]:
                d2 = (xs_new[i] - xs_new[j]) ** 2 + (ys_new[i] - ys_new[j]) ** 2
                r = abs(mp.mpf(d2) / s_mp - mp.mpf(1))
                if r > mr_post:
                    mr_post = r
            for i, j in cert["cables_core"]:
                d2 = (xs_new[i] - xs_new[j]) ** 2 + (ys_new[i] - ys_new[j]) ** 2
                r = abs(mp.mpf(d2) / s_mp - D2_mp)
                if r > mr_post:
                    mr_post = r
            max_res_post = float(mr_post)

        new_key = f"28A1_recentered_{cid}"
        out_certs[new_key] = {
            "n": n,
            "Q": str(Q),
            "source_cert_key": cert_key,
            "exact_ratio_valid": bool(or_post["exact_ratio_valid"]),
            "raw_grid_unit_sep": bool(or_post["raw_grid_unit_sep"]),
            "min_d2_int_str": str(or_post["min_d2_int"]),
            "max_d2_int_str": str(or_post["max_d2_int"]),
            "c_lo_frac_str": str(or_post["c_lo_frac_str"]),
            "c_hi_frac_str": str(or_post["c_hi_frac_str"]),
            "xs_int_str": [str(v) for v in xs_new],
            "ys_int_str": [str(v) for v in ys_new],
            "V_core_gn": v_core_gn,
            "V_core_ids": v_core_ids,
            "struts_core": cert["struts_core"],
            "cables_core": cert["cables_core"],
        }

        row = {
            "cid": cid,
            "is_control": is_ctrl,
            "n": n,
            "n_v_core_gn": len(v_core_gn),
            "n_v_core_ids": len(v_core_ids),
            "n_rattlers": rec["n_rattlers"],
            "v_core_bit_identical": rec["v_core_bit_identical"],
            "slp_iters": rec["slp_iters"],
            "clearance_before": rec["clearance_before"],
            "clearance_after": rec["clearance_after"],
            "min_all_gap_before": stats_pre["min_all_gap_from_1"],
            "min_all_gap_after": stats_post["min_all_gap_from_1"],
            "min_noncore_gap_before": stats_pre["min_noncore_gap_from_1"],
            "min_noncore_gap_after": stats_post["min_noncore_gap_from_1"],
            "min_all_ge_1_minus_1e60_after": stats_post["min_all_ge_q2_minus_1e60"],
            "max_core_res_post": max_res_post,
            "D_before": float(c27.str_to_frac(or_pre["D_hi_frac_str"])),
            "D_after": float(c27.str_to_frac(or_post["D_hi_frac_str"])),
            "c_lo_before": float(c27.str_to_frac(or_pre["c_lo_frac_str"])),
            "c_lo_after": float(c27.str_to_frac(or_post["c_lo_frac_str"])),
            "t1_exact_1e60_before": int(grain_pre["n_t1_approx_B"]),
            "t1_exact_1e60_after": int(grain_post["n_t1_approx_B"]),
            "k0_tri_count_after": int(grain_post["k0_tri_count"]),
            "n_grains_after": int(grain_post["n_grains"]),
            "cert_key": new_key,
            "elapsed_sec": float(time.perf_counter() - t0),
        }
        rows.append(row)
        print(
            f"[28A-1] {cid:18s} n={n:4d} gap: {row['min_all_gap_before']:.2e} -> {row['min_all_gap_after']:.2e} | "
            f"T1(1e-60): {row['t1_exact_1e60_before']} -> {row['t1_exact_1e60_after']} "
            f"(K0={row['k0_tri_count_after']}, clr={row['clearance_after']:.2e}, {row['elapsed_sec']:.1f}s)",
            flush=True,
        )

    return rows, out_certs


# ---------------------------------------------------------------------------
# ARM 28A-2: Event-Driven Contact Activation & Iterated Connelly Buckling-GN
# ---------------------------------------------------------------------------


def compute_connelly_spectrum_and_kick_vec(
    P_f64: np.ndarray,
    D_gn: float,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> Dict[str, Any]:
    """
    Compute blocking prestress, Connelly beta*, and unit-norm buckling eigenvector v_min
    (extending c27.solve_blocking_and_accel_lp by also returning v_min for buckling kicks).
    """
    M = c27.build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
    nrows, m = M.shape
    _, Q_rigid = c27.build_rigid_basis_f64(P_f64[verts])
    U, s_vals, _ = np.linalg.svd(M.toarray(), full_matrices=True)
    rank = int(np.sum(s_vals > 1e-9 * max(1.0, float(s_vals[0]) if len(s_vals) else 1.0)))
    null_basis = U[:, rank:]
    # Project out 3D rigid motions
    if null_basis.shape[1] > 0:
        proj = null_basis - Q_rigid @ (Q_rigid.T @ null_basis)
        Up, sp, _ = np.linalg.svd(proj, full_matrices=False)
        keep = sp > 1e-7
        V_soft = Up[:, keep]
    else:
        V_soft = np.zeros((nrows, 0), dtype=np.float64)

    d_f = int(V_soft.shape[1])
    if d_f == 0:
        return {
            "d_f": 0,
            "beta_star": None,
            "prestress_status": "infinitesimally_rigid",
            "v_min": None,
            "a_orth": None,
        }

    # Solve blocking prestress via c27 helper
    t_sum_core, omega, omega_status = c27._solve_res1_and_ipm_stress_on_graph(M, len(struts), len(cables))
    if omega is None or t_sum_core is None or omega_status == "failed":
        return {
            "d_f": d_f,
            "beta_star": None,
            "prestress_status": str(omega_status),
            "v_min": None,
            "a_orth": None,
        }
    omega = np.array(omega, dtype=np.float64)
    H_full = c27._assemble_stress_laplacian_f64(P_f64, verts, struts, cables, omega)
    H_red = V_soft.T @ H_full @ V_soft
    H_red = 0.5 * (H_red + H_red.T)
    eigvals, _ = np.linalg.eigh(H_red)
    beta_star = float(eigvals[0])
    v_min, _ = c27.select_basis_invariant_min_eigenvector(V_soft, H_red)

    # Also invoke c27.solve_blocking_and_accel_lp for full parity + second-order acceleration
    accel = c27.solve_blocking_and_accel_lp(
        P_f64, D_gn, verts, struts, cables, M, v_min, float(t_sum_core), Q_rigid
    )
    return {
        "d_f": d_f,
        "beta_star": float(accel["beta_star"]) if accel.get("beta_star") is not None else beta_star,
        "prestress_status": str(accel.get("prestress_status", "ok")),
        "accel_status": accel.get("accel_status"),
        "accel_delta2_opt": accel.get("accel_delta2_opt"),
        "v_min": v_min,
        "a_orth": accel.get("a_orth"),
    }


def jam_activate_and_certify_q85(
    P_start: np.ndarray,
    label: str,
    *,
    do_precompress: bool = True,
    max_act_rounds: int = 4,
) -> Dict[str, Any]:
    """
    Event-driven contact activation (SLTP tightening to close slack contacts before
    Stiemke cable confirmation) + Q=10^85 safe_chord_gn + Chebyshev rattler re-centering
    + Connelly buckling spectrum + exact automorphism/grain audit.
    """
    n = len(P_start)
    guard_not_confirm(n, f"jam_activate:{label}")
    P_cur = np.ascontiguousarray(P_start, dtype=np.float64)
    d_min, _ = c27._all_pairs_dmin_dmax(P_cur)
    if d_min < 1.0:
        P_cur = P_cur / d_min
    P_cur = P_cur - np.mean(P_cur, axis=0, keepdims=True)

    act_rounds_used = 0
    if do_precompress:
        # Step 1: High-accuracy SLTP compression + exact Q40 monotonic polish to close slack gaps
        res_d2 = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
            P_cur,
            r0=0.02,
            r_max=0.06,
            r_min=1e-12,
            max_iter=180,
            polish_iters=80,
            label=f"{label}_precomp",
        )
        if res_d2["exact_ratio_valid"]:
            xs40, ys40 = res_d2["xs40"], res_d2["ys40"]
            s40 = int(res_d2["oracle_q40"]["min_d2_int"])
            P_cur = c27.ints_to_norm_f64(xs40, ys40, s40, zero_mean=True)

    # Step 2: Event-driven contact activation loop (if Stiemke finds first-order descent z > 1e-7,
    # run fine-grained no-dilation SLTP to push into colliding struts/cables instead of dropping cables!)
    best_confirm = None
    best_gn = None
    best_xs85 = None
    best_ys85 = None
    best_oracle = None
    best_rec = None

    for act_it in range(max_act_rounds):
        act_rounds_used = act_it + 1
        xs40, ys40, or40 = c27.quantize_and_eval_q40(P_cur)
        s40 = int(or40["min_d2_int"])
        P_norm = c27.ints_to_norm_f64(xs40, ys40, s40, zero_mean=True)

        # Quick check on current contact pool before expensive GN
        V_p, S_p, C_p, _ = c27.extract_pool_1e6(P_norm, tol=1e-6)
        conf_pre = c27._stall_free_confirm_loop_norm(P_norm, V_p, S_p, C_p)
        if not conf_pre["ok"] and act_it + 1 < max_act_rounds:
            # Fine-grained SLTP compression to activate missing load-bearing struts/cables!
            res_fine = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
                P_norm,
                r0=0.005 / (3.0**act_it),
                r_max=0.02,
                r_min=1e-13,
                max_iter=140,
                polish_iters=80,
                label=f"{label}_act{act_it}",
            )
            if res_fine["exact_ratio_valid"]:
                P_cur = c27.ints_to_norm_f64(
                    res_fine["xs40"], res_fine["ys40"], int(res_fine["oracle_q40"]["min_d2_int"]), zero_mean=True
                )
                continue

        # Run full 100-digit safe_chord_gn + Chebyshev rattler re-centering
        gn = c27.run_adaptive_batch_drop_gn(P_norm, xs40, ys40, s40, max_drops=48)
        if not gn["gn_converged"]:
            if act_it + 1 < max_act_rounds:
                res_fine = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
                    P_norm,
                    r0=0.002,
                    r_max=0.01,
                    r_min=1e-13,
                    max_iter=120,
                    polish_iters=60,
                    label=f"{label}_gnretry{act_it}",
                )
                if res_fine["exact_ratio_valid"]:
                    P_cur = c27.ints_to_norm_f64(
                        res_fine["xs40"], res_fine["ys40"], int(res_fine["oracle_q40"]["min_d2_int"]), zero_mean=True
                    )
                    continue
            best_gn = gn
            best_confirm = {"ok": False, "confirm_status": f"gn_{gn['gn_status']}"}
            break

        # Re-center rattlers while keeping V_core_gn bit-identical!
        rec = chebyshev_recenter_rattlers(gn["xs85"], gn["ys85"], gn["V_core_gn"], Q=Q85)
        xs85, ys85 = rec["xs85"], rec["ys85"]
        or85 = c27.eval_exact_oracle_from_ints(xs85, ys85, Q85)
        s85 = int(or85["min_d2_int"])
        P85 = c27.ints_to_norm_f64(xs85, ys85, s85, zero_mean=True)

        conf = c27._stall_free_confirm_loop_norm(P85, gn["V_core_gn"], gn["S_core_gn"], gn["C_core_gn"])
        best_gn = gn
        best_confirm = conf
        best_xs85 = xs85
        best_ys85 = ys85
        best_oracle = or85
        best_rec = rec
        if conf["ok"]:
            break
        if act_it + 1 < max_act_rounds:
            res_fine = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
                P85,
                r0=0.002,
                r_max=0.01,
                r_min=1e-13,
                max_iter=120,
                polish_iters=60,
                label=f"{label}_postgn{act_it}",
            )
            if res_fine["exact_ratio_valid"]:
                P_cur = c27.ints_to_norm_f64(
                    res_fine["xs40"], res_fine["ys40"], int(res_fine["oracle_q40"]["min_d2_int"]), zero_mean=True
                )

    out: Dict[str, Any] = {
        "label": label,
        "n": n,
        "act_rounds_used": act_rounds_used,
        "gn_status": best_gn["gn_status"] if best_gn else "failed",
        "gn_converged": bool(best_gn["gn_converged"]) if best_gn else False,
        "confirm_ok": bool(best_confirm["ok"]) if best_confirm else False,
        "confirm_status": str(best_confirm["confirm_status"]) if best_confirm else "failed",
        "n_v_core": 0,
        "n_mob": n,
        "n_s_core": 0,
        "n_c_core": 0,
        "d_f": None,
        "beta_star": None,
        "prestress_status": None,
        "sym_order": None,
        "t1_exact_1e60": 0,
        "D_cert": None,
        "c_lo": None,
        "max_core_res_post": None,
        "xs85": best_xs85,
        "ys85": best_ys85,
        "oracle85": best_oracle,
        "v_core_gn": best_gn["V_core_gn"] if best_gn else [],
        "v_core_ids": [],
        "struts_core": [],
        "cables_core": [],
        "v_min": None,
    }

    if best_gn and best_gn["gn_converged"] and best_xs85 is not None and best_oracle is not None:
        s85 = int(best_oracle["min_d2_int"])
        b85 = int(best_oracle["max_d2_int"])
        P85 = c27.ints_to_norm_f64(best_xs85, best_ys85, s85, zero_mean=True)
        D_cert = float(c27.str_to_frac(best_oracle["D_hi_frac_str"]))
        c_lo = float(c27.str_to_frac(best_oracle["c_lo_frac_str"]))
        hull_ccw, _ = c27.exact_integer_convex_hull_ccw(best_xs85, best_ys85)
        sym_ord = int(c27.exact_hull_automorphism_order(best_xs85, best_ys85, hull_ccw))
        out["D_cert"] = D_cert
        out["c_lo"] = c_lo
        out["sym_order"] = sym_ord
        out["clearance_after"] = best_rec["clearance_after"] if best_rec else None

        if best_confirm and best_confirm["ok"]:
            v_core = [int(v) for v in best_confirm["v_core"]]
            s_core = [tuple(e) for e in best_confirm["s_core"]]
            c_core = [tuple(e) for e in best_confirm["c_core"]]
            out["v_core_ids"] = v_core
            out["struts_core"] = [list(e) for e in s_core]
            out["cables_core"] = [list(e) for e in c_core]
            out["n_v_core"] = len(v_core)
            out["n_mob"] = n - len(v_core)
            out["n_s_core"] = len(s_core)
            out["n_c_core"] = len(c_core)

            with mp.workdps(100):
                s_mp = mp.mpf(s85)
                D2_mp = mp.mpf(b85) / s_mp
                mr = mp.mpf(0)
                for i, j in s_core:
                    d2 = (best_xs85[i] - best_xs85[j]) ** 2 + (best_ys85[i] - best_ys85[j]) ** 2
                    r = abs(mp.mpf(d2) / s_mp - mp.mpf(1))
                    if r > mr:
                        mr = r
                for i, j in c_core:
                    d2 = (best_xs85[i] - best_xs85[j]) ** 2 + (best_ys85[i] - best_ys85[j]) ** 2
                    r = abs(mp.mpf(d2) / s_mp - D2_mp)
                    if r > mr:
                        mr = r
                out["max_core_res_post"] = float(mr)

            spec = compute_connelly_spectrum_and_kick_vec(P85, D_cert, v_core, s_core, c_core)
            out["d_f"] = spec["d_f"]
            out["beta_star"] = spec["beta_star"]
            out["prestress_status"] = spec["prestress_status"]
            out["v_min"] = spec["v_min"]
            grain = count_exact_1e60_unit_triangles(best_xs85, best_ys85, s85, v_core)
            out["t1_exact_1e60"] = int(grain["n_t1_approx_B"])
            out["k0_tri_count"] = int(grain["k0_tri_count"])

    return out


def _run_group1_job(job: Tuple[str, str, bool, Dict[str, Any]]) -> Tuple[Dict[str, Any], Optional[Tuple[str, Dict[str, Any]]]]:
    cid, ckey, in_gate_4, cert = job
    t0 = time.perf_counter()
    xs, ys, Q = load_cert_ints(cert)
    or0 = c27.eval_exact_oracle_from_ints(xs, ys, Q)
    P0 = c27.ints_to_norm_f64(xs, ys, int(or0["min_d2_int"]), zero_mean=True)
    res = jam_activate_and_certify_q85(P0, cid, do_precompress=True, max_act_rounds=4)
    cert_key = None
    cert_out = None
    if res["confirm_ok"] and res["xs85"] is not None:
        cert_key = f"28A2_g1_{cid}"
        cert_out = (
            cert_key,
            {
                "n": res["n"],
                "Q": str(Q85),
                "source_cert_key": ckey,
                "exact_ratio_valid": bool(res["oracle85"]["exact_ratio_valid"]),
                "raw_grid_unit_sep": bool(res["oracle85"]["raw_grid_unit_sep"]),
                "min_d2_int_str": str(res["oracle85"]["min_d2_int"]),
                "max_d2_int_str": str(res["oracle85"]["max_d2_int"]),
                "c_lo_frac_str": str(res["oracle85"]["c_lo_frac_str"]),
                "c_hi_frac_str": str(res["oracle85"]["c_hi_frac_str"]),
                "xs_int_str": [str(v) for v in res["xs85"]],
                "ys_int_str": [str(v) for v in res["ys85"]],
                "V_core_gn": res["v_core_gn"],
                "V_core_ids": res["v_core_ids"],
                "struts_core": res["struts_core"],
                "cables_core": res["cables_core"],
            },
        )
    row = {
        "cid": cid,
        "source_cert_key": ckey,
        "in_gate_28a2a": in_gate_4,
        "n": res["n"],
        "act_rounds_used": res["act_rounds_used"],
        "gn_status": res["gn_status"],
        "confirm_ok": res["confirm_ok"],
        "confirm_status": res["confirm_status"],
        "n_v_core": res["n_v_core"],
        "n_mob": res["n_mob"],
        "n_s_core": res["n_s_core"],
        "n_c_core": res["n_c_core"],
        "d_f": res["d_f"],
        "beta_star": res["beta_star"],
        "prestress_status": res["prestress_status"],
        "sym_order": res["sym_order"],
        "t1_exact_1e60": res["t1_exact_1e60"],
        "max_core_res_post": res["max_core_res_post"],
        "D_init": float(c27.str_to_frac(or0["D_hi_frac_str"])),
        "D_cert": res["D_cert"],
        "c_lo": res["c_lo"],
        "cert_key": cert_key,
        "elapsed_sec": float(time.perf_counter() - t0),
    }
    return row, cert_out


def _run_g2_kick_job(job: Tuple[np.ndarray, float, str]) -> Dict[str, Any]:
    P_try, signed_eps, label = job
    r_opt = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_try,
        r0=0.03,
        r_max=0.08,
        r_min=1e-12,
        max_iter=160,
        polish_iters=60,
        label=label,
    )
    if r_opt["exact_ratio_valid"]:
        D_try = float(c27.str_to_frac(r_opt["oracle_q40"]["D_hi_frac_str"]))
        P_out = c27.ints_to_norm_f64(
            r_opt["xs40"], r_opt["ys40"], int(r_opt["oracle_q40"]["min_d2_int"]), zero_mean=True
        )
        return {"valid": True, "D": D_try, "P": P_out, "eps": signed_eps}
    return {"valid": False, "D": None, "P": None, "eps": signed_eps}


def run_arm_28a2(
    c27_certs: Dict[str, Any],
    arm28a1_certs: Dict[str, Any],
    workers: int = 6,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    out_certs: Dict[str, Any] = {}

    # Group I: 5 failed_zero_cables + 4 Cycle 27B micro-odd winners (parallelized across workers)
    group1_specs = [
        ("506_freshwin", "27A_gn85_506_freshwin", False),
        ("697_c22win", "27A_gn85_697_c22win", False),
        ("26C_n1165", "27A_gn85_26C_n1165", True),
        ("26C_n1395", "27A_gn85_26C_n1395", True),
        ("26C_n1573", "27A_gn85_26C_n1573", True),
        ("27B_win_n697", "27B_winner_n697_q40", False),
        ("27B_win_n1165", "27B_winner_n1165_q40", False),
        ("27B_win_n1395", "27B_winner_n1395_q40", False),
        ("27B_win_n1573", "27B_winner_n1573_q40", True),
    ]
    g1_jobs = [(cid, ckey, in_gate_4, c27_certs[ckey]) for cid, ckey, in_gate_4 in group1_specs]
    group1_rows: List[Dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for row, cert_out in ex.map(_run_group1_job, g1_jobs):
            if cert_out is not None:
                out_certs[cert_out[0]] = cert_out[1]
            group1_rows.append(row)
            print(
                f"[28A-2 G1] {row['cid']:15s} ok={row['confirm_ok']} ({row['confirm_status']}) "
                f"v_core={row['n_v_core']} mob={row['n_mob']} c={row['n_c_core']} "
                f"d_f={row['d_f']} beta={row['beta_star']} T1={row['t1_exact_1e60']} "
                f"res={row['max_core_res_post']} ({row['elapsed_sec']:.1f}s)",
                flush=True,
            )

    # Group II: Iterated Connelly buckling-GN on the 3 beta* < 0 saddle cores (up to 5 rounds)
    group2_specs = [
        ("506_c22win", "28A1_recentered_506_c22win"),
        ("1483_uncon_c24win", "28A1_recentered_1483_uncon_c24win"),
        ("c25_winner_1573", "28A1_recentered_c25_winner_1573"),
    ]
    group2_rows: List[Dict[str, Any]] = []
    for cid, ckey in group2_specs:
        t0 = time.perf_counter()
        cert = arm28a1_certs[ckey]
        xs, ys, Q = load_cert_ints(cert)
        n = len(xs)
        or_cur = c27.eval_exact_oracle_from_ints(xs, ys, Q)
        s_cur = int(or_cur["min_d2_int"])
        P_cur = c27.ints_to_norm_f64(xs, ys, s_cur, zero_mean=True)
        D_cur = float(c27.str_to_frac(or_cur["D_hi_frac_str"]))
        v_core = [int(v) for v in cert["V_core_ids"]]
        s_core = [tuple(e) for e in cert["struts_core"]]
        c_core = [tuple(e) for e in cert["cables_core"]]
        spec = compute_connelly_spectrum_and_kick_vec(P_cur, D_cur, v_core, s_core, c_core)

        rounds_log: List[Dict[str, Any]] = [
            {
                "round": 0,
                "D_cert": D_cur,
                "c_lo": float(c27.str_to_frac(or_cur["c_lo_frac_str"])),
                "n_v_core": len(v_core),
                "n_mob": n - len(v_core),
                "d_f": spec["d_f"],
                "beta_star": spec["beta_star"],
                "prestress_status": spec["prestress_status"],
            }
        ]
        last_res = None
        final_cert_key = None
        stop_reason = "already_stable"

        for r_idx in range(1, 6):
            beta = spec["beta_star"]
            v_min = spec["v_min"]
            if spec["d_f"] == 0:
                stop_reason = "infinitesimally_rigid"
                break
            if beta is None or v_min is None:
                stop_reason = f"no_buckling_vec:{spec['prestress_status']}"
                break
            if beta >= -1e-12:
                stop_reason = "prestress_stable_beta_ge_0"
                break

            # Build normalized full-space buckling kick
            kick_full = np.zeros((n, 2), dtype=np.float64)
            for vi, v in enumerate(v_core):
                kick_full[v, 0] = v_min[2 * vi]
                kick_full[v, 1] = v_min[2 * vi + 1]
            max_disp = float(np.max(np.hypot(kick_full[:, 0], kick_full[:, 1])))
            if max_disp <= 1e-15:
                stop_reason = "zero_kick"
                break
            kick_unit = kick_full / max_disp

            best_cand_P = None
            best_cand_D = D_cur
            best_eps = None
            kick_jobs = [
                (P_cur + (sign * eps) * kick_unit, sign * eps, f"{cid}_r{r_idx}_{sign:+.0f}_{eps}")
                for sign in (+1.0, -1.0)
                for eps in (2e-3, 8e-3, 2.5e-2)
            ]
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(kick_jobs))) as ex:
                for kr in ex.map(_run_g2_kick_job, kick_jobs):
                    if kr["valid"] and kr["D"] < best_cand_D - 1e-10:
                        best_cand_D = kr["D"]
                        best_cand_P = kr["P"]
                        best_eps = kr["eps"]

            if best_cand_P is None:
                stop_reason = "no_strict_descent_on_kick"
                break

            res_r = jam_activate_and_certify_q85(
                best_cand_P, f"{cid}_buck_r{r_idx}", do_precompress=False, max_act_rounds=3
            )
            last_res = res_r
            rounds_log.append(
                {
                    "round": r_idx,
                    "kick_eps": best_eps,
                    "D_post_sltp": best_cand_D,
                    "confirm_ok": res_r["confirm_ok"],
                    "confirm_status": res_r["confirm_status"],
                    "D_cert": res_r["D_cert"],
                    "c_lo": res_r["c_lo"],
                    "n_v_core": res_r["n_v_core"],
                    "n_mob": res_r["n_mob"],
                    "d_f": res_r["d_f"],
                    "beta_star": res_r["beta_star"],
                    "sym_order": res_r["sym_order"],
                    "t1_exact_1e60": res_r["t1_exact_1e60"],
                }
            )
            print(
                f"[28A-2 G2] {cid:18s} r={r_idx} eps={best_eps:+.3f} D={res_r['D_cert']} "
                f"ok={res_r['confirm_ok']} mob={res_r['n_mob']} d_f={res_r['d_f']} beta={res_r['beta_star']}",
                flush=True,
            )

            if not res_r["confirm_ok"] or res_r["xs85"] is None:
                stop_reason = f"rejam_failed:{res_r['confirm_status']}"
                break

            # Advance state
            s_cur = int(res_r["oracle85"]["min_d2_int"])
            P_cur = c27.ints_to_norm_f64(res_r["xs85"], res_r["ys85"], s_cur, zero_mean=True)
            D_cur = float(res_r["D_cert"])
            v_core = list(res_r["v_core_ids"])
            s_core = [tuple(e) for e in res_r["struts_core"]]
            c_core = [tuple(e) for e in res_r["cables_core"]]
            spec = {
                "d_f": res_r["d_f"],
                "beta_star": res_r["beta_star"],
                "prestress_status": res_r["prestress_status"],
                "v_min": res_r["v_min"],
            }
            if r_idx == 5 and spec["beta_star"] is not None and spec["beta_star"] < -1e-12:
                stop_reason = "cap_5_rounds_still_negative_beta"
            elif spec["d_f"] == 0:
                stop_reason = "infinitesimally_rigid"
                break
            elif spec["beta_star"] is not None and spec["beta_star"] >= -1e-12:
                stop_reason = "prestress_stable_beta_ge_0"
                break

        if last_res is not None and last_res["confirm_ok"] and last_res["xs85"] is not None:
            final_cert_key = f"28A2_g2_{cid}_final"
            out_certs[final_cert_key] = {
                "n": n,
                "Q": str(Q85),
                "source_cert_key": ckey,
                "exact_ratio_valid": bool(last_res["oracle85"]["exact_ratio_valid"]),
                "raw_grid_unit_sep": bool(last_res["oracle85"]["raw_grid_unit_sep"]),
                "min_d2_int_str": str(last_res["oracle85"]["min_d2_int"]),
                "max_d2_int_str": str(last_res["oracle85"]["max_d2_int"]),
                "c_lo_frac_str": str(last_res["oracle85"]["c_lo_frac_str"]),
                "c_hi_frac_str": str(last_res["oracle85"]["c_hi_frac_str"]),
                "xs_int_str": [str(v) for v in last_res["xs85"]],
                "ys_int_str": [str(v) for v in last_res["ys85"]],
                "V_core_gn": last_res["v_core_gn"],
                "V_core_ids": last_res["v_core_ids"],
                "struts_core": last_res["struts_core"],
                "cables_core": last_res["cables_core"],
            }

        final_round = rounds_log[-1]
        group2_rows.append(
            {
                "cid": cid,
                "n": n,
                "stop_reason": stop_reason,
                "rounds_completed": len(rounds_log) - 1,
                "D_start": rounds_log[0]["D_cert"],
                "D_final": final_round.get("D_cert"),
                "c_lo_start": rounds_log[0]["c_lo"],
                "c_lo_final": final_round.get("c_lo"),
                "n_mob_start": rounds_log[0]["n_mob"],
                "n_mob_final": final_round.get("n_mob"),
                "d_f_final": final_round.get("d_f"),
                "beta_star_final": final_round.get("beta_star"),
                "sym_order_final": final_round.get("sym_order"),
                "final_cert_key": final_cert_key,
                "rounds": rounds_log,
                "elapsed_sec": float(time.perf_counter() - t0),
            }
        )

    return {"group1_zero_cable_recovery": group1_rows, "group2_iterated_buckling": group2_rows}, out_certs


# ---------------------------------------------------------------------------
# ARM 28B: Exact Circular-Arc Arrangement pi_0(F_i) & m in {1, 2, 3} MWIS
# ---------------------------------------------------------------------------


def _circle_intersections(
    c1: np.ndarray, r1: float, c2: np.ndarray, r2: float, tol: float = 1e-10
) -> List[np.ndarray]:
    dx = float(c2[0] - c1[0])
    dy = float(c2[1] - c1[1])
    d = math.hypot(dx, dy)
    if d < 1e-13:
        return []
    if d > r1 + r2 + tol or d < abs(r1 - r2) - tol:
        return []
    a = (r1 * r1 - r2 * r2 + d * d) / (2.0 * d)
    h2 = r1 * r1 - a * a
    if h2 < -tol:
        return []
    h = math.sqrt(max(0.0, h2))
    xm = c1[0] + a * dx / d
    ym = c1[1] + a * dy / d
    if h <= 1e-12:
        return [np.array([xm, ym], dtype=np.float64)]
    rx = -dy * (h / d)
    ry = dx * (h / d)
    return [
        np.array([xm + rx, ym + ry], dtype=np.float64),
        np.array([xm - rx, ym - ry], dtype=np.float64),
    ]


def _seg_min_dist_to_points(a: np.ndarray, b: np.ndarray, pts: np.ndarray) -> float:
    ab = b - a
    l2 = float(ab[0] * ab[0] + ab[1] * ab[1])
    if l2 <= 1e-24:
        diffs = pts - a
        return float(np.min(np.hypot(diffs[:, 0], diffs[:, 1])))
    t = ((pts[:, 0] - a[0]) * ab[0] + (pts[:, 1] - a[1]) * ab[1]) / l2
    t = np.clip(t, 0.0, 1.0)
    px = a[0] + t * ab[0]
    py = a[1] + t * ab[1]
    return float(np.min(np.hypot(pts[:, 0] - px, pts[:, 1] - py)))


def _segments_intersect(p1: np.ndarray, q1: np.ndarray, p2: np.ndarray, q2: np.ndarray) -> bool:
    def orient(a: np.ndarray, b: np.ndarray, c: np.ndarray) -> float:
        return float((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))

    o1 = orient(p1, q1, p2)
    o2 = orient(p1, q1, q2)
    o3 = orient(p2, q2, p1)
    o4 = orient(p2, q2, q1)
    if (o1 * o2 < 0.0) and (o3 * o4 < 0.0):
        return True
    return False


def analyze_m1_circular_arc_arrangement(
    P: np.ndarray, D: float, hull_idxs: List[int], v_idx: int, local_rad: float = 3.5
) -> Dict[str, Any]:
    """
    Exact 2D circular-arc boundary arrangement analysis of F(B) for B = A \\ {v_idx}.
    Determines exact path-component count pi_0(F_i) (both local and global vacancy check),
    straight-chord obstruction vs same-component circular-arc connectivity, mutual exclusivity
    dist(p, p') < 1, local jamming, and sqrt(3) < ell < 2 bridge crossing classification.
    """
    n = len(P)
    p0 = P[v_idx]
    mask = np.ones(n, dtype=bool)
    mask[v_idx] = False
    B_idxs = np.nonzero(mask)[0]
    B_pts = P[B_idxs]
    H_idxs = [h for h in hull_idxs if h != v_idx]
    H_pts = P[H_idxs]

    def is_feasible(pt: np.ndarray, tol: float = 1e-8) -> bool:
        d_all = np.hypot(B_pts[:, 0] - pt[0], B_pts[:, 1] - pt[1])
        if float(np.min(d_all)) < 1.0 - tol:
            return False
        d_hull = np.hypot(H_pts[:, 0] - pt[0], H_pts[:, 1] - pt[1])
        if float(np.max(d_hull)) > D + tol:
            return False
        return True

    # Active circles in neighborhood of p0:
    # 1. Unit circles C_b (r=1) for b in B within local_rad + 1.1 of p0
    d_from_p0 = np.hypot(B_pts[:, 0] - p0[0], B_pts[:, 1] - p0[1])
    near_local_mask = d_from_p0 <= local_rad + 1.2
    unit_b_idxs = B_idxs[near_local_mask]

    # 2. Outer D-circles C_q (r=D) for q in H whose boundary comes within local_rad + 1.0 of p0
    d_h_p0 = np.hypot(H_pts[:, 0] - p0[0], H_pts[:, 1] - p0[1])
    active_h_idxs = [H_idxs[k] for k in range(len(H_idxs)) if abs(float(d_h_p0[k]) - D) <= local_rad + 1.2]

    circles: List[Tuple[str, int, np.ndarray, float]] = []
    for b in unit_b_idxs:
        circles.append(("unit", int(b), P[int(b)], 1.0))
    for q in active_h_idxs:
        circles.append(("diam", int(q), P[int(q)], D))

    # Generate all feasible circle-circle intersection vertices
    raw_verts: List[Tuple[np.ndarray, Set[int]]] = []
    nc = len(circles)
    for i in range(nc):
        _, _, c1, r1 = circles[i]
        for j in range(i + 1, nc):
            _, _, c2, r2 = circles[j]
            pts_ij = _circle_intersections(c1, r1, c2, r2, tol=1e-9)
            for pt in pts_ij:
                if float(np.hypot(pt[0] - p0[0], pt[1] - p0[1])) <= local_rad and is_feasible(pt, tol=1e-8):
                    raw_verts.append((pt, {i, j}))

    # Merge coincident vertices within 1e-7
    verts: List[np.ndarray] = []
    vert_circles: List[Set[int]] = []
    for pt, cset in raw_verts:
        merged = False
        for k, v_old in enumerate(verts):
            if float(np.hypot(pt[0] - v_old[0], pt[1] - v_old[1])) < 1e-7:
                vert_circles[k].update(cset)
                merged = True
                break
        if not merged:
            verts.append(pt)
            vert_circles.append(set(cset))

    # Add p0 itself as vertex 0 (or merge if already on a vertex)
    p0_vid = None
    for k, v_old in enumerate(verts):
        if float(np.hypot(p0[0] - v_old[0], p0[1] - v_old[1])) < 1e-7:
            p0_vid = k
            break
    if p0_vid is None:
        p0_vid = len(verts)
        verts.append(p0.copy())
        vert_circles.append(set())

    nv = len(verts)
    # Also associate vertices lying on circle c within 1e-7 (handles triple tangencies cleanly)
    for ci, (_, _, cc, cr) in enumerate(circles):
        for vi in range(nv):
            if abs(float(np.hypot(verts[vi][0] - cc[0], verts[vi][1] - cc[1])) - cr) < 1e-7:
                vert_circles[vi].add(ci)

    # Union-Find over boundary vertices + feasible circular arcs
    parent = list(range(nv))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    n_feasible_arcs = 0
    for ci, (_, _, cc, cr) in enumerate(circles):
        on_c = [vi for vi in range(nv) if ci in vert_circles[vi]]
        if len(on_c) < 2:
            continue
        ang_v = sorted(
            ((math.atan2(float(verts[vi][1] - cc[1]), float(verts[vi][0] - cc[0])), vi) for vi in on_c),
            key=lambda t: t[0],
        )
        m = len(ang_v)
        for k in range(m):
            a1, v1 = ang_v[k]
            a2, v2 = ang_v[(k + 1) % m]
            da = a2 - a1
            if da <= 0.0:
                da += 2.0 * math.pi
            amid = a1 + 0.5 * da
            mid_pt = np.array([cc[0] + cr * math.cos(amid), cc[1] + cr * math.sin(amid)], dtype=np.float64)
            if is_feasible(mid_pt, tol=1e-8):
                union(v1, v2)
                n_feasible_arcs += 1

    # Merge any two components connected by a strictly feasible straight interior segment!
    # (Covers p0 inside interior of F(B), and inner obstacle islands inside a wide face!)
    comps_map: Dict[int, List[int]] = {}
    for vi in range(nv):
        comps_map.setdefault(find(vi), []).append(vi)

    comp_roots = list(comps_map.keys())
    if len(comp_roots) > 1:
        merged_any = True
        while merged_any:
            merged_any = False
            comps_map = {}
            for vi in range(nv):
                comps_map.setdefault(find(vi), []).append(vi)
            comp_roots = list(comps_map.keys())
            for a_i in range(len(comp_roots)):
                for b_i in range(a_i + 1, len(comp_roots)):
                    ra, rb = comp_roots[a_i], comp_roots[b_i]
                    if find(ra) == find(rb):
                        continue
                    va_list = comps_map[ra]
                    vb_list = comps_map[rb]
                    # Check closest pairs between the two components
                    best_pairs: List[Tuple[float, int, int]] = []
                    for va in va_list:
                        for vb in vb_list:
                            d = float(np.hypot(verts[va][0] - verts[vb][0], verts[va][1] - verts[vb][1]))
                            best_pairs.append((d, va, vb))
                    best_pairs.sort()
                    for _, va, vb in best_pairs[:8]:
                        if _seg_min_dist_to_points(verts[va], verts[vb], B_pts) >= 1.0 - 1e-8:
                            # Since H_D(B) is convex and va, vb in H_D(B), the entire segment is in H_D(B)!
                            union(va, vb)
                            merged_any = True
                            break
                    if merged_any:
                        break
                if merged_any:
                    break

    # Final components
    final_comps: Dict[int, List[int]] = {}
    for vi in range(nv):
        final_comps.setdefault(find(vi), []).append(vi)

    p0_root = find(p0_vid)
    comp_list = list(final_comps.values())
    pi0_local = len(comp_list)

    # Check furthest vertex in SAME component as p0 with obstructed straight chord!
    same_comp_vids = final_comps[p0_root]
    max_same_dist = 0.0
    n_same_chord_obstructed = 0
    max_same_chord_obstructed_dist = 0.0
    for vi in same_comp_vids:
        d = float(np.hypot(verts[vi][0] - p0[0], verts[vi][1] - p0[1]))
        if d > max_same_dist:
            max_same_dist = d
        if d > 1e-5:
            if _seg_min_dist_to_points(p0, verts[vi], B_pts) < 1.0 - 1e-7:
                n_same_chord_obstructed += 1
                if d > max_same_chord_obstructed_dist:
                    max_same_chord_obstructed_dist = d

    # Classify every OTHER connected component (pi_0 >= 2)
    other_components: List[Dict[str, Any]] = []
    n_disc_subunit_jammed = 0
    for root, vids in final_comps.items():
        if root == p0_root:
            continue
        pts_c = np.array([verts[vi] for vi in vids], dtype=np.float64)
        c_diam = float(np.max(spatial.distance.pdist(pts_c))) if len(pts_c) >= 2 else 0.0
        dists_to_p0 = np.hypot(pts_c[:, 0] - p0[0], pts_c[:, 1] - p0[1])
        best_k = int(np.argmin(dists_to_p0))
        rep_pt = pts_c[best_k]
        dist_p0_rep = float(dists_to_p0[best_k])
        subunit = dist_p0_rep < 1.0 - 1e-8
        vacancy = dist_p0_rep >= 1.0 - 1e-8

        # Check local jamming of this component: diameter < 1e-6 (point component!)
        locally_jammed = c_diam < 1e-6

        # Check whether [p0, rep_pt] crosses a bridge [b1, b2] with sqrt(3) < ell < 2
        crossing_bridge_ell: Optional[float] = None
        for i_u in range(len(unit_b_idxs)):
            b1 = int(unit_b_idxs[i_u])
            for j_u in range(i_u + 1, len(unit_b_idxs)):
                b2 = int(unit_b_idxs[j_u])
                ell = float(np.hypot(P[b1, 0] - P[b2, 0], P[b1, 1] - P[b2, 1]))
                if ell < 2.0 + 1e-6 and _segments_intersect(p0, rep_pt, P[b1], P[b2]):
                    if crossing_bridge_ell is None or ell < crossing_bridge_ell:
                        crossing_bridge_ell = ell

        if subunit and locally_jammed:
            n_disc_subunit_jammed += 1

        other_components.append(
            {
                "n_verts": len(vids),
                "comp_diam": c_diam,
                "dist_to_p0": dist_p0_rep,
                "is_subunit_lt_1": subunit,
                "is_vacancy_ge_1": vacancy,
                "locally_jammed": locally_jammed,
                "crossing_bridge_ell": crossing_bridge_ell,
                "rep_xy": [float(rep_pt[0]), float(rep_pt[1])],
            }
        )

    return {
        "v_idx": int(v_idx),
        "n_arrangement_verts": nv,
        "n_feasible_arcs": n_feasible_arcs,
        "pi0_local": int(pi0_local),
        "max_same_comp_dist": float(max_same_dist),
        "n_same_comp_chord_obstructed": int(n_same_chord_obstructed),
        "max_same_comp_chord_obstructed_dist": float(max_same_chord_obstructed_dist),
        "n_other_components": len(other_components),
        "n_disc_subunit_jammed": int(n_disc_subunit_jammed),
        "other_components": other_components,
    }


def _check_cluster_local_jamming(
    P_full: np.ndarray, D: float, cluster_idxs: List[int]
) -> Tuple[bool, float]:
    """
    Test whether cluster C has ZERO first-order feasible displacement inside frozen B = A \\ C.
    Maximize sum_i (|dx_i| + |dy_i|) via L1-probes along coordinate axes subject to linearized
    unit-separation and diameter constraints. Returns (is_locally_jammed, max_l1_step).
    """
    n = len(P_full)
    m = len(cluster_idxs)
    cmap = {v: i for i, v in enumerate(cluster_idxs)}
    cset = set(cluster_idxs)
    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    b_ub: List[float] = []
    rid = 0

    for v in cluster_idxs:
        iv = cmap[v]
        diffs = P_full[v] - P_full
        dists = np.hypot(diffs[:, 0], diffs[:, 1])
        dists[v] = 1e9
        near_us = np.nonzero(dists <= 1.0 + 1e-5)[0]
        for u_raw in near_us:
            u = int(u_raw)
            if (u in cset) and u < v:
                continue
            d = float(dists[u])
            ux, uy = float(diffs[u, 0]) / d, float(diffs[u, 1]) / d
            # -(ux*(dx_v - dx_u) + uy*(dy_v - dy_u)) <= d - 1.0
            rows.extend([rid, rid])
            cols.extend([2 * iv, 2 * iv + 1])
            vals.extend([-ux, -uy])
            if u in cset:
                iu = cmap[u]
                rows.extend([rid, rid])
                cols.extend([2 * iu, 2 * iu + 1])
                vals.extend([ux, uy])
            b_ub.append(max(0.0, d - 1.0))
            rid += 1

        dists[v] = 0.0
        far_us = np.nonzero(dists >= D - 1e-5)[0]
        for u_raw in far_us:
            u = int(u_raw)
            if (u in cset) and u < v:
                continue
            d = float(dists[u])
            ux, uy = float(diffs[u, 0]) / d, float(diffs[u, 1]) / d
            rows.extend([rid, rid])
            cols.extend([2 * iv, 2 * iv + 1])
            vals.extend([ux, uy])
            if u in cset:
                iu = cmap[u]
                rows.extend([rid, rid])
                cols.extend([2 * iu, 2 * iu + 1])
                vals.extend([-ux, -uy])
            b_ub.append(max(0.0, D - d))
            rid += 1

    if rid == 0:
        return False, 1.0

    A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(rid, 2 * m), dtype=np.float64)
    b_arr = np.array(b_ub, dtype=np.float64)
    bounds = [(-1.0, 1.0)] * (2 * m)
    max_move = 0.0
    for k in range(2 * m):
        for sgn in (+1.0, -1.0):
            c_obj = np.zeros(2 * m, dtype=np.float64)
            c_obj[k] = -sgn
            res = c27.linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_arr, bounds=bounds, method="highs-ds", presolve=True)
            if res.success and res.x is not None:
                val = float(sgn * res.x[k])
                if val > max_move:
                    max_move = val
    return bool(max_move < 1e-5), float(max_move)


def search_cooperative_m23_switches(
    P: np.ndarray,
    D: float,
    mobile_idxs: List[int],
    rng: np.random.Generator,
    max_clusters: int = 40,
) -> Dict[str, Any]:
    """
    Search adjacent m in {2, 3} clusters in mobile_idxs with ALL other n - m vertices frozen
    (100% baseline-consistent — zero unselected-mobile c4 collisions).
    Tests for distinct, feasible, non-vacancy, barrier-separated, locally jammed cluster states.
    """
    n = len(P)
    nm = len(mobile_idxs)
    if nm < 2:
        return {"n_clusters_tested": 0, "n_distinct_feasible": 0, "n_barrier_jammed": 0, "clusters": []}

    # Build mobile proximity graph (dist <= 2.3)
    adj: Dict[int, List[int]] = {u: [] for u in mobile_idxs}
    clusters: List[List[int]] = []
    for i in range(nm):
        u = mobile_idxs[i]
        for j in range(i + 1, nm):
            v = mobile_idxs[j]
            if float(np.hypot(P[u, 0] - P[v, 0], P[u, 1] - P[v, 1])) <= 2.3:
                adj[u].append(v)
                adj[v].append(u)
                clusters.append([u, v])

    # Connected m=3 clusters
    triples_seen: Set[Tuple[int, int, int]] = set()
    for u in mobile_idxs:
        nu = adj[u]
        for a_i in range(len(nu)):
            for b_i in range(a_i + 1, len(nu)):
                tri = tuple(sorted((u, nu[a_i], nu[b_i])))
                if tri not in triples_seen:
                    triples_seen.add(tri)
                    clusters.append(list(tri))

    clusters = clusters[:max_clusters]
    n_distinct_feasible = 0
    n_barrier_jammed = 0
    found_details: List[Dict[str, Any]] = []

    for cl in clusters:
        m = len(cl)
        cset = set(cl)
        frozen_idxs = [i for i in range(n) if i not in cset]
        B_pts = P[frozen_idxs]
        orig_pts = P[cl].copy()
        centroid = np.mean(orig_pts, axis=0)

        # Build 20 deterministic perturbations (T1 rotations, mirror flips, kicks)
        inits: List[np.ndarray] = []
        for ang_deg in (30, 60, 90, 120, 150, 180, -30, -60, -90):
            th = math.radians(ang_deg)
            Rmat = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
            inits.append(centroid + (orig_pts - centroid) @ Rmat.T)
        # Mirror flips across 3 axes
        for ang_deg in (0, 60, 120):
            th = math.radians(ang_deg)
            ux, uy = math.cos(th), math.sin(th)
            Mmat = np.array([[2 * ux * ux - 1, 2 * ux * uy], [2 * ux * uy, 2 * uy * uy - 1]])
            inits.append(centroid + (orig_pts - centroid) @ Mmat.T)
        # Random kicks inside pocket
        for _ in range(8):
            inits.append(orig_pts + rng.normal(0.0, 0.25, size=(m, 2)))

        distinct_states: List[np.ndarray] = [orig_pts]
        state_meta: List[Dict[str, Any]] = []

        for X0 in inits:
            # Project X0 to max-clearance inside frozen B_pts via 25 SLP steps
            X = X0.copy()
            step_r = 0.08
            for _ in range(25):
                # Quick evaluation
                rows, cols, vals, b_ub = [], [], [], []
                rid = 0
                for a in range(m):
                    diffs_B = X[a] - B_pts
                    dB = np.hypot(diffs_B[:, 0], diffs_B[:, 1])
                    for u in np.nonzero(dB < 1.35)[0]:
                        d = max(float(dB[u]), 1e-9)
                        ux, uy = float(diffs_B[u, 0]) / d, float(diffs_B[u, 1]) / d
                        rows.extend([rid, rid, rid])
                        cols.extend([2 * a, 2 * a + 1, 2 * m])
                        vals.extend([-ux, -uy, 1.0])
                        b_ub.append(d - 1.0)
                        rid += 1
                    for u in np.nonzero(dB > D - 0.35)[0]:
                        d = max(float(dB[u]), 1e-9)
                        ux, uy = float(diffs_B[u, 0]) / d, float(diffs_B[u, 1]) / d
                        rows.extend([rid, rid, rid])
                        cols.extend([2 * a, 2 * a + 1, 2 * m])
                        vals.extend([ux, uy, 1.0])
                        b_ub.append(D - d)
                        rid += 1
                    for b in range(a + 1, m):
                        dx, dy = float(X[a, 0] - X[b, 0]), float(X[a, 1] - X[b, 1])
                        d = max(math.hypot(dx, dy), 1e-9)
                        if d < 1.35:
                            ux, uy = dx / d, dy / d
                            rows.extend([rid, rid, rid, rid, rid])
                            cols.extend([2 * a, 2 * a + 1, 2 * b, 2 * b + 1, 2 * m])
                            vals.extend([-ux, -uy, ux, uy, 1.0])
                            b_ub.append(d - 1.0)
                            rid += 1
                if rid == 0:
                    break
                A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(rid, 2 * m + 1), dtype=np.float64)
                c_obj = np.zeros(2 * m + 1, dtype=np.float64)
                c_obj[2 * m] = -1.0
                bnds = [(-step_r, step_r)] * (2 * m) + [(-2.0, 0.2)]
                res = c27.linprog_highs(c=c_obj, A_ub=A_ub, b_ub=np.array(b_ub), bounds=bnds, method="highs-ds", presolve=True)
                if not res.success or res.x is None:
                    step_r *= 0.5
                    continue
                X = X + res.x[: 2 * m].reshape((m, 2))
                if float(res.x[2 * m]) > 1e-6:
                    step_r = min(0.05, step_r * 0.8)
                else:
                    step_r *= 0.7
                if step_r < 1e-7:
                    break

            # Verify strict feasibility
            P_cand = P.copy()
            P_cand[cl] = X
            d_min_c, d_max_c = c27._all_pairs_dmin_dmax(P_cand)
            if d_min_c < 1.0 - 1e-8 or d_max_c > D + 1e-8:
                continue

            # Check Hausdorff distinctness up to permutation of cluster vertices
            def perm_hausdorff(A_pts: np.ndarray, B_p: np.ndarray) -> float:
                from itertools import permutations

                best_h = float("inf")
                for perm in permutations(range(m)):
                    hd = float(np.max(np.hypot(A_pts[:, 0] - B_p[list(perm), 0], A_pts[:, 1] - B_p[list(perm), 1])))
                    if hd < best_h:
                        best_h = hd
                return best_h

            if any(perm_hausdorff(X, S_old) < 1e-3 for S_old in distinct_states):
                continue

            # Test non-vacancy: can any point of X be added to P without violating separation/diam?
            has_vacancy = False
            for a in range(m):
                d_to_all = np.hypot(P[:, 0] - X[a, 0], P[:, 1] - X[a, 1])
                if float(np.min(d_to_all)) >= 1.0 - 1e-7 and float(np.max(d_to_all)) <= D + 1e-7:
                    has_vacancy = True
                    break

            # Test straight-line barrier separation (best permutation matching)
            from itertools import permutations

            best_perm = min(
                permutations(range(m)),
                key=lambda pm: float(np.sum((X[list(pm)] - orig_pts) ** 2)),
            )
            X_matched = X[list(best_perm)]
            min_path_sep = float("inf")
            for t in np.linspace(0.05, 0.95, 19):
                P_mid = P.copy()
                P_mid[cl] = (1.0 - t) * orig_pts + t * X_matched
                dm_mid, _ = c27._all_pairs_dmin_dmax(P_mid)
                if dm_mid < min_path_sep:
                    min_path_sep = dm_mid
            straight_barrier = min_path_sep < 1.0 - 1e-4

            is_jammed, max_l1 = _check_cluster_local_jamming(P_cand, D, cl)
            distinct_states.append(X)
            n_distinct_feasible += 1
            if (not has_vacancy) and straight_barrier and is_jammed:
                n_barrier_jammed += 1
            state_meta.append(
                {
                    "hausdorff_from_orig": perm_hausdorff(X, orig_pts),
                    "has_vacancy": has_vacancy,
                    "min_straight_path_sep": float(min_path_sep),
                    "straight_barrier": straight_barrier,
                    "locally_jammed": is_jammed,
                    "max_l1_rattle": max_l1,
                }
            )

        if state_meta:
            found_details.append({"cluster": cl, "m": m, "n_alt_states": len(state_meta), "states": state_meta})

    return {
        "n_clusters_tested": len(clusters),
        "n_distinct_feasible": n_distinct_feasible,
        "n_barrier_jammed": n_barrier_jammed,
        "clusters": found_details,
    }


def run_arm_28b(
    arm28a1_certs: Dict[str, Any],
    arm28a2_res: Dict[str, Any],
    arm28a2_certs: Dict[str, Any],
) -> Dict[str, Any]:
    targets: List[Tuple[str, Dict[str, Any]]] = []
    for k, cert in arm28a1_certs.items():
        targets.append((k, cert))
    # Also include every Arm 28A-2 confirmed beta* >= 0 (or d_f == 0) core with n_mob > 0
    for row in arm28a2_res["group1_zero_cable_recovery"]:
        ck = row.get("cert_key")
        if ck and ck in arm28a2_certs and row["n_mob"] > 0:
            if row["d_f"] == 0 or (row["beta_star"] is not None and row["beta_star"] >= -1e-12):
                targets.append((ck, arm28a2_certs[ck]))
    for row in arm28a2_res["group2_iterated_buckling"]:
        ck = row.get("final_cert_key")
        if ck and ck in arm28a2_certs and (row["n_mob_final"] or 0) > 0:
            if row["d_f_final"] == 0 or (
                row["beta_star_final"] is not None and row["beta_star_final"] >= -1e-12
            ):
                targets.append((ck, arm28a2_certs[ck]))

    results: List[Dict[str, Any]] = []
    total_k_disc_m1 = 0
    total_m23_barrier_jammed = 0

    for label, cert in targets:
        t0 = time.perf_counter()
        xs, ys, Q = load_cert_ints(cert)
        n = len(xs)
        or85 = c27.eval_exact_oracle_from_ints(xs, ys, Q)
        s85 = int(or85["min_d2_int"])
        P = c27.ints_to_norm_f64(xs, ys, s85, zero_mean=True)
        D = float(c27.str_to_frac(or85["D_hi_frac_str"]))
        hull_ccw, _ = c27.exact_integer_convex_hull_ccw(xs, ys)

        v_core_ids = set(int(v) for v in cert["V_core_ids"])
        mobile_idxs = sorted(i for i in range(n) if i not in v_core_ids)

        m1_rows: List[Dict[str, Any]] = []
        n_pi0_ge_2 = 0
        n_disc_subunit_jammed = 0
        n_same_comp_obstructed_chord_sites = 0
        for v in mobile_idxs:
            m1 = analyze_m1_circular_arc_arrangement(P, D, hull_ccw, v)
            m1_rows.append(m1)
            if m1["pi0_local"] >= 2:
                n_pi0_ge_2 += 1
            if m1["n_disc_subunit_jammed"] > 0:
                n_disc_subunit_jammed += 1
            if m1["n_same_comp_chord_obstructed"] > 0:
                n_same_comp_obstructed_chord_sites += 1

        rng = np.random.default_rng(c27.deterministic_seed("28B_m23", label, n))
        m23 = search_cooperative_m23_switches(P, D, mobile_idxs, rng, max_clusters=40)

        total_k_disc_m1 += n_disc_subunit_jammed
        total_m23_barrier_jammed += int(m23["n_barrier_jammed"])

        rec = {
            "label": label,
            "n": n,
            "n_v_core_ids": len(v_core_ids),
            "n_mobile": len(mobile_idxs),
            "m1_summary": {
                "n_sites_analyzed": len(mobile_idxs),
                "n_sites_pi0_ge_2": n_pi0_ge_2,
                "k_disc_m1_subunit_jammed": n_disc_subunit_jammed,
                "n_sites_same_comp_obstructed_chord": n_same_comp_obstructed_chord_sites,
                "max_same_comp_rattle_diam": max((r["max_same_comp_dist"] for r in m1_rows), default=0.0),
                "pi0_ge_2_sites": [r for r in m1_rows if r["pi0_local"] >= 2],
                "same_comp_obstructed_examples": [
                    {
                        "v_idx": r["v_idx"],
                        "pi0_local": r["pi0_local"],
                        "max_same_comp_dist": r["max_same_comp_dist"],
                        "max_same_comp_chord_obstructed_dist": r["max_same_comp_chord_obstructed_dist"],
                    }
                    for r in m1_rows
                    if r["n_same_comp_chord_obstructed"] > 0
                ][:10],
            },
            "m23_summary": m23,
            "elapsed_sec": float(time.perf_counter() - t0),
        }
        results.append(rec)
        print(
            f"[28B] {label:32s} n={n:4d} mob={len(mobile_idxs):2d} | "
            f"m=1: pi0>=2={n_pi0_ge_2}, k_disc_jammed={n_disc_subunit_jammed}, "
            f"same_comp_obs_chord={n_same_comp_obstructed_chord_sites} | "
            f"m=2,3: tested={m23['n_clusters_tested']}, dist_feas={m23['n_distinct_feasible']}, "
            f"barrier_jammed={m23['n_barrier_jammed']} ({rec['elapsed_sec']:.1f}s)",
            flush=True,
        )

    return {
        "targets": results,
        "total_k_disc_m1_subunit_jammed": total_k_disc_m1,
        "total_m23_barrier_jammed": total_m23_barrier_jammed,
    }


# ---------------------------------------------------------------------------
# ARM 28C: Bragg-Row Commensurability Oscillation Scan + Unsealed n in {61, 91}
# ---------------------------------------------------------------------------


def _run_single_bragg_job(job: Tuple[int, str, str, Tuple[float, float], float, float, int]) -> Dict[str, Any]:
    n, family, cell, z_sh, amp, phi3, k_rep = job
    guard_not_confirm(n, f"bragg:{cell}")
    guard_not_confirm(n + 18, f"bragg_peel:{cell}")
    D_e = math.sqrt((2.0 * SQRT3 / math.pi) * float(n))
    beta3 = 2.0 * amp / D_e
    chosen = c27._select_constant_width_a2_lattice(n + 18, z_sh, beta3, phi3)
    pts_lat = c27._peel_18_exact_hull(chosen, n)
    P = np.array(
        [[float(a) + 0.5 * float(b) - z_sh[0], SQRT3_HALF * float(b) - z_sh[1]] for a, b in pts_lat],
        dtype=np.float64,
    )
    P = c27._apply_radial_bow(P, 0.004)
    rng = np.random.default_rng(c27.deterministic_seed("28C_bragg", n, cell, k_rep))
    P = P + rng.normal(0.0, 1e-3, size=P.shape)
    res = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P, r0=0.06, r_max=0.14, r_min=1e-10, max_iter=180, polish_iters=50, label=f"28C_{n}_{cell}_k{k_rep}"
    )
    or40 = res["oracle_q40"]
    D_val = float(c27.str_to_frac(or40["D_hi_frac_str"])) if res["exact_ratio_valid"] else None
    c_lo = float(c27.str_to_frac(or40["c_lo_frac_str"])) if res["exact_ratio_valid"] else None
    return {
        "n": n,
        "family": family,
        "cell": cell,
        "k_rep": k_rep,
        "exact_ratio_valid": bool(res["exact_ratio_valid"]),
        "D": D_val,
        "c_lo": c_lo,
        "xs40": res["xs40"],
        "ys40": res["ys40"],
        "s40": int(or40["min_d2_int"]) if res["exact_ratio_valid"] else None,
        "or40": c27.strip_frac_fields(or40),
        "elapsed_sec": res["elapsed_sec"],
    }


def _run_small_n_job(job: Tuple[int, str, int]) -> Dict[str, Any]:
    n, mode, seed_idx = job
    guard_not_confirm(n, f"small_n:{mode}")
    rng = np.random.default_rng(c27.deterministic_seed("28C_small", n, mode, seed_idx))
    z_1a = (0.0, 0.0)
    z_2b = (0.5, 1.0 / (2.0 * SQRT3))
    D_e = math.sqrt((2.0 * SQRT3 / math.pi) * float(n))

    if mode.startswith("D3_"):
        parts = mode.split("_")
        z_sh = z_1a if parts[1] == "1a" else z_2b
        amp = float(parts[2])
        beta3 = min(0.06, 2.0 * amp / D_e)
        chosen = c27._select_constant_width_a2_lattice(n + 6, z_sh, beta3, math.pi / 6.0)
        pts_lat = c27._peel_18_exact_hull(chosen, n)
        P = np.array(
            [[float(a) + 0.5 * float(b) - z_sh[0], SQRT3_HALF * float(b) - z_sh[1]] for a, b in pts_lat],
            dtype=np.float64,
        )
        P = c27._apply_radial_bow(P, 0.004) + rng.normal(0.0, 0.03, size=(n, 2))
    elif mode == "curved_hex_perturb":
        # Start from A2 disk of size n + strong random perturbation
        chosen = c27._select_constant_width_a2_lattice(n, z_1a, 0.0, 0.0)
        P = np.array([[float(a) + 0.5 * float(b), SQRT3_HALF * float(b)] for a, b in chosen], dtype=np.float64)
        P = P + rng.normal(0.0, 0.12, size=(n, 2))
    else:
        # Random disk seed
        R_est = 0.52 * D_e
        ang = rng.uniform(0, 2 * math.pi, size=n)
        rad = R_est * np.sqrt(rng.uniform(0, 1, size=n))
        P = np.column_stack([rad * np.cos(ang), rad * np.sin(ang)])

    res = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P, r0=0.12, r_max=0.25, r_min=1e-11, max_iter=300, polish_iters=100, label=f"28C_n{n}_{mode}_s{seed_idx}"
    )
    or40 = res["oracle_q40"]
    D_val = float(c27.str_to_frac(or40["D_hi_frac_str"])) if res["exact_ratio_valid"] else None
    c_lo = float(c27.str_to_frac(or40["c_lo_frac_str"])) if res["exact_ratio_valid"] else None
    return {
        "n": n,
        "mode": mode,
        "seed_idx": seed_idx,
        "exact_ratio_valid": bool(res["exact_ratio_valid"]),
        "D": D_val,
        "c_lo": c_lo,
        "xs40": res["xs40"],
        "ys40": res["ys40"],
        "s40": int(or40["min_d2_int"]) if res["exact_ratio_valid"] else None,
        "or40": c27.strip_frac_fields(or40),
    }


def run_arm_28c(workers: int = 6) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    t0 = time.perf_counter()
    z_1a = (0.0, 0.0)
    z_2b = (0.5, 1.0 / (2.0 * SQRT3))
    jobs: List[Tuple[int, str, str, Tuple[float, float], float, float, int]] = []
    for n in N_BRAGG_GRID:
        guard_not_confirm(n, "arm28c_grid")
        # Matched 4-vs-4 budget per n: 4 D6 starts vs 4 D3 (phi_3 = pi/6) starts
        for k_rep in range(4):
            jobs.append((n, "D6", "D6_1a", z_1a, 0.0, math.pi / 6.0, k_rep))
        jobs.append((n, "D3", "D3_2b_000", z_2b, 0.0, math.pi / 6.0, 0))
        jobs.append((n, "D3", "D3_1a_h050", z_1a, 0.050, math.pi / 6.0, 0))
        jobs.append((n, "D3", "D3_2b_h050", z_2b, 0.050, math.pi / 6.0, 0))
        jobs.append((n, "D3", "D3_1a_h100", z_1a, 0.100, math.pi / 6.0, 0))

    raw_runs: List[Dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for r in ex.map(_run_single_bragg_job, jobs):
            raw_runs.append(r)

    by_n: Dict[int, List[Dict[str, Any]]] = {}
    for r in raw_runs:
        by_n.setdefault(r["n"], []).append(r)

    grid_rows: List[Dict[str, Any]] = []
    delta_cs: List[float] = []
    neg_cos_phis: List[float] = []
    a3_unnorms: List[float] = []

    for n in N_BRAGG_GRID:
        runs_n = [r for r in by_n[n] if r["exact_ratio_valid"]]
        d6_runs = [r for r in runs_n if r["family"] == "D6"]
        d3_runs = [r for r in runs_n if r["family"] == "D3"]
        best_d6 = max(d6_runs, key=lambda r: r["c_lo"])
        best_d3 = max(d3_runs, key=lambda r: r["c_lo"])
        best_all = best_d3 if best_d3["c_lo"] >= best_d6["c_lo"] else best_d6

        fourier_d3 = c27.compute_normal_arc_fourier(best_d3["xs40"], best_d3["ys40"], best_d3["s40"], f"28C_D3_{n}")
        fourier_d6 = c27.compute_normal_arc_fourier(best_d6["xs40"], best_d6["ys40"], best_d6["s40"], f"28C_D6_{n}")

        # Note: compute_normal_arc_fourier returns mode_amplitudes_1_12["k"] = |h_hat(k)|; cosine amplitude is 2*|h_hat(k)|
        a3_d3 = 2.0 * float(fourier_d3["mode_amplitudes_1_12"]["3"])
        a6_d3 = 2.0 * float(fourier_d3["mode_amplitudes_1_12"]["6"])
        a9_d3 = 2.0 * float(fourier_d3["mode_amplitudes_1_12"]["9"])
        a3_d6 = 2.0 * float(fourier_d6["mode_amplitudes_1_12"]["3"])

        D_ref = float(best_all["D"])
        phi_B = (D_ref / SQRT3_HALF) % 2.0
        delta_c = float(best_d3["c_lo"] - best_d6["c_lo"])
        neg_cos = -math.cos(math.pi * phi_B)

        delta_cs.append(delta_c)
        neg_cos_phis.append(neg_cos)
        a3_unnorms.append(a3_d3)

        row = {
            "n": n,
            "D_d6": float(best_d6["D"]),
            "c_d6": float(best_d6["c_lo"]),
            "D_d3": float(best_d3["D"]),
            "c_d3": float(best_d3["c_lo"]),
            "best_d3_cell": best_d3["cell"],
            "delta_c_d3_minus_d6": delta_c,
            "D_over_hB": D_ref / SQRT3_HALF,
            "phi_B_mod2": phi_B,
            "neg_cos_pi_phi_B": neg_cos,
            "a3_d3_unnorm": a3_d3,
            "a6_d3_unnorm": a6_d3,
            "a9_d3_unnorm": a9_d3,
            "a9_over_a3_d3": (a9_d3 / a3_d3) if a3_d3 > 1e-12 else None,
            "a3_d6_unnorm": a3_d6,
        }
        grid_rows.append(row)
        print(
            f"[28C Bragg] n={n:3d} D/hB={row['D_over_hB']:5.2f} (phi={phi_B:.2f}) | "
            f"c_D6={row['c_d6']:.5f} c_D3={row['c_d3']:.5f} ({best_d3['cell']:10s}) "
            f"dC={delta_c:+.5f} | |a3|={a3_d3:.4f} |a6|={a6_d3:.4f} |a9|/|a3|={row['a9_over_a3_d3']}",
            flush=True,
        )

    # Pearson correlation corr(delta_c, -cos(pi * phi_B))
    x_arr = np.array(delta_cs, dtype=np.float64)
    y_arr = np.array(neg_cos_phis, dtype=np.float64)
    if float(np.std(x_arr)) > 1e-15 and float(np.std(y_arr)) > 1e-15:
        corr_bragg = float(np.corrcoef(x_arr, y_arr)[0, 1])
    else:
        corr_bragg = 0.0

    # Bonus n in {61, 91} check against 1 / sin(pi / (6k))
    small_jobs: List[Tuple[int, str, int]] = []
    for n_sm in (61, 91):
        for mode in ("D3_1a_0.00", "D3_2b_0.00", "D3_1a_0.05", "D3_2b_0.05", "D3_1a_0.10", "curved_hex_perturb", "random"):
            n_reps = 4 if mode in ("curved_hex_perturb", "random") else 2
            for si in range(n_reps):
                small_jobs.append((n_sm, mode, si))

    small_runs: List[Dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for r in ex.map(_run_small_n_job, small_jobs):
            small_runs.append(r)

    small_summary: Dict[str, Any] = {}
    out_certs: Dict[str, Any] = {}
    for n_sm, k_hex in ((61, 4), (91, 5)):
        bound = 1.0 / math.sin(math.pi / (6.0 * k_hex))
        valid_r = [r for r in small_runs if r["n"] == n_sm and r["exact_ratio_valid"]]
        best_r = min(valid_r, key=lambda r: r["D"])
        beaten = bool(best_r["D"] < bound - 1e-9)
        cert_key = None
        if beaten:
            cert_key = f"28C_bonus_n{n_sm}_q40"
            out_certs[cert_key] = {
                "n": n_sm,
                "Q": str(Q40),
                "mode": best_r["mode"],
                "exact_ratio_valid": True,
                "D_q40": best_r["D"],
                "xs_int_str": [str(v) for v in best_r["xs40"]],
                "ys_int_str": [str(v) for v in best_r["ys40"]],
            }
        small_summary[str(n_sm)] = {
            "n": n_sm,
            "k_hex": k_hex,
            "curved_hex_bound_1_over_sin_pi_6k": bound,
            "best_D": float(best_r["D"]),
            "best_c_lo": float(best_r["c_lo"]),
            "best_mode": best_r["mode"],
            "beats_curved_hex_bound": beaten,
            "gap_bound_minus_D": float(bound - best_r["D"]),
            "n_trials": len(valid_r),
            "cert_key": cert_key,
        }
        print(
            f"[28C Bonus] n={n_sm} (k={k_hex}) bound={bound:.10f} best_D={best_r['D']:.10f} "
            f"gap={bound - best_r['D']:+.3e} beaten={beaten} ({best_r['mode']})",
            flush=True,
        )

    return (
        {
            "bragg_grid": grid_rows,
            "n_d3_wins": sum(1 for r in grid_rows if r["delta_c_d3_minus_d6"] > 0.0),
            "n_grid_sizes": len(grid_rows),
            "mean_delta_c": float(np.mean(delta_cs)),
            "corr_delta_c_vs_neg_cos_pi_phi_B": corr_bragg,
            "max_a3_unnorm_d3": float(max(a3_unnorms)),
            "small_n_curved_hex_check": small_summary,
            "elapsed_sec": float(time.perf_counter() - t0),
        },
        out_certs,
    )


def evaluate_gates(
    arm28a1: List[Dict[str, Any]],
    arm28a2: Dict[str, Any],
    arm28b: Dict[str, Any],
    arm28c: Dict[str, Any],
) -> Dict[str, Any]:
    # Gate 28A-1: 4/4 large cores have min_all >= 1 - 1e-60 and T1(1e-60) >= 500
    large_a1 = [r for r in arm28a1 if not r["is_control"]]
    a1_pass_count = sum(
        1
        for r in large_a1
        if r["v_core_bit_identical"] and r["min_all_ge_1_minus_1e60_after"] and r["t1_exact_1e60_after"] >= 500
    )
    gate_28a1_pass = a1_pass_count == 4

    # Gate 28A-2a: >= 3/4 of {26C_n1165, 26C_n1395, 26C_n1573, 27B_win_n1573} converge with >0 cables & res < 1e-60
    g1_4 = [r for r in arm28a2["group1_zero_cable_recovery"] if r["in_gate_28a2a"]]
    a2a_pass_count = sum(
        1
        for r in g1_4
        if r["confirm_ok"]
        and r["n_c_core"] > 0
        and r["max_core_res_post"] is not None
        and r["max_core_res_post"] < 1e-60
    )
    gate_28a2a_pass = a2a_pass_count >= 3

    # Gate 28A-2b: P4/P3b Null — any relaxed beta* >= 0 core with n_mob == 0, beta* > 0, sym == 1?
    all_relaxed_stable = []
    for r in arm28a2["group1_zero_cable_recovery"]:
        if r["confirm_ok"] and (r["d_f"] == 0 or (r["beta_star"] is not None and r["beta_star"] >= -1e-12)):
            all_relaxed_stable.append(
                {"cid": r["cid"], "n_mob": r["n_mob"], "d_f": r["d_f"], "beta_star": r["beta_star"], "sym": r["sym_order"]}
            )
    for r in arm28a2["group2_iterated_buckling"]:
        if r["stop_reason"] in ("prestress_stable_beta_ge_0", "infinitesimally_rigid"):
            all_relaxed_stable.append(
                {
                    "cid": r["cid"],
                    "n_mob": r["n_mob_final"],
                    "d_f": r["d_f_final"],
                    "beta_star": r["beta_star_final"],
                    "sym": r["sym_order_final"],
                }
            )
    zero_mob_rigid_asymm = [
        x
        for x in all_relaxed_stable
        if x["n_mob"] == 0
        and x["sym"] == 1
        and (x["d_f"] == 0 or (x["beta_star"] is not None and x["beta_star"] > 0.0))
    ]
    if zero_mob_rigid_asymm:
        gate_28a2b_verdict = "SUPPORT_NULL_RIGID_MODEL"
    elif all_relaxed_stable:
        gate_28a2b_verdict = "WEAKEN_NULL_MOBILITY_PERSISTS"
    else:
        gate_28a2b_verdict = "UNKNOWN_NO_STABLE_CORES"

    # Gate 28B: H2 vs H4
    k_disc_m1 = int(arm28b["total_k_disc_m1_subunit_jammed"])
    n_m23_jam = int(arm28b["total_m23_barrier_jammed"])
    h2_pass = k_disc_m1 == 0
    h4_pass = n_m23_jam >= 1

    # Gate 28C: H3 Bragg commensurability
    corr_b = float(arm28c["corr_delta_c_vs_neg_cos_pi_phi_B"])
    max_a3 = float(arm28c["max_a3_unnorm_d3"])
    gate_28c_pass = (corr_b >= 0.50) and (max_a3 <= 0.30)
    bonus_n91 = bool(arm28c["small_n_curved_hex_check"]["91"]["beats_curved_hex_bound"])

    return {
        "gate_28a1_H1a_rattler_recentering": {
            "pass": gate_28a1_pass,
            "large_cores_passed": a1_pass_count,
            "large_cores_total": len(large_a1),
        },
        "gate_28a2a_H1b_contact_activation": {
            "pass": gate_28a2a_pass,
            "micro_odd_passed": a2a_pass_count,
            "micro_odd_total": len(g1_4),
        },
        "gate_28a2b_P4_P3b_mobility_null": {
            "verdict": gate_28a2b_verdict,
            "n_stable_cores_found": len(all_relaxed_stable),
            "n_zero_mob_rigid_asymmetric": len(zero_mob_rigid_asymm),
            "stable_cores": all_relaxed_stable,
        },
        "gate_28b_H2_vs_H4_pockets": {
            "H2_m1_rattler_illusion_pass": h2_pass,
            "total_k_disc_m1_subunit_jammed": k_disc_m1,
            "H4_m23_cooperative_pass": h4_pass,
            "total_m23_barrier_jammed": n_m23_jam,
        },
        "gate_28c_H3_bragg_commensurability": {
            "pass": gate_28c_pass,
            "corr_delta_c_vs_neg_cos_pi_phi_B": corr_b,
            "max_a3_unnorm_d3": max_a3,
            "bonus_n91_beats_curved_hex": bonus_n91,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 28 Track 28-2 sealed N_DEV audit")
    parser.add_argument("--workers", type=int, default=6)
    args = parser.parse_args()

    t0_all = time.perf_counter()
    inputs_sha: Dict[str, str] = {}
    _, inputs_sha[SEALED_INPUTS[0]] = load_sealed_json(SEALED_INPUTS[0])
    c27_coords_data, inputs_sha[SEALED_INPUTS[1]] = load_sealed_json(SEALED_INPUTS[1])
    _, inputs_sha[SEALED_INPUTS[2]] = load_sealed_json(SEALED_INPUTS[2])
    c27_certs = c27_coords_data["certificates"]

    all_certs: Dict[str, Any] = {}

    with warnings.catch_warnings(record=True) as w_list:
        warnings.simplefilter("always")

        print("=== Cycle 28 Arm 28A-1: Chebyshev Rattler Re-Centering ===", flush=True)
        arm28a1_rows, certs_a1 = run_arm_28a1(c27_certs)
        all_certs.update(certs_a1)

        print("\n=== Cycle 28 Arm 28A-2: Contact Activation & Iterated Buckling-GN ===", flush=True)
        arm28a2_res, certs_a2 = run_arm_28a2(c27_certs, certs_a1, workers=max(1, int(args.workers)))
        all_certs.update(certs_a2)

        print("\n=== Cycle 28 Arm 28B: Exact Circular-Arc pi_0(F_i) & m in {2,3} Switches ===", flush=True)
        arm28b_res = run_arm_28b(certs_a1, arm28a2_res, certs_a2)

        print("\n=== Cycle 28 Arm 28C: Bragg-Row Commensurability Scan & n in {61, 91} ===", flush=True)
        arm28c_res, certs_c = run_arm_28c(workers=max(1, int(args.workers)))
        all_certs.update(certs_c)

    gates = evaluate_gates(arm28a1_rows, arm28a2_res, arm28b_res, arm28c_res)

    summary = {
        "spec_id": SPEC_ID,
        "git_head_sha": _git_head_sha(),
        "scipy_version": scipy.__version__,
        "mpmath_version": mp.__version__,
        "python_version": sys.version.split()[0],
        "warnings_count": len(w_list),
        "holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []},
        "inputs_read_sha256": inputs_sha,
        "elapsed_total_sec": float(time.perf_counter() - t0_all),
        "gates": gates,
        "arm_28a1": arm28a1_rows,
        "arm_28a2": arm28a2_res,
        "arm_28b": arm28b_res,
        "arm_28c": arm28c_res,
    }

    coords_payload = {
        "spec_id": SPEC_ID,
        "git_head_sha": summary["git_head_sha"],
        "holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []},
        "n_certificates": len(all_certs),
        "certificates": all_certs,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    with gzip.open(OUT_COORDS_GZ, "wt", encoding="utf-8", compresslevel=6) as gz_f:
        json.dump(coords_payload, gz_f, allow_nan=False)

    print("\n=== CYCLE 28 GATES SUMMARY ===", flush=True)
    print(json.dumps(gates, indent=2), flush=True)
    print(
        f"[C28 COMPLETE] Wrote {OUT_JSON.name} & {OUT_COORDS_GZ.name} "
        f"(certs={len(all_certs)}, warnings={len(w_list)}, total={summary['elapsed_total_sec']:.1f}s)",
        flush=True,
    )


if __name__ == "__main__":
    main()
