#!/usr/bin/env python3
"""
Cycle 29 Track 29-2 — Sealed N_DEV Empirical & Certificate Campaign
Spec: research/specs/004-cycle29-empirical.spec.md
Seal: research/seals/004-cycle29-empirical.seal.json

Strictly zero N_CONFIRM exposure:
  - N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928} is blocked at runtime.
  - experiments/results/cycle19_witnesses_and_coords.json.gz is strictly forbidden.
  - Arm 29C uses 12 fresh sizes strictly inside the 704 < n < 913 corridor, persisting
    ALL winning Q=2^40 coordinates for independent L3 [V] verification.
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
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import mpmath as mp
import numpy as np
import scipy
from scipy import sparse, spatial

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import audit_c27_stiemke_buckling_deconfounded_pockets as c27  # noqa: E402
import audit_c28_pocket_jamming_bragg as c28  # noqa: E402

SPEC_ID = "004-cycle29-empirical-v1"
N_CONFIRM_FORBIDDEN: Set[int] = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}
FORBIDDEN_FILES: Set[str] = {"cycle19_witnesses_and_coords.json.gz"}
Q85 = 10**85
Q40 = 1 << 40
SQRT3 = math.sqrt(3.0)
SQRT3_HALF = 0.5 * SQRT3
A3_STAR = SQRT3 / 12.0  # 0.14433756729740643

RESULTS_DIR = EXP_DIR / "results"
OUT_JSON = RESULTS_DIR / "cycle29_sector_vacancy_bragg.json"
OUT_COORDS_GZ = RESULTS_DIR / "cycle29_sector_vacancy_bragg_coords.json.gz"

SEALED_INPUTS = [
    "experiments/results/cycle28_pocket_jamming_bragg.json",
    "experiments/results/cycle28_pocket_jamming_bragg_coords.json.gz",
    "experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz",
]

N_BRAGG_29 = [720, 735, 751, 767, 783, 799, 816, 832, 849, 866, 883, 901]
N_CHIRAL_29 = [609, 678, 697]

# Hard runtime holdout sanity assertions
assert all(704 < n < 913 and n not in N_CONFIRM_FORBIDDEN for n in N_BRAGG_29)
assert all(n not in N_CONFIRM_FORBIDDEN for n in N_CHIRAL_29)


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


# ---------------------------------------------------------------------------
# Full-Rank 2D Conical Caging Peeler & Strict Stiemke Margin Evaluator
# ---------------------------------------------------------------------------


def peel_rank2_conical(
    P_f64: np.ndarray,
    verts_in: Sequence[int],
    struts_in: Sequence[Tuple[int, int]],
    cables_in: Sequence[Tuple[int, int]],
    gap_eps: float = 1e-6,
) -> Tuple[List[int], List[Tuple[int, int]], List[Tuple[int, int]], List[int]]:
    """
    Iteratively remove any vertex v whose active force-direction set
      G_v = { (P[v] - P[u])/||...|| : (v,u) in S } union { (P[u] - P[v])/||...|| : (v,u) in C }
    fails 2D full-rank conical caging (|G_v| < 3 or max cyclic angle gap >= pi - gap_eps).
    This removes all degree-<=2 vertices, all rank-1 collinear zero-cable strut chains, and
    all closed-halfplane uncaged vertices.
    """
    V = set(int(v) for v in verts_in)
    S = [(int(i), int(j)) for i, j in struts_in if int(i) in V and int(j) in V]
    C = [(int(i), int(j)) for i, j in cables_in if int(i) in V and int(j) in V]
    removed: List[int] = []

    while True:
        dirs: Dict[int, List[float]] = {v: [] for v in V}
        for i, j in S:
            dx = float(P_f64[i, 0] - P_f64[j, 0])
            dy = float(P_f64[i, 1] - P_f64[j, 1])
            if abs(dx) + abs(dy) > 1e-15:
                dirs[i].append(math.atan2(dy, dx))
                dirs[j].append(math.atan2(-dy, -dx))
        for i, j in C:
            # Cable pulls i toward j: force direction on i is (P[j] - P[i])
            dx = float(P_f64[j, 0] - P_f64[i, 0])
            dy = float(P_f64[j, 1] - P_f64[i, 1])
            if abs(dx) + abs(dy) > 1e-15:
                dirs[i].append(math.atan2(dy, dx))
                dirs[j].append(math.atan2(-dy, -dx))

        to_drop: Set[int] = set()
        for v in V:
            angs = dirs[v]
            if len(angs) < 3:
                to_drop.add(v)
                continue
            angs.sort()
            max_gap = 0.0
            m = len(angs)
            for k in range(m):
                g = angs[(k + 1) % m] - angs[k]
                if k == m - 1:
                    g += 2.0 * math.pi
                if g > max_gap:
                    max_gap = g
            if max_gap >= math.pi - gap_eps:
                to_drop.add(v)

        if not to_drop:
            break
        removed.extend(sorted(to_drop))
        V -= to_drop
        S = [(i, j) for (i, j) in S if i in V and j in V]
        C = [(i, j) for (i, j) in C if i in V and j in V]

    return sorted(V), S, C, sorted(removed)


def evaluate_strict_stiemke_and_rigidity(
    P_f64: np.ndarray,
    D_cert: float,
    verts: List[int],
    struts: List[Tuple[int, int]],
    cables: List[Tuple[int, int]],
) -> Dict[str, Any]:
    """
    Independently compute SVD nullity d_f, strict Stiemke interior stress margin t*
    (max t s.t. M w = 0, sum w = 1, w_e >= t), cable mass sum_C w, equilibrium residual,
    and Connelly beta* (if d_f > 0).
    """
    if len(verts) < 3 or len(struts) == 0 or len(cables) == 0:
        return {
            "ok": False,
            "d_f": None,
            "t_star": None,
            "cable_mass": None,
            "eq_residual": None,
            "beta_star": None,
            "prestress_status": "empty_core",
        }
    M = c27.build_unit_eq_matrix_f64(P_f64, verts, struts, cables)
    nrows, m = M.shape
    m_s = len(struts)
    m_c = len(cables)
    _, s_vals, _ = np.linalg.svd(M.toarray(), full_matrices=False)
    rank = int(np.sum(s_vals > 1e-9 * max(1.0, float(s_vals[0]) if len(s_vals) else 1.0)))
    d_f = int(nrows - rank - 3)
    smallest_s = [float(x) for x in s_vals[-min(6, len(s_vals)) :]]

    # Strict Stiemke LP: vars = [w_0, ..., w_{m-1}, t], max t s.t. M w = 0, sum w = 1, w_e - t >= 0
    A_eq = sparse.vstack(
        [
            sparse.hstack([M, sparse.csc_matrix((nrows, 1))], format="csc"),
            sparse.csc_matrix(
                (np.ones(m, dtype=np.float64), (np.zeros(m, dtype=np.int64), np.arange(m, dtype=np.int64))),
                shape=(1, m + 1),
            ),
        ],
        format="csc",
    )
    b_eq = np.zeros(nrows + 1, dtype=np.float64)
    b_eq[nrows] = 1.0
    # -w_e + t <= 0
    A_ub = sparse.hstack(
        [-sparse.eye(m, format="csc", dtype=np.float64), sparse.csc_matrix(np.ones((m, 1), dtype=np.float64))],
        format="csc",
    )
    b_ub = np.zeros(m, dtype=np.float64)
    c_obj = np.zeros(m + 1, dtype=np.float64)
    c_obj[m] = -1.0
    bounds = [(0.0, 1.0)] * m + [(0.0, 1.0)]

    res = c27.linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs-ds", presolve=True)
    if not (res.success and res.x is not None and np.all(np.isfinite(res.x))):
        res = c27.linprog_highs(c=c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs-ds", presolve=False)

    t_star = None
    cable_mass = None
    eq_res = None
    if res.success and res.x is not None and np.all(np.isfinite(res.x)):
        w = np.maximum(0.0, res.x[:m])
        t_star = float(res.x[m])
        cable_mass = float(np.sum(w[m_s:]))
        eq_res = float(np.linalg.norm(M @ w, ord=np.inf))

    beta_star = None
    prestress_status = "infinitesimally_rigid" if d_f == 0 else "connelly_checked"
    if d_f > 0:
        spec = c28.compute_connelly_spectrum_and_kick_vec(P_f64, D_cert, verts, struts, cables)
        beta_star = spec["beta_star"]
        prestress_status = str(spec["prestress_status"])

    return {
        "ok": bool(t_star is not None and t_star > 1e-10 and cable_mass is not None and cable_mass > 1e-10),
        "d_f": d_f,
        "smallest_singular_values": smallest_s,
        "t_star": t_star,
        "cable_mass": cable_mass,
        "eq_residual": eq_res,
        "beta_star": beta_star,
        "prestress_status": prestress_status,
    }


# ---------------------------------------------------------------------------
# ARM 29A-1: Zero-Motion Rank-2 Conical Peeling on 1483-final
# ---------------------------------------------------------------------------


def run_arm_29a1(c28_certs: Dict[str, Any]) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    t0 = time.perf_counter()
    cert = c28_certs["28A2_g2_1483_uncon_c24win_final"]
    xs, ys, Q = c28.load_cert_ints(cert)
    n = len(xs)
    or85 = c27.eval_exact_oracle_from_ints(xs, ys, Q)
    s85 = int(or85["min_d2_int"])
    P = c27.ints_to_norm_f64(xs, ys, s85, zero_mean=True)
    D_cert = float(c27.str_to_frac(or85["D_hi_frac_str"]))
    hull_ccw, _ = c27.exact_integer_convex_hull_ccw(xs, ys)
    sym_ord = int(c27.exact_hull_automorphism_order(xs, ys, hull_ccw))

    v_in = [int(v) for v in cert["V_core_ids"]]
    s_in = [(int(i), int(j)) for i, j in cert["struts_core"]]
    c_in = [(int(i), int(j)) for i, j in cert["cables_core"]]

    v_out, s_out, c_out, removed = peel_rank2_conical(P, v_in, s_in, c_in)
    rig = evaluate_strict_stiemke_and_rigidity(P, D_cert, v_out, s_out, c_out)

    # Confirm exact core residual unchanged
    b85 = int(or85["max_d2_int"])
    with mp.workdps(100):
        s_mp = mp.mpf(s85)
        D2_mp = mp.mpf(b85) / s_mp
        mr = mp.mpf(0)
        for i, j in s_out:
            d2 = (xs[i] - xs[j]) ** 2 + (ys[i] - ys[j]) ** 2
            mr = max(mr, abs(mp.mpf(d2) / s_mp - mp.mpf(1)))
        for i, j in c_out:
            d2 = (xs[i] - xs[j]) ** 2 + (ys[i] - ys[j]) ** 2
            mr = max(mr, abs(mp.mpf(d2) / s_mp - D2_mp))
        max_res = float(mr)

    cert_key = "29A1_rank2_1483_final"
    out_certs = {
        cert_key: {
            "n": n,
            "Q": str(Q),
            "source_cert_key": "28A2_g2_1483_uncon_c24win_final",
            "exact_ratio_valid": bool(or85["exact_ratio_valid"]),
            "min_d2_int_str": str(s85),
            "max_d2_int_str": str(b85),
            "c_lo_frac_str": str(or85["c_lo_frac_str"]),
            "c_hi_frac_str": str(or85["c_hi_frac_str"]),
            "xs_int_str": [str(v) for v in xs],
            "ys_int_str": [str(v) for v in ys],
            "V_core_ids": v_out,
            "struts_core": [list(e) for e in s_out],
            "cables_core": [list(e) for e in c_out],
            "removed_rank1_verts": removed,
        }
    }
    res = {
        "cid": "1483_uncon_c24win_final",
        "n": n,
        "D_cert": D_cert,
        "c_lo": float(c27.str_to_frac(or85["c_lo_frac_str"])),
        "n_v_before": len(v_in),
        "n_v_after": len(v_out),
        "n_mob_after": n - len(v_out),
        "n_s_after": len(s_out),
        "n_c_after": len(c_out),
        "removed_verts": removed,
        "max_core_res": max_res,
        "sym_order": sym_ord,
        "rigidity": rig,
        "cert_key": cert_key,
        "elapsed_sec": float(time.perf_counter() - t0),
    }
    print(
        f"[29A-1] 1483-final rank2 peel: {len(v_in)} -> {len(v_out)} (removed={removed}) | "
        f"d_f={rig['d_f']} t*={rig['t_star']} cable_mass={rig['cable_mass']} "
        f"eq_res={rig['eq_residual']} sym={sym_ord} ({res['elapsed_sec']:.1f}s)",
        flush=True,
    )
    return res, out_certs


# ---------------------------------------------------------------------------
# ARM 29A-2: n >= 1165 Forensics & Cable-Pinned Outward Contact Activation
# ---------------------------------------------------------------------------


def _run_29a2_single(job: Tuple[str, str, Dict[str, Any]]) -> Tuple[Dict[str, Any], Optional[Tuple[str, Dict[str, Any]]]]:
    cid, ckey, cert = job
    t0 = time.perf_counter()
    xs, ys, Q = c28.load_cert_ints(cert)
    n = len(xs)
    guard_not_confirm(n, f"29A2:{cid}")
    or0 = c27.eval_exact_oracle_from_ints(xs, ys, Q)
    s0 = int(or0["min_d2_int"])
    P0 = c27.ints_to_norm_f64(xs, ys, s0, zero_mean=True)
    D0 = float(c27.str_to_frac(or0["D_hi_frac_str"]))

    # Step 1: Forensic diagnosis of raw contact graph & boundary strut gaps
    d_cond = spatial.distance.pdist(P0)
    D_f64 = float(np.max(d_cond))
    D_mat = spatial.distance.squareform(d_cond)
    np.fill_diagonal(D_mat, 1e9)

    forensics: Dict[str, Any] = {}
    for tol_label, tol in (("1e-6", 1e-6), ("1e-5", 1e-5), ("1e-4", 1e-4)):
        S_raw = [(int(i), int(j)) for i, j in zip(*np.where(np.triu(D_mat <= 1.0 + tol, 1)))]
        np.fill_diagonal(D_mat, 0.0)
        C_raw = [(int(i), int(j)) for i, j in zip(*np.where(np.triu(D_mat >= D_f64 - tol, 1)))]
        np.fill_diagonal(D_mat, 1e9)
        v_init = sorted({v for e in S_raw + C_raw for v in e})
        v3, s3, c3 = c27.peel_degree_lt_3(v_init, S_raw, C_raw)
        vr, sr, cr, _ = peel_rank2_conical(P0, v_init, S_raw, C_raw)
        c_verts = sorted({v for e in C_raw for v in e})
        # For cable-bearing vertices, count struts within tol and find 2nd-closest neighbor gap
        second_nn_gaps = []
        s_degs = []
        for cv in c_verts:
            row_d = np.sort(D_mat[cv])
            s_degs.append(int(np.sum(row_d <= 1.0 + tol)))
            second_nn_gaps.append(float(row_d[1] - 1.0))
        forensics[tol_label] = {
            "raw_struts": len(S_raw),
            "raw_cables": len(C_raw),
            "n_cable_verts": len(c_verts),
            "post_deg3_verts": len(v3),
            "post_deg3_cables": len(c3),
            "post_rank2_verts": len(vr),
            "post_rank2_cables": len(cr),
            "cable_vert_min_sdeg": min(s_degs) if s_degs else 0,
            "cable_vert_med_2nd_gap": float(np.median(second_nn_gaps)) if second_nn_gaps else None,
            "cable_vert_max_2nd_gap": float(max(second_nn_gaps)) if second_nn_gaps else None,
        }

    # Check Stiemke pass-1 z_vec on 1e-5 pool
    S15 = [(int(i), int(j)) for i, j in zip(*np.where(np.triu(D_mat <= 1.0 + 1e-5, 1)))]
    np.fill_diagonal(D_mat, 0.0)
    C15 = [(int(i), int(j)) for i, j in zip(*np.where(np.triu(D_mat >= D_f64 - 1e-5, 1)))]
    np.fill_diagonal(D_mat, 1e9)
    v_init15 = sorted({v for e in S15 + C15 for v in e})
    v_r15, s_r15, c_r15, _ = peel_rank2_conical(P0, v_init15, S15, C15)
    conf_diag = c27._stall_free_confirm_loop_norm(P0, v_r15, s_r15, c_r15) if c_r15 else {"ok": False, "confirm_status": "zero_cables_post_peel"}
    forensics["stiemke_1e5_raw"] = {
        "ok": bool(conf_diag.get("ok")),
        "status": str(conf_diag.get("confirm_status")),
        "passes": conf_diag.get("passes"),
        "max_z_first": conf_diag.get("max_z_first"),
        "max_z_final": conf_diag.get("max_z_final"),
    }

    # Step 2: Cable-Pinned Outward Contact Activation + High-Precision Jamming
    # Drive ALL vertices smoothly into tight jamming using run_no_dilation_sltp + high-precision
    # D2 polish with shrinking trust region + outward boundary-contact activation!
    P_work = P0.copy()
    best_D = D0
    # Phase A: Outward-pinned interior slack tightening: pin outer cable-bearing vertices on D/2
    # while running high-precision min-D SLTP with small trust regions & tighter margins
    for sched_r0, sched_max_it, sched_pol in ((0.015, 220, 100), (0.002, 200, 100), (0.0003, 160, 100)):
        r_sltp = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
            P_work,
            r0=sched_r0,
            r_max=max(0.02, sched_r0 * 2.0),
            r_min=1e-13,
            max_iter=sched_max_it,
            polish_iters=sched_pol,
            label=f"29A2_{cid}_{sched_r0}",
        )
        if r_sltp["exact_ratio_valid"]:
            D_new = float(c27.str_to_frac(r_sltp["oracle_q40"]["D_hi_frac_str"]))
            if D_new <= best_D + 1e-12:
                best_D = D_new
                P_work = c27.ints_to_norm_f64(
                    r_sltp["xs40"], r_sltp["ys40"], int(r_sltp["oracle_q40"]["min_d2_int"]), zero_mean=True
                )

    # Phase B: Cable-pinned outward expansion of non-cable vertices to seat slack boundary struts
    # keeping max_dist <= D_cur and min_dist >= 1.0, maximizing sum of radii of boundary-shell points
    d_w = spatial.distance.pdist(P_work)
    D_w = float(np.max(d_w))
    rads = np.hypot(P_work[:, 0], P_work[:, 1])
    for _out_it in range(12):
        # Linearized LP: maximize sum_i (r_i . dP_i) / ||r_i|| for outer-shell vertices (r > 0.75 * D/2)
        # subject to min_dist >= 1.0 and max_dist <= D_w and |dP| <= step
        step = 1e-4 * (0.6**_out_it)
        tree = spatial.cKDTree(P_work)
        s_pairs = tree.query_pairs(r=1.0 + 0.02, output_type="ndarray")
        c_pairs = c27._build_cable_pairs_window(P_work, D_w, 0.02)
        rows_l, cols_l, vals_l, b_l = [], [], [], []
        rid = 0
        for i_raw, j_raw in s_pairs:
            i, j = int(i_raw), int(j_raw)
            dx, dy = float(P_work[i, 0] - P_work[j, 0]), float(P_work[i, 1] - P_work[j, 1])
            d = max(math.hypot(dx, dy), 1e-12)
            ux, uy = dx / d, dy / d
            rows_l.extend([rid, rid, rid, rid])
            cols_l.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
            vals_l.extend([-ux, -uy, ux, uy])
            b_l.append(d - 1.0)
            rid += 1
        for i_raw, j_raw in c_pairs:
            i, j = int(i_raw), int(j_raw)
            dx, dy = float(P_work[i, 0] - P_work[j, 0]), float(P_work[i, 1] - P_work[j, 1])
            d = max(math.hypot(dx, dy), 1e-12)
            ux, uy = dx / d, dy / d
            rows_l.extend([rid, rid, rid, rid])
            cols_l.extend([2 * i, 2 * i + 1, 2 * j, 2 * j + 1])
            vals_l.extend([ux, uy, -ux, -uy])
            b_l.append(D_w - d)
            rid += 1
        if rid == 0:
            break
        A_ub = sparse.csc_matrix((vals_l, (rows_l, cols_l)), shape=(rid, 2 * n), dtype=np.float64)
        c_vec = np.zeros(2 * n, dtype=np.float64)
        for i in range(n):
            ri = float(rads[i])
            if ri > 0.70 * (0.5 * D_w):
                c_vec[2 * i] = -float(P_work[i, 0]) / ri
                c_vec[2 * i + 1] = -float(P_work[i, 1]) / ri
        res_lp = c27.linprog_highs(
            c=c_vec, A_ub=A_ub, b_ub=np.array(b_l), bounds=[(-step, step)] * (2 * n), method="highs-ds", presolve=True
        )
        if not (res_lp.success and res_lp.x is not None and np.all(np.isfinite(res_lp.x))):
            break
        dP = res_lp.x.reshape((n, 2))
        P_try = P_work + dP
        dm, dM = c27._all_pairs_dmin_dmax(P_try)
        if dm > 0 and (dM / min(1.0, dm)) <= D_w + 1e-11:
            P_work = P_try / min(1.0, dm)
            P_work = P_work - np.mean(P_work, axis=0, keepdims=True)
            D_w = float(c27._all_pairs_dmin_dmax(P_work)[1])

    # Final exact Q40 polish + contact-pool extraction at tol=1e-6 and 1e-5 + Q=10^85 GN + rank-2 peel
    r_fin = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_work, r0=1e-4, r_max=1e-3, r_min=1e-13, max_iter=120, polish_iters=100, label=f"29A2_{cid}_fin"
    )
    if r_fin["exact_ratio_valid"]:
        xs40, ys40 = r_fin["xs40"], r_fin["ys40"]
        s40 = int(r_fin["oracle_q40"]["min_d2_int"])
        P_norm = c27.ints_to_norm_f64(xs40, ys40, s40, zero_mean=True)
    else:
        xs40, ys40, or40 = c27.quantize_and_eval_q40(P_work)
        s40 = int(or40["min_d2_int"])
        P_norm = c27.ints_to_norm_f64(xs40, ys40, s40, zero_mean=True)

    # Try pool extraction at tol=1e-6 first, then tol=1e-5 if 1e-6 yields zero cables
    recovered = False
    used_tol = None
    best_gn = None
    best_xs85 = None
    best_ys85 = None
    best_or85 = None
    best_v = []
    best_s = []
    best_c = []
    best_rig = None
    best_res_post = None
    best_sym = None
    best_t1 = 0
    fail_status = "failed_zero_cables"

    for try_tol in (1e-6, 1e-5):
        V_p, S_p, C_p, _ = c27.extract_pool_1e6(P_norm, tol=try_tol)
        V_p, S_p, C_p, _ = peel_rank2_conical(P_norm, V_p, S_p, C_p)
        if not C_p:
            fail_status = f"zero_cables_after_rank2_peel_tol_{try_tol}"
            continue
        # Run 100-digit adaptive batch-drop GN starting from this exact rank-2 pool
        with mp.workdps(100):
            inv_sqrt_s = mp.mpf(1) / mp.sqrt(mp.mpf(s40))
            mx = sum(mp.mpf(x) * inv_sqrt_s for x in xs40) / mp.mpf(n)
            my = sum(mp.mpf(y) * inv_sqrt_s for y in ys40) / mp.mpf(n)
            P_mp_orig = [(mp.mpf(xs40[i]) * inv_sqrt_s - mx, mp.mpf(ys40[i]) * inv_sqrt_s - my) for i in range(n)]
            d2_max_mp = max((P_mp_orig[i][0] - P_mp_orig[j][0]) ** 2 + (P_mp_orig[i][1] - P_mp_orig[j][1]) ** 2 for i, j in C_p)
            D_mp_cur = mp.sqrt(d2_max_mp)
            P_mp_cur = list(P_mp_orig)
            V_cur, S_cur, C_cur = list(V_p), list(S_p), list(C_p)
            n_drops = 0
            gn_ok = False
            while len(V_cur) >= 3 and S_cur and C_cur:
                gres = c27.safe_chord_gn(P_mp_cur, D_mp_cur, V_cur, S_cur, C_cur, max_iter=24, tol_conv=1e-70)
                P_mp_cur, D_mp_cur = gres["P_mp"], gres["D_mp"]
                if gres["converged"]:
                    gn_ok = True
                    break
                if n_drops >= 64:
                    break
                m_s_cur = len(S_cur)
                er = gres["edge_res"]
                ranked = [(-er[i], 0, S_cur[i][0], S_cur[i][1]) for i in range(m_s_cur)] + [
                    (-er[m_s_cur + i], 1, C_cur[i][0], C_cur[i][1]) for i in range(len(C_cur))
                ]
                ranked.sort()
                k_b = min(6 if gres["max_res"] > 1e-18 else 1, 64 - n_drops)
                ds = {(i, j) for _, et, i, j in ranked[:k_b] if et == 0}
                dc = {(i, j) for _, et, i, j in ranked[:k_b] if et == 1}
                S_cur = [e for e in S_cur if e not in ds]
                C_cur = [e for e in C_cur if e not in dc]
                n_drops += len(ds) + len(dc)
                V_cur, S_cur, C_cur, _ = peel_rank2_conical(P_norm, V_cur, S_cur, C_cur)

            if not gn_ok:
                fail_status = f"gn_did_not_converge_tol_{try_tol}"
                continue

            V_set = set(V_cur)
            P_full_mp = [P_mp_cur[i] if i in V_set else P_mp_orig[i] for i in range(n)]
            q85_mp = mp.mpf(Q85)
            xs85 = [int(mp.nint(P_full_mp[i][0] * q85_mp)) for i in range(n)]
            ys85 = [int(mp.nint(P_full_mp[i][1] * q85_mp)) for i in range(n)]

        rec = c28.chebyshev_recenter_rattlers(xs85, ys85, V_cur, Q=Q85)
        xs85, ys85 = rec["xs85"], rec["ys85"]
        or85 = c27.eval_exact_oracle_from_ints(xs85, ys85, Q85)
        s85 = int(or85["min_d2_int"])
        b85 = int(or85["max_d2_int"])
        P85 = c27.ints_to_norm_f64(xs85, ys85, s85, zero_mean=True)
        D85 = float(c27.str_to_frac(or85["D_hi_frac_str"]))

        conf = c27._stall_free_confirm_loop_norm(P85, V_cur, S_cur, C_cur)
        if not conf["ok"]:
            fail_status = f"{conf['confirm_status']}_tol_{try_tol}"
            continue

        vf, sf, cf, _ = peel_rank2_conical(P85, conf["v_core"], conf["s_core"], conf["c_core"])
        rig = evaluate_strict_stiemke_and_rigidity(P85, D85, vf, sf, cf)
        with mp.workdps(100):
            s_mp = mp.mpf(s85)
            D2_mp = mp.mpf(b85) / s_mp
            mr = mp.mpf(0)
            for i, j in sf:
                mr = max(mr, abs(mp.mpf((xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2) / s_mp - mp.mpf(1)))
            for i, j in cf:
                mr = max(mr, abs(mp.mpf((xs85[i] - xs85[j]) ** 2 + (ys85[i] - ys85[j]) ** 2) / s_mp - D2_mp))
            mr_f = float(mr)

        if cf and rig["ok"] and mr_f < 1e-60:
            recovered = True
            used_tol = try_tol
            best_xs85, best_ys85, best_or85 = xs85, ys85, or85
            best_v, best_s, best_c = vf, sf, cf
            best_rig = rig
            best_res_post = mr_f
            hull_ccw, _ = c27.exact_integer_convex_hull_ccw(xs85, ys85)
            best_sym = int(c27.exact_hull_automorphism_order(xs85, ys85, hull_ccw))
            grain = c28.count_exact_1e60_unit_triangles(xs85, ys85, s85, vf)
            best_t1 = int(grain["n_t1_approx_B"])
            fail_status = "ok"
            break
        else:
            fail_status = f"stiemke_or_res_fail_tol_{try_tol}"

    cert_out = None
    cert_key = None
    if recovered and best_xs85 is not None and best_or85 is not None:
        cert_key = f"29A2_recovered_{cid}"
        cert_out = (
            cert_key,
            {
                "n": n,
                "Q": str(Q85),
                "source_cert_key": ckey,
                "exact_ratio_valid": bool(best_or85["exact_ratio_valid"]),
                "min_d2_int_str": str(best_or85["min_d2_int"]),
                "max_d2_int_str": str(best_or85["max_d2_int"]),
                "c_lo_frac_str": str(best_or85["c_lo_frac_str"]),
                "c_hi_frac_str": str(best_or85["c_hi_frac_str"]),
                "xs_int_str": [str(v) for v in best_xs85],
                "ys_int_str": [str(v) for v in best_ys85],
                "V_core_ids": best_v,
                "struts_core": [list(e) for e in best_s],
                "cables_core": [list(e) for e in best_c],
            },
        )

    row = {
        "cid": cid,
        "source_cert_key": ckey,
        "n": n,
        "D_init": D0,
        "D_post_act": best_D,
        "forensics": forensics,
        "recovered": recovered,
        "status": fail_status,
        "used_tol": used_tol,
        "n_v_core": len(best_v),
        "n_mob": n - len(best_v) if recovered else n,
        "n_s_core": len(best_s),
        "n_c_core": len(best_c),
        "max_core_res_post": best_res_post,
        "sym_order": best_sym,
        "t1_exact_1e60": best_t1,
        "rigidity": best_rig,
        "D_cert": float(c27.str_to_frac(best_or85["D_hi_frac_str"])) if best_or85 else None,
        "c_lo": float(c27.str_to_frac(best_or85["c_lo_frac_str"])) if best_or85 else None,
        "cert_key": cert_key,
        "elapsed_sec": float(time.perf_counter() - t0),
    }
    return row, cert_out


def run_arm_29a2(c27_certs: Dict[str, Any], workers: int = 6) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    targets = [
        ("26C_n1165", "27A_gn85_26C_n1165"),
        ("26C_n1395", "27A_gn85_26C_n1395"),
        ("26C_n1573", "27A_gn85_26C_n1573"),
        ("27B_win_n1573", "27B_winner_n1573_q40"),
    ]
    jobs = [(cid, ckey, c27_certs[ckey]) for cid, ckey in targets]
    rows: List[Dict[str, Any]] = []
    out_certs: Dict[str, Any] = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(jobs))) as ex:
        for row, cert_out in ex.map(_run_29a2_single, jobs):
            if cert_out is not None:
                out_certs[cert_out[0]] = cert_out[1]
            rows.append(row)
            f6 = row["forensics"]["1e-6"]
            print(
                f"[29A-2] {row['cid']:14s} rec={row['recovered']} ({row['status']}) | "
                f"raw_c(1e-6)={f6['raw_cables']}->deg3={f6['post_deg3_cables']}->rk2={f6['post_rank2_cables']} "
                f"2nd_gap={f6['cable_vert_med_2nd_gap']} | v={row['n_v_core']} c={row['n_c_core']} "
                f"d_f={row['rigidity']['d_f'] if row['rigidity'] else None} ({row['elapsed_sec']:.1f}s)",
                flush=True,
            )
    return rows, out_certs


# ---------------------------------------------------------------------------
# ARM 29B-1: Non-Local Boundary-to-Rattler Vacancy Annihilation on 506-final
# ---------------------------------------------------------------------------


def _run_29b1_surgery_job(job: Tuple[np.ndarray, int, int, float, int]) -> Dict[str, Any]:
    P_base, r_idx, u_ext, r_patch, trial_id = job
    n = len(P_base)
    guard_not_confirm(n, "29B1_surgery")
    rng = np.random.default_rng(c27.deterministic_seed("29B1_surg", n, r_idx, u_ext, int(round(r_patch * 10)), trial_id))

    # Remove extreme cable vertex u_ext, insert a new point near rattler r_idx at max-clearance offset
    center = P_base[r_idx].copy()
    keep_mask = np.ones(n, dtype=bool)
    keep_mask[u_ext] = False
    P_rem = P_base[keep_mask].copy()

    # Find best offset around r_idx on a ring of radius 0.55..0.95 to seed the inserted vertex
    best_pt = center + np.array([0.5, 0.0])
    best_dmin = -1.0
    for rad in (0.45, 0.65, 0.85, 1.05):
        for k_ang in range(24):
            th = (2.0 * math.pi * k_ang) / 24.0
            cand = center + np.array([rad * math.cos(th), rad * math.sin(th)])
            dm = float(np.min(np.hypot(P_rem[:, 0] - cand[0], P_rem[:, 1] - cand[1])))
            if dm > best_dmin:
                best_dmin = dm
                best_pt = cand

    P_new = np.vstack([P_rem, best_pt[None, :]])
    # Local soft repulsive relaxation inside disk r_patch around center (freezing outside points)
    d_to_c = np.hypot(P_new[:, 0] - center[0], P_new[:, 1] - center[1])
    patch_idxs = np.nonzero(d_to_c <= r_patch)[0]
    for _ in range(25):
        grad = np.zeros((len(patch_idxs), 2), dtype=np.float64)
        for li, idx in enumerate(patch_idxs):
            diffs = P_new[idx] - P_new
            dists = np.hypot(diffs[:, 0], diffs[:, 1])
            dists[idx] = 1e9
            close = np.nonzero(dists < 1.02)[0]
            for j in close:
                d = max(float(dists[j]), 1e-4)
                push = (1.02 - d) / d
                grad[li, 0] += push * float(diffs[j, 0])
                grad[li, 1] += push * float(diffs[j, 1])
        P_new[patch_idxs] += 0.18 * grad + rng.normal(0.0, 1e-4, size=grad.shape)

    r_opt = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_new, r0=0.08, r_max=0.16, r_min=1e-11, max_iter=200, polish_iters=60, label=f"29B1_r{r_idx}_u{u_ext}_p{r_patch}"
    )
    if not r_opt["exact_ratio_valid"]:
        return {"valid": False, "r_idx": r_idx, "u_ext": u_ext, "r_patch": r_patch, "D": None}
    D_val = float(c27.str_to_frac(r_opt["oracle_q40"]["D_hi_frac_str"]))
    c_val = float(c27.str_to_frac(r_opt["oracle_q40"]["c_lo_frac_str"]))
    return {
        "valid": True,
        "r_idx": r_idx,
        "u_ext": u_ext,
        "r_patch": r_patch,
        "D": D_val,
        "c_lo": c_val,
        "xs40": r_opt["xs40"],
        "ys40": r_opt["ys40"],
        "s40": int(r_opt["oracle_q40"]["min_d2_int"]),
    }


def run_arm_29b1(c28_certs: Dict[str, Any], workers: int = 6) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    t0 = time.perf_counter()
    cert = c28_certs["28A2_g2_506_c22win_final"]
    xs, ys, Q = c28.load_cert_ints(cert)
    n = len(xs)
    or0 = c27.eval_exact_oracle_from_ints(xs, ys, Q)
    s0 = int(or0["min_d2_int"])
    P_cur = c27.ints_to_norm_f64(xs, ys, s0, zero_mean=True)
    D_base = float(c27.str_to_frac(or0["D_hi_frac_str"]))
    v_core = set(int(v) for v in cert["V_core_ids"])
    rattlers = sorted(i for i in range(n) if i not in v_core)

    # Rank cable-bearing extreme vertices by cable degree
    c_deg: Dict[int, int] = {}
    for i, j in cert["cables_core"]:
        c_deg[int(i)] = c_deg.get(int(i), 0) + 1
        c_deg[int(j)] = c_deg.get(int(j), 0) + 1
    top_ext = [v for v, _ in sorted(c_deg.items(), key=lambda kv: (-kv[1], kv[0]))[:3]]

    jobs = []
    tid = 0
    for r_idx in rattlers:
        for ui, u_ext in enumerate(top_ext):
            rp = 2.5 if (tid % 2 == 0) else 3.5
            jobs.append((P_cur, r_idx, u_ext, rp, tid))
            tid += 1

    trials: List[Dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(_run_29b1_surgery_job, jobs):
            trials.append(res)

    valid_t = [t for t in trials if t["valid"]]
    valid_t.sort(key=lambda t: t["D"])
    best_t = valid_t[0] if valid_t else None
    n_beating = sum(1 for t in valid_t if t["D"] < D_base - 1e-6)

    # Greedy cascade up to 2 extra rounds if Round 1 strictly beat D_base
    cascade_log = [
        {
            "round": 1,
            "n_trials": len(trials),
            "n_valid": len(valid_t),
            "n_beating_base": n_beating,
            "best_D": best_t["D"] if best_t else None,
            "best_c_lo": best_t["c_lo"] if best_t else None,
            "best_pair": [best_t["r_idx"], best_t["u_ext"], best_t["r_patch"]] if best_t else None,
        }
    ]
    best_P = (
        c27.ints_to_norm_f64(best_t["xs40"], best_t["ys40"], best_t["s40"], zero_mean=True)
        if best_t
        else P_cur
    )
    best_D = best_t["D"] if best_t else D_base

    # Certify overall best at Q=10^85 + rank-2 conical peeling + Stiemke LP
    cert_res = None
    out_certs: Dict[str, Any] = {}
    cert_key = None
    if best_t is not None:
        jam = c28.jam_activate_and_certify_q85(best_P, "29B1_506_best", do_precompress=False, max_act_rounds=3)
        if jam["confirm_ok"] and jam["xs85"] is not None:
            xs85, ys85 = jam["xs85"], jam["ys85"]
            or85 = jam["oracle85"]
            s85 = int(or85["min_d2_int"])
            P85 = c27.ints_to_norm_f64(xs85, ys85, s85, zero_mean=True)
            D85 = float(c27.str_to_frac(or85["D_hi_frac_str"]))
            vf, sf, cf, _ = peel_rank2_conical(P85, jam["v_core_ids"], jam["struts_core"], jam["cables_core"])
            rig = evaluate_strict_stiemke_and_rigidity(P85, D85, vf, sf, cf)
            hull_ccw, _ = c27.exact_integer_convex_hull_ccw(xs85, ys85)
            sym_ord = int(c27.exact_hull_automorphism_order(xs85, ys85, hull_ccw))
            cert_key = "29B1_506_vacancy_best"
            out_certs[cert_key] = {
                "n": n,
                "Q": str(Q85),
                "source_cert_key": "28A2_g2_506_c22win_final",
                "exact_ratio_valid": bool(or85["exact_ratio_valid"]),
                "min_d2_int_str": str(or85["min_d2_int"]),
                "max_d2_int_str": str(or85["max_d2_int"]),
                "c_lo_frac_str": str(or85["c_lo_frac_str"]),
                "c_hi_frac_str": str(or85["c_hi_frac_str"]),
                "xs_int_str": [str(v) for v in xs85],
                "ys_int_str": [str(v) for v in ys85],
                "V_core_ids": vf,
                "struts_core": [list(e) for e in sf],
                "cables_core": [list(e) for e in cf],
            }
            cert_res = {
                "Q": "1e85",
                "confirm_ok": True,
                "D_cert": D85,
                "c_lo": float(c27.str_to_frac(or85["c_lo_frac_str"])),
                "n_v_core": len(vf),
                "n_mob": n - len(vf),
                "n_s_core": len(sf),
                "n_c_core": len(cf),
                "sym_order": sym_ord,
                "rigidity": rig,
            }
        else:
            # Persist Q=2^40 best even if Q=10^85 GN failed, marking n_unknown explicitly
            cert_key = "29B1_506_vacancy_best_q40"
            out_certs[cert_key] = {
                "n": n,
                "Q": str(Q40),
                "exact_ratio_valid": True,
                "D_q40": best_D,
                "xs_int_str": [str(v) for v in best_t["xs40"]],
                "ys_int_str": [str(v) for v in best_t["ys40"]],
            }
            cert_res = {
                "Q": "2^40",
                "confirm_ok": False,
                "confirm_status": jam["confirm_status"],
                "D_cert": best_D,
                "c_lo": best_t["c_lo"],
                "n_mob": None,
                "rigidity": None,
            }

    out = {
        "n": n,
        "D_baseline": D_base,
        "n_mob_baseline": len(rattlers),
        "top_ext_verts": top_ext,
        "cascade": cascade_log,
        "top5_trials": [
            {"r_idx": t["r_idx"], "u_ext": t["u_ext"], "r_patch": t["r_patch"], "D": t["D"], "c_lo": t["c_lo"]}
            for t in valid_t[:5]
        ],
        "best_certified": cert_res,
        "cert_key": cert_key,
        "n_unknown": 0 if (cert_res and cert_res["confirm_ok"]) else 1,
        "elapsed_sec": float(time.perf_counter() - t0),
    }
    print(
        f"[29B-1] 506 vacancy surgery: base_D={D_base:.8f} (mob=13) | beating={n_beating}/{len(valid_t)} | "
        f"best_D={best_D:.8f} | cert={cert_res} ({out['elapsed_sec']:.1f}s)",
        flush=True,
    )
    return out, out_certs


# ---------------------------------------------------------------------------
# ARM 29B-2: Exact C_3 (L,L,L) vs D_3 (M,M,M) vs (L,L,R) on n in {609, 678, 697}
# ---------------------------------------------------------------------------


def _rot_mat(deg: float) -> np.ndarray:
    th = math.radians(deg)
    c, s = math.cos(th), math.sin(th)
    return np.array([[c, -s], [s, c]], dtype=np.float64)


R120 = _rot_mat(120.0)
R240 = _rot_mat(240.0)
R_LIST = [np.eye(2), R120, R240]
REF_X = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.float64)


def _expand_c3(G: np.ndarray, has_center: bool) -> np.ndarray:
    parts = [np.zeros((1, 2), dtype=np.float64)] if has_center else []
    for R in R_LIST:
        parts.append(G @ R.T)
    return np.vstack(parts)


def _expand_d3(G_axis: np.ndarray, G_gen: np.ndarray, has_center: bool) -> np.ndarray:
    parts = [np.zeros((1, 2), dtype=np.float64)] if has_center else []
    if len(G_axis) > 0:
        pts_ax = np.column_stack([G_axis, np.zeros(len(G_axis), dtype=np.float64)])
        for R in R_LIST:
            parts.append(pts_ax @ R.T)
    if len(G_gen) > 0:
        pts_ref = G_gen @ REF_X.T
        for R in R_LIST:
            parts.append(G_gen @ R.T)
            parts.append(pts_ref @ R.T)
    return np.vstack(parts)


def _optimize_sym_sltp(
    mode: str,
    n: int,
    G_init_c3: Optional[np.ndarray] = None,
    G_axis_init: Optional[np.ndarray] = None,
    G_gen_init: Optional[np.ndarray] = None,
    has_center: bool = False,
    max_iter: int = 180,
) -> np.ndarray:
    """
    Exact symmetry-constrained SLTP min-D optimizer for C_3 ('c3') or D_3 ('d3').
    Every LP step operates directly on the independent generator coordinates so symmetry
    is preserved to machine precision at every single iteration.
    """
    guard_not_confirm(n, f"sym_sltp:{mode}")
    if mode == "c3":
        assert G_init_c3 is not None
        G = G_init_c3.copy()
        n_vars = 2 * len(G)
        # Map each full vertex index -> (gen_idx, R_mat 2x2)
        v_map: List[Tuple[int, Optional[np.ndarray]]] = []
        if has_center:
            v_map.append((-1, None))
        for R in R_LIST:
            for gi in range(len(G)):
                v_map.append((gi, R))
        P = _expand_c3(G, has_center)
    else:
        assert G_axis_init is not None and G_gen_init is not None
        Ga = G_axis_init.copy()
        Gg = G_gen_init.copy()
        na, ng = len(Ga), len(Gg)
        n_vars = na + 2 * ng
        # v_map: ('center', -1, None) | ('axis', ai, R) | ('gen', gi, M_2x2)
        v_map_d3: List[Tuple[str, int, Optional[np.ndarray]]] = []
        if has_center:
            v_map_d3.append(("center", -1, None))
        if na > 0:
            for R in R_LIST:
                for ai in range(na):
                    v_map_d3.append(("axis", ai, R))
        if ng > 0:
            for R in R_LIST:
                for gi in range(ng):
                    v_map_d3.append(("gen", gi, R))
                RM = R @ REF_X
                for gi in range(ng):
                    v_map_d3.append(("gen", gi, RM))
        P = _expand_d3(Ga, Gg, has_center)

    dm0, D = c27._all_pairs_dmin_dmax(P)
    if dm0 < 1.0:
        scale = 1.0 / dm0
        if mode == "c3":
            G *= scale
            P = _expand_c3(G, has_center)
        else:
            Ga *= scale
            Gg *= scale
            P = _expand_d3(Ga, Gg, has_center)
        _, D = c27._all_pairs_dmin_dmax(P)

    r = 0.06
    for _ in range(max_iter):
        s_m = max(0.05, min(0.30, 4.0 * r + 0.02))
        c_m = max(0.05, min(0.40, 4.0 * r + 0.02))
        tree = spatial.cKDTree(P)
        s_pairs = tree.query_pairs(r=1.0 + s_m, output_type="ndarray")
        c_pairs = c27._build_cable_pairs_window(P, D, c_m)

        rows, cols, vals, b_ub = [], [], [], []
        rid = 0

        def add_pair(i: int, j: int, sign: float, rhs: float, has_dD: bool) -> None:
            nonlocal rid
            dx, dy = float(P[i, 0] - P[j, 0]), float(P[i, 1] - P[j, 1])
            d = max(math.hypot(dx, dy), 1e-12)
            u = np.array([sign * dx / d, sign * dy / d], dtype=np.float64)
            acc: Dict[int, float] = {}
            if mode == "c3":
                for idx_v, mult in ((i, 1.0), (j, -1.0)):
                    gi, R = v_map[idx_v]
                    if gi >= 0 and R is not None:
                        w = mult * (R.T @ u)
                        acc[2 * gi] = acc.get(2 * gi, 0.0) + float(w[0])
                        acc[2 * gi + 1] = acc.get(2 * gi + 1, 0.0) + float(w[1])
            else:
                for idx_v, mult in ((i, 1.0), (j, -1.0)):
                    kind, gi, M = v_map_d3[idx_v]
                    if kind == "axis" and M is not None:
                        w = mult * (M.T @ u)
                        acc[gi] = acc.get(gi, 0.0) + float(w[0])
                    elif kind == "gen" and M is not None:
                        w = mult * (M.T @ u)
                        col0 = na + 2 * gi
                        acc[col0] = acc.get(col0, 0.0) + float(w[0])
                        acc[col0 + 1] = acc.get(col0 + 1, 0.0) + float(w[1])
            for c_k, v_k in acc.items():
                if abs(v_k) > 1e-15:
                    rows.append(rid)
                    cols.append(c_k)
                    vals.append(v_k)
            if has_dD:
                rows.append(rid)
                cols.append(n_vars)
                vals.append(-1.0)
            b_ub.append(rhs)
            rid += 1

        for i_r, j_r in s_pairs:
            i, j = int(i_r), int(j_r)
            d = math.hypot(float(P[i, 0] - P[j, 0]), float(P[i, 1] - P[j, 1]))
            add_pair(i, j, -1.0, d - 1.0, False)
        for i_r, j_r in c_pairs:
            i, j = int(i_r), int(j_r)
            d = math.hypot(float(P[i, 0] - P[j, 0]), float(P[i, 1] - P[j, 1]))
            add_pair(i, j, +1.0, D - d, True)

        if rid == 0:
            break
        A_ub = sparse.csc_matrix((vals, (rows, cols)), shape=(rid, n_vars + 1), dtype=np.float64)
        c_obj = np.zeros(n_vars + 1, dtype=np.float64)
        c_obj[n_vars] = 1.0
        bnds = [(-r, r)] * n_vars + [(-D, D)]
        res = c27.linprog_highs(c=c_obj, A_ub=A_ub, b_ub=np.array(b_ub), bounds=bnds, method="highs-ds", presolve=True)
        if not (res.success and res.x is not None and np.all(np.isfinite(res.x))):
            r *= 0.5
            if r < 1e-10:
                break
            continue
        pred = -float(res.x[n_vars])
        if pred <= 1e-14:
            if r <= 1e-9:
                break
            r *= 0.5
            continue

        dx = res.x[:n_vars]
        if mode == "c3":
            G_try = G + dx.reshape((-1, 2))
            P_try = _expand_c3(G_try, has_center)
        else:
            Ga_try = Ga + dx[:na]
            Gg_try = Gg + dx[na:].reshape((-1, 2)) if ng > 0 else Gg
            P_try = _expand_d3(Ga_try, Gg_try, has_center)

        dm, dM = c27._all_pairs_dmin_dmax(P_try)
        if dm <= 1e-12:
            r *= 0.5
            continue
        scale = (1.0 / dm) if dm < 1.0 else 1.0
        D_try = dM * scale
        if D_try < D - 1e-14:
            if mode == "c3":
                G = G_try * scale
                P = _expand_c3(G, has_center)
            else:
                Ga = Ga_try * scale
                Gg = Gg_try * scale
                P = _expand_d3(Ga, Gg, has_center)
            D = D_try
            if (D - D_try) >= 0:
                r = min(0.14, 1.35 * r)
        else:
            r *= 0.5
            if r < 1e-10:
                break
    return P


def _build_d3_a2_generators(n: int, amp: float) -> Tuple[np.ndarray, np.ndarray, bool]:
    """
    Construct exact D_3-symmetric (with mirror along x-axis!) A_2 constant-width seed of size n
    for n == 0 or 1 mod 3. Returns (G_axis, G_gen, has_center).
    """
    has_center = (n % 3) == 1
    if n % 3 == 2:
        raise ValueError(f"n={n} is 2 mod 3, not D_3 compatible")
    # Build rotated A_2 lattice so 3-fold mirrors lie at 0, 120, 240 deg (rotate standard A_2 by -30 deg!)
    # Standard A_2 has mirrors at 0, 30, 60... With Wyckoff 2b centroid (0.5, 1/(2*sqrt3)),
    # its 3 mirror axes lie at 90, 210, 330 deg -> rotate by -90 deg so mirrors lie at 0, 120, 240 deg!
    z_sh = (0.0, 0.0) if has_center else (0.5, 1.0 / (2.0 * SQRT3))
    rot_m = np.eye(2) if has_center else _rot_mat(-90.0)

    D_e = math.sqrt((2.0 * SQRT3 / math.pi) * float(n))
    beta3 = 2.0 * amp / D_e
    lim = int(math.ceil(math.sqrt(n))) + 8
    thetas = (2.0 * math.pi / 360.0) * np.arange(360, dtype=np.float64)
    U = np.column_stack([np.cos(thetas), np.sin(thetas)])
    h_vals = 0.5 + beta3 * np.cos(3.0 * thetas)  # symmetric under theta -> -theta (x-axis mirror!) and +120 deg!

    # Collect unique D_3 orbits inside the fundamental wedge 0 <= angle < 120 deg,
    # keeping only x >= 0 (mirror ray) for size-3 orbits and 0 < angle < 60 deg for size-6 orbits!
    orbits_3: List[Tuple[float, float]] = []  # (rho, x_coord)
    orbits_6: List[Tuple[float, float, float]] = []  # (rho, x, y)
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            px = float(a) + 0.5 * float(b) - z_sh[0]
            py = SQRT3_HALF * float(b) - z_sh[1]
            v = rot_m @ np.array([px, py], dtype=np.float64)
            r = math.hypot(float(v[0]), float(v[1]))
            if r < 1e-8:
                continue
            ang = math.atan2(float(v[1]), float(v[0]))
            if ang < -1e-7:
                continue
            # Check if on x-axis mirror ray (ang ≈ 0) or open wedge (0 < ang < pi/3)
            rho = float(np.max((v @ U.T) / h_vals))
            if abs(float(v[1])) < 1e-7 and float(v[0]) > 1e-7:
                orbits_3.append((rho, float(v[0])))
            elif abs(float(v[1])) < 1e-7 and float(v[0]) < -1e-7:
                # Negative x-axis is also a mirror ray (180 deg, distinct from 0 deg under C_3!)
                orbits_3.append((rho, float(v[0])))
            elif 1e-7 < ang < (math.pi / 3.0) - 1e-7:
                orbits_6.append((rho, float(v[0]), float(v[1])))

    orbits_3.sort()
    orbits_6.sort()
    target_rem = n - (1 if has_center else 0)
    # Greedily add lowest-rho orbits (size 3 or 6) to hit exact target_rem (divisible by 3!)
    sel_3: List[float] = []
    sel_6: List[Tuple[float, float]] = []
    i3, i6 = 0, 0
    cur = 0
    while cur < target_rem:
        rem = target_rem - cur
        r3 = orbits_3[i3][0] if i3 < len(orbits_3) else 1e9
        r6 = orbits_6[i6][0] if i6 < len(orbits_6) else 1e9
        if rem == 3 or r3 <= r6:
            sel_3.append(orbits_3[i3][1])
            i3 += 1
            cur += 3
        else:
            sel_6.append((orbits_6[i6][1], orbits_6[i6][2]))
            i6 += 1
            cur += 6
    return np.array(sel_3, dtype=np.float64), np.array(sel_6, dtype=np.float64).reshape((-1, 2)), has_center


def _chirality_distance(P: np.ndarray) -> float:
    """Minimum Hausdorff distance between P and any mirror reflection of P across axes through centroid."""
    Pc = P - np.mean(P, axis=0, keepdims=True)
    tree = spatial.cKDTree(Pc)
    best = float("inf")
    for k in range(180):
        th = (math.pi * k) / 180.0
        c2, s2 = math.cos(2.0 * th), math.sin(2.0 * th)
        M = np.array([[c2, s2], [s2, -c2]], dtype=np.float64)
        Pr = Pc @ M.T
        d1 = float(np.max(tree.query(Pr)[0]))
        if d1 < best:
            best = d1
    return best


def _run_29b2_single(n: int) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    t0 = time.perf_counter()
    guard_not_confirm(n, f"29B2:n={n}")
    out_certs: Dict[str, Any] = {}

    best_mmm = None
    best_lll = None

    for k_rep, amp in enumerate((0.0, 0.05, A3_STAR, 0.18)):
        rng = np.random.default_rng(c27.deterministic_seed("29B2_chiral", n, k_rep))
        Ga, Gg, has_c = _build_d3_a2_generators(n, amp)
        # D_3 achiral (M,M,M)
        Ga_p = Ga + rng.normal(0.0, 1e-3, size=Ga.shape)
        Gg_p = Gg + rng.normal(0.0, 1e-3, size=Gg.shape)
        P_mmm = _optimize_sym_sltp("d3", n, G_axis_init=Ga_p, G_gen_init=Gg_p, has_center=has_c, max_iter=180)
        xs_m, ys_m, or_m = c27.quantize_and_eval_q40(P_mmm)
        D_m = float(c27.str_to_frac(or_m["D_hi_frac_str"]))
        c_m = float(c27.str_to_frac(or_m["c_lo_frac_str"]))
        if best_mmm is None or D_m < best_mmm["D"]:
            best_mmm = {"D": D_m, "c_lo": c_m, "P": P_mmm, "xs40": xs_m, "ys40": ys_m, "or40": or_m, "amp": amp}

        # C_3 chiral (L,L,L): unpack D_3 generators into C_3 generators + mirror-breaking chiral kick!
        g_parts = []
        if len(Ga) > 0:
            g_parts.append(np.column_stack([Ga, np.zeros(len(Ga), dtype=np.float64)]))
        if len(Gg) > 0:
            g_parts.append(Gg)
            g_parts.append(Gg @ REF_X.T)
        G_c3 = np.vstack(g_parts)
        # Apply gentle chiral azimuthal twist + random mirror-breaking kick
        r_g = np.hypot(G_c3[:, 0], G_c3[:, 1])
        r_max_g = max(float(np.max(r_g)), 1.0)
        twist = 0.025 * (r_g / r_max_g) ** 2
        G_c3_rot = np.column_stack(
            [
                G_c3[:, 0] * np.cos(twist) - G_c3[:, 1] * np.sin(twist),
                G_c3[:, 0] * np.sin(twist) + G_c3[:, 1] * np.cos(twist),
            ]
        ) + rng.normal(0.0, 4e-3, size=G_c3.shape)
        P_lll = _optimize_sym_sltp("c3", n, G_init_c3=G_c3_rot, has_center=has_c, max_iter=180)
        xs_l, ys_l, or_l = c27.quantize_and_eval_q40(P_lll)
        D_l = float(c27.str_to_frac(or_l["D_hi_frac_str"]))
        c_l = float(c27.str_to_frac(or_l["c_lo_frac_str"]))
        if best_lll is None or D_l < best_lll["D"]:
            best_lll = {"D": D_l, "c_lo": c_l, "P": P_lll, "xs40": xs_l, "ys40": ys_l, "or40": or_l, "amp": amp}

    assert best_mmm is not None and best_lll is not None
    P_lll = best_lll["P"]
    chiral_dist = _chirality_distance(P_lll)
    hull_l, _ = c27.exact_integer_convex_hull_ccw(best_lll["xs40"], best_lll["ys40"])
    sym_lll = int(c27.exact_hull_automorphism_order(best_lll["xs40"], best_lll["ys40"], hull_l))

    # Construct (L,L,R) by reflecting outer mantle Sector 3 (around 240 deg, half-width 25 deg, r > 0.78 R_max)
    # across the 240 deg bisector!
    Pc = P_lll - np.mean(P_lll, axis=0, keepdims=True)
    rads = np.hypot(Pc[:, 0], Pc[:, 1])
    angs = np.degrees(np.arctan2(Pc[:, 1], Pc[:, 0])) % 360.0
    r_cut = 0.78 * float(np.max(rads))
    sec3_mask = (rads >= r_cut) & (np.abs(((angs - 240.0 + 180.0) % 360.0) - 180.0) <= 25.0)
    P_llr_pin = Pc.copy()
    th_ref = math.radians(240.0)
    M_240 = np.array(
        [[math.cos(2 * th_ref), math.sin(2 * th_ref)], [math.sin(2 * th_ref), -math.cos(2 * th_ref)]],
        dtype=np.float64,
    )
    P_llr_pin[sec3_mask] = P_llr_pin[sec3_mask] @ M_240.T
    dm_p, dM_p = c27._all_pairs_dmin_dmax(P_llr_pin)
    D_llr_pinned = dM_p / min(1.0, dm_p)

    # Relax (L,L,R) unconstrained via SLTP + Q40 polish
    r_llr = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P_llr_pin, r0=0.04, r_max=0.10, r_min=1e-11, max_iter=180, polish_iters=60, label=f"29B2_LLR_n{n}"
    )
    xs_r, ys_r, or_r = r_llr["xs40"], r_llr["ys40"], r_llr["oracle_q40"]
    D_llr_rel = float(c27.str_to_frac(or_r["D_hi_frac_str"]))
    c_llr_rel = float(c27.str_to_frac(or_r["c_lo_frac_str"]))
    hull_r, _ = c27.exact_integer_convex_hull_ccw(xs_r, ys_r)
    sym_llr = int(c27.exact_hull_automorphism_order(xs_r, ys_r, hull_r))

    for tag, xs_s, ys_s, or_s in (
        ("MMM", best_mmm["xs40"], best_mmm["ys40"], best_mmm["or40"]),
        ("LLL", best_lll["xs40"], best_lll["ys40"], best_lll["or40"]),
        ("LLR", xs_r, ys_r, or_r),
    ):
        ck = f"29B2_n{n}_{tag}_q40"
        out_certs[ck] = {
            "n": n,
            "Q": str(Q40),
            "tag": tag,
            "exact_ratio_valid": bool(or_s["exact_ratio_valid"]),
            "min_d2_int_str": str(or_s["min_d2_int"]),
            "max_d2_int_str": str(or_s["max_d2_int"]),
            "c_lo_frac_str": str(or_s["c_lo_frac_str"]),
            "c_hi_frac_str": str(or_s["c_hi_frac_str"]),
            "xs_int_str": [str(v) for v in xs_s],
            "ys_int_str": [str(v) for v in ys_s],
        }

    row = {
        "n": n,
        "D_MMM": best_mmm["D"],
        "c_MMM": best_mmm["c_lo"],
        "D_LLL": best_lll["D"],
        "c_LLL": best_lll["c_lo"],
        "D_MMM_minus_D_LLL": best_mmm["D"] - best_lll["D"],
        "lll_chirality_hausdorff": chiral_dist,
        "n_sec3_flipped_pts": int(np.sum(sec3_mask)),
        "D_LLR_pinned": float(D_llr_pinned),
        "D_LLR_relaxed": D_llr_rel,
        "c_LLR_relaxed": c_llr_rel,
        "abs_D_LLR_rel_minus_D_LLL": abs(D_llr_rel - best_lll["D"]),
        "sym_LLL": sym_lll,
        "sym_LLR": sym_llr,
        "cert_keys": [f"29B2_n{n}_MMM_q40", f"29B2_n{n}_LLL_q40", f"29B2_n{n}_LLR_q40"],
        "elapsed_sec": float(time.perf_counter() - t0),
    }
    print(
        f"[29B-2] n={n} D_MMM={row['D_MMM']:.6f} D_LLL={row['D_LLL']:.6f} (gain={row['D_MMM_minus_D_LLL']:+.5f}, "
        f"chiral={chiral_dist:.4f}) | D_LLR_pin={D_llr_pinned:.6f} D_LLR_rel={D_llr_rel:.6f} "
        f"(|dD|={row['abs_D_LLR_rel_minus_D_LLL']:.2e}, sym={sym_lll}->{sym_llr}) ({row['elapsed_sec']:.1f}s)",
        flush=True,
    )
    return row, out_certs


def run_arm_29b2(workers: int = 3) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    out_certs: Dict[str, Any] = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(N_CHIRAL_29))) as ex:
        for row, certs in ex.map(_run_29b2_single, N_CHIRAL_29):
            rows.append(row)
            out_certs.update(certs)
    return rows, out_certs


# ---------------------------------------------------------------------------
# ARM 29C: Out-of-Sample Bragg-Row Confirmation in 704 < n < 913 Corridor
# ---------------------------------------------------------------------------


def _run_29c_job(job: Tuple[int, str, str, Tuple[float, float], float, int]) -> Dict[str, Any]:
    n, family, cell, z_sh, amp, k_rep = job
    guard_not_confirm(n, f"29C:{cell}")
    rng = np.random.default_rng(c27.deterministic_seed("29C_bragg", n, cell, k_rep))
    D_e = math.sqrt((2.0 * SQRT3 / math.pi) * float(n))

    if family == "rand":
        R_est = 0.52 * D_e
        ang = rng.uniform(0.0, 2.0 * math.pi, size=n)
        rad = R_est * np.sqrt(rng.uniform(0.0, 1.0, size=n))
        P = np.column_stack([rad * np.cos(ang), rad * np.sin(ang)])
        r0_use, rmax_use, max_it = 0.14, 0.25, 220
    else:
        guard_not_confirm(n + 18, f"29C_peel:{cell}")
        beta3 = 2.0 * amp / D_e
        chosen = c27._select_constant_width_a2_lattice(n + 18, z_sh, beta3, math.pi / 6.0)
        pts_lat = c27._peel_18_exact_hull(chosen, n)
        P = np.array(
            [[float(a) + 0.5 * float(b) - z_sh[0], SQRT3_HALF * float(b) - z_sh[1]] for a, b in pts_lat],
            dtype=np.float64,
        )
        P = c27._apply_radial_bow(P, 0.004) + rng.normal(0.0, 1e-3, size=(n, 2))
        r0_use, rmax_use, max_it = 0.06, 0.14, 180

    res = c27.run_d2_hybrid_v2_and_monotonic_q40_polish(
        P, r0=r0_use, r_max=rmax_use, r_min=1e-10, max_iter=max_it, polish_iters=50, label=f"29C_{n}_{cell}_k{k_rep}"
    )
    or40 = res["oracle_q40"]
    return {
        "n": n,
        "family": family,
        "cell": cell,
        "k_rep": k_rep,
        "exact_ratio_valid": bool(res["exact_ratio_valid"]),
        "D": float(c27.str_to_frac(or40["D_hi_frac_str"])) if res["exact_ratio_valid"] else None,
        "c_lo": float(c27.str_to_frac(or40["c_lo_frac_str"])) if res["exact_ratio_valid"] else None,
        "xs40": res["xs40"],
        "ys40": res["ys40"],
        "s40": int(or40["min_d2_int"]) if res["exact_ratio_valid"] else None,
        "or40": or40,
    }


def _estimate_outer_belt_delta_R(P_norm: np.ndarray, D: float, tol: float = 1e-4) -> Dict[str, Any]:
    """Measure empirical radial thickness delta_R_shell = D/2 - R_grain(K_0) of dominant A_2 grain."""
    n = len(P_norm)
    tree = spatial.cKDTree(P_norm)
    pairs = tree.query_pairs(r=1.0 + tol)
    adj: List[Set[int]] = [set() for _ in range(n)]
    for i, j in pairs:
        adj[i].add(j)
        adj[j].add(i)
    # Unit triangles
    tris: List[Tuple[int, int, int]] = []
    edge_to_tris: Dict[Tuple[int, int], List[int]] = {}
    for i in range(n):
        for j in adj[i]:
            if j <= i:
                continue
            common = adj[i].intersection(adj[j])
            for k in common:
                if k > j:
                    tid = len(tris)
                    tris.append((i, j, k))
                    for e in ((i, j), (i, k), (j, k)):
                        edge_to_tris.setdefault(e, []).append(tid)
    if not tris:
        return {"n_tris": 0, "k0_verts": 0, "delta_R_eq": None, "delta_R_max": None}
    # Largest edge-sharing component
    visited = [False] * len(tris)
    best_comp: List[int] = []
    for t0 in range(len(tris)):
        if visited[t0]:
            continue
        stack = [t0]
        visited[t0] = True
        comp = []
        while stack:
            cur = stack.pop()
            comp.append(cur)
            a, b, c = tris[cur]
            for e in ((a, b), (a, c), (b, c)):
                for nb in edge_to_tris[e]:
                    if not visited[nb]:
                        visited[nb] = True
                        stack.append(nb)
        if len(comp) > len(best_comp):
            best_comp = comp
    k0_verts = sorted({v for t in best_comp for v in tris[t]})
    Pk = P_norm[k0_verts]
    ctr = np.mean(P_norm, axis=0)
    r_k = np.hypot(Pk[:, 0] - ctr[0], Pk[:, 1] - ctr[1])
    # Area-equivalent grain radius R_eq = sqrt(|K0| * sqrt(3) / (2 * pi))
    R_eq = math.sqrt(len(k0_verts) * SQRT3 / (2.0 * math.pi))
    R_95 = float(np.percentile(r_k, 95))
    return {
        "n_tris": len(tris),
        "k0_tris": len(best_comp),
        "k0_verts": len(k0_verts),
        "delta_R_eq": float(0.5 * D - R_eq),
        "delta_R_p95": float(0.5 * D - R_95),
        "delta_R_eq_over_hB": float((0.5 * D - R_eq) / SQRT3_HALF),
    }


def run_arm_29c(workers: int = 6) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    t0 = time.perf_counter()
    z_1a = (0.0, 0.0)
    z_2b = (0.5, 1.0 / (2.0 * SQRT3))
    jobs: List[Tuple[int, str, str, Tuple[float, float], float, int]] = []
    for n in N_BRAGG_29:
        guard_not_confirm(n, "29C_grid")
        for k_rep in range(4):
            jobs.append((n, "D6", "D6_1a", z_1a, 0.0, k_rep))
        jobs.append((n, "D3", "D3_2b_000", z_2b, 0.0, 0))
        jobs.append((n, "D3", "D3_2b_h050", z_2b, 0.050, 0))
        jobs.append((n, "D3", "D3_2b_a3star", z_2b, A3_STAR, 0))
        jobs.append((n, "D3", "D3_1a_h050", z_1a, 0.050, 0))
        for k_rep in range(4):
            jobs.append((n, "rand", "rand_disk", z_1a, 0.0, k_rep))

    raw_runs: List[Dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for r in ex.map(_run_29c_job, jobs):
            raw_runs.append(r)

    by_n: Dict[int, List[Dict[str, Any]]] = {}
    for r in raw_runs:
        by_n.setdefault(r["n"], []).append(r)

    grid_rows: List[Dict[str, Any]] = []
    out_certs: Dict[str, Any] = {}
    delta_cs, neg_sins, delta_c_rand, a3_2b_odd, delta_r_list = [], [], [], [], []
    n_unknown = 0

    for n in N_BRAGG_29:
        runs_n = [r for r in by_n[n] if r["exact_ratio_valid"]]
        d6_r = [r for r in runs_n if r["family"] == "D6"]
        d3_r = [r for r in runs_n if r["family"] == "D3"]
        rn_r = [r for r in runs_n if r["family"] == "rand"]
        if not d6_r or not d3_r or not rn_r:
            n_unknown += 1
            continue
        best_d6 = max(d6_r, key=lambda r: r["c_lo"])
        best_d3 = max(d3_r, key=lambda r: r["c_lo"])
        best_rn = max(rn_r, key=lambda r: r["c_lo"])
        best_all = best_d3 if best_d3["c_lo"] >= best_d6["c_lo"] else best_d6

        # Persist ALL 3 winning Q=2^40 certificates per size (36 total!) for L3 [V] verification
        cert_keys = {}
        for fam_tag, b_obj in (("D6", best_d6), ("D3", best_d3), ("rand", best_rn)):
            ck = f"29C_n{n}_{fam_tag}_q40"
            cert_keys[fam_tag] = ck
            or40 = b_obj["or40"]
            out_certs[ck] = {
                "n": n,
                "Q": str(Q40),
                "family": fam_tag,
                "cell": b_obj["cell"],
                "exact_ratio_valid": True,
                "min_d2_int_str": str(or40["min_d2_int"]),
                "max_d2_int_str": str(or40["max_d2_int"]),
                "c_lo_frac_str": str(or40["c_lo_frac_str"]),
                "c_hi_frac_str": str(or40["c_hi_frac_str"]),
                "xs_int_str": [str(v) for v in b_obj["xs40"]],
                "ys_int_str": [str(v) for v in b_obj["ys40"]],
            }

        f_d3 = c27.compute_normal_arc_fourier(best_d3["xs40"], best_d3["ys40"], best_d3["s40"], f"29C_D3_{n}")
        f_d6 = c27.compute_normal_arc_fourier(best_d6["xs40"], best_d6["ys40"], best_d6["s40"], f"29C_D6_{n}")
        f_rn = c27.compute_normal_arc_fourier(best_rn["xs40"], best_rn["ys40"], best_rn["s40"], f"29C_rn_{n}")
        a3_d3 = 2.0 * float(f_d3["mode_amplitudes_1_12"]["3"])
        a6_d3 = 2.0 * float(f_d3["mode_amplitudes_1_12"]["6"])
        a9_d3 = 2.0 * float(f_d3["mode_amplitudes_1_12"]["9"])
        a3_d6 = 2.0 * float(f_d6["mode_amplitudes_1_12"]["3"])
        a3_rn = 2.0 * float(f_rn["mode_amplitudes_1_12"]["3"])

        D_ref = float(best_all["D"])
        phi_B = (D_ref / SQRT3_HALF) % 2.0
        dc = float(best_d3["c_lo"] - best_d6["c_lo"])
        dc_rn = float(best_d3["c_lo"] - best_rn["c_lo"])
        nsin = -math.sin(math.pi * phi_B)

        P_win = c27.ints_to_norm_f64(best_all["xs40"], best_all["ys40"], best_all["s40"], zero_mean=True)
        belt = _estimate_outer_belt_delta_R(P_win, D_ref)

        delta_cs.append(dc)
        neg_sins.append(nsin)
        delta_c_rand.append(dc_rn)
        if 1.0 < phi_B < 2.0 and best_d3["cell"].startswith("D3_2b"):
            a3_2b_odd.append(a3_d3)
        if belt["delta_R_eq_over_hB"] is not None:
            delta_r_list.append(belt["delta_R_eq_over_hB"])

        row = {
            "n": n,
            "D_d6": float(best_d6["D"]),
            "c_d6": float(best_d6["c_lo"]),
            "D_d3": float(best_d3["D"]),
            "c_d3": float(best_d3["c_lo"]),
            "best_d3_cell": best_d3["cell"],
            "D_rand": float(best_rn["D"]),
            "c_rand": float(best_rn["c_lo"]),
            "delta_c_d3_minus_d6": dc,
            "delta_c_d3_minus_rand": dc_rn,
            "D_over_hB": D_ref / SQRT3_HALF,
            "phi_B_mod2": phi_B,
            "neg_sin_pi_phi_B": nsin,
            "a3_d3_unnorm": a3_d3,
            "a6_d3_unnorm": a6_d3,
            "a9_d3_unnorm": a9_d3,
            "a3_d6_unnorm": a3_d6,
            "a3_rand_unnorm": a3_rn,
            "belt_diag": belt,
            "cert_keys": cert_keys,
        }
        grid_rows.append(row)
        print(
            f"[29C Bragg] n={n:3d} D/hB={row['D_over_hB']:5.2f} (phi={phi_B:.2f}, -sin={nsin:+.2f}) | "
            f"c_D6={row['c_d6']:.5f} c_D3={row['c_d3']:.5f} ({best_d3['cell']:12s}) c_rn={row['c_rand']:.5f} | "
            f"dC={dc:+.5f} |a3|={a3_d3:.4f} dR/hB={belt['delta_R_eq_over_hB']}",
            flush=True,
        )

    def _safe_corr(a: List[float], b: List[float]) -> float:
        xa, xb = np.array(a, dtype=np.float64), np.array(b, dtype=np.float64)
        if len(xa) < 3 or float(np.std(xa)) <= 1e-15 or float(np.std(xb)) <= 1e-15:
            return 0.0
        return float(np.corrcoef(xa, xb)[0, 1])

    corr_primary = _safe_corr(delta_cs, neg_sins)
    corr_vs_rand = _safe_corr(delta_c_rand, neg_sins)

    return (
        {
            "bragg_grid": grid_rows,
            "n_sizes": len(grid_rows),
            "n_unknown": n_unknown,
            "n_d3_wins_vs_d6": sum(1 for r in grid_rows if r["delta_c_d3_minus_d6"] > 0.0),
            "corr_delta_c_vs_neg_sin_pi_phi_B": corr_primary,
            "corr_d3_minus_rand_vs_neg_sin_pi_phi_B": corr_vs_rand,
            "mean_a3_2b_odd_half": float(np.mean(a3_2b_odd)) if a3_2b_odd else None,
            "max_a3_d3_unnorm": float(max(r["a3_d3_unnorm"] for r in grid_rows)) if grid_rows else None,
            "mean_a3_rand_unnorm": float(np.mean([r["a3_rand_unnorm"] for r in grid_rows])) if grid_rows else None,
            "mean_delta_R_eq_over_hB": float(np.mean(delta_r_list)) if delta_r_list else None,
            "elapsed_sec": float(time.perf_counter() - t0),
        },
        out_certs,
    )


def evaluate_gates(
    a1: Dict[str, Any],
    a2: List[Dict[str, Any]],
    b1: Dict[str, Any],
    b2: List[Dict[str, Any]],
    c_res: Dict[str, Any],
) -> Dict[str, Any]:
    # Gate 29A-1
    r1 = a1["rigidity"]
    g29a1_pass = bool(r1["ok"] and r1["d_f"] == 0 and a1["sym_order"] == 1)

    # Gate 29A-2
    n_rec = sum(1 for r in a2 if r["recovered"])
    g29a2_pass = n_rec >= 3

    # Gate 29B-1
    bc = b1["best_certified"]
    g29b1_confirm = bool(
        bc is not None
        and bc.get("confirm_ok")
        and bc["D_cert"] < b1["D_baseline"] - 1e-6
        and bc["n_mob"] is not None
        and bc["n_mob"] < b1["n_mob_baseline"]
    )
    g29b1_strong = bool(g29b1_confirm and bc["n_mob"] == 0)

    # Gate 29B-2
    n_h5_pass = sum(
        1
        for r in b2
        if (r["D_MMM"] - r["D_LLL"] > 1e-5)
        and (r["abs_D_LLR_rel_minus_D_LLL"] <= 1e-9)
        and (r["sym_LLL"] != r["sym_LLR"])
    )
    g29b2_pass = n_h5_pass >= 1

    # Gate 29C (sole primary predictor: corr(delta_c, -sin(pi * phi_B)) >= 0.55)
    corr_p = float(c_res["corr_delta_c_vs_neg_sin_pi_phi_B"])
    g29c_pass = corr_p >= 0.55

    n_unknown_total = (
        (0 if a1["rigidity"]["ok"] else 1)
        + sum(0 if r["recovered"] else 1 for r in a2)
        + int(b1["n_unknown"])
        + int(c_res["n_unknown"])
    )

    return {
        "gate_29a1_H2a_1483_rank2_peel": {
            "pass": g29a1_pass,
            "d_f": r1["d_f"],
            "t_star": r1["t_star"],
            "n_v_after": a1["n_v_after"],
            "n_mob_after": a1["n_mob_after"],
        },
        "gate_29a2_H2b_n1165_recovery": {
            "pass": g29a2_pass,
            "recovered_count": n_rec,
            "total": len(a2),
        },
        "gate_29b1_H1_P4_506_vacancy_annihilation": {
            "confirm_suboptimality": g29b1_confirm,
            "strong_confirm_zero_mob": g29b1_strong,
            "D_baseline": b1["D_baseline"],
            "D_best": bc["D_cert"] if bc else None,
            "n_mob_best": bc.get("n_mob") if bc else None,
        },
        "gate_29b2_H5_D3_chiral_sector_isomerism": {
            "confirm_empirical": g29b2_pass,
            "sizes_passed": n_h5_pass,
            "total": len(b2),
        },
        "gate_29c_H3_out_of_sample_neg_sin_bragg": {
            "pass": g29c_pass,
            "corr_delta_c_vs_neg_sin_pi_phi_B": corr_p,
            "threshold": 0.55,
            "mean_a3_2b_odd_half": c_res["mean_a3_2b_odd_half"],
            "mean_delta_R_eq_over_hB": c_res["mean_delta_R_eq_over_hB"],
            "corr_d3_minus_rand_vs_neg_sin": c_res["corr_d3_minus_rand_vs_neg_sin_pi_phi_B"],
        },
        "n_unknown_total": n_unknown_total,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Cycle 29 Track 29-2 sealed N_DEV campaign")
    parser.add_argument("--workers", type=int, default=6)
    args = parser.parse_args()
    w = max(1, int(args.workers))

    t0_all = time.perf_counter()
    inputs_sha: Dict[str, str] = {}
    _, inputs_sha[SEALED_INPUTS[0]] = load_sealed_json(SEALED_INPUTS[0])
    c28_coords_data, inputs_sha[SEALED_INPUTS[1]] = load_sealed_json(SEALED_INPUTS[1])
    c27_coords_data, inputs_sha[SEALED_INPUTS[2]] = load_sealed_json(SEALED_INPUTS[2])
    c28_certs = c28_coords_data["certificates"]
    c27_certs = c27_coords_data["certificates"]

    all_certs: Dict[str, Any] = {}

    with warnings.catch_warnings(record=True) as w_list:
        warnings.simplefilter("always")

        print("=== Cycle 29 Arm 29A-1: 1483-final Zero-Motion Rank-2 Conical Peeling ===", flush=True)
        arm29a1_res, certs_a1 = run_arm_29a1(c28_certs)
        all_certs.update(certs_a1)

        print("\n=== Cycle 29 Arm 29A-2: n >= 1165 Forensics & Cable-Pinned Outward Activation ===", flush=True)
        arm29a2_rows, certs_a2 = run_arm_29a2(c27_certs, workers=w)
        all_certs.update(certs_a2)

        print("\n=== Cycle 29 Arm 29B-1: 506-final Non-Local Vacancy Annihilation Surgery ===", flush=True)
        arm29b1_res, certs_b1 = run_arm_29b1(c28_certs, workers=w)
        all_certs.update(certs_b1)

        print("\n=== Cycle 29 Arm 29B-2: D_3 Chiral (L,L,L) vs Achiral (M,M,M) vs (L,L,R) ===", flush=True)
        arm29b2_rows, certs_b2 = run_arm_29b2(workers=min(w, 3))
        all_certs.update(certs_b2)

        print("\n=== Cycle 29 Arm 29C: Out-of-Sample Bragg-Row Scan (704 < n < 913 Corridor) ===", flush=True)
        arm29c_res, certs_c = run_arm_29c(workers=w)
        all_certs.update(certs_c)

    gates = evaluate_gates(arm29a1_res, arm29a2_rows, arm29b1_res, arm29b2_rows, arm29c_res)

    summary = {
        "spec_id": SPEC_ID,
        "git_head_sha": _git_head_sha(),
        "scipy_version": scipy.__version__,
        "mpmath_version": mp.__version__,
        "python_version": sys.version.split()[0],
        "warnings_count": len(w_list),
        "n_unknown_total": gates["n_unknown_total"],
        "holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []},
        "inputs_read_sha256": inputs_sha,
        "elapsed_total_sec": float(time.perf_counter() - t0_all),
        "gates": gates,
        "arm_29a1": arm29a1_res,
        "arm_29a2": arm29a2_rows,
        "arm_29b1": arm29b1_res,
        "arm_29b2": arm29b2_rows,
        "arm_29c": arm29c_res,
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

    print("\n=== CYCLE 29 GATES SUMMARY ===", flush=True)
    print(json.dumps(gates, indent=2), flush=True)
    print(
        f"[C29 COMPLETE] Wrote {OUT_JSON.name} & {OUT_COORDS_GZ.name} "
        f"(certs={len(all_certs)}, warnings={len(w_list)}, total={summary['elapsed_total_sec']:.1f}s)",
        flush=True,
    )


if __name__ == "__main__":
    main()
