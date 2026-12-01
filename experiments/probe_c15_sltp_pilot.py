"""Cycle 15 Secondary Empirical Kill-Gate: Pre-Registered H5 + H3 SLTP Pilot.

Implements docs/specs/cycle15_sltp_pilot_spec.md (`cycle15-sltp-pilot-v1`, sealed at commit ec2796c)
with all 8 Opus Phase 1 protocol requirements:
  1. 2x2 control arm at n = 127, 129: Arm R (2 r3-descended controls) vs Arm F (6 r3-independent seeds),
     plus 6 r3-independent seeds at n = 217, 331.
  2. Sparse O(n) Sequential Linear Tensegrity Programming (SLTP) via HiGHS with active band
     (d < 1.08, d > D - 0.08), strict trust-region cap r <= 0.025 (2*sqrt(2)*0.025 = 0.0707 < 0.08),
     exact full-pair acceptance check (strict decrease in max_d / min_d), and shrink to r_min = 1e-13.
  3. Exact scale-invariant integer/Fraction oracle on all n(n-1)/2 pairs: exact min_d2, max_d2,
     ratio_sq = max_d2 / min_d2, D_ratio_exact, c_n_ratio_exact.
  4. Floor benchmark check against floor_D = min(D_A2, prior_best_D).
  5. Four-part KKT certification at tol = 1e-9: normalized equilibrium self-stress (sum c = 1,
     ||R^T omega||_inf < 1e-10), Motzkin first-order descent LP infeasibility (delta* >= -1e-11),
     multi-tolerance contact-count ladder (1e-12..1e-7), and max-support stress + per-vertex escape LP
     rattler classification.
  6. All runs logged (successes and failures, assay I4.e) to experiments/results/cycle15_sltp_pilot.json.
"""
from __future__ import annotations

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from probe_c14_gate1a_postcrossover import a2_core_alignment, constant_width_cut_a2, enclosing_diam
from probe_n9_20 import gauge_fix, normalize_unit_sep, pair_indices
from probe_n127_crossover import lg_curved_hex_k, stage1_diam_smooth

getcontext().prec = 50

THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
RESULTS_PATH = Path("experiments/results/cycle15_sltp_pilot.json")

# Pre-registered floors from docs/specs/cycle15_sltp_pilot_spec.md Section 3
FLOORS: dict[int, dict[str, float]] = {
    127: {"D_A2": math.sqrt(133.0), "prior_best_D": 11.436149, "floor_D": 11.436149},
    129: {"D_A2": math.sqrt(133.0), "prior_best_D": math.sqrt(133.0), "floor_D": math.sqrt(133.0)},
    217: {"D_A2": math.sqrt(229.0), "prior_best_D": 15.128201, "floor_D": 15.128201},
    331: {"D_A2": 19.0, "prior_best_D": 18.950766, "floor_D": 18.950766},
}

MAX_ITERS: dict[int, int] = {
    127: 300,
    129: 300,
    217: 350,
    331: 400,
}

ACTIVE_BAND = 0.08
R_CAP = 0.025
R_MIN = 1e-13
TOL_LADDER = [1e-12, 1e-10, 1e-9, 1e-8, 1e-7]


def exact_fraction_oracle(P: np.ndarray) -> dict[str, Any]:
    """Bit-exact all-pair squared distance oracle using exact IEEE-754 dyadic Fractions."""
    n = len(P)
    fracs = [(Fraction(float(P[i, 0])), Fraction(float(P[i, 1]))) for i in range(n)]
    # Every binary float has a power-of-2 denominator, so the max denominator is the exact LCM!
    L = 1
    for fx, fy in fracs:
        if fx.denominator > L:
            L = fx.denominator
        if fy.denominator > L:
            L = fy.denominator
    xs = [int(fx * L) for fx, _ in fracs]
    ys = [int(fy * L) for _, fy in fracs]

    min_d2_int: int | None = None
    max_d2_int = -1
    for i in range(n):
        xi = xs[i]
        yi = ys[i]
        for j in range(i + 1, n):
            dx = xi - xs[j]
            dy = yi - ys[j]
            d2 = dx * dx + dy * dy
            if min_d2_int is None or d2 < min_d2_int:
                min_d2_int = d2
            if d2 > max_d2_int:
                max_d2_int = d2

    assert min_d2_int is not None and min_d2_int > 0
    L2 = L * L
    min_d2_frac = Fraction(min_d2_int, L2)
    max_d2_frac = Fraction(max_d2_int, L2)
    ratio_sq = Fraction(max_d2_int, min_d2_int)
    min_d2_minus_1 = min_d2_frac - 1

    # High-precision Decimal sqrt for D_ratio_exact and c_n_ratio_exact
    ratio_sq_dec = Decimal(ratio_sq.numerator) / Decimal(ratio_sq.denominator)
    D_ratio_dec = ratio_sq_dec.sqrt()
    D_ratio_exact = float(D_ratio_dec)
    c_n_ratio_exact = THUE_COEFF * math.sqrt(n) - D_ratio_exact

    return {
        "min_d2_exact_float": float(min_d2_frac),
        "max_d2_exact_float": float(max_d2_frac),
        "min_d2_minus_1_exact": float(min_d2_minus_1),
        "strictly_unit_separated": bool(min_d2_int >= L2),
        "ratio_sq_float": float(ratio_sq),
        "D_ratio_exact": D_ratio_exact,
        "D_ratio_exact_str": f"{D_ratio_dec:.18f}",
        "c_n_ratio_exact": c_n_ratio_exact,
    }


def enforce_exact_unit_sep(P: np.ndarray) -> np.ndarray:
    """Scale P in float64 so exact Fraction min_d2 >= 1 (scale-invariant on ratio_sq)."""
    Q, _ = normalize_unit_sep(P)
    for _ in range(12):
        ora = exact_fraction_oracle(Q)
        if ora["strictly_unit_separated"]:
            return Q
        # Bump slightly above 1.0 to clear float64 rounding (changes ratio_sq by 0)
        scale = 1.0 / math.sqrt(ora["min_d2_exact_float"])
        Q = Q * (scale * (1.0 + 4.440892098500626e-16))
    return Q


def pairwise_d2_and_ratio(P: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> tuple[np.ndarray, float, float, float]:
    """Fast vectorized float64 all-pair d^2, min_d, max_d, and scale-invariant ratio."""
    diff = P[iu] - P[ju]
    d2 = np.sum(diff * diff, axis=1)
    min_d2 = float(np.min(d2))
    max_d2 = float(np.max(d2))
    min_d = math.sqrt(max(min_d2, 0.0))
    max_d = math.sqrt(max(max_d2, 0.0))
    ratio = max_d / min_d if min_d > 0.0 else 1e9
    return d2, min_d, max_d, ratio


def run_sltp(
    P0: np.ndarray,
    max_iter: int,
    band: float = ACTIVE_BAND,
    r0: float = R_CAP,
    r_cap: float = R_CAP,
    r_min: float = R_MIN,
) -> dict[str, Any]:
    """Sparse O(n) Sequential Linear Tensegrity Programming (SLTP) via HiGHS.

    Strictly enforces r <= r_cap = 0.025, band = 0.08, exact all-pair acceptance
    requiring strict decrease in max_d / min_d, and shrink down to r_min = 1e-13.
    """
    n = len(P0)
    iu, ju = pair_indices(n)
    P, _ = normalize_unit_sep(P0)
    P = P - P.mean(axis=0)
    d2, min_d, max_d, ratio = pairwise_d2_and_ratio(P, iu, ju)
    ratio_init = ratio

    # Anchor 3 rigid-body degrees of freedom cleanly (exact invariance of pairwise distances):
    # fix point i0 (closest to centroid) and tangential motion of i1 (farthest from i0).
    i0 = int(np.argmin(np.sum(P * P, axis=1)))
    i1 = int(np.argmax(np.sum((P - P[i0]) ** 2, axis=1)))

    r = min(r0, r_cap)
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    last_pred = None
    last_n_struts_band = 0
    last_n_cables_band = 0
    stop_reason = "max_iter"

    # Variables: [dx_0, dy_0, ..., dx_{n-1}, dy_{n-1}, tau] (2n + 1 vars)
    n_vars = 2 * n + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    for it in range(max_iter):
        if r < r_min:
            stop_reason = "r_below_r_min"
            break

        D = max_d
        D2 = D * D
        strut_thresh2 = (1.0 + band) ** 2
        cable_thresh2 = max(0.0, D - band) ** 2

        s_mask = d2 <= strut_thresh2
        c_mask = d2 >= cable_thresh2
        s_idx = np.flatnonzero(s_mask)
        c_idx = np.flatnonzero(c_mask)
        ns = len(s_idx)
        nc = len(c_idx)
        last_n_struts_band = ns
        last_n_cables_band = nc

        # Build sparse A_ub @ x <= b_ub
        # Strut (i,j): -2*(p_i - p_j) . (d_i - d_j) <= d2_ij - 1
        # Cable (i,j): +2*(p_i - p_j) . (d_i - d_j) - tau <= D2 - d2_ij
        n_rows = ns + nc
        nnz = 4 * ns + 5 * nc
        rows = np.empty(nnz, dtype=np.int32)
        cols = np.empty(nnz, dtype=np.int32)
        vals = np.empty(nnz, dtype=np.float64)
        b_ub = np.empty(n_rows, dtype=np.float64)

        pos = 0
        if ns > 0:
            si = iu[s_idx]
            sj = ju[s_idx]
            sd = P[si] - P[sj]
            r_ids = np.arange(ns, dtype=np.int32)
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * si
            vals[pos : pos + ns] = -2.0 * sd[:, 0]
            pos += ns
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * si + 1
            vals[pos : pos + ns] = -2.0 * sd[:, 1]
            pos += ns
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * sj
            vals[pos : pos + ns] = 2.0 * sd[:, 0]
            pos += ns
            rows[pos : pos + ns] = r_ids
            cols[pos : pos + ns] = 2 * sj + 1
            vals[pos : pos + ns] = 2.0 * sd[:, 1]
            pos += ns
            b_ub[:ns] = d2[s_idx] - 1.0

        if nc > 0:
            ci = iu[c_idx]
            cj = ju[c_idx]
            cd = P[ci] - P[cj]
            r_ids = np.arange(ns, ns + nc, dtype=np.int32)
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * ci
            vals[pos : pos + nc] = 2.0 * cd[:, 0]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * ci + 1
            vals[pos : pos + nc] = 2.0 * cd[:, 1]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * cj
            vals[pos : pos + nc] = -2.0 * cd[:, 0]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * cj + 1
            vals[pos : pos + nc] = -2.0 * cd[:, 1]
            pos += nc
            rows[pos : pos + nc] = r_ids
            cols[pos : pos + nc] = 2 * n
            vals[pos : pos + nc] = -1.0
            pos += nc
            b_ub[ns:] = D2 - d2[c_idx]

        A_ub = csc_matrix((vals, (rows, cols)), shape=(n_rows, n_vars))

        # Equality constraints removing the 3 rigid-body motions: d_{i0} = 0, (p_{i1}-p_{i0})_perp . d_{i1} = 0
        dv = P[i1] - P[i0]
        eq_rows = np.array([0, 1, 2, 2], dtype=np.int32)
        eq_cols = np.array([2 * i0, 2 * i0 + 1, 2 * i1, 2 * i1 + 1], dtype=np.int32)
        eq_vals = np.array([1.0, 1.0, -dv[1], dv[0]], dtype=np.float64)
        A_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(3, n_vars))
        b_eq = np.zeros(3, dtype=np.float64)

        bounds = [(-r, r)] * (2 * n) + [(None, 0.0)]
        res = linprog(
            c_obj,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )

        if not res.success or res.x is None:
            n_lp_fail += 1
            r *= 0.5
            continue

        tau = float(res.x[2 * n])
        pred = -tau
        last_pred = pred
        if pred <= 1e-15:
            if r <= 1e-10:
                stop_reason = "pred_zero_converged"
                break
            r *= 0.5
            n_rejected += 1
            continue

        delta = res.x[: 2 * n].reshape(n, 2)
        P_cand = P + delta
        d2_c, min_d_c, max_d_c, ratio_c = pairwise_d2_and_ratio(P_cand, iu, ju)

        # Exact all-pair acceptance test: strict decrease in scale-invariant ratio max_d / min_d
        if ratio_c < ratio:
            act_d2 = ratio * ratio - ratio_c * ratio_c
            rho = act_d2 / pred if pred > 0.0 else 0.0
            P = P_cand / min_d_c
            d2, min_d, max_d, ratio = pairwise_d2_and_ratio(P, iu, ju)
            n_accepted += 1
            if rho > 0.75:
                r = min(r_cap, 1.5 * r)
            elif rho < 0.25:
                r = max(r_min * 0.5, 0.5 * r)
        else:
            n_rejected += 1
            r *= 0.5

    P = enforce_exact_unit_sep(gauge_fix(P))
    return {
        "P": P,
        "ratio_init": ratio_init,
        "ratio_final": ratio,
        "iters_run": it + 1 if max_iter > 0 else 0,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "final_r": r,
        "last_pred": last_pred,
        "last_n_struts_band": last_n_struts_band,
        "last_n_cables_band": last_n_cables_band,
        "stop_reason": stop_reason,
    }


def certify_kkt_and_rattlers(P: np.ndarray, tol: float = 1e-9) -> dict[str, Any]:
    """Four-part KKT certification + multi-tol ladder + per-vertex escape LP (Opus Note 2)."""
    n = len(P)
    iu, ju = pair_indices(n)
    diff = P[iu] - P[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])
    min_d = float(np.min(d))
    max_d = float(np.max(d))

    # 3. Contact-count ladder across 1e-12..1e-7
    ladder: dict[str, dict[str, int]] = {}
    for t in TOL_LADDER:
        ns_t = int(np.sum(d <= min_d + t))
        nc_t = int(np.sum(d >= max_d - t))
        ladder[f"{t:.0e}"] = {"n_struts": ns_t, "n_cables": nc_t}

    s_idx = np.flatnonzero(d <= min_d + tol)
    c_idx = np.flatnonzero(d >= max_d - tol)
    ns = len(s_idx)
    nc = len(c_idx)

    # Rigidity matrix R_s (struts) and R_c (cables)
    # Row for pair (i,j): +(p_i - p_j) at cols (2i,2i+1), -(p_i - p_j) at cols (2j,2j+1)
    R_full = np.zeros((ns + nc, 2 * n), dtype=np.float64)
    for k, idx in enumerate(s_idx):
        i, j = int(iu[idx]), int(ju[idx])
        R_full[k, 2 * i : 2 * i + 2] = diff[idx]
        R_full[k, 2 * j : 2 * j + 2] = -diff[idx]
    for k, idx in enumerate(c_idx):
        i, j = int(iu[idx]), int(ju[idx])
        R_full[ns + k, 2 * i : 2 * i + 2] = diff[idx]
        R_full[ns + k, 2 * j : 2 * j + 2] = -diff[idx]

    full_rank = int(np.linalg.matrix_rank(R_full, tol=1e-8)) if (ns + nc) > 0 else 0

    # 1. Normalized equilibrium self-stress LP:
    #    min t s.t. |(R_c^T c - R_s^T s)_k| <= t, sum(c) = 1, s >= 0, c >= 0, t >= 0
    stress_ok = False
    stress_inf_res = float("inf")
    if nc > 0:
        n_v = ns + nc + 1
        # Rows: + (R_c^T c - R_s^T s) - t <= 0  and  - (R_c^T c - R_s^T s) - t <= 0
        # Let M = [-R_s^T, R_c^T] of shape (2n, ns + nc)
        M = np.zeros((2 * n, ns + nc), dtype=np.float64)
        if ns > 0:
            M[:, :ns] = -R_full[:ns].T
        M[:, ns:] = R_full[ns:].T

        A_ub = np.zeros((4 * n, n_v), dtype=np.float64)
        A_ub[: 2 * n, : ns + nc] = M
        A_ub[: 2 * n, ns + nc] = -1.0
        A_ub[2 * n :, : ns + nc] = -M
        A_ub[2 * n :, ns + nc] = -1.0
        b_ub = np.zeros(4 * n, dtype=np.float64)

        A_eq = np.zeros((1, n_v), dtype=np.float64)
        A_eq[0, ns : ns + nc] = 1.0
        b_eq = np.array([1.0], dtype=np.float64)

        c_lp = np.zeros(n_v, dtype=np.float64)
        c_lp[ns + nc] = 1.0
        res1 = linprog(
            c_lp,
            A_ub=csc_matrix(A_ub),
            b_ub=b_ub,
            A_eq=csc_matrix(A_eq),
            b_eq=b_eq,
            bounds=[(0.0, None)] * n_v,
            method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        if res1.success and res1.x is not None:
            w_s = res1.x[:ns]
            w_c = res1.x[ns : ns + nc]
            stress_inf_res = float(np.max(np.abs(M @ np.concatenate([w_s, w_c]))))
            stress_ok = stress_inf_res < 1e-10

    # 2. Motzkin dual: first-order descent LP
    #    min delta s.t. -(p_i-p_j).(v_i-v_j) <= 0 (struts), (p_i-p_j).(v_i-v_j) - delta <= 0 (cables), v in [-1,1]^{2n}
    motzkin_ok = False
    motzkin_delta = float("-inf")
    if nc > 0:
        n_v2 = 2 * n + 1
        A_m = np.zeros((ns + nc, n_v2), dtype=np.float64)
        if ns > 0:
            A_m[:ns, : 2 * n] = -R_full[:ns]
        A_m[ns:, : 2 * n] = R_full[ns:]
        A_m[ns:, 2 * n] = -1.0
        b_m = np.zeros(ns + nc, dtype=np.float64)
        c_m = np.zeros(n_v2, dtype=np.float64)
        c_m[2 * n] = 1.0
        res2 = linprog(
            c_m,
            A_ub=csc_matrix(A_m),
            b_ub=b_m,
            bounds=[(-1.0, 1.0)] * (2 * n) + [(None, 0.0)],
            method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10},
        )
        if res2.success and res2.x is not None:
            motzkin_delta = float(res2.x[2 * n])
            motzkin_ok = motzkin_delta >= -1e-11

    # 4a. Max-support stress LP (when stress_ok)
    n_stressed_struts = 0
    n_stressed_cables = 0
    stressed_verts: set[int] = set()
    core_rank = 0
    core_target_rank = 0
    if stress_ok and nc > 0:
        # Maximize sum(z_e) s.t. 0 <= z_e <= 1, z_e <= 1e5 * w_e, |M w|_inf <= 1e-10, sum(w_c) = 1
        m_e = ns + nc
        n_v3 = 2 * m_e
        # w in [0, None], z in [0, 1]
        # Constraints:
        #   M w <= 1e-10, -M w <= 1e-10
        #   z_e - 1e5 * w_e <= 0
        A3_rows = []
        b3_rows = []
        # Use sparse construction directly
        A_M = np.zeros((4 * n, n_v3), dtype=np.float64)
        A_M[: 2 * n, :m_e] = M
        A_M[2 * n :, :m_e] = -M
        # z_e - 1e4 w_e <= 0, w_e in [0, 1e4], z_e in [0, 1], presolve=False for exact conditioning
        b_M = np.full(4 * n, max(1e-10, 10.0 * stress_inf_res), dtype=np.float64)
        rows_z = np.concatenate([np.arange(m_e), np.arange(m_e)])
        cols_z = np.concatenate([np.arange(m_e), m_e + np.arange(m_e)])
        vals_z = np.concatenate([np.full(m_e, -1e4), np.ones(m_e)])
        A_z = csc_matrix((vals_z, (rows_z, cols_z)), shape=(m_e, n_v3))
        b_z = np.zeros(m_e, dtype=np.float64)

        from scipy.sparse import vstack as sp_vstack
        A3 = sp_vstack([csc_matrix(A_M), A_z], format="csc")
        b3 = np.concatenate([b_M, b_z])
        A3_eq = csc_matrix(
            (np.ones(nc), (np.zeros(nc, dtype=np.int32), np.arange(ns, ns + nc, dtype=np.int32))),
            shape=(1, n_v3),
        )
        b3_eq = np.array([1.0], dtype=np.float64)
        c3 = np.zeros(n_v3, dtype=np.float64)
        c3[m_e:] = -1.0
        bounds3 = [(0.0, 1e4)] * m_e + [(0.0, 1.0)] * m_e
        res3 = linprog(
            c3,
            A_ub=A3,
            b_ub=b3,
            A_eq=A3_eq,
            b_eq=b3_eq,
            bounds=bounds3,
            method="highs",
            options={"presolve": False},
        )
        if res3.success and res3.x is not None:
            w_opt = res3.x[:m_e]
            s_act = w_opt[:ns] > 1e-9
            c_act = w_opt[ns:] > 1e-9
            n_stressed_struts = int(np.sum(s_act))
            n_stressed_cables = int(np.sum(c_act))
            for k in np.flatnonzero(s_act):
                idx = s_idx[k]
                stressed_verts.add(int(iu[idx]))
                stressed_verts.add(int(ju[idx]))
            for k in np.flatnonzero(c_act):
                idx = c_idx[k]
                stressed_verts.add(int(iu[idx]))
                stressed_verts.add(int(ju[idx]))
            # Compute core rigidity rank on stressed vertices and active edges between them
            if len(stressed_verts) >= 2:
                v_list = sorted(stressed_verts)
                v_map = {v: idx for idx, v in enumerate(v_list)}
                core_edges = []
                for idx in np.concatenate([s_idx, c_idx]):
                    u, v = int(iu[idx]), int(ju[idx])
                    if u in v_map and v in v_map:
                        core_edges.append((v_map[u], v_map[v], diff[idx]))
                if core_edges:
                    Rc = np.zeros((len(core_edges), 2 * len(v_list)), dtype=np.float64)
                    for r_k, (a, b, vec) in enumerate(core_edges):
                        Rc[r_k, 2 * a : 2 * a + 2] = vec
                        Rc[r_k, 2 * b : 2 * b + 2] = -vec
                    core_rank = int(np.linalg.matrix_rank(Rc, tol=1e-8))
                core_target_rank = max(0, 2 * len(v_list) - 3)

    # 4b. Per-vertex single-vertex strict escape LP (and degree/half-plane check)
    adj_s: list[list[np.ndarray]] = [[] for _ in range(n)]
    adj_c: list[list[np.ndarray]] = [[] for _ in range(n)]
    for idx in s_idx:
        i, j = int(iu[idx]), int(ju[idx])
        adj_s[i].append(diff[idx])      # p_i - p_j
        adj_s[j].append(-diff[idx])     # p_j - p_i
    for idx in c_idx:
        i, j = int(iu[idx]), int(ju[idx])
        adj_c[i].append(diff[idx])      # p_i - p_j
        adj_c[j].append(-diff[idx])     # p_j - p_i

    strict_rattlers: list[int] = []
    zero_contact_verts: list[int] = []
    max_escape_t = 0.0
    for i in range(n):
        ns_i = len(adj_s[i])
        nc_i = len(adj_c[i])
        if ns_i + nc_i == 0:
            zero_contact_verts.append(i)
            strict_rattlers.append(i)
            continue
        # Maximize t s.t. (p_i - p_j).d >= t (struts), (p_i - p_j).d <= -t (cables), d in [-1, 1]^2
        # i.e. -(p_i-p_j).d + t <= 0 (struts), +(p_i-p_j).d + t <= 0 (cables)
        A_v = np.zeros((ns_i + nc_i, 3), dtype=np.float64)
        for k, vec in enumerate(adj_s[i]):
            A_v[k, 0] = -vec[0]
            A_v[k, 1] = -vec[1]
            A_v[k, 2] = 1.0
        for k, vec in enumerate(adj_c[i]):
            A_v[ns_i + k, 0] = vec[0]
            A_v[ns_i + k, 1] = vec[1]
            A_v[ns_i + k, 2] = 1.0
        b_v = np.zeros(ns_i + nc_i, dtype=np.float64)
        res_v = linprog(
            [0.0, 0.0, -1.0],
            A_ub=A_v,
            b_ub=b_v,
            bounds=[(-1.0, 1.0), (-1.0, 1.0), (0.0, 10.0)],
            method="highs",
        )
        if res_v.success and res_v.x is not None:
            t_val = float(res_v.x[2])
            if t_val > max_escape_t:
                max_escape_t = t_val
            if t_val > 1e-9:
                strict_rattlers.append(i)

    n_unstressed = n - len(stressed_verts) if stress_ok else n
    # Conservative rattler count: vertices with single-vertex strict escape OR zero contacts
    # Also report n_unstressed_vertices separately (which includes trapped zero-stress passengers)
    kkt_certified = bool(stress_ok and motzkin_ok)

    return {
        "tol": tol,
        "kkt_certified": kkt_certified,
        "stress_ok": stress_ok,
        "stress_inf_res": stress_inf_res,
        "motzkin_ok": motzkin_ok,
        "motzkin_delta": motzkin_delta,
        "n_struts": ns,
        "n_cables": nc,
        "full_rank": full_rank,
        "target_rank": 2 * n - 3,
        "contact_ladder": ladder,
        "n_stressed_struts": n_stressed_struts,
        "n_stressed_cables": n_stressed_cables,
        "n_stressed_vertices": len(stressed_verts),
        "n_unstressed_vertices": n_unstressed,
        "core_rank": core_rank,
        "core_target_rank": core_target_rank,
        "n_single_vertex_rattlers": len(strict_rattlers),
        "n_zero_contact_verts": len(zero_contact_verts),
        "max_single_vertex_escape_t": max_escape_t,
        "single_vertex_rattler_indices": strict_rattlers,
    }


def load_r3_base() -> np.ndarray:
    """Load audited Cycle 10 n=127 r3 coordinates."""
    p127 = Path("experiments/results/cycle10_n127_crossover.json")
    d127 = json.load(open(p127))
    if "opus_audit_record_r3" in d127 and "coords" in d127["opus_audit_record_r3"]:
        return np.array(d127["opus_audit_record_r3"]["coords"], dtype=np.float64)
    return np.array(d127["top_distinct_certified"][0]["coords"], dtype=np.float64)


def make_curved_hex_seed(n: int, rng: np.random.Generator) -> np.ndarray:
    """r3-independent curved-hexagonal seed for n in {127, 129, 217, 331}."""
    k_map = {127: 6, 129: 7, 217: 8, 331: 10}
    k = k_map[n]
    P = lg_curved_hex_k(k, tuple(range(k)))
    if len(P) > n:
        r = np.hypot(P[:, 0], P[:, 1]) + rng.normal(0.0, 1e-3, size=len(P))
        P = P[np.argsort(r)[:n]]
    P = P + rng.normal(0.0, 0.015, size=P.shape)
    P, _ = normalize_unit_sep(P)
    return P


def make_rand_relax_seed(n: int, rng: np.random.Generator) -> np.ndarray:
    """r3-independent random disk seed relaxed via smooth L-BFGS-B into separated initial state."""
    R_est = 0.5 * THUE_COEFF * math.sqrt(n)
    # Stratified random disk (uniform area)
    u = rng.uniform(0.0, 1.0, size=n)
    th = rng.uniform(0.0, 2.0 * math.pi, size=n)
    rad = R_est * np.sqrt(u)
    P0 = np.column_stack([rad * np.cos(th), rad * np.sin(th)])
    iu, ju = pair_indices(n)
    return stage1_diam_smooth(P0, iu, ju)


def make_r3_control_seed(n: int, trial: int, r3_base: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Arm R control seed descended from Cycle 10 r3 (n=127 perturbed; n=129 extended +2 perimeter pts)."""
    Q = r3_base.copy()
    Q -= Q.mean(axis=0)
    if n == 127:
        sig = 0.003 if trial == 0 else 0.012
        Q = Q + rng.normal(0.0, sig, size=Q.shape)
        Q, _ = normalize_unit_sep(Q)
        return Q
    elif n == 129:
        # Add 2 boundary points around perimeter at least 1.05 from all existing points, then mild smooth relax
        R_out = float(np.max(np.hypot(Q[:, 0], Q[:, 1]))) + 0.55
        best_pts = []
        base_ang = 0.37 if trial == 0 else 1.91
        for k in range(2):
            ang = base_ang + math.pi * k + float(rng.uniform(-0.2, 0.2))
            cand = np.array([R_out * math.cos(ang), R_out * math.sin(ang)], dtype=np.float64)
            # Push outward if too close
            while float(np.min(np.hypot(Q[:, 0] - cand[0], Q[:, 1] - cand[1]))) < 1.05:
                cand *= 1.03
            best_pts.append(cand)
        Q = np.vstack([Q, np.array(best_pts, dtype=np.float64)])
        Q = Q + rng.normal(0.0, 0.015 * (trial + 1), size=Q.shape)
        iu, ju = pair_indices(n)
        return stage1_diam_smooth(Q, iu, ju)
    raise ValueError(f"Arm R only defined for n=127,129, got {n}")


def build_all_tasks() -> list[dict[str, Any]]:
    """Construct the exact pre-registered task matrix from docs/specs/cycle15_sltp_pilot_spec.md."""
    rng = np.random.default_rng(2026120115)
    r3_base = load_r3_base()
    tasks: list[dict[str, Any]] = []

    for n in [127, 129, 217, 331]:
        # Arm R (r3-descended control, 2 seeds/n for n in {127, 129})
        if n in (127, 129):
            for t in range(2):
                P0 = make_r3_control_seed(n, t, r3_base, rng)
                tasks.append({
                    "n": n,
                    "arm": "R_r3_control",
                    "seed_label": f"r3_ctrl_{t}",
                    "max_iter": MAX_ITERS[n],
                    "P0": P0,
                })

        # Arm F (6 r3-independent seeds/n for ALL n in {127, 129, 217, 331})
        a2_specs = [
            ("a2_disk_0", (0.0, 0.0), 0.0, 0, 0.0),
            ("a2_disk_1", (0.5, math.sqrt(3.0) / 6.0), 0.0, 0, 0.0),
            ("a2_reul3_0", (0.0, 0.0), 0.0, 3, 0.035),
            ("a2_reul3_1", (0.5, math.sqrt(3.0) / 6.0), math.pi / 12.0, 3, 0.045),
        ]
        for label, sh, rot, mh, eps in a2_specs:
            P0 = constant_width_cut_a2(n, sh, rot, mh, eps)
            # Small outer-heavy jitter to break rigid lattice symmetry while keeping r3-independence
            r = np.hypot(P0[:, 0], P0[:, 1])
            rmax = float(np.max(r))
            sig = np.where(r > 0.75 * rmax, 0.04, 0.01)[:, None]
            P0 = P0 + rng.normal(0.0, 1.0, size=P0.shape) * sig
            P0, _ = normalize_unit_sep(P0)
            tasks.append({
                "n": n,
                "arm": "F_r3_independent",
                "seed_label": label,
                "max_iter": MAX_ITERS[n],
                "P0": P0,
            })

        # curved_hex_0
        P_ch = make_curved_hex_seed(n, rng)
        tasks.append({
            "n": n,
            "arm": "F_r3_independent",
            "seed_label": "curved_hex_0",
            "max_iter": MAX_ITERS[n],
            "P0": P_ch,
        })

        # rand_relax_0 (relaxed inside worker so setup stays instant!)
        tasks.append({
            "n": n,
            "arm": "F_r3_independent",
            "seed_label": "rand_relax_0",
            "max_iter": MAX_ITERS[n],
            "P0": None,
            "rand_seed": int(rng.integers(0, 2**31 - 1)),
        })

    return tasks


def execute_task(task: dict[str, Any]) -> dict[str, Any]:
    """Run one pre-registered SLTP task, exact oracle, floor check, and 4-part KKT certification."""
    t0 = time.time()
    n = task["n"]
    arm = task["arm"]
    label = task["seed_label"]
    max_iter = task["max_iter"]

    if task["P0"] is None:
        rng = np.random.default_rng(task["rand_seed"])
        P0 = make_rand_relax_seed(n, rng)
    else:
        P0 = task["P0"]

    sltp = run_sltp(P0, max_iter=max_iter)
    P = sltp["P"]
    ora = exact_fraction_oracle(P)
    kkt = certify_kkt_and_rattlers(P, tol=1e-9)
    enc_d = enclosing_diam(P)
    align = a2_core_alignment(P, tol_deg=1.0)

    floor_info = FLOORS[n]
    D_ex = ora["D_ratio_exact"]
    beats_D_A2 = bool(D_ex < floor_info["D_A2"] - 1e-9)
    beats_floor = bool(D_ex <= floor_info["floor_D"] + 1e-9)
    fails_floor = bool(D_ex > floor_info["floor_D"] + 1e-9)

    elapsed = time.time() - t0
    return {
        "n": n,
        "arm": arm,
        "seed_label": label,
        "max_iter": max_iter,
        "elapsed_sec": elapsed,
        "sltp_meta": {
            "ratio_init": sltp["ratio_init"],
            "ratio_final": sltp["ratio_final"],
            "iters_run": sltp["iters_run"],
            "n_accepted": sltp["n_accepted"],
            "n_rejected": sltp["n_rejected"],
            "n_lp_fail": sltp["n_lp_fail"],
            "final_r": sltp["final_r"],
            "last_pred": sltp["last_pred"],
            "last_n_struts_band": sltp["last_n_struts_band"],
            "last_n_cables_band": sltp["last_n_cables_band"],
            "stop_reason": sltp["stop_reason"],
        },
        "exact_oracle": ora,
        "floor_check": {
            "D_A2": floor_info["D_A2"],
            "prior_best_D": floor_info["prior_best_D"],
            "floor_D": floor_info["floor_D"],
            "beats_D_A2": beats_D_A2,
            "beats_or_matches_floor": beats_floor,
            "fails_floor": fails_floor,
            "delta_vs_floor": D_ex - floor_info["floor_D"],
            "delta_vs_D_A2": D_ex - floor_info["D_A2"],
        },
        "geometry": {
            "two_R_enc": enc_d,
            "two_R_enc_minus_D": enc_d - D_ex,
            "a2_align_1deg": align,
        },
        "kkt": kkt,
        "pts": P.tolist(),
    }


def evaluate_preregistered_gates(runs: list[dict[str, Any]]) -> dict[str, Any]:
    """Evaluate exact pre-registered H5 and H3 decision rules from Section 4B of the spec."""
    # H5: Arm F at n in {127, 129}
    arm_f_127_129 = [r for r in runs if r["arm"] == "F_r3_independent" and r["n"] in (127, 129)]
    h5_pervasive_hits = [
        r for r in arm_f_127_129
        if r["kkt"]["kkt_certified"]
        and r["floor_check"]["beats_D_A2"]
        and r["kkt"]["n_single_vertex_rattlers"] >= 1
    ]
    h5_jammed_alerts = [
        r for r in arm_f_127_129
        if r["kkt"]["kkt_certified"]
        and r["floor_check"]["beats_or_matches_floor"]
        and r["kkt"]["n_single_vertex_rattlers"] == 0
        and r["kkt"]["n_unstressed_vertices"] == 0
        and r["kkt"]["core_rank"] == 2 * r["n"] - 3
    ]
    if h5_jammed_alerts:
        h5_verdict = "jammed_singleton_alert_needs_hp_verify"
    elif len(h5_pervasive_hits) >= 2:
        h5_verdict = "artifact_falsified_pervasive_rattlers"
    else:
        h5_verdict = "inconclusive"

    # H3: Arm F at n = 331
    runs_331 = [r for r in runs if r["n"] == 331]
    cert_331 = [r for r in runs_331 if r["kkt"]["kkt_certified"]]
    best_331_cert = max(cert_331, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"]) if cert_331 else None
    best_331_all = max(runs_331, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"]) if runs_331 else None

    # Plateau check over last 25% of seeds (last 2 of 6 seeds in pre-registered order)
    ordered_labels = ["a2_disk_0", "a2_disk_1", "a2_reul3_0", "a2_reul3_1", "curved_hex_0", "rand_relax_0"]
    by_lbl_331 = {r["seed_label"]: r for r in runs_331}
    first4_best_cn = max(
        (by_lbl_331[lbl]["exact_oracle"]["c_n_ratio_exact"] for lbl in ordered_labels[:4] if lbl in by_lbl_331),
        default=float("-inf"),
    )
    last2_best_cn = max(
        (by_lbl_331[lbl]["exact_oracle"]["c_n_ratio_exact"] for lbl in ordered_labels[4:] if lbl in by_lbl_331),
        default=float("-inf"),
    )
    last25_gain = max(0.0, last2_best_cn - first4_best_cn)
    plateau_met = bool(last25_gain < 0.005)

    if best_331_cert is None:
        h3_verdict = "inconclusive_no_kkt_certified_331"
    else:
        c331 = best_331_cert["exact_oracle"]["c_n_ratio_exact"]
        if plateau_met and c331 >= 0.30:
            h3_verdict = "bounded_away_signal"
        elif plateau_met and c331 < 0.20:
            h3_verdict = "decay_signal"
        else:
            h3_verdict = "inconclusive"

    return {
        "H5": {
            "verdict": h5_verdict,
            "n_arm_f_127_129_total": len(arm_f_127_129),
            "n_pervasive_rattler_hits": len(h5_pervasive_hits),
            "pervasive_hit_labels": [(r["n"], r["seed_label"], r["exact_oracle"]["D_ratio_exact"], r["kkt"]["n_single_vertex_rattlers"]) for r in h5_pervasive_hits],
            "n_jammed_alerts": len(h5_jammed_alerts),
            "jammed_alert_labels": [(r["n"], r["seed_label"], r["exact_oracle"]["D_ratio_exact"]) for r in h5_jammed_alerts],
        },
        "H3": {
            "verdict": h3_verdict,
            "n_331_total": len(runs_331),
            "n_331_kkt_certified": len(cert_331),
            "best_331_kkt_cert_c_n": best_331_cert["exact_oracle"]["c_n_ratio_exact"] if best_331_cert else None,
            "best_331_kkt_cert_seed": best_331_cert["seed_label"] if best_331_cert else None,
            "best_331_all_c_n": best_331_all["exact_oracle"]["c_n_ratio_exact"] if best_331_all else None,
            "best_331_all_seed": best_331_all["seed_label"] if best_331_all else None,
            "first4_best_c_n": first4_best_cn,
            "last2_best_c_n": last2_best_cn,
            "last25_gain": last25_gain,
            "plateau_met": plateau_met,
        },
    }


def main() -> None:
    t_start = time.time()
    tasks = build_all_tasks()
    max_workers = min(8, os.cpu_count() or 4)
    print(f"Launching {len(tasks)} pre-registered Cycle 15 SLTP pilot runs on {max_workers} cores...", flush=True)

    results: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        fut_map = {ex.submit(execute_task, t): t for t in tasks}
        for fut in as_completed(fut_map):
            r = fut.result()
            results.append(r)
            ora = r["exact_oracle"]
            kkt = r["kkt"]
            fl = r["floor_check"]
            sm = r["sltp_meta"]
            print(
                f"n={r['n']:3d} | {r['arm']:16s} | {r['seed_label']:12s} | "
                f"D={ora['D_ratio_exact']:.8f} | c_n={ora['c_n_ratio_exact']:+.5f} | "
                f"fl={'OK' if fl['beats_or_matches_floor'] else 'FAIL'} (vsA2={fl['delta_vs_D_A2']:+.5f}) | "
                f"kkt={str(kkt['kkt_certified']):5s} (res={kkt['stress_inf_res']:.1e}, d*={kkt['motzkin_delta']:.1e}) | "
                f"rat={kkt['n_single_vertex_rattlers']:2d} unstr={kkt['n_unstressed_vertices']:2d} "
                f"core={kkt['core_rank']}/{kkt['core_target_rank']} | "
                f"it={sm['iters_run']:3d} acc={sm['n_accepted']:3d} r={sm['final_r']:.1e} ({r['elapsed_sec']:.1f}s)",
                flush=True,
            )

    # Sort deterministically by (n, arm, seed_label)
    results.sort(key=lambda r: (r["n"], r["arm"], r["seed_label"]))
    gates = evaluate_preregistered_gates(results)

    out = {
        "meta": {
            "spec_id": "cycle15-sltp-pilot-v1",
            "prereg_commit": "ec2796c",
            "date": "2026-12-01",
            "cycle": 15,
            "n_runs_total": len(results),
            "elapsed_sec": time.time() - t_start,
            "params": {
                "active_band": ACTIVE_BAND,
                "r_cap": R_CAP,
                "r_min": R_MIN,
                "max_iters": MAX_ITERS,
                "kkt_tol": 1e-9,
                "tol_ladder": TOL_LADDER,
            },
        },
        "floors": FLOORS,
        "gate_verdicts": gates,
        "runs": results,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    with open(RESULTS_PATH, "w") as f:
        json.dump(out, f, indent=2)

    print("\n=== PRE-REGISTERED GATE VERDICTS ===", flush=True)
    print(json.dumps(gates, indent=2), flush=True)
    print(f"Saved {len(results)} runs to {RESULTS_PATH} in {time.time() - t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
