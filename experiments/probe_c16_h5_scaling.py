"""Cycle 16 Sealed Pre-Registered H5 Adversarial Scaling Audit.

Implements docs/specs/cycle16_h5_scaling_spec.md (`cycle16-h5-scaling-v2`, revised per
Opus Phase 1 audit) across 5 verified uniform-depth Loeschian cliffs:
  n in {331, 506, 697, 902, 1057}  (c_n(A2) in [0.0955, 0.1049])
with 54 exchangeable r3-independent runs (8 / 8 / 10 / 12 / 16 seeds; master RNG 2026120116),
sparse O(n) HiGHS SLTP, exact dyadic integer/Fraction all-pair oracle, 5-part first-order KKT
certification (including both all-contacts and stressed-only core rank), and exact-arithmetic
finite-move rattler verification over the epsilon ladder 1e-2..1e-8.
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
from scipy.sparse import csc_matrix, vstack as sp_vstack

from probe_c14_gate1a_postcrossover import a2_core_alignment, constant_width_cut_a2
from probe_n9_20 import gauge_fix, normalize_unit_sep, pair_indices

getcontext().prec = 50

THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
SPEC_ID = "cycle16-h5-scaling-v2"
MASTER_SEED = 2026120116
BASELINES_PATH = Path("experiments/results/cycle16_a2_baselines.json")
RESULTS_PATH = Path("experiments/results/cycle16_h5_scaling.json")

TARGETS = [331, 506, 697, 902, 1057]
SEED_COUNTS = {331: 8, 506: 8, 697: 10, 902: 12, 1057: 16}
MAX_ITERS = {331: 500, 506: 700, 697: 900, 902: 1100, 1057: 1300}

ACTIVE_BAND = 0.08
R_CAP = 0.025
R_MIN = 1e-13
TOL_LADDER = [1e-12, 1e-10, 1e-9, 1e-8, 1e-7]
EPS_LADDER = [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]


def exact_fraction_oracle(P: np.ndarray) -> dict[str, Any]:
    """Bit-exact all-pair squared distance oracle using exact IEEE-754 dyadic integers."""
    n = len(P)
    fracs = [(Fraction(float(P[i, 0])), Fraction(float(P[i, 1]))) for i in range(n)]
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
        "_L": L,
        "_max_d2_int": max_d2_int,
    }


def enforce_exact_unit_sep(P: np.ndarray) -> np.ndarray:
    """Scale P in float64 so exact Fraction min_d2 >= 1 (scale-invariant on ratio_sq)."""
    Q, _ = normalize_unit_sep(P)
    for _ in range(12):
        ora = exact_fraction_oracle(Q)
        if ora["strictly_unit_separated"]:
            return Q
        scale = 1.0 / math.sqrt(ora["min_d2_exact_float"])
        Q = Q * (scale * (1.0 + 4.440892098500626e-16))
    return Q


def pairwise_d2_and_ratio(P: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> tuple[np.ndarray, float, float, float]:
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
    """Sparse O(n) Sequential Linear Tensegrity Programming (SLTP) via HiGHS."""
    n = len(P0)
    iu, ju = pair_indices(n)
    P, _ = normalize_unit_sep(P0)
    P = P - P.mean(axis=0)
    d2, min_d, max_d, ratio = pairwise_d2_and_ratio(P, iu, ju)
    ratio_init = ratio

    i0 = int(np.argmin(np.sum(P * P, axis=1)))
    i1 = int(np.argmax(np.sum((P - P[i0]) ** 2, axis=1)))

    r = min(r0, r_cap)
    n_accepted = 0
    n_rejected = 0
    n_lp_fail = 0
    last_pred = None
    stop_reason = "max_iter"

    n_vars = 2 * n + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[2 * n] = 1.0

    iters_run = 0
    for it in range(max_iter):
        iters_run = it + 1
        if r < r_min:
            stop_reason = "r_below_r_min"
            break

        D = max_d
        D2 = D * D
        strut_thresh2 = (1.0 + band) ** 2
        cable_thresh2 = max(0.0, D - band) ** 2

        s_idx = np.flatnonzero(d2 <= strut_thresh2)
        c_idx = np.flatnonzero(d2 >= cable_thresh2)
        ns = len(s_idx)
        nc = len(c_idx)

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
            options={
                "primal_feasibility_tolerance": 1e-10,
                "dual_feasibility_tolerance": 1e-10,
                "time_limit": 10.0,
            },
        )
        if (not res.success or res.x is None) and res.status == 1:
            res = linprog(
                c_obj,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=b_eq,
                bounds=bounds,
                method="highs-ipm",
                options={
                    "primal_feasibility_tolerance": 1e-10,
                    "dual_feasibility_tolerance": 1e-10,
                    "time_limit": 10.0,
                },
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
        _, min_d_c, _, ratio_c = pairwise_d2_and_ratio(P_cand, iu, ju)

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
        "iters_run": iters_run,
        "n_accepted": n_accepted,
        "n_rejected": n_rejected,
        "n_lp_fail": n_lp_fail,
        "final_r": r,
        "last_pred": last_pred,
        "stop_reason": stop_reason,
    }


def exact_finite_move_check(
    P: np.ndarray,
    idx: int,
    direction: np.ndarray,
    max_d2_orig: Fraction,
) -> float:
    """Test largest epsilon in EPS_LADDER where moving P[idx] by eps * unit_dir preserves
    exact Fraction min_d2 >= 1 and max_d2 <= max_d2_orig against all other n-1 points."""
    norm = float(np.hypot(direction[0], direction[1]))
    if norm < 1e-15:
        return 0.0
    u = direction / norm
    n = len(P)
    other_x = [Fraction(float(P[j, 0])) for j in range(n) if j != idx]
    other_y = [Fraction(float(P[j, 1])) for j in range(n) if j != idx]
    x0 = float(P[idx, 0])
    y0 = float(P[idx, 1])

    for eps in EPS_LADDER:
        nx = Fraction(float(x0 + eps * u[0]))
        ny = Fraction(float(y0 + eps * u[1]))
        ok = True
        for ox, oy in zip(other_x, other_y):
            dx = nx - ox
            dy = ny - oy
            d2 = dx * dx + dy * dy
            if d2 < 1 or d2 > max_d2_orig:
                ok = False
                break
        if ok:
            return eps
    return 0.0


def certify_kkt_and_rattlers(P: np.ndarray, max_d2_exact_frac: Fraction, tol: float = 1e-9) -> dict[str, Any]:
    """5-part first-order KKT + both core ranks + exact finite-move rattler epsilon ladder."""
    n = len(P)
    iu, ju = pair_indices(n)
    diff = P[iu] - P[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])
    min_d = float(np.min(d))
    max_d = float(np.max(d))

    ladder: dict[str, dict[str, int]] = {}
    for t in TOL_LADDER:
        ladder[f"{t:.0e}"] = {
            "n_struts": int(np.sum(d <= min_d + t)),
            "n_cables": int(np.sum(d >= max_d - t)),
        }

    s_idx = np.flatnonzero(d <= min_d + tol)
    c_idx = np.flatnonzero(d >= max_d - tol)
    ns = len(s_idx)
    nc = len(c_idx)
    m_e = ns + nc

    R_full = np.zeros((m_e, 2 * n), dtype=np.float64)
    for k, idx in enumerate(s_idx):
        i, j = int(iu[idx]), int(ju[idx])
        R_full[k, 2 * i : 2 * i + 2] = diff[idx]
        R_full[k, 2 * j : 2 * j + 2] = -diff[idx]
    for k, idx in enumerate(c_idx):
        i, j = int(iu[idx]), int(ju[idx])
        R_full[ns + k, 2 * i : 2 * i + 2] = diff[idx]
        R_full[ns + k, 2 * j : 2 * j + 2] = -diff[idx]

    # 1. Normalized equilibrium self-stress LP
    stress_ok = False
    stress_inf_res = float("inf")
    M = np.zeros((2 * n, m_e), dtype=np.float64)
    if ns > 0:
        M[:, :ns] = -R_full[:ns].T
    if nc > 0:
        M[:, ns:] = R_full[ns:].T

    if nc > 0:
        n_v = m_e + 1
        A_ub = np.zeros((4 * n, n_v), dtype=np.float64)
        A_ub[: 2 * n, :m_e] = M
        A_ub[: 2 * n, m_e] = -1.0
        A_ub[2 * n :, :m_e] = -M
        A_ub[2 * n :, m_e] = -1.0
        b_ub = np.zeros(4 * n, dtype=np.float64)
        A_eq = np.zeros((1, n_v), dtype=np.float64)
        A_eq[0, ns:m_e] = 1.0
        b_eq = np.array([1.0], dtype=np.float64)
        c_lp = np.zeros(n_v, dtype=np.float64)
        c_lp[m_e] = 1.0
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
            stress_inf_res = float(np.max(np.abs(M @ res1.x[:m_e])))
            stress_ok = stress_inf_res < 1e-10

    # 2. Motzkin dual first-order descent LP
    motzkin_ok = False
    motzkin_delta = float("-inf")
    if nc > 0:
        n_v2 = 2 * n + 1
        A_m = np.zeros((m_e, n_v2), dtype=np.float64)
        if ns > 0:
            A_m[:ns, : 2 * n] = -R_full[:ns]
        A_m[ns:, : 2 * n] = R_full[ns:]
        A_m[ns:, 2 * n] = -1.0
        b_m = np.zeros(m_e, dtype=np.float64)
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

    # 3. Max-support stress LP + BOTH all-contacts and stressed-only core ranks
    n_stressed_struts = 0
    n_stressed_cables = 0
    stressed_verts: set[int] = set()
    core_rank_all = 0
    core_rank_stressed = 0
    core_target_rank = 0
    if stress_ok and nc > 0:
        n_v3 = 2 * m_e
        A_M = np.zeros((4 * n, n_v3), dtype=np.float64)
        A_M[: 2 * n, :m_e] = M
        A_M[2 * n :, :m_e] = -M
        b_M = np.full(4 * n, max(1e-10, 10.0 * stress_inf_res), dtype=np.float64)
        rows_z = np.concatenate([np.arange(m_e), np.arange(m_e)])
        cols_z = np.concatenate([np.arange(m_e), m_e + np.arange(m_e)])
        vals_z = np.concatenate([np.full(m_e, -1e4), np.ones(m_e)])
        A3 = sp_vstack([csc_matrix(A_M), csc_matrix((vals_z, (rows_z, cols_z)), shape=(m_e, n_v3))], format="csc")
        b3 = np.concatenate([b_M, np.zeros(m_e, dtype=np.float64)])
        A3_eq = csc_matrix(
            (np.ones(nc), (np.zeros(nc, dtype=np.int32), np.arange(ns, m_e, dtype=np.int32))),
            shape=(1, n_v3),
        )
        c3 = np.zeros(n_v3, dtype=np.float64)
        c3[m_e:] = -1.0
        res3 = linprog(
            c3,
            A_ub=A3,
            b_ub=b3,
            A_eq=A3_eq,
            b_eq=np.array([1.0], dtype=np.float64),
            bounds=[(0.0, 1e4)] * m_e + [(0.0, 1.0)] * m_e,
            method="highs",
            options={"presolve": False, "time_limit": 20.0},
        )
        if not res3.success or res3.x is None:
            res3 = linprog(
                c3,
                A_ub=A3,
                b_ub=b3,
                A_eq=A3_eq,
                b_eq=np.array([1.0], dtype=np.float64),
                bounds=[(0.0, 1e4)] * m_e + [(0.0, 1.0)] * m_e,
                method="highs-ipm",
                options={"time_limit": 20.0},
            )
        if res3.success and res3.x is not None:
            w_opt = res3.x[:m_e]
            s_act = w_opt[:ns] > 1e-9
            c_act = w_opt[ns:] > 1e-9
            n_stressed_struts = int(np.sum(s_act))
            n_stressed_cables = int(np.sum(c_act))
            stressed_edge_indices: list[int] = []
            for k in np.flatnonzero(s_act):
                idx = int(s_idx[k])
                stressed_verts.add(int(iu[idx]))
                stressed_verts.add(int(ju[idx]))
                stressed_edge_indices.append(idx)
            for k in np.flatnonzero(c_act):
                idx = int(c_idx[k])
                stressed_verts.add(int(iu[idx]))
                stressed_verts.add(int(ju[idx]))
                stressed_edge_indices.append(idx)
            if len(stressed_verts) >= 2:
                v_list = sorted(stressed_verts)
                v_map = {v: idx for idx, v in enumerate(v_list)}
                core_target_rank = max(0, 2 * len(v_list) - 3)
                # All active contacts among stressed vertices
                all_edges = []
                for idx in np.concatenate([s_idx, c_idx]):
                    u, v = int(iu[idx]), int(ju[idx])
                    if u in v_map and v in v_map:
                        all_edges.append((v_map[u], v_map[v], diff[idx]))
                if all_edges:
                    Ra = np.zeros((len(all_edges), 2 * len(v_list)), dtype=np.float64)
                    for r_k, (a, b, vec) in enumerate(all_edges):
                        Ra[r_k, 2 * a : 2 * a + 2] = vec
                        Ra[r_k, 2 * b : 2 * b + 2] = -vec
                    core_rank_all = int(np.linalg.matrix_rank(Ra, tol=1e-8))
                # Stressed edges only
                if stressed_edge_indices:
                    Rs = np.zeros((len(stressed_edge_indices), 2 * len(v_list)), dtype=np.float64)
                    for r_k, idx in enumerate(stressed_edge_indices):
                        a, b = v_map[int(iu[idx])], v_map[int(ju[idx])]
                        Rs[r_k, 2 * a : 2 * a + 2] = diff[idx]
                        Rs[r_k, 2 * b : 2 * b + 2] = -diff[idx]
                    core_rank_stressed = int(np.linalg.matrix_rank(Rs, tol=1e-8))

    # 4. Per-vertex strict escape LP + exact finite-move epsilon ladder
    adj_s: list[list[np.ndarray]] = [[] for _ in range(n)]
    adj_c: list[list[np.ndarray]] = [[] for _ in range(n)]
    for idx in s_idx:
        i, j = int(iu[idx]), int(ju[idx])
        adj_s[i].append(diff[idx])
        adj_s[j].append(-diff[idx])
    for idx in c_idx:
        i, j = int(iu[idx]), int(ju[idx])
        adj_c[i].append(diff[idx])
        adj_c[j].append(-diff[idx])

    escape_lp_rattlers: list[int] = []
    rattler_eps_max: dict[str, float] = {}
    for i in range(n):
        ns_i = len(adj_s[i])
        nc_i = len(adj_c[i])
        if ns_i + nc_i == 0:
            escape_lp_rattlers.append(i)
            # Move directly away from nearest neighbor
            dists = np.hypot(P[:, 0] - P[i, 0], P[:, 1] - P[i, 1])
            dists[i] = 1e9
            nn = int(np.argmin(dists))
            eps_m = exact_finite_move_check(P, i, P[i] - P[nn], max_d2_exact_frac)
            rattler_eps_max[str(i)] = eps_m
            continue
        A_v = np.zeros((ns_i + nc_i, 3), dtype=np.float64)
        for k, vec in enumerate(adj_s[i]):
            A_v[k, 0] = -vec[0]
            A_v[k, 1] = -vec[1]
            A_v[k, 2] = 1.0
        for k, vec in enumerate(adj_c[i]):
            A_v[ns_i + k, 0] = vec[0]
            A_v[ns_i + k, 1] = vec[1]
            A_v[ns_i + k, 2] = 1.0
        res_v = linprog(
            [0.0, 0.0, -1.0],
            A_ub=A_v,
            b_ub=np.zeros(ns_i + nc_i, dtype=np.float64),
            bounds=[(-1.0, 1.0), (-1.0, 1.0), (0.0, 10.0)],
            method="highs",
        )
        if res_v.success and res_v.x is not None and float(res_v.x[2]) > 1e-9:
            escape_lp_rattlers.append(i)
            eps_m = exact_finite_move_check(P, i, res_v.x[:2], max_d2_exact_frac)
            rattler_eps_max[str(i)] = eps_m

    n_fin_1e6 = sum(1 for v in rattler_eps_max.values() if v >= 1e-6)
    n_fin_1e8 = sum(1 for v in rattler_eps_max.values() if v >= 1e-8)

    return {
        "tol": tol,
        "kkt_certified": bool(stress_ok and motzkin_ok),
        "stress_ok": stress_ok,
        "stress_inf_res": stress_inf_res,
        "motzkin_ok": motzkin_ok,
        "motzkin_delta": motzkin_delta,
        "n_struts": ns,
        "n_cables": nc,
        "contact_ladder": ladder,
        "n_stressed_struts": n_stressed_struts,
        "n_stressed_cables": n_stressed_cables,
        "n_stressed_vertices": len(stressed_verts),
        "n_unstressed_vertices": n - len(stressed_verts) if stress_ok else n,
        "core_rank_all_contacts": core_rank_all,
        "core_rank_stressed_only": core_rank_stressed,
        "core_target_rank": core_target_rank,
        "n_escape_lp_rattlers": len(escape_lp_rattlers),
        "n_finite_move_rattlers_ge_1e6": n_fin_1e6,
        "n_finite_move_rattlers_ge_1e8": n_fin_1e8,
        "rattler_eps_max": rattler_eps_max,
    }


def build_exchangeable_tasks(baselines: dict[int, dict[str, Any]]) -> list[dict[str, Any]]:
    """Generate 54 exchangeable r3-independent seeds from MASTER_SEED = 2026120116."""
    rng = np.random.default_rng(MASTER_SEED)
    s3_2 = math.sqrt(3.0) / 2.0
    tasks: list[dict[str, Any]] = []

    for n in TARGETS:
        k_tot = SEED_COUNTS[n]
        half = k_tot // 2
        # Interleave disk & reul3 so first 8 seeds at n=1057 have exact 4 disk + 4 reul3 split!
        for idx in range(k_tot):
            is_disk = (idx % 2 == 0)
            u = float(rng.uniform(0.0, 1.0))
            v = float(rng.uniform(0.0, 1.0))
            shift = (u + 0.5 * v, v * s3_2)
            rot = float(rng.uniform(0.0, math.pi / 3.0))
            if is_disk:
                mh, eps = 0, 0.0
                fam = "a2_disk"
            else:
                mh = 3
                eps = float(rng.uniform(0.02, 0.055))
                fam = "a2_reul3"
            P0 = constant_width_cut_a2(n, shift, rot, mh, eps)
            r = np.hypot(P0[:, 0], P0[:, 1])
            rmax = float(np.max(r))
            sig = np.where(r > 0.75 * rmax, 0.04, 0.01)[:, None]
            P0 = P0 + rng.normal(0.0, 1.0, size=P0.shape) * sig
            P0, _ = normalize_unit_sep(P0)
            tasks.append({
                "n": n,
                "seed_idx": idx,
                "family": fam,
                "seed_label": f"{fam}_{idx:02d}",
                "max_iter": MAX_ITERS[n],
                "baseline": baselines[n],
                "P0": P0,
            })
    return tasks


def execute_task(task: dict[str, Any]) -> dict[str, Any]:
    t0 = time.time()
    n = task["n"]
    sltp = run_sltp(task["P0"], max_iter=task["max_iter"])
    P = sltp["P"]
    ora_raw = exact_fraction_oracle(P)
    L = ora_raw.pop("_L")
    max_d2_int = ora_raw.pop("_max_d2_int")
    max_d2_frac = Fraction(max_d2_int, L * L)

    kkt = certify_kkt_and_rattlers(P, max_d2_exact_frac=max_d2_frac, tol=1e-9)
    align = a2_core_alignment(P, tol_deg=1.0)
    b = task["baseline"]
    c_n = ora_raw["c_n_ratio_exact"]
    valid_converged = bool(kkt["kkt_certified"] and sltp["final_r"] < 1e-10)

    return {
        "n": n,
        "seed_idx": task["seed_idx"],
        "family": task["family"],
        "seed_label": task["seed_label"],
        "max_iter": task["max_iter"],
        "elapsed_sec": time.time() - t0,
        "valid_converged": valid_converged,
        "sltp_meta": {
            "ratio_init": sltp["ratio_init"],
            "ratio_final": sltp["ratio_final"],
            "iters_run": sltp["iters_run"],
            "n_accepted": sltp["n_accepted"],
            "n_rejected": sltp["n_rejected"],
            "n_lp_fail": sltp["n_lp_fail"],
            "final_r": sltp["final_r"],
            "last_pred": sltp["last_pred"],
            "stop_reason": sltp["stop_reason"],
        },
        "exact_oracle": ora_raw,
        "cliff_comparison": {
            "D_A2_sq_exact": b["D_A2_sq_exact"],
            "D_A2": b["D_A2"],
            "c_n_A2": b["c_n_A2"],
            "cliff_gain": c_n - b["c_n_A2"],
            "model_092_n_m1_6": b["model_092_n_m1_6"],
            "delta_vs_092_model": c_n - b["model_092_n_m1_6"],
        },
        "a2_align_1deg": align,
        "kkt": kkt,
        "pts": P.tolist(),
    }


def evaluate_gates(runs: list[dict[str, Any]], baselines: dict[int, dict[str, Any]]) -> dict[str, Any]:
    """Evaluate exact order-invariant decision rules from docs/specs/cycle16_h5_scaling_spec.md §4."""
    summary_by_n: dict[str, Any] = {}
    best_cn_map: dict[int, float] = {}
    validity_by_n: dict[int, bool] = {}

    for n in TARGETS:
        sub = [r for r in runs if r["n"] == n]
        conv = [r for r in sub if r["valid_converged"]]
        req = math.ceil(0.75 * SEED_COUNTS[n])
        valid_n = len(conv) >= req
        validity_by_n[n] = valid_n

        conv_sorted = sorted(conv, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"], reverse=True)
        all_sorted = sorted(sub, key=lambda r: r["exact_oracle"]["c_n_ratio_exact"], reverse=True)
        best = conv_sorted[0] if conv_sorted else all_sorted[0]
        top2_gap = (
            conv_sorted[0]["exact_oracle"]["c_n_ratio_exact"] - conv_sorted[1]["exact_oracle"]["c_n_ratio_exact"]
            if len(conv_sorted) >= 2
            else None
        )
        c_best = best["exact_oracle"]["c_n_ratio_exact"]
        best_cn_map[n] = c_best

        entry: dict[str, Any] = {
            "n": n,
            "n_total": len(sub),
            "n_valid_converged": len(conv),
            "required_converged": req,
            "validity_passed": valid_n,
            "best_seed": best["seed_label"],
            "best_D_ratio_exact": best["exact_oracle"]["D_ratio_exact"],
            "best_c_n": c_best,
            "c_n_A2": baselines[n]["c_n_A2"],
            "cliff_gain": c_best - baselines[n]["c_n_A2"],
            "model_092_n_m1_6": baselines[n]["model_092_n_m1_6"],
            "c_n_times_n_1_6": c_best * (n ** (1.0 / 6.0)),
            "top1_vs_top2_gap": top2_gap,
            "best_rattlers_escape_lp": best["kkt"]["n_escape_lp_rattlers"],
            "best_rattlers_fin_ge_1e6": best["kkt"]["n_finite_move_rattlers_ge_1e6"],
            "best_rattlers_fin_ge_1e8": best["kkt"]["n_finite_move_rattlers_ge_1e8"],
            "best_core_rank_all": f"{best['kkt']['core_rank_all_contacts']}/{best['kkt']['core_target_rank']}",
            "best_core_rank_stressed": f"{best['kkt']['core_rank_stressed_only']}/{best['kkt']['core_target_rank']}",
        }
        if n == 1057:
            first8 = [r for r in conv if r["seed_idx"] < 8]
            c_first8 = max((r["exact_oracle"]["c_n_ratio_exact"] for r in first8), default=float("-inf"))
            entry["first8_best_c_n"] = c_first8
            entry["delta_16_vs_8"] = c_best - c_first8 if math.isfinite(c_first8) else None
        summary_by_n[str(n)] = entry

    # OLS log-log slope of best_c_n vs n (only if all positive)
    if all(best_cn_map[n] > 0 for n in TARGETS):
        xs = np.log(np.array(TARGETS, dtype=np.float64))
        ys = np.log(np.array([best_cn_map[n] for n in TARGETS], dtype=np.float64))
        slope = float(np.polyfit(xs, ys, 1)[0])
    else:
        slope = None

    all_valid = all(validity_by_n.values())
    delta_16_vs_8 = summary_by_n["1057"].get("delta_16_vs_8")
    effort_ok = delta_16_vs_8 is not None and delta_16_vs_8 <= 0.010

    if not (validity_by_n[902] and validity_by_n[1057]):
        verdict = "inconclusive_underconverged"
    elif all_valid and best_cn_map[902] >= 0.320 and best_cn_map[1057] >= 0.320:
        verdict = "bounded_away_kills_092_decay"
    elif (
        all_valid
        and effort_ok
        and best_cn_map[902] <= 0.295
        and best_cn_map[1057] <= 0.285
        and best_cn_map[1057] <= best_cn_map[331] - 0.040
        and slope is not None
        and slope <= -0.10
    ):
        verdict = "decay_consistent_lower_bound_limited"
    else:
        verdict = "inconclusive"

    return {
        "verdict": verdict,
        "all_sizes_valid_converged": all_valid,
        "effort_sensitivity_delta_16_vs_8": delta_16_vs_8,
        "effort_sensitivity_passed_for_decay": effort_ok,
        "ols_log_slope_beta": slope,
        "summary_by_n": summary_by_n,
    }


def main() -> None:
    t_start = time.time()
    raw_b = json.load(open(BASELINES_PATH))
    baselines = {row["n"]: row for row in raw_b["baselines"]}
    tasks = build_exchangeable_tasks(baselines)
    max_workers = min(8, os.cpu_count() or 4)
    print(f"Launching {len(tasks)} sealed Cycle 16 H5 runs on {max_workers} cores...", flush=True)

    results: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(execute_task, t) for t in tasks]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            ora = r["exact_oracle"]
            kkt = r["kkt"]
            cc = r["cliff_comparison"]
            sm = r["sltp_meta"]
            print(
                f"n={r['n']:4d} | {r['seed_label']:11s} | D={ora['D_ratio_exact']:.8f} | "
                f"c_n={ora['c_n_ratio_exact']:+.5f} (gain={cc['cliff_gain']:+.5f}) | "
                f"conv={str(r['valid_converged']):5s} (res={kkt['stress_inf_res']:.1e}, r={sm['final_r']:.1e}, it={sm['iters_run']:3d}) | "
                f"rat_lp={kkt['n_escape_lp_rattlers']:2d} fin1e6={kkt['n_finite_move_rattlers_ge_1e6']:2d} "
                f"core_all={kkt['core_rank_all_contacts']}/{kkt['core_target_rank']} "
                f"core_str={kkt['core_rank_stressed_only']}/{kkt['core_target_rank']} ({r['elapsed_sec']:.1f}s)",
                flush=True,
            )

    results.sort(key=lambda r: (r["n"], r["seed_idx"]))
    gates = evaluate_gates(results, baselines)

    out = {
        "meta": {
            "spec_id": SPEC_ID,
            "master_seed": MASTER_SEED,
            "date": "2026-12-01",
            "cycle": 16,
            "n_runs_total": len(results),
            "elapsed_sec": time.time() - t_start,
            "params": {
                "targets": TARGETS,
                "seed_counts": SEED_COUNTS,
                "max_iters": MAX_ITERS,
                "active_band": ACTIVE_BAND,
                "r_cap": R_CAP,
                "r_min": R_MIN,
                "kkt_tol": 1e-9,
                "tol_ladder": TOL_LADDER,
                "eps_ladder": EPS_LADDER,
            },
        },
        "gate_evaluation": gates,
        "runs": results,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    with open(RESULTS_PATH, "w") as f:
        json.dump(out, f, indent=2)

    print("\n=== CYCLE 16 H5 GATE EVALUATION ===", flush=True)
    print(json.dumps(gates, indent=2), flush=True)
    print(f"Saved {len(results)} runs to {RESULTS_PATH} in {time.time() - t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
