#!/usr/bin/env python3
"""
Cycle 17 Track 3 (H4a) — Pre-Registered Multi-Body Unilateral & Second-Order
Collective Jamming Census.

Strictly implements `docs/specs/cycle17_h4a_jamming_spec.md` (`cycle17-h4a-jamming-v3`):
  - Tier A (Primary): 71 eligible KKT-certified & strictly unit-separated runs
    (28 from `cycle15_sltp_pilot.json` + 43 from `cycle16_h5_scaling.json`),
    plus 1 dedicated supplemental non-KKT row (`C16 n=902 a2_reul3_09`).
  - Tier B (Secondary, [E] exploratory_slsqp_tol, never pooled with Tier A):
    56 packings across `cycle02`, `cycle05` (14 present, 6 absent), `cycle06`,
    `cycle08`, and `cycle14` (`census_125_134`, `slsqp_ok == False`).
  - Stage 1: Order-invariant strict max-min-slack single-vertex peeling.
  - Stage 2: Iterated sigma-capped bounded-slack LP completion (`B = 10`,
    `tau_sigma = 1e-6`, HiGHS default tolerances, 3-step fallback chain),
    canonical anchor (`longest tight cable`) + L1 minimal-support witness `v_canon`,
    and scale-free exact `Fraction` finite-move + `sqSum` non-congruence
    certification (`[V]`) over exact `Fraction(1, 10**k)` (`k = 2..8`).
  - Stage 3: Relative-threshold bilateral tight-framework kernel SVD
    (`nullity = max(0, 2|S_1| - rank - 3)`) and 2-stage `w`-dependent
    second-order blocking-stress LP across SVD basis + 1000 seeded (`20261201`)
    unit directions (`[E] incomplete_directional_audit`).
  - Sensitivity ladders on all 9 per-file Tier-A winners:
    (a) contact tolerance ladder `tol in {1e-11, 1e-10, 1e-9, 1e-8, 1e-7}`;
    (b) Stage-2 `(B, tau_sigma)` grid `{1.0, 10.0} x {1e-7, 1e-6, 1e-5}`.

Run with `/usr/bin/python3 experiments/audit_c17_multibody_jamming.py`.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import math
import os
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

ROOT = pathlib.Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "experiments" / "results"
SPEC_PATH = ROOT / "docs" / "specs" / "cycle17_h4a_jamming_spec.md"
OUT_PATH = RESULTS_DIR / "cycle17_h4a_jamming_census.json"

SPEC_ID = "cycle17-h4a-jamming-v3.1"
STAGE3_SEED = 20261201
STAGE3_N_SAMPLES = 1000
MAX_WORKERS = min(14, os.cpu_count() or 1)
EXACT_EPS_EXPONENTS = [2, 3, 4, 5, 6, 7, 8]
WINNER_TOL_LADDER = [1e-11, 1e-10, 1e-9, 1e-8, 1e-7]
WINNER_BOX_GRID = [1.0, 10.0]
WINNER_TAU_GRID = [1e-7, 1e-6, 1e-5]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Solver fallback chain (Spec v3 §3.2, B1, F6.10)
# ---------------------------------------------------------------------------

def solve_lp_fallback(
    c: np.ndarray,
    A_ub=None,
    b_ub=None,
    A_eq=None,
    b_eq=None,
    bounds=None,
    time_limit: float = 10.0,
    extra_opts: Optional[Dict[str, Any]] = None,
    allow_status2_fallback: bool = False,
) -> Tuple[Any, str, bool]:
    """3-step deterministic HiGHS fallback chain (default tolerances unless extra_opts given)."""
    base_extra = dict(extra_opts) if extra_opts else {}
    attempts = [
        ("highs-ds", {**base_extra, "time_limit": time_limit}),
        ("highs-ipm", {**base_extra, "time_limit": time_limit}),
        ("highs-ds-nopresolve", {**base_extra, "presolve": False, "time_limit": time_limit}),
    ]
    last_res = None
    for idx, (label, opts) in enumerate(attempts):
        method = "highs-ipm" if label == "highs-ipm" else "highs-ds"
        try:
            res = linprog(
                c,
                A_ub=A_ub,
                b_ub=b_ub,
                A_eq=A_eq,
                b_eq=b_eq,
                bounds=bounds,
                method=method,
                options=opts,
            )
            last_res = res
            if res.success:
                return res, label, (idx > 0)
            if (not allow_status2_fallback) and res.status in (2, 3) and idx == 0:
                return res, label, False
        except Exception:
            last_res = None
    return last_res, "solver_unknown", True


# ---------------------------------------------------------------------------
# Active graph construction (Spec v3 §3.1, m3)
# ---------------------------------------------------------------------------

def build_active_graph(pts: np.ndarray, tol: float) -> Dict[str, Any]:
    n = pts.shape[0]
    diff = pts[:, None, :] - pts[None, :, :]
    d2 = np.sum(diff * diff, axis=2)
    iu, ju = np.triu_indices(n, k=1)
    dists = np.sqrt(d2[iu, ju])
    min_d = float(np.min(dists))
    max_d = float(np.max(dists))

    s_mask = dists <= min_d + tol
    c_mask = dists >= max_d - tol

    s_idx = np.nonzero(s_mask)[0]
    c_idx = np.nonzero(c_mask)[0]

    struts: List[Tuple[int, int, float, float, float]] = []
    for idx in s_idx:
        i = int(iu[idx])
        j = int(ju[idx])
        d = float(dists[idx])
        ux = float((pts[i, 0] - pts[j, 0]) / d)
        uy = float((pts[i, 1] - pts[j, 1]) / d)
        struts.append((i, j, ux, uy, d))

    cables: List[Tuple[int, int, float, float, float]] = []
    for idx in c_idx:
        i = int(iu[idx])
        j = int(ju[idx])
        d = float(dists[idx])
        ux = float((pts[i, 0] - pts[j, 0]) / d)
        uy = float((pts[i, 1] - pts[j, 1]) / d)
        cables.append((i, j, ux, uy, d))

    return {
        "n": n,
        "min_d": min_d,
        "max_d": max_d,
        "struts": struts,
        "cables": cables,
    }


# ---------------------------------------------------------------------------
# Stage 1: Strict max-min-slack single-vertex peeling (Spec v3 §3.3, F6.1, m3)
# ---------------------------------------------------------------------------

def run_stage1(graph: Dict[str, Any]) -> Dict[str, Any]:
    n = graph["n"]
    struts = graph["struts"]
    cables = graph["cables"]

    active = set(range(n))
    rounds: List[int] = []
    peeled_order: List[List[int]] = []
    fallback_used = False
    solver_unknown = False

    c_obj = np.array([0.0, 0.0, -1.0], dtype=float)
    bounds = [(-1.0, 1.0), (-1.0, 1.0), (0.0, 1.0)]

    while True:
        # Build incident list restricted to `active`
        inc: Dict[int, List[Tuple[float, float]]] = {i: [] for i in active}
        for i, j, ux, uy, _ in struts:
            if i in active and j in active:
                # For tested vertex i: u_ij = (p_i - p_j)/d, strut: <u_ij, v> >= delta  => -u_ij.v + delta <= 0
                inc[i].append((-ux, -uy))
                # For tested vertex j: u_ji = -u_ij, strut: <-u_ij, v> >= delta  => +u_ij.v + delta <= 0
                inc[j].append((ux, uy))
        for i, j, ux, uy, _ in cables:
            if i in active and j in active:
                # For tested vertex i: u_ij = (p_i - p_j)/d, cable: -<u_ij, v> >= delta => +u_ij.v + delta <= 0
                inc[i].append((ux, uy))
                # For tested vertex j: u_ji = -u_ij, cable: -<-u_ij, v> >= delta => -u_ij.v + delta <= 0
                inc[j].append((-ux, -uy))

        to_peel: List[int] = []
        for i in sorted(active):
            rows = inc[i]
            if not rows:
                to_peel.append(i)
                continue
            m = len(rows)
            A_ub = np.empty((m, 3), dtype=float)
            for r_idx, (ax, ay) in enumerate(rows):
                A_ub[r_idx, 0] = ax
                A_ub[r_idx, 1] = ay
                A_ub[r_idx, 2] = 1.0
            b_ub = np.zeros(m, dtype=float)
            res, method, fb = solve_lp_fallback(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
            if fb:
                fallback_used = True
            if method == "solver_unknown" or res is None or not res.success:
                solver_unknown = True
                break
            delta_star = float(res.x[2])
            if delta_star > 1e-9:
                to_peel.append(i)

        if solver_unknown:
            break
        if not to_peel:
            break
        rounds.append(len(to_peel))
        peeled_order.append(to_peel)
        for i in to_peel:
            active.remove(i)

    s1_sorted = sorted(active)
    return {
        "status": "solver_unknown" if solver_unknown else "ok",
        "S1": s1_sorted,
        "n_S1": len(s1_sorted),
        "n_stage1_rattlers": n - len(s1_sorted),
        "stage1_rounds": rounds,
        "fallback_used": fallback_used,
    }


# ---------------------------------------------------------------------------
# Stage 2: Iterated sigma-capped completion + canonical witness + exact Fraction
# ---------------------------------------------------------------------------

def extract_subframework(graph: Dict[str, Any], s1: List[int]) -> Dict[str, Any]:
    loc_of = {orig: idx for idx, orig in enumerate(s1)}
    edges: List[Dict[str, Any]] = []
    for i, j, ux, uy, d in graph["struts"]:
        if i in loc_of and j in loc_of:
            edges.append({
                "kind": "strut",
                "orig_i": i,
                "orig_j": j,
                "loc_i": loc_of[i],
                "loc_j": loc_of[j],
                "ux": ux,
                "uy": uy,
                "d": d,
                "sign": 1.0,  # (G v)_e = +<u_ij, v_i - v_j>
            })
    for i, j, ux, uy, d in graph["cables"]:
        if i in loc_of and j in loc_of:
            edges.append({
                "kind": "cable",
                "orig_i": i,
                "orig_j": j,
                "loc_i": loc_of[i],
                "loc_j": loc_of[j],
                "ux": ux,
                "uy": uy,
                "d": d,
                "sign": -1.0,  # (G v)_e = -<u_ij, v_i - v_j>
            })
    return {"s1": s1, "loc_of": loc_of, "edges": edges}


def build_neg_G_sparse(k: int, edges: List[Dict[str, Any]]) -> sparse.csc_matrix:
    """Build sparse matrix `-G` of shape `(m, 2k)` so `(-G) v <= 0` encodes `(G v)_e >= 0`."""
    m = len(edges)
    if m == 0:
        return sparse.csc_matrix((0, 2 * k), dtype=float)
    rows = np.empty(4 * m, dtype=np.int32)
    cols = np.empty(4 * m, dtype=np.int32)
    vals = np.empty(4 * m, dtype=float)
    for e_idx, e in enumerate(edges):
        li = e["loc_i"]
        lj = e["loc_j"]
        s = -e["sign"]  # -sign * <u, v_i - v_j>
        ux = s * e["ux"]
        uy = s * e["uy"]
        base = 4 * e_idx
        rows[base : base + 4] = e_idx
        cols[base] = 2 * li
        vals[base] = ux
        cols[base + 1] = 2 * li + 1
        vals[base + 1] = uy
        cols[base + 2] = 2 * lj
        vals[base + 2] = -ux
        cols[base + 3] = 2 * lj + 1
        vals[base + 3] = -uy
    return sparse.csc_matrix((vals, (rows, cols)), shape=(m, 2 * k))


def run_stage2_eplus(
    subfw: Dict[str, Any],
    box_B: float = 10.0,
    tau_sigma: float = 1e-6,
    max_rounds: int = 50,
) -> Dict[str, Any]:
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    m = len(edges)

    if k == 0 or m == 0:
        return {
            "status": "ok",
            "E_plus": [],
            "n_E_plus": 0,
            "n_V_E_plus": 0,
            "n_struts_in_E_plus": 0,
            "n_cables_in_E_plus": 0,
            "n_completion_rounds": 0,
            "n_fractional_sigma": 0,
            "fallback_used": False,
            "methods_used": [],
        }

    neg_G = build_neg_G_sparse(k, edges)
    E_plus_set = set()
    n_rounds = 0
    n_frac = 0
    fallback_used = False
    methods_used: List[str] = []

    while n_rounds < max_rounds:
        U = [e for e in range(m) if e not in E_plus_set]
        if not U:
            break
        nu = len(U)
        # Variables: v (2k) in [-B, B], sigma (nu) in [0, 1]
        c_obj = np.zeros(2 * k + nu, dtype=float)
        c_obj[2 * k :] = -1.0

        # Matrix: [neg_G, S_U] where row e of S_U has +1 in col u_idx if e == U[u_idx]
        s_rows = np.array(U, dtype=np.int32)
        s_cols = np.arange(nu, dtype=np.int32)
        s_vals = np.ones(nu, dtype=float)
        S_U = sparse.csc_matrix((s_vals, (s_rows, s_cols)), shape=(m, nu))
        A_ub = sparse.hstack([neg_G, S_U], format="csc")
        b_ub = np.zeros(m, dtype=float)

        bounds = [(-box_B, box_B)] * (2 * k) + [(0.0, 1.0)] * nu
        res, method, fb = solve_lp_fallback(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
        methods_used.append(method)
        if fb:
            fallback_used = True
        if method == "solver_unknown" or res is None or not res.success:
            return {
                "status": "solver_unknown",
                "E_plus": sorted(E_plus_set),
                "n_E_plus": len(E_plus_set),
                "n_V_E_plus": 0,
                "n_struts_in_E_plus": 0,
                "n_cables_in_E_plus": 0,
                "n_completion_rounds": n_rounds,
                "n_fractional_sigma": n_frac,
                "fallback_used": fallback_used,
                "methods_used": methods_used,
            }

        sigma = res.x[2 * k :]
        n_rounds += 1
        n_frac += int(np.sum((sigma > 1e-6) & (sigma < 1.0 - 1e-6)))
        E_new = [U[u_idx] for u_idx in range(nu) if sigma[u_idx] > tau_sigma]
        if not E_new:
            break
        E_plus_set.update(E_new)

    E_plus = sorted(E_plus_set)
    verts_inc = set()
    n_s_plus = 0
    n_c_plus = 0
    for e_idx in E_plus:
        e = edges[e_idx]
        verts_inc.add(e["orig_i"])
        verts_inc.add(e["orig_j"])
        if e["kind"] == "strut":
            n_s_plus += 1
        else:
            n_c_plus += 1

    return {
        "status": "ok",
        "E_plus": E_plus,
        "n_E_plus": len(E_plus),
        "n_V_E_plus": len(verts_inc),
        "n_struts_in_E_plus": n_s_plus,
        "n_cables_in_E_plus": n_c_plus,
        "n_completion_rounds": n_rounds,
        "n_fractional_sigma": n_frac,
        "fallback_used": fallback_used,
        "methods_used": sorted(set(methods_used)),
    }


def extract_canonical_witness(
    subfw: Dict[str, Any],
    E_plus: List[int],
) -> Dict[str, Any]:
    """Single canonical witness extraction rule (Spec v3 §3.4, B2)."""
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    m = len(edges)
    E_plus_set = set(E_plus)

    if not E_plus:
        return {
            "status": "empty_E_plus",
            "kkt_anomaly": False,
            "anchor_orig": None,
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_canon": None,
            "fallback_used": False,
        }

    tight_cables = [e_idx for e_idx, e in enumerate(edges) if e["kind"] == "cable" and e_idx not in E_plus_set]
    if not tight_cables:
        return {
            "status": "kkt_anomaly_all_cables_in_E_plus",
            "kkt_anomaly": True,
            "anchor_orig": None,
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_canon": None,
            "fallback_used": False,
        }

    # Canonical anchor: longest cable in E_c \ E+, ties broken by lex smallest (orig_i, orig_j)
    best_e_idx = min(
        tight_cables,
        key=lambda idx: (-edges[idx]["d"], edges[idx]["orig_i"], edges[idx]["orig_j"]),
    )
    anchor_e = edges[best_e_idx]
    a_loc, b_loc = anchor_e["loc_i"], anchor_e["loc_j"]
    anchor_orig = [anchor_e["orig_i"], anchor_e["orig_j"]]

    # L1 minimization LP: variables [v (2k), t (2k)]
    # min sum t  s.t.  v - t <= 0, -v - t <= 0, -G v <= b_G, v_a = v_b = 0
    neg_G = build_neg_G_sparse(k, edges)
    I_2k = sparse.eye(2 * k, format="csc")
    Z_m_2k = sparse.csc_matrix((m, 2 * k), dtype=float)

    A_ub = sparse.vstack(
        [
            sparse.hstack([neg_G, Z_m_2k], format="csc"),
            sparse.hstack([I_2k, -I_2k], format="csc"),
            sparse.hstack([-I_2k, -I_2k], format="csc"),
        ],
        format="csc",
    )
    b_ub = np.zeros(m + 4 * k, dtype=float)
    for e_idx in E_plus:
        b_ub[e_idx] = -1.0

    c_obj = np.zeros(4 * k, dtype=float)
    c_obj[2 * k :] = 1.0

    bounds = [(None, None)] * (2 * k) + [(0.0, None)] * (2 * k)
    for loc in (a_loc, b_loc):
        bounds[2 * loc] = (0.0, 0.0)
        bounds[2 * loc + 1] = (0.0, 0.0)

    res, method, fb = solve_lp_fallback(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds)
    if method == "solver_unknown" or res is None or not res.success:
        return {
            "status": f"witness_lp_failed_{method}_st{None if res is None else res.status}",
            "kkt_anomaly": False,
            "anchor_orig": anchor_orig,
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_canon": None,
            "fallback_used": fb,
        }

    v_canon = res.x[: 2 * k].reshape((k, 2))
    norms = np.linalg.norm(v_canon, axis=1)
    max_norm = float(np.max(norms)) if k > 0 else 0.0
    if max_norm <= 0.0:
        return {
            "status": "zero_witness",
            "kkt_anomaly": False,
            "anchor_orig": anchor_orig,
            "n_M_canon": 0,
            "M_canon_orig": [],
            "v_canon": v_canon,
            "fallback_used": fb,
        }

    M_loc = [loc for loc in range(k) if norms[loc] > 1e-6 * max_norm]
    M_orig = [s1[loc] for loc in M_loc]
    return {
        "status": "ok",
        "kkt_anomaly": False,
        "anchor_orig": anchor_orig,
        "n_M_canon": len(M_orig),
        "M_canon_orig": M_orig,
        "v_canon": v_canon,
        "v_canon_max_norm": max_norm,
        "fallback_used": fb,
    }


# ---------------------------------------------------------------------------
# Exact-Fraction scale-free finite-move & non-congruence certifier (Spec v3 §3.4)
# ---------------------------------------------------------------------------

def exact_sqSum_O_n(px: List[Fraction], py: List[Fraction]) -> Fraction:
    """Exact rational sum_{i<j} ||p_i - p_j||^2 = n * sum ||p_i||^2 - ||sum p_i||^2."""
    n = len(px)
    sum_sq = Fraction(0)
    sx = Fraction(0)
    sy = Fraction(0)
    for x, y in zip(px, py):
        sum_sq += x * x + y * y
        sx += x
        sy += y
    return n * sum_sq - (sx * sx + sy * sy)


def exact_min_max_d2(
    pts_float: np.ndarray,
    px: List[Fraction],
    py: List[Fraction],
    band: float = 1e-3,
) -> Tuple[Fraction, Fraction]:
    """
    100% mathematically exact global min_d2 and max_d2 over ALL n(n-1)/2 pairs.

    For n <= 220, checks every single pair directly in exact `Fraction`.
    For n > 220, uses a rigorous float64 screening band (`band = 1e-3`, which is
    > 10^8 times larger than float64 rounding error for coordinates |x| < 500) and
    asserts strict interiority of exact min/max relative to the screened boundary.
    """
    n = len(px)
    if n <= 220:
        min_d2: Optional[Fraction] = None
        max_d2: Optional[Fraction] = None
        for i in range(n):
            xi, yi = px[i], py[i]
            for j in range(i + 1, n):
                dx = xi - px[j]
                dy = yi - py[j]
                d2 = dx * dx + dy * dy
                if min_d2 is None or d2 < min_d2:
                    min_d2 = d2
                if max_d2 is None or d2 > max_d2:
                    max_d2 = d2
        assert min_d2 is not None and max_d2 is not None
        return min_d2, max_d2

    # Rigorous float64 screening for large n
    max_coord = float(np.max(np.abs(pts_float)))
    assert max_coord < 500.0, f"Unexpectedly large coordinate {max_coord}"
    # Worst-case float64 error on (dx^2 + dy^2) for |x| < 500 is < 1e-9 << band/4
    diff = pts_float[:, None, :] - pts_float[None, :, :]
    d2_mat = np.sum(diff * diff, axis=2)
    iu, ju = np.triu_indices(n, k=1)
    d2_flat = d2_mat[iu, ju]
    min_f = float(np.min(d2_flat))
    max_f = float(np.max(d2_flat))
    err_bound = 1e-6  # > 1000x worst-case float64 error

    min_mask = d2_flat <= min_f + band
    max_mask = d2_flat >= max_f - band
    min_idxs = np.nonzero(min_mask)[0]
    max_idxs = np.nonzero(max_mask)[0]
    assert len(min_idxs) > 0 and len(max_idxs) > 0

    min_d2 = None
    for idx in min_idxs:
        i = int(iu[idx])
        j = int(ju[idx])
        dx = px[i] - px[j]
        dy = py[i] - py[j]
        d2 = dx * dx + dy * dy
        if min_d2 is None or d2 < min_d2:
            min_d2 = d2
    max_d2 = None
    for idx in max_idxs:
        i = int(iu[idx])
        j = int(ju[idx])
        dx = px[i] - px[j]
        dy = py[i] - py[j]
        d2 = dx * dx + dy * dy
        if max_d2 is None or d2 > max_d2:
            max_d2 = d2

    assert min_d2 is not None and max_d2 is not None
    # Verify rigorous separation from unscreened pairs:
    # Every unscreened pair has exact d2 > (min_f + band) - err_bound and < (max_f - band) + err_bound
    assert float(min_d2) < min_f + band - err_bound
    assert float(max_d2) > max_f - band + err_bound
    return min_d2, max_d2


def certify_exact_finite_move(
    pts: np.ndarray,
    subfw: Dict[str, Any],
    witness: Dict[str, Any],
) -> Dict[str, Any]:
    """Scale-free exact-Fraction finite-move & non-congruence certification (m1, m2)."""
    if witness["status"] != "ok" or witness["v_canon"] is None or witness["n_M_canon"] == 0:
        return {
            "certified_collective_release": False,
            "eps_cert_max_str": None,
            "strict_diameter_decrease_at_cert": False,
            "any_strict_diameter_decrease": False,
            "ladder": [],
        }

    n = pts.shape[0]
    s1 = subfw["s1"]
    v_canon = witness["v_canon"]
    max_norm = witness["v_canon_max_norm"]
    M_set = set(witness["M_canon_orig"])

    # Exact baseline coordinates for ALL n points (including Stage-1 rattlers!)
    px0 = [Fraction(float(pts[i, 0])) for i in range(n)]
    py0 = [Fraction(float(pts[i, 1])) for i in range(n)]

    # Exact rational velocity v_rat (normalized by max_norm, zero outside M_canon)
    vx = [Fraction(0)] * n
    vy = [Fraction(0)] * n
    v_float = np.zeros((n, 2), dtype=float)
    for loc, orig in enumerate(s1):
        if orig in M_set:
            fx = float(v_canon[loc, 0] / max_norm)
            fy = float(v_canon[loc, 1] / max_norm)
            vx[orig] = Fraction(fx)
            vy[orig] = Fraction(fy)
            v_float[orig, 0] = fx
            v_float[orig, 1] = fy

    min0, max0 = exact_min_max_d2(pts, px0, py0)
    sq0 = exact_sqSum_O_n(px0, py0)

    ladder_out: List[Dict[str, Any]] = []
    eps_cert_max_str: Optional[str] = None
    strict_at_cert = False
    any_strict = False

    for k_exp in EXACT_EPS_EXPONENTS:
        eps = Fraction(1, 10 ** k_exp)
        eps_f = float(eps)
        pts_eps_f = pts + eps_f * v_float
        px_e = [px0[i] + eps * vx[i] for i in range(n)]
        py_e = [py0[i] + eps * vy[i] for i in range(n)]

        min_e, max_e = exact_min_max_d2(pts_eps_f, px_e, py_e)
        sq_e = exact_sqSum_O_n(px_e, py_e)

        # Scale-free ratio check: max_e / min_e <= max0 / min0  <=>  max_e * min0 <= max0 * min_e
        lhs = max_e * min0
        rhs = max0 * min_e
        ratio_noninc = (min_e > 0) and (lhs <= rhs)
        strict_dec = (min_e > 0) and (lhs < rhs)
        non_congruent = (min_e > 0) and (sq_e * min0 != sq0 * min_e)
        both_ok = ratio_noninc and non_congruent

        if strict_dec:
            any_strict = True
        if both_ok and eps_cert_max_str is None:
            eps_cert_max_str = f"1/10^{k_exp}"
            strict_at_cert = strict_dec

        ladder_out.append({
            "eps_str": f"1/10^{k_exp}",
            "ratio_non_increasing": ratio_noninc,
            "strict_diameter_decrease": strict_dec,
            "non_congruent_certified": non_congruent,
            "certified_both": both_ok,
        })

    return {
        "certified_collective_release": eps_cert_max_str is not None,
        "eps_cert_max_str": eps_cert_max_str,
        "strict_diameter_decrease_at_cert": strict_at_cert,
        "any_strict_diameter_decrease": any_strict,
        "ladder": ladder_out,
    }


# ---------------------------------------------------------------------------
# Stage 3: Bilateral tight-framework kernel SVD + 2-stage second-order LP (B3)
# ---------------------------------------------------------------------------

def run_stage3(
    pts: np.ndarray,
    subfw: Dict[str, Any],
    E_plus: List[int],
) -> Dict[str, Any]:
    s1 = subfw["s1"]
    edges = subfw["edges"]
    k = len(s1)
    E_plus_set = set(E_plus)
    tight_edges = [e for e_idx, e in enumerate(edges) if e_idx not in E_plus_set]
    m_tight = len(tight_edges)

    if k <= 1:
        return {
            "status": "degenerate_small_core",
            "n_S1": k,
            "m_tight": m_tight,
            "rank": 0,
            "nullity_bilateral": 0,
            "sigma_max": 0.0,
            "sigma_min_nonzero_ratio": None,
            "epistemic_label": "[E] incomplete_directional_audit",
        }

    # Build unit-normalized bilateral rigidity matrix R_norm (m_tight x 2k)
    R = np.zeros((m_tight, 2 * k), dtype=float)
    for row_idx, e in enumerate(tight_edges):
        li, lj = e["loc_i"], e["loc_j"]
        R[row_idx, 2 * li] = e["ux"]
        R[row_idx, 2 * li + 1] = e["uy"]
        R[row_idx, 2 * lj] = -e["ux"]
        R[row_idx, 2 * lj + 1] = -e["uy"]

    if m_tight == 0:
        sigma_max = 0.0
        rank = 0
        Vt = np.eye(2 * k, dtype=float)
        sigma_min_ratio = None
    else:
        _, S, Vt = np.linalg.svd(R, full_matrices=True)
        sigma_max = float(S[0]) if len(S) > 0 else 0.0
        rank = int(np.sum(S >= 1e-8 * sigma_max)) if sigma_max > 0 else 0
        if len(S) >= 2 * k - 3 and 2 * k >= 4 and sigma_max > 0:
            sigma_min_ratio = float(S[2 * k - 4] / sigma_max)
        else:
            sigma_min_ratio = None

    nullity = max(0, 2 * k - rank - 3)
    base_out: Dict[str, Any] = {
        "n_S1": k,
        "m_tight": m_tight,
        "rank": rank,
        "nullity_bilateral": nullity,
        "sigma_max": sigma_max,
        "sigma_min_nonzero_ratio": sigma_min_ratio,
        "epistemic_label": "[E] incomplete_directional_audit",
    }

    if nullity == 0:
        base_out["status"] = "infinitesimally_rigid_NA"
        return base_out

    # Extract orthonormal basis of ker(R_norm) \cap se(2)^perp (B3.2)
    pts_s1 = pts[s1]
    centroid = np.mean(pts_s1, axis=0)
    shifted = pts_s1 - centroid

    B_se2 = np.zeros((2 * k, 3), dtype=float)
    B_se2[0::2, 0] = 1.0
    B_se2[1::2, 1] = 1.0
    B_se2[0::2, 2] = -shifted[:, 1]
    B_se2[1::2, 2] = shifted[:, 0]
    Q_se2, R_se2 = np.linalg.qr(B_se2, mode="reduced")
    se2_rank = int(np.sum(np.abs(np.diag(R_se2)) > 1e-10))
    Q_se2 = Q_se2[:, :se2_rank]

    V_ker = Vt[rank:, :].T  # shape (2k, 2k - rank)
    V_proj = V_ker - Q_se2 @ (Q_se2.T @ V_ker)
    U_p, S_p, _ = np.linalg.svd(V_proj, full_matrices=False)
    d_eff = int(np.sum(S_p > 1e-6))
    B_flex = U_p[:, :d_eff]  # shape (2k, d_eff), orthonormal columns

    # Deterministic direction set W_test: SVD basis + 1000 seeded unit directions if d_eff >= 2
    W_basis = [B_flex[:, col] for col in range(d_eff)]
    W_sample: List[np.ndarray] = []
    if d_eff >= 2:
        rng = np.random.default_rng(STAGE3_SEED)
        Z = rng.standard_normal((STAGE3_N_SAMPLES, d_eff))
        Z /= np.linalg.norm(Z, axis=1, keepdims=True)
        W_mat = Z @ B_flex.T
        W_sample = [W_mat[r] for r in range(STAGE3_N_SAMPLES)]

    # Build 2-stage equilibrium polytope on tight edges (B3.3)
    tight_struts = [e for e in tight_edges if e["kind"] == "strut"]
    tight_cables = [e for e in tight_edges if e["kind"] == "cable"]
    n_st = len(tight_struts)
    n_ct = len(tight_cables)
    n_var = n_st + n_ct

    if n_ct == 0:
        base_out["status"] = "eq_infeasible_no_tight_cables"
        base_out["d_flex_effective"] = d_eff
        base_out["eq_infeasible"] = True
        return base_out

    # Equilibrium matrix F of shape (2k, n_st + n_ct):
    # Strut e=(i,j): +(p_i - p_j) at i, -(p_i - p_j) at j
    # Cable e=(i,j): -(p_i - p_j) at i, +(p_i - p_j) at j
    f_rows = np.empty(4 * n_var, dtype=np.int32)
    f_cols = np.empty(4 * n_var, dtype=np.int32)
    f_vals = np.empty(4 * n_var, dtype=float)

    for idx, e in enumerate(tight_struts):
        li, lj = e["loc_i"], e["loc_j"]
        dx = float(pts[e["orig_i"], 0] - pts[e["orig_j"], 0])
        dy = float(pts[e["orig_i"], 1] - pts[e["orig_j"], 1])
        b = 4 * idx
        f_rows[b] = 2 * li;     f_cols[b] = idx;     f_vals[b] = dx
        f_rows[b + 1] = 2 * li + 1; f_cols[b + 1] = idx; f_vals[b + 1] = dy
        f_rows[b + 2] = 2 * lj;     f_cols[b + 2] = idx; f_vals[b + 2] = -dx
        f_rows[b + 3] = 2 * lj + 1; f_cols[b + 3] = idx; f_vals[b + 3] = -dy

    for c_i, e in enumerate(tight_cables):
        idx = n_st + c_i
        li, lj = e["loc_i"], e["loc_j"]
        dx = float(pts[e["orig_i"], 0] - pts[e["orig_j"], 0])
        dy = float(pts[e["orig_i"], 1] - pts[e["orig_j"], 1])
        b = 4 * idx
        f_rows[b] = 2 * li;     f_cols[b] = idx;     f_vals[b] = -dx
        f_rows[b + 1] = 2 * li + 1; f_cols[b + 1] = idx; f_vals[b + 1] = -dy
        f_rows[b + 2] = 2 * lj;     f_cols[b + 2] = idx; f_vals[b + 2] = dx
        f_rows[b + 3] = 2 * lj + 1; f_cols[b + 3] = idx; f_vals[b + 3] = dy

    F = sparse.csc_matrix((f_vals, (f_rows, f_cols)), shape=(2 * k, n_var))

    # Normalization row: sum_{c} c_e = 2
    A_eq_base = sparse.csc_matrix(
        (np.ones(n_ct, dtype=float), (np.zeros(n_ct, dtype=np.int32), np.arange(n_st, n_var, dtype=np.int32))),
        shape=(1, n_var),
    )
    b_eq_base = np.array([2.0], dtype=float)

    # Stage-3 tolerance options (v3.1 bugfix: HiGHS default 1e-7 collapses 1e-9 slab)
    s3_tol_opts = {
        "primal_feasibility_tolerance": 1e-10,
        "dual_feasibility_tolerance": 1e-10,
    }

    # Step (i): Find minimum equilibrium residual eta_min and verify actual max|F x|
    ones_col = sparse.csc_matrix(np.ones((2 * k, 1), dtype=float))
    A_ub_eq = sparse.vstack(
        [
            sparse.hstack([F, -ones_col], format="csc"),
            sparse.hstack([-F, -ones_col], format="csc"),
        ],
        format="csc",
    )
    b_ub_eq = np.zeros(4 * k, dtype=float)
    A_eq_1 = sparse.hstack([A_eq_base, sparse.csc_matrix((1, 1), dtype=float)], format="csc")
    c_1 = np.zeros(n_var + 1, dtype=float)
    c_1[-1] = 1.0
    bounds_1 = [(0.0, None)] * (n_var + 1)

    res1, method1, fb1 = solve_lp_fallback(
        c_1,
        A_ub=A_ub_eq,
        b_ub=b_ub_eq,
        A_eq=A_eq_1,
        b_eq=b_eq_base,
        bounds=bounds_1,
        extra_opts=s3_tol_opts,
        allow_status2_fallback=True,
    )
    if method1 == "solver_unknown" or res1 is None or not res1.success:
        base_out["status"] = "solver_unknown"
        base_out["d_flex_effective"] = d_eff
        base_out["fallback_used"] = fb1
        return base_out

    actual_eq_res = float(np.max(np.abs(F @ res1.x[:n_var])))
    eq_res_min = max(float(res1.x[-1]), actual_eq_res)
    if eq_res_min > 1e-9:
        base_out["status"] = "eq_infeasible_gt_1e9"
        base_out["d_flex_effective"] = d_eff
        base_out["eq_infeasible"] = True
        base_out["eq_res_min"] = eq_res_min
        base_out["fallback_used"] = fb1
        return base_out

    # Step (ii): Maximize blocking margin mu*(w) = sum c ||dw||^2 - sum s ||dw||^2
    # Bounded-slack equality form: F x - r = 0, r in [-1e-9, 1e-9], sum c = 2, x >= 0
    I_2k = sparse.eye(2 * k, format="csc")
    A_eq_2 = sparse.vstack(
        [
            sparse.hstack([F, -I_2k], format="csc"),
            sparse.hstack([A_eq_base, sparse.csc_matrix((1, 2 * k), dtype=float)], format="csc"),
        ],
        format="csc",
    )
    b_eq_2 = np.zeros(2 * k + 1, dtype=float)
    b_eq_2[-1] = 2.0
    bounds_2 = [(0.0, None)] * n_var + [(-1e-9, 1e-9)] * (2 * k)

    # Precompute E+ unilateral matrix G_ep for Opus N6.1 admissibility split
    eplus_edges = [edges[e_idx] for e_idx in E_plus]
    G_ep = -build_neg_G_sparse(k, eplus_edges) if eplus_edges else None

    def is_unilaterally_admissible(w_vec: np.ndarray) -> bool:
        if G_ep is None:
            return True
        gw = G_ep @ w_vec
        return (float(np.min(gw)) >= -1e-9) or (float(np.max(gw)) <= 1e-9)

    # Precompute edge endpoint index arrays for vectorized objective evaluation
    st_li = np.array([e["loc_i"] for e in tight_struts], dtype=np.int32)
    st_lj = np.array([e["loc_j"] for e in tight_struts], dtype=np.int32)
    ct_li = np.array([e["loc_i"] for e in tight_cables], dtype=np.int32)
    ct_lj = np.array([e["loc_j"] for e in tight_cables], dtype=np.int32)

    def eval_mu(w_vec: np.ndarray) -> Tuple[Optional[float], bool, bool]:
        W2 = w_vec.reshape((k, 2))
        c_obj = np.zeros(n_var + 2 * k, dtype=float)
        if n_st > 0:
            dw_s = W2[st_li] - W2[st_lj]
            c_obj[:n_st] = np.sum(dw_s * dw_s, axis=1)  # minimize +sum s ||dw||^2 - sum c ||dw||^2
        dw_c = W2[ct_li] - W2[ct_lj]
        c_obj[n_st:n_var] = -np.sum(dw_c * dw_c, axis=1)
        res, meth, fb = solve_lp_fallback(
            c_obj,
            A_eq=A_eq_2,
            b_eq=b_eq_2,
            bounds=bounds_2,
            extra_opts=s3_tol_opts,
            allow_status2_fallback=True,
        )
        if meth == "solver_unknown" or res is None or not res.success:
            return None, fb, True
        return float(-res.fun), fb, False

    any_fb = fb1
    n_unknown_dirs = 0
    basis_mus: List[float] = []
    sample_mus: List[float] = []
    adm_mus: List[float] = []
    inadm_mus: List[float] = []
    n_adm_total = 0
    n_inadm_total = 0

    for w in W_basis:
        adm = is_unilaterally_admissible(w)
        if adm:
            n_adm_total += 1
        else:
            n_inadm_total += 1
        mu, fb, unk = eval_mu(w)
        if fb:
            any_fb = True
        if unk or mu is None:
            n_unknown_dirs += 1
        else:
            basis_mus.append(mu)
            (adm_mus if adm else inadm_mus).append(mu)

    for w in W_sample:
        adm = is_unilaterally_admissible(w)
        if adm:
            n_adm_total += 1
        else:
            n_inadm_total += 1
        mu, fb, unk = eval_mu(w)
        if fb:
            any_fb = True
        if unk or mu is None:
            n_unknown_dirs += 1
        else:
            sample_mus.append(mu)
            (adm_mus if adm else inadm_mus).append(mu)

    all_mus = basis_mus + sample_mus
    n_neg = sum(1 for mu in all_mus if mu < -1e-9)
    n_neg_adm = sum(1 for mu in adm_mus if mu < -1e-9)
    n_neg_inadm = sum(1 for mu in inadm_mus if mu < -1e-9)

    base_out.update({
        "status": "audited_partial_unknown" if n_unknown_dirs > 0 else "audited_ok",
        "d_flex_effective": d_eff,
        "eq_infeasible": False,
        "eq_res_min": eq_res_min,
        "n_tight_struts": n_st,
        "n_tight_cables": n_ct,
        "n_basis_dirs": len(W_basis),
        "n_sample_dirs": len(W_sample),
        "n_dirs_admissible_unilateral": n_adm_total,
        "n_dirs_inadmissible_unilateral": n_inadm_total,
        "n_dirs_solver_unknown": n_unknown_dirs,
        "n_dirs_negative_mu": n_neg,
        "n_dirs_negative_mu_admissible": n_neg_adm,
        "n_dirs_negative_mu_inadmissible": n_neg_inadm,
        "mu_basis_min": min(basis_mus) if basis_mus else None,
        "mu_basis_max": max(basis_mus) if basis_mus else None,
        "mu_sample_min": min(sample_mus) if sample_mus else None,
        "mu_sample_max": max(sample_mus) if sample_mus else None,
        "mu_admissible_min": min(adm_mus) if adm_mus else None,
        "mu_admissible_max": max(adm_mus) if adm_mus else None,
        "mu_inadmissible_min": min(inadm_mus) if inadm_mus else None,
        "mu_inadmissible_max": max(inadm_mus) if inadm_mus else None,
        "fallback_used": any_fb,
    })
    return base_out


# ---------------------------------------------------------------------------
# Full 3-stage audit for a single packing
# ---------------------------------------------------------------------------

def audit_packing(
    pts: np.ndarray,
    tol: float,
    run_exact_cert: bool = True,
    run_s3: bool = True,
) -> Dict[str, Any]:
    graph = build_active_graph(pts, tol)
    s1_res = run_stage1(graph)
    out: Dict[str, Any] = {
        "n": graph["n"],
        "tol": tol,
        "min_d": graph["min_d"],
        "max_d": graph["max_d"],
        "n_active_struts": len(graph["struts"]),
        "n_active_cables": len(graph["cables"]),
        "stage1": {
            "status": s1_res["status"],
            "n_S1": s1_res["n_S1"],
            "n_stage1_rattlers": s1_res["n_stage1_rattlers"],
            "stage1_rounds": s1_res["stage1_rounds"],
            "fallback_used": s1_res["fallback_used"],
        },
    }

    if s1_res["status"] != "ok":
        out["overall_solver_unknown"] = True
        return out

    subfw = extract_subframework(graph, s1_res["S1"])
    s2_ep = run_stage2_eplus(subfw, box_B=10.0, tau_sigma=1e-6)
    s2_out: Dict[str, Any] = {
        "status": s2_ep["status"],
        "n_E_plus": s2_ep["n_E_plus"],
        "n_V_E_plus": s2_ep["n_V_E_plus"],
        "n_struts_in_E_plus": s2_ep["n_struts_in_E_plus"],
        "n_cables_in_E_plus": s2_ep["n_cables_in_E_plus"],
        "n_completion_rounds": s2_ep["n_completion_rounds"],
        "n_fractional_sigma": s2_ep["n_fractional_sigma"],
        "fallback_used": s2_ep["fallback_used"],
        "methods_used": s2_ep["methods_used"],
    }

    any_unknown = s2_ep["status"] == "solver_unknown"

    if s2_ep["status"] == "ok":
        witness = extract_canonical_witness(subfw, s2_ep["E_plus"])
        s2_out["witness_status"] = witness["status"]
        s2_out["kkt_anomaly"] = witness["kkt_anomaly"]
        s2_out["anchor_orig"] = witness["anchor_orig"]
        s2_out["n_M_canon"] = witness["n_M_canon"]
        s2_out["M_canon_orig"] = witness["M_canon_orig"]
        s2_out["witness_fallback_used"] = witness["fallback_used"]
        if witness["status"].startswith("witness_lp_failed_solver_unknown"):
            any_unknown = True

        if run_exact_cert:
            cert = certify_exact_finite_move(pts, subfw, witness)
            s2_out["exact_cert"] = cert

        if run_s3:
            s3_res = run_stage3(pts, subfw, s2_ep["E_plus"])
            out["stage3"] = s3_res
            if s3_res.get("status") in ("solver_unknown", "audited_partial_unknown"):
                any_unknown = True

    out["stage2"] = s2_out
    out["overall_solver_unknown"] = any_unknown
    out["completely_unilaterally_jammed"] = (
        (not any_unknown)
        and (s1_res["n_stage1_rattlers"] == 0)
        and (s2_ep["status"] == "ok")
        and (s2_ep["n_E_plus"] == 0)
        and (out.get("stage3", {}).get("nullity_bilateral", -1) == 0)
    )
    return out


# ---------------------------------------------------------------------------
# Deterministic parallel worker entry points
# ---------------------------------------------------------------------------

def _worker_audit(args: Tuple[np.ndarray, float]) -> Dict[str, Any]:
    pts, tol = args
    return audit_packing(pts, tol=tol, run_exact_cert=True, run_s3=True)


def _worker_winner_sensitivity(args: Tuple[str, int, str, np.ndarray]) -> Dict[str, Any]:
    src, n_val, seed_label, pts = args
    tol_rows = []
    for tol_v in WINNER_TOL_LADDER:
        ares = audit_packing(pts, tol=tol_v, run_exact_cert=True, run_s3=True)
        tol_rows.append({
            "tol": tol_v,
            "n_active_struts": ares["n_active_struts"],
            "n_active_cables": ares["n_active_cables"],
            "n_stage1_rattlers": ares["stage1"]["n_stage1_rattlers"],
            "n_S1": ares["stage1"]["n_S1"],
            "n_E_plus": ares.get("stage2", {}).get("n_E_plus"),
            "n_V_E_plus": ares.get("stage2", {}).get("n_V_E_plus"),
            "n_M_canon": ares.get("stage2", {}).get("n_M_canon"),
            "certified_collective_release": ares.get("stage2", {}).get("exact_cert", {}).get("certified_collective_release"),
            "eps_cert_max_str": ares.get("stage2", {}).get("exact_cert", {}).get("eps_cert_max_str"),
            "nullity_bilateral": ares.get("stage3", {}).get("nullity_bilateral"),
            "overall_solver_unknown": ares["overall_solver_unknown"],
        })

    g9 = build_active_graph(pts, tol=1e-9)
    s1_9 = run_stage1(g9)
    subfw9 = extract_subframework(g9, s1_9["S1"])
    grid_rows = []
    for B_val in WINNER_BOX_GRID:
        for tau_val in WINNER_TAU_GRID:
            ep_res = run_stage2_eplus(subfw9, box_B=B_val, tau_sigma=tau_val)
            grid_rows.append({
                "box_B": B_val,
                "tau_sigma": tau_val,
                "status": ep_res["status"],
                "n_E_plus": ep_res["n_E_plus"],
                "n_V_E_plus": ep_res["n_V_E_plus"],
                "n_completion_rounds": ep_res["n_completion_rounds"],
                "n_fractional_sigma": ep_res["n_fractional_sigma"],
                "fallback_used": ep_res["fallback_used"],
            })

    return {
        "source_file": src,
        "n": n_val,
        "seed_label": seed_label,
        "epistemic_label": "[E] sensitivity_ladder",
        "tol_ladder": tol_rows,
        "stage2_B_tau_grid": grid_rows,
    }


# ---------------------------------------------------------------------------
# Main census driver
# ---------------------------------------------------------------------------

def load_json(name: str) -> Any:
    return json.loads((RESULTS_DIR / name).read_text())


def main() -> None:
    t0 = time.time()
    print(f"[H4a] Starting Cycle 17 Multi-Body Jamming Census ({SPEC_ID})", flush=True)

    # 1. Load Tier A archives
    c15 = load_json("cycle15_sltp_pilot.json")
    c16 = load_json("cycle16_h5_scaling.json")

    tier_a_entries: List[Dict[str, Any]] = []
    c15_excluded_kkt_not_sep = 0
    c16_excluded_kkt_not_sep = 0
    supplemental_902_run = None

    for idx, r in enumerate(c15["runs"]):
        kkt_ok = bool(r["kkt"]["kkt_certified"])
        sep_ok = bool(r["exact_oracle"]["strictly_unit_separated"])
        if kkt_ok and not sep_ok:
            c15_excluded_kkt_not_sep += 1
        if kkt_ok and sep_ok:
            tier_a_entries.append({
                "source_file": "cycle15_sltp_pilot.json",
                "run_idx": idx,
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n_ratio_exact": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "D_ratio_exact": float(r["exact_oracle"]["D_ratio_exact"]),
                "pts": np.array(r["pts"], dtype=float),
            })

    for idx, r in enumerate(c16["runs"]):
        kkt_ok = bool(r["kkt"]["kkt_certified"])
        sep_ok = bool(r["exact_oracle"]["strictly_unit_separated"])
        if kkt_ok and not sep_ok:
            c16_excluded_kkt_not_sep += 1
        if int(r["n"]) == 902 and r["seed_label"] == "a2_reul3_09":
            supplemental_902_run = {
                "source_file": "cycle16_h5_scaling.json",
                "run_idx": idx,
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n_ratio_exact": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "D_ratio_exact": float(r["exact_oracle"]["D_ratio_exact"]),
                "kkt_certified": kkt_ok,
                "strictly_unit_separated": sep_ok,
                "stress_ok": bool(r["kkt"]["stress_ok"]),
                "stress_inf_res": float(r["kkt"]["stress_inf_res"]),
                "motzkin_ok": bool(r["kkt"]["motzkin_ok"]),
                "valid_converged": bool(r["valid_converged"]),
                "stop_reason": r["sltp_meta"].get("stop_reason"),
                "pts": np.array(r["pts"], dtype=float),
            }
        if kkt_ok and sep_ok:
            tier_a_entries.append({
                "source_file": "cycle16_h5_scaling.json",
                "run_idx": idx,
                "n": int(r["n"]),
                "seed_label": r["seed_label"],
                "c_n_ratio_exact": float(r["exact_oracle"]["c_n_ratio_exact"]),
                "D_ratio_exact": float(r["exact_oracle"]["D_ratio_exact"]),
                "pts": np.array(r["pts"], dtype=float),
            })

    assert len(tier_a_entries) == 71, f"Expected 71 Tier-A runs, got {len(tier_a_entries)}"
    assert c15_excluded_kkt_not_sep == 0 and c16_excluded_kkt_not_sep == 4
    assert supplemental_902_run is not None

    # Identify 9 per-file Tier-A winners & cross-file n=331 overall winner
    per_file_winners: Dict[Tuple[str, int], Dict[str, Any]] = {}
    for entry in tier_a_entries:
        key = (entry["source_file"], entry["n"])
        if key not in per_file_winners or entry["c_n_ratio_exact"] > per_file_winners[key]["c_n_ratio_exact"]:
            per_file_winners[key] = entry
    assert len(per_file_winners) == 9

    n331_candidates = [e for e in tier_a_entries if e["n"] == 331]
    n331_overall_winner = max(n331_candidates, key=lambda e: e["c_n_ratio_exact"])

    # Audit all 71 Tier-A runs in deterministic parallel
    print(f"[H4a] Auditing {len(tier_a_entries)} Tier-A runs (tol=1e-9, workers={MAX_WORKERS})...", flush=True)
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        tier_a_audits = list(pool.map(_worker_audit, [(e["pts"], 1e-9) for e in tier_a_entries]))

    tier_a_results: List[Dict[str, Any]] = []
    for i, (entry, res) in enumerate(zip(tier_a_entries, tier_a_audits)):
        is_pf_winner = (per_file_winners[(entry["source_file"], entry["n"])] is entry)
        is_331_overall = (n331_overall_winner is entry)
        row = {
            "source_file": entry["source_file"],
            "run_idx": entry["run_idx"],
            "n": entry["n"],
            "seed_label": entry["seed_label"],
            "c_n_ratio_exact": entry["c_n_ratio_exact"],
            "D_ratio_exact": entry["D_ratio_exact"],
            "is_per_file_winner": is_pf_winner,
            "is_cross_file_n331_winner": is_331_overall,
            "audit": res,
        }
        tier_a_results.append(row)
        if is_pf_winner or (i + 1) % 15 == 0 or (i + 1) == len(tier_a_entries):
            s1r = res["stage1"]["n_stage1_rattlers"]
            ep = res.get("stage2", {}).get("n_E_plus")
            mc = res.get("stage2", {}).get("n_M_canon")
            cert = res.get("stage2", {}).get("exact_cert", {}).get("certified_collective_release")
            nul = res.get("stage3", {}).get("nullity_bilateral")
            tag = " [WINNER]" if is_pf_winner else ""
            print(
                f"  Tier A {i+1:2d}/71 {entry['source_file'][:7]} n={entry['n']:4d} {entry['seed_label']:14s}: "
                f"S1_rat={s1r:3d} |E+|={ep} |M|={mc} cert={cert} null={nul}{tag}",
                flush=True,
            )

    # Audit supplemental non-KKT row + 9 winners' sensitivity ladders in parallel
    print("[H4a] Auditing supplemental non-KKT row & 9 winner sensitivity ladders in parallel...", flush=True)
    winner_keys = sorted(per_file_winners.keys())
    winner_jobs = [
        (src, n_val, per_file_winners[(src, n_val)]["seed_label"], per_file_winners[(src, n_val)]["pts"])
        for (src, n_val) in winner_keys
    ]
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        supp_fut = pool.submit(_worker_audit, (supplemental_902_run["pts"], 1e-9))
        winner_sensitivity = list(pool.map(_worker_winner_sensitivity, winner_jobs))
        supp_audit = supp_fut.result()

    supplemental_out = {k: v for k, v in supplemental_902_run.items() if k != "pts"}
    supplemental_out["audit"] = supp_audit

    # 2. Load & audit Tier B (Secondary, exploratory_slsqp_tol, tol=1e-7) in deterministic parallel
    print("[H4a] Auditing Tier-B secondary exploratory archives (tol=1e-7)...", flush=True)
    tier_b_specs = [
        ("cycle02_refined_n9_20.json", "results", "best_coords"),
        ("cycle05_probe_n21_40.json", "results", "best_coords"),
        ("cycle06_probe_n43_50.json", "results", "best_coords"),
        ("cycle08_probe_n51_62.json", "results", "best_coords"),
    ]
    tier_b_meta: List[Dict[str, Any]] = []
    tier_b_pts: List[np.ndarray] = []
    c05_present_n: List[int] = []

    for fname, container, coord_key in tier_b_specs:
        raw = load_json(fname)[container]
        for k_str in sorted(raw.keys(), key=lambda x: int(x)):
            n_val = int(k_str)
            rec = raw[k_str]
            if fname == "cycle05_probe_n21_40.json":
                c05_present_n.append(n_val)
            tier_b_pts.append(np.array(rec[coord_key], dtype=float))
            tier_b_meta.append({
                "source_file": fname,
                "n": n_val,
                "best_seed": rec.get("best_seed"),
                "epistemic_label": "[E] exploratory_slsqp_tol",
            })

    c05_absent_n = [n_v for n_v in range(21, 41) if n_v not in c05_present_n]

    c14 = load_json("cycle14_gate1a_postcrossover.json")["census_125_134"]
    for rec in c14:
        n_val = int(rec["n"])
        tier_b_pts.append(np.array(rec["pts"], dtype=float))
        tier_b_meta.append({
            "source_file": "cycle14_gate1a_postcrossover.json",
            "n": n_val,
            "best_seed": rec.get("best_seed"),
            "slsqp_ok": bool(rec.get("slsqp_ok", False)),
            "overlaps_tier_a_n": n_val in (127, 129),
            "epistemic_label": "[E] exploratory_slsqp_tol",
        })

    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        tier_b_audits = list(pool.map(_worker_audit, [(p, 1e-7) for p in tier_b_pts]))

    tier_b_results: List[Dict[str, Any]] = []
    for meta_row, ares in zip(tier_b_meta, tier_b_audits):
        row = dict(meta_row)
        row["audit"] = ares
        tier_b_results.append(row)

    # 3. Aggregate summary statistics (strictly separating Tier A vs Tier B)
    def summarize_rows(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
        total = len(rows)
        n_unk = sum(1 for r in rows if r["audit"]["overall_solver_unknown"])
        n_s1_zero = sum(1 for r in rows if r["audit"]["stage1"]["n_stage1_rattlers"] == 0)
        n_ep_pos = sum(1 for r in rows if r["audit"].get("stage2", {}).get("n_E_plus", 0) > 0)
        n_cert_v = sum(
            1 for r in rows
            if r["audit"].get("stage2", {}).get("exact_cert", {}).get("certified_collective_release") is True
        )
        n_cert_strict_dec = sum(
            1 for r in rows
            if r["audit"].get("stage2", {}).get("exact_cert", {}).get("strict_diameter_decrease_at_cert") is True
        )
        n_kkt_anom = sum(1 for r in rows if r["audit"].get("stage2", {}).get("kkt_anomaly") is True)
        n_jammed = sum(1 for r in rows if r["audit"].get("completely_unilaterally_jammed") is True)
        n_s3_null_pos = sum(
            1 for r in rows if r["audit"].get("stage3", {}).get("nullity_bilateral", 0) > 0
        )
        n_s3_neg_mu = sum(
            1 for r in rows if r["audit"].get("stage3", {}).get("n_dirs_negative_mu", 0) > 0
        )
        n_s3_neg_mu_adm = sum(
            1 for r in rows if r["audit"].get("stage3", {}).get("n_dirs_negative_mu_admissible", 0) > 0
        )
        n_s3_neg_mu_inadm = sum(
            1 for r in rows if r["audit"].get("stage3", {}).get("n_dirs_negative_mu_inadmissible", 0) > 0
        )
        n_fb = sum(
            1 for r in rows
            if r["audit"]["stage1"].get("fallback_used")
            or r["audit"].get("stage2", {}).get("fallback_used")
            or r["audit"].get("stage2", {}).get("witness_fallback_used")
            or r["audit"].get("stage3", {}).get("fallback_used")
        )
        return {
            "n_total": total,
            "n_unknown": n_unk,
            "n_stage1_zero_rattlers": n_s1_zero,
            "n_stage2_E_plus_positive": n_ep_pos,
            "n_certified_collective_release_V": n_cert_v,
            "n_strict_diameter_decrease_at_cert": n_cert_strict_dec,
            "n_kkt_anomaly_all_cables_in_E_plus": n_kkt_anom,
            "n_completely_unilaterally_jammed": n_jammed,
            "n_stage3_nullity_positive": n_s3_null_pos,
            "n_stage3_any_negative_mu_dir": n_s3_neg_mu,
            "n_stage3_any_negative_mu_admissible_dir": n_s3_neg_mu_adm,
            "n_stage3_any_negative_mu_inadmissible_dir": n_s3_neg_mu_inadm,
            "n_runs_any_solver_fallback": n_fb,
        }

    tier_a_summary = summarize_rows(tier_a_results)
    tier_a_winners_summary = summarize_rows([r for r in tier_a_results if r["is_per_file_winner"]])
    tier_b_summary = summarize_rows(tier_b_results)

    payload = {
        "meta": {
            "spec_id": SPEC_ID,
            "spec_sha256": sha256_file(SPEC_PATH),
            "script_sha256": sha256_file(pathlib.Path(__file__)),
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "elapsed_sec": round(time.time() - t0, 3),
            "python_version": sys.version.split()[0],
            "stage3_rng_seed": STAGE3_SEED,
            "stage3_n_samples": STAGE3_N_SAMPLES,
            "stage3_cable_norm_note": "unordered sum c_e = 2 (2x Tensegrity2 ordered-pair sum c = 2; sign invariant, Opus N6.2)",
            "max_workers": MAX_WORKERS,
            "tier_a_counts": {
                "c15_total": len(c15["runs"]),
                "c15_eligible": sum(1 for r in tier_a_results if r["source_file"] == "cycle15_sltp_pilot.json"),
                "c15_excluded_kkt_true_sep_false": c15_excluded_kkt_not_sep,
                "c16_total": len(c16["runs"]),
                "c16_eligible": sum(1 for r in tier_a_results if r["source_file"] == "cycle16_h5_scaling.json"),
                "c16_excluded_kkt_true_sep_false": c16_excluded_kkt_not_sep,
                "tier_a_total_eligible": len(tier_a_results),
                "n_per_file_winners": len(per_file_winners),
                "cross_file_n331_winner": {
                    "source_file": n331_overall_winner["source_file"],
                    "seed_label": n331_overall_winner["seed_label"],
                    "c_n_ratio_exact": n331_overall_winner["c_n_ratio_exact"],
                },
            },
            "tier_b_counts": {
                "total": len(tier_b_results),
                "c05_present_n": c05_present_n,
                "c05_absent_n": c05_absent_n,
                "n_absent_c05": len(c05_absent_n),
                "c14_all_slsqp_false": all(not r.get("slsqp_ok", True) for r in tier_b_results if r["source_file"] == "cycle14_gate1a_postcrossover.json"),
            },
            "input_sha256": {
                fname: sha256_file(RESULTS_DIR / fname)
                for fname in [
                    "cycle15_sltp_pilot.json",
                    "cycle16_h5_scaling.json",
                    "cycle02_refined_n9_20.json",
                    "cycle05_probe_n21_40.json",
                    "cycle06_probe_n43_50.json",
                    "cycle08_probe_n51_62.json",
                    "cycle14_gate1a_postcrossover.json",
                ]
            },
        },
        "tier_a_summary": tier_a_summary,
        "tier_a_per_file_winners_summary": tier_a_winners_summary,
        "tier_b_summary": tier_b_summary,
        "tier_a_runs": tier_a_results,
        "supplemental_non_kkt_c16_n902_a2_reul3_09": supplemental_out,
        "winner_sensitivity_ladders": winner_sensitivity,
        "tier_b_runs": tier_b_results,
    }

    OUT_PATH.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"[H4a] Done in {payload['meta']['elapsed_sec']}s. Wrote {OUT_PATH.relative_to(ROOT)}", flush=True)
    print(f"[H4a] Tier A summary (71 runs): {json.dumps(tier_a_summary)}", flush=True)
    print(f"[H4a] Tier A winners (9 runs):  {json.dumps(tier_a_winners_summary)}", flush=True)
    print(f"[H4a] Tier B summary (56 runs): {json.dumps(tier_b_summary)}", flush=True)


if __name__ == "__main__":
    main()
