"""Cycle 8 Uncharted Frontier Probe: n = 51..62 (Beyond Friedman's n <= 50 Table).

Two-pass parallelized optimization across 8 CPU workers with:
1. Zonotope / multi-orientation A2-sheared sector seeds (inspired by n=48 12-direction module),
2. A2 lattice cuts + 3/5/6-fold warps, concentric curved multi-shell seeds (incl. hexagonal n=61),
   Vogel spirals, random disk starts, and full Pass-2 neighbor cross-seeding (n+-1, n+-2),
3. Distinct E(2) equal-diameter twin/polytype detection (sqSum & unit-triangle graph),
4. Chebyshev joint-independent pocket-inradius verification for every rattler/passenger,
5. 90-digit mpmath Newton + Krawczyk local-minimiser certification on every stressed core.
"""
from __future__ import annotations

import json
import math
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

from pocket_inradius import analyze_pockets
from probe_n9_20 import (
    a2_lattice_points,
    analyze_tensegrity,
    basin_hop_refine,
    cluster_e2_classes,
    e2_distance_signature,
    normalize_unit_sep,
    pair_indices,
    regular_ring,
    stage1_smooth,
    stage2_polish_slsqp,
)
from probe_n21_40 import inactive_gaps

TARGET_NS: list[int] = list(range(51, 63))

SHELL_PRESETS: dict[int, list[tuple[int, ...]]] = {
    51: [(1, 6, 12, 18, 14), (3, 9, 15, 24), (3, 9, 16, 23), (4, 10, 16, 21), (1, 7, 13, 18, 12), (2, 8, 14, 18, 9)],
    52: [(1, 6, 12, 18, 15), (4, 10, 16, 22), (3, 9, 15, 25), (1, 6, 13, 18, 14), (3, 9, 16, 24), (2, 8, 15, 27)],
    53: [(1, 6, 12, 18, 16), (3, 9, 15, 26), (4, 10, 16, 23), (5, 11, 16, 21), (1, 7, 13, 19, 13), (2, 8, 14, 19, 10)],
    54: [(1, 6, 12, 18, 17), (3, 9, 15, 21, 6), (6, 12, 18, 18), (4, 10, 16, 24), (3, 9, 16, 26), (1, 6, 13, 19, 15)],
    55: [(1, 6, 12, 18, 18), (1, 6, 12, 18, 12, 6), (3, 9, 15, 21, 7), (4, 10, 16, 25), (5, 11, 17, 22), (1, 7, 14, 19, 14)],
    56: [(1, 6, 12, 18, 19), (2, 8, 14, 20, 12), (3, 9, 15, 21, 8), (4, 10, 16, 26), (1, 6, 13, 19, 17), (5, 11, 17, 23)],
    57: [(1, 6, 12, 18, 20), (3, 9, 15, 21, 9), (1, 6, 12, 19, 19), (4, 10, 16, 21, 6), (3, 9, 16, 20, 9), (5, 11, 17, 24)],
    58: [(1, 6, 12, 18, 21), (1, 6, 12, 19, 20), (3, 9, 15, 21, 10), (4, 10, 16, 22, 6), (2, 8, 14, 20, 14), (1, 7, 13, 19, 18)],
    59: [(1, 6, 12, 18, 22), (1, 6, 12, 19, 21), (3, 9, 15, 21, 11), (4, 10, 16, 22, 7), (5, 11, 17, 20, 6), (2, 8, 15, 20, 14)],
    60: [(1, 6, 12, 18, 23), (3, 9, 15, 21, 12), (6, 12, 18, 24), (4, 10, 16, 22, 8), (1, 6, 13, 19, 21), (2, 8, 14, 20, 16)],
    61: [(1, 6, 12, 18, 24), (1, 6, 12, 19, 23), (1, 6, 12, 18, 18, 6), (3, 9, 15, 21, 13), (4, 10, 16, 22, 9), (1, 7, 13, 19, 21)],
    62: [(1, 6, 12, 18, 25), (1, 6, 12, 18, 24, 1), (2, 8, 14, 20, 18), (3, 9, 15, 21, 14), (4, 10, 16, 22, 10), (1, 6, 13, 19, 23)],
}


def load_base_optima() -> dict[int, np.ndarray]:
    res_dir = Path(__file__).parent / "results"
    known: dict[int, np.ndarray] = {}
    c6 = res_dir / "cycle06_probe_n43_50.json"
    if c6.exists():
        data = json.loads(c6.read_text())
        for k, v in data.get("results", {}).items():
            if "best_coords" in v:
                known[int(k)] = np.array(v["best_coords"], dtype=np.float64)
    return known


def make_zonotope_sector_seeds(n: int, rng: np.random.Generator) -> list[tuple[str, np.ndarray]]:
    """Build multi-orientation A2 + rotated-A2 zonotopal / sector-sheared seeds."""
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(max(7.5, 1.30 * math.sqrt(n)))

    # (a) Core-shell relative rotation: inner r < r_cut from A2, outer r >= r_cut rotated by theta
    for shift_tag, sh in [("v", np.array([0.0, 0.0])), ("t", np.array([0.5, math.sqrt(3.0) / 6.0])), ("e", np.array([0.5, 0.0]))]:
        shifted = lat - sh
        r_all = np.linalg.norm(shifted, axis=1)
        order = np.argsort(r_all)
        P0 = shifted[order[:n]].copy()
        r0 = np.linalg.norm(P0, axis=1)
        r_med = float(np.median(r0))
        for deg in (12.0, 17.15, 22.0, 30.0):
            th = math.radians(deg)
            R = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
            P = P0.copy()
            outer_mask = r0 > 0.88 * r_med
            P[outer_mask] = P[outer_mask] @ R.T
            seeds.append((f"zono_coreshell_{shift_tag}_{deg:.0f}", P + rng.normal(0.0, 0.025, size=P.shape)))

    # (b) 3-sector & 6-sector C3/C6 rotated A2 wedges (direct generalization of n=48 twins!)
    for m_sec in (3, 6):
        sec_w = 2.0 * math.pi / m_sec
        sh = np.array([0.5, math.sqrt(3.0) / 6.0]) if m_sec == 3 else np.array([0.0, 0.0])
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P0 = shifted[order[:n]].copy()
        ang = np.arctan2(P0[:, 1], P0[:, 0]) % (2.0 * math.pi)
        r0 = np.linalg.norm(P0, axis=1)
        for deg in (14.0, 17.15, 21.0):
            th = math.radians(deg)
            P = P0.copy()
            for idx_pt in range(n):
                if r0[idx_pt] < 1.1:
                    continue
                sec_id = int(ang[idx_pt] // sec_w)
                sign = 1.0 if (sec_id % 2 == 0) else -1.0
                a = sign * th * (r0[idx_pt] / float(np.max(r0)))
                ca, sa = math.cos(a), math.sin(a)
                x, y = P[idx_pt]
                P[idx_pt] = [ca * x - sa * y, sa * x + ca * y]
            seeds.append((f"zono_wedge{m_sec}_{deg:.0f}", P + rng.normal(0.0, 0.02, size=P.shape)))

    # (c) Projected 12-direction A2 + R(theta)A2 + R(-theta)A2 Voronoi-greedy point selection
    for deg in (15.0, 17.15, 20.0):
        th = math.radians(deg)
        c, s = math.cos(th), math.sin(th)
        R1 = np.array([[c, -s], [s, c]])
        R2 = np.array([[c, s], [-s, c]])
        cand = np.vstack([lat, lat @ R1.T, lat @ R2.T])
        # Sort by norm and greedily pick n points separated by >= 0.92
        ord_c = np.argsort(np.sum(cand * cand, axis=1))
        chosen: list[np.ndarray] = []
        for idx_c in ord_c:
            pt = cand[idx_c]
            if not chosen or all(float(np.linalg.norm(pt - q)) >= 0.92 for q in chosen):
                chosen.append(pt)
                if len(chosen) == n:
                    break
        if len(chosen) == n:
            P = np.array(chosen, dtype=np.float64)
            seeds.append((f"zono_12dir_{deg:.0f}", P + rng.normal(0.0, 0.02, size=P.shape)))

    return seeds


def build_seeds_cycle8(
    n: int,
    rng: np.random.Generator,
    known: dict[int, np.ndarray],
    n_random: int,
) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    lat = a2_lattice_points(max(7.5, 1.25 * math.sqrt(n)))

    # 1. A2 lattice cuts & warps
    shifts = [
        np.array([0.0, 0.0]),
        np.array([0.5, 0.0]),
        np.array([0.5, math.sqrt(3.0) / 6.0]),
        np.array([0.25, math.sqrt(3.0) / 12.0]),
        np.array([0.33, 0.19]),
        np.array([0.15, 0.42]),
    ]
    for idx, sh in enumerate(shifts):
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:n]].copy()
        seeds.append((f"a2_cut_{idx}", P))
        seeds.append((f"a2_pert_sm_{idx}", P + rng.normal(0.0, 0.05, size=P.shape)))
        seeds.append((f"a2_pert_md_{idx}", P + rng.normal(0.0, 0.14, size=P.shape)))
        ang = np.arctan2(P[:, 1], P[:, 0])
        r = np.linalg.norm(P, axis=1)
        for m_sym in (3, 5, 6):
            warp = 1.0 + 0.04 * np.cos(m_sym * ang)
            Pw = np.column_stack([r * warp * np.cos(ang), r * warp * np.sin(ang)])
            seeds.append((f"a2_warp{m_sym}_{idx}", Pw + rng.normal(0.0, 0.03, size=P.shape)))

    # 2. Zonotope & multi-orientation A2 seeds
    seeds.extend(make_zonotope_sector_seeds(n, rng))

    # 3. Concentric curved multi-shell seeds
    for s_idx, rings in enumerate(SHELL_PRESETS.get(n, [])):
        if sum(rings) != n:
            continue
        for ph_mode in (0, 1):
            parts = []
            cur_r = 0.0
            for r_i, k in enumerate(rings):
                if k == 1 and r_i == 0:
                    parts.append(np.zeros((1, 2)))
                    cur_r = 0.0
                else:
                    min_r = 1.0 / (2.0 * math.sin(math.pi / k)) if k >= 2 else 0.0
                    cur_r = max(min_r, cur_r + (1.0 if r_i == 1 and rings[0] == 1 else 0.88))
                    ph = (math.pi / k) * (r_i % 2) if ph_mode == 1 else 0.0
                    parts.append(regular_ring(k, cur_r, phase=ph))
            P = np.vstack(parts)
            seeds.append((f"shells_{s_idx}_{ph_mode}", P + rng.normal(0.0, 0.025, size=P.shape)))

    # Exact D6 concentric hexagonal shell for n = 61 (1 + 6 + 12 + 18 + 24)
    if n == 61:
        pts61 = []
        for a in range(-4, 5):
            for b in range(-4, 5):
                if abs(a + b) <= 4:
                    pts61.append([a + 0.5 * b, (math.sqrt(3.0) / 2.0) * b])
        P61 = np.array(pts61, dtype=np.float64)
        assert len(P61) == 61
        seeds.append(("exact_hex61_clean", P61))
        seeds.append(("exact_hex61_pert1", P61 + rng.normal(0.0, 0.02, size=P61.shape)))
        seeds.append(("exact_hex61_pert2", P61 + rng.normal(0.0, 0.08, size=P61.shape)))
        # Radially curved hex61 (pushing corners slightly inward toward circle)
        r61 = np.linalg.norm(P61, axis=1)
        th61 = np.arctan2(P61[:, 1], P61[:, 0])
        for alpha in (0.04, 0.08, 0.12):
            rw = r61 * (1.0 - alpha * (r61 / 4.0) ** 2 * np.cos(6.0 * th61))
            Pw = np.column_stack([rw * np.cos(th61), rw * np.sin(th61)])
            seeds.append((f"hex61_round_{alpha:.2f}", Pw))

    # 4. Vogel sunflower spirals
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.48, 0.51, 0.54, 0.57):
        idx = np.arange(n) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sunflower_{scale:.2f}", P))
        seeds.append((f"sunflower_pert_{scale:.2f}", P + rng.normal(0.0, 0.09, size=P.shape)))

    # 5. Neighbor cross-seeding
    if (n - 1) in known:
        Pprev = known[n - 1]
        rad = float(np.max(np.linalg.norm(Pprev, axis=1)))
        for j in range(20):
            ang = 2.0 * math.pi * j / 20.0 + rng.uniform(-0.08, 0.08)
            r = rng.choice([0.1, 0.45 * rad, 0.78 * rad, 0.98 * rad, 1.06 * rad])
            extra = np.array([[r * math.cos(ang), r * math.sin(ang)]])
            seeds.append((f"from_{n-1}_add_{j}", np.vstack([Pprev + rng.normal(0.0, 0.025, size=Pprev.shape), extra])))
    if (n + 1) in known:
        Pnext = known[n + 1]
        step = max(1, (n + 1) // 22)
        for idx in range(0, n + 1, step):
            Q = np.delete(Pnext, idx, axis=0)
            seeds.append((f"from_{n+1}_del_{idx}", Q + rng.normal(0.0, 0.02, size=Q.shape)))
    if (n - 2) in known:
        Pprev2 = known[n - 2]
        rad = float(np.max(np.linalg.norm(Pprev2, axis=1)))
        for j in range(8):
            angs = rng.uniform(0.0, 2.0 * math.pi, size=2)
            rs = rng.uniform(0.3 * rad, 1.05 * rad, size=2)
            extra = np.column_stack([rs * np.cos(angs), rs * np.sin(angs)])
            seeds.append((f"from_{n-2}_add2_{j}", np.vstack([Pprev2 + rng.normal(0.0, 0.025, size=Pprev2.shape), extra])))
    if (n + 2) in known:
        Pnext2 = known[n + 2]
        for j in range(8):
            drop = rng.choice(n + 2, size=2, replace=False)
            Q = np.delete(Pnext2, drop, axis=0)
            seeds.append((f"from_{n+2}_del2_{j}", Q + rng.normal(0.0, 0.025, size=Q.shape)))

    # 6. Random disk starts
    R_init = 0.53 * math.sqrt(n)
    for j in range(n_random):
        u = rng.uniform(0.0, 1.0, size=n)
        th = rng.uniform(0.0, 2.0 * math.pi, size=n)
        r = R_init * np.sqrt(u)
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"rand_{j}", P))

    return seeds


def unit_triangle_component_sizes(P: np.ndarray, tol: float = 1e-4) -> list[int]:
    """Compute sorted connected-component vertex counts of the unit-distance triangle 2-skeleton."""
    n = len(P)
    iu, ju = pair_indices(n)
    d = np.linalg.norm(P[iu] - P[ju], axis=1)
    adj: dict[int, set[int]] = {i: set() for i in range(n)}
    for idx_e in np.where(np.abs(d - 1.0) <= tol)[0]:
        u, v = int(iu[idx_e]), int(ju[idx_e])
        adj[u].add(v)
        adj[v].add(u)
    tri_adj: dict[int, set[int]] = {i: set() for i in range(n)}
    for u in range(n):
        for v in adj[u]:
            if v <= u:
                continue
            common = adj[u].intersection(adj[v])
            for w in common:
                if w > v:
                    for a, b in ((u, v), (v, w), (u, w)):
                        tri_adj[a].add(b)
                        tri_adj[b].add(a)
    seen: set[int] = set()
    sizes: list[int] = []
    for i in range(n):
        if i in seen or not tri_adj[i]:
            continue
        stack = [i]
        comp = 0
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            comp += 1
            stack.extend(tri_adj[cur] - seen)
        sizes.append(comp)
    sizes.sort()
    return sizes


def sq_sum_invariant(P: np.ndarray) -> float:
    iu, ju = pair_indices(len(P))
    diff = P[iu] - P[ju]
    return float(np.sum(diff * diff))


def certify_core_mpmath(P: np.ndarray, active_tol: float = 1e-5, dps: int = 90) -> dict[str, Any]:
    """90-digit mpmath Newton + Krawczyk certification of the stressed core."""
    mp.mp.dps = dps
    n = len(P)
    P_norm, D_est = normalize_unit_sep(P)
    diag = analyze_tensegrity(P_norm, D_est, active_tol=active_tol)
    rat = set(diag["unstressed_vertices"])
    core_idx = [i for i in range(n) if i not in rat]
    m = len(core_idx)
    if m < 3:
        return {"certified": False, "reason": "core_too_small", "n_core": m}

    Pc = P_norm[core_idx].copy()
    ic, jc = pair_indices(m)
    dc = np.linalg.norm(Pc[ic] - Pc[jc], axis=1)
    struts = [(int(ic[k]), int(jc[k])) for k in np.where(np.abs(dc - 1.0) <= active_tol)[0]]
    cables = [(int(ic[k]), int(jc[k])) for k in np.where(np.abs(dc - D_est) <= active_tol)[0]]

    # Pin gauge: anchor vertex 0 at origin, vertex v_pin (first strut neighbor of 0, or 1) on +x axis
    v_pin = 1
    for a, b in struts:
        if a == 0:
            v_pin = b
            break
    # Shift & rotate Pc so Pc[0] = (0,0) and Pc[v_pin] = (r, 0) with r > 0
    Pc = Pc - Pc[0]
    ang = math.atan2(Pc[v_pin, 1], Pc[v_pin, 0])
    ca, sa = math.cos(-ang), math.sin(-ang)
    R = np.array([[ca, -sa], [sa, ca]])
    Pc = Pc @ R.T

    # Unknown vector x: all (x_i, y_i) except x_0, y_0, y_{v_pin}, plus D^2
    # Total unknowns = 2*m - 2 (variables: 2*m - 3 coordinates + 1 for D^2)
    var_map: list[tuple[int, int]] = []
    for i in range(m):
        if i == 0:
            continue
        var_map.append((i, 0))
        if i != v_pin:
            var_map.append((i, 1))
    n_vars = len(var_map) + 1  # last variable is s = D^2

    all_eqs: list[tuple[str, int, int]] = [("s", a, b) for a, b in struts] + [("c", a, b) for a, b in cables]
    if len(all_eqs) < n_vars:
        return {
            "certified": False,
            "reason": f"underdetermined_eqs={len(all_eqs)}_vars={n_vars}",
            "n_core": m,
            "n_struts": len(struts),
            "n_cables": len(cables),
        }

    # Build float Jacobian to pick an invertible n_vars x n_vars basis via column-pivoted QR on J^T
    J_flt = np.zeros((len(all_eqs), n_vars), dtype=np.float64)
    coord_to_col = {pair: idx for idx, pair in enumerate(var_map)}
    for r_idx, (kind, a, b) in enumerate(all_eqs):
        dx = Pc[a, 0] - Pc[b, 0]
        dy = Pc[a, 1] - Pc[b, 1]
        for v_id, sgn in ((a, 2.0), (b, -2.0)):
            if (v_id, 0) in coord_to_col:
                J_flt[r_idx, coord_to_col[(v_id, 0)]] += sgn * dx
            if (v_id, 1) in coord_to_col:
                J_flt[r_idx, coord_to_col[(v_id, 1)]] += sgn * dy
        if kind == "c":
            J_flt[r_idx, n_vars - 1] = -1.0

    _, R_qr, piv = qr(J_flt.T, pivoting=True)
    rank_est = int(np.sum(np.abs(np.diag(R_qr)) > 1e-8))
    if rank_est < n_vars:
        return {
            "certified": False,
            "reason": f"rank_deficient_{rank_est}_lt_{n_vars}",
            "n_core": m,
            "n_struts": len(struts),
            "n_cables": len(cables),
        }
    basis_rows = [int(piv[k]) for k in range(n_vars)]
    extra_rows = [int(piv[k]) for k in range(n_vars, len(all_eqs))]

    # Initialize mpmath vector x0
    x = mp.matrix([mp.mpf(float(Pc[i, c_id])) for (i, c_id) in var_map] + [mp.mpf(float(D_est * D_est))])

    def unpack(xv: Any) -> tuple[list[tuple[Any, Any]], Any]:
        pts = [(mp.mpf(0), mp.mpf(0)) for _ in range(m)]
        xs = [mp.mpf(0)] * m
        ys = [mp.mpf(0)] * m
        for col, (i, c_id) in enumerate(var_map):
            if c_id == 0:
                xs[i] = xv[col]
            else:
                ys[i] = xv[col]
        for i in range(m):
            pts[i] = (xs[i], ys[i])
        return pts, xv[n_vars - 1]

    def eval_FJ(xv: Any, rows: list[int]) -> tuple[Any, Any]:
        pts, s_val = unpack(xv)
        F = mp.matrix(len(rows), 1)
        J = mp.zeros(len(rows), n_vars)
        for loc_r, r_idx in enumerate(rows):
            kind, a, b = all_eqs[r_idx]
            dx = pts[a][0] - pts[b][0]
            dy = pts[a][1] - pts[b][1]
            dist2 = dx * dx + dy * dy
            F[loc_r] = (dist2 - mp.mpf(1)) if kind == "s" else (dist2 - s_val)
            for v_id, sgn in ((a, mp.mpf(2)), (b, mp.mpf(-2))):
                if (v_id, 0) in coord_to_col:
                    J[loc_r, coord_to_col[(v_id, 0)]] += sgn * dx
                if (v_id, 1) in coord_to_col:
                    J[loc_r, coord_to_col[(v_id, 1)]] += sgn * dy
            if kind == "c":
                J[loc_r, n_vars - 1] = mp.mpf(-1)
        return F, J

    # Newton-Raphson iterations
    for _ in range(10):
        F, J = eval_FJ(x, basis_rows)
        res_inf = max(abs(F[i]) for i in range(n_vars))
        if res_inf < mp.mpf("1e-78"):
            break
        try:
            dx = mp.lu_solve(J, -F)
        except Exception as exc:
            return {"certified": False, "reason": f"lu_fail:{exc}", "n_core": m}
        x = x + dx

    F, J = eval_FJ(x, basis_rows)
    res_inf = max(abs(F[i]) for i in range(n_vars))
    try:
        J_inv = J ** (-1)
    except Exception as exc:
        return {"certified": False, "reason": f"inv_fail:{exc}", "n_core": m}

    # Exact Krawczyk contraction test in L_inf norm:
    # Each equation is quadratic with Hessian entries in {-2, 0, +2}, and for any row k:
    # ||grad f_k(x + h) - grad f_k(x)||_1 = sum_j |sum_l H_{k,j,l} h_l| <= 16 * ||h||_inf
    # (at most 4 coordinate vars appear in (x_a - x_b)^2 + (y_a - y_b)^2, each derivative changes by <= 4 * ||h||_inf -> row L1 norm <= 16 * ||h||_inf)
    # Therefore ||I - J_inv * J(y)||_inf <= ||J_inv||_inf * 16 * r
    J_inv_inf = max(sum(abs(J_inv[i, j]) for j in range(n_vars)) for i in range(n_vars))
    eta = max(abs((J_inv * F)[i]) for i in range(n_vars))
    r_box = max(mp.mpf("2") * eta, mp.mpf("1e-65"))
    kappa = J_inv_inf * mp.mpf(16) * r_box
    krawczyk_ok = bool(eta + kappa * r_box < r_box and kappa < mp.mpf("0.5"))

    # Check overdetermined extra active equations (if any)
    max_extra_res = mp.mpf(0)
    if extra_rows:
        F_ex, _ = eval_FJ(x, extra_rows)
        max_extra_res = max(abs(F_ex[i]) for i in range(len(extra_rows)))

    # Check inactive gaps in high precision
    pts_hp, s_hp = unpack(x)
    active_set = {(min(a, b), max(a, b)) for _, a, b in all_eqs}
    min_inact_strut_gap = mp.mpf("1e9")
    min_inact_cable_gap = mp.mpf("1e9")
    for i in range(m):
        for j in range(i + 1, m):
            if (i, j) in active_set:
                continue
            dx = pts_hp[i][0] - pts_hp[j][0]
            dy = pts_hp[i][1] - pts_hp[j][1]
            d2 = dx * dx + dy * dy
            if d2 - mp.mpf(1) < min_inact_strut_gap:
                min_inact_strut_gap = d2 - mp.mpf(1)
            if s_hp - d2 < min_inact_cable_gap:
                min_inact_cable_gap = s_hp - d2

    # Exact LP strict self-stress margin t* on the stressed core (R_core^T w = 0, w >= t, sum w = 1)
    # Using exact high-precision coordinates rounded to float64 for LP, checking cable/strut signs
    pts_flt = np.array([[float(pt[0]), float(pt[1])] for pt in pts_hp], dtype=np.float64)
    n_eq = len(all_eqs)
    R_core = np.zeros((n_eq, 2 * m), dtype=np.float64)
    for r_idx, (kind, a, b) in enumerate(all_eqs):
        diff = pts_flt[a] - pts_flt[b]
        sgn = -1.0 if kind == "s" else 1.0  # strut compression (-), cable tension (+)
        R_core[r_idx, 2 * a : 2 * a + 2] = sgn * diff
        R_core[r_idx, 2 * b : 2 * b + 2] = -sgn * diff
    # Variables: [w_0, ..., w_{n_eq-1}, t]; maximize t -> minimize -t
    c_lp = np.zeros(n_eq + 1, dtype=np.float64)
    c_lp[-1] = -1.0
    A_eq_lp = np.zeros((2 * m + 1, n_eq + 1), dtype=np.float64)
    A_eq_lp[: 2 * m, :n_eq] = R_core.T
    A_eq_lp[2 * m, :n_eq] = 1.0
    b_eq_lp = np.zeros(2 * m + 1, dtype=np.float64)
    b_eq_lp[2 * m] = 1.0
    # -w_k + t <= 0 for all k
    A_ub_lp = np.zeros((n_eq, n_eq + 1), dtype=np.float64)
    A_ub_lp[:, :n_eq] = -np.eye(n_eq)
    A_ub_lp[:, -1] = 1.0
    b_ub_lp = np.zeros(n_eq, dtype=np.float64)
    bounds_lp = [(0.0, None)] * n_eq + [(0.0, None)]
    res_lp = linprog(c_lp, A_ub=A_ub_lp, b_ub=b_ub_lp, A_eq=A_eq_lp, b_eq=b_eq_lp, bounds=bounds_lp, method="highs")
    t_star = float(res_lp.x[-1]) if (res_lp.success and res_lp.x is not None) else 0.0
    # Also check strict stress exists on at least one cable (and max-support stress covers all core vertices)
    n_cables_core = len(cables)
    cable_stress_sum = float(np.sum(res_lp.x[len(struts) : n_eq])) if (res_lp.success and res_lp.x is not None) else 0.0

    certified = bool(
        krawczyk_ok
        and max_extra_res < mp.mpf("1e-60")
        and min_inact_strut_gap > mp.mpf("1e-6")
        and min_inact_cable_gap > mp.mpf("1e-6")
        and t_star > 1e-7
        and cable_stress_sum > 1e-6
    )

    return {
        "certified": certified,
        "n_core": m,
        "n_vars": n_vars,
        "n_active_core": len(all_eqs),
        "n_struts_core": len(struts),
        "n_cables_core": n_cables_core,
        "overdetermined_by": len(extra_rows),
        "D2_hp_40": mp.nstr(s_hp, 40),
        "D_hp_40": mp.nstr(mp.sqrt(s_hp), 40),
        "basis_res_inf": float(res_inf),
        "extra_res_inf": float(max_extra_res),
        "J_inv_inf": float(J_inv_inf),
        "krawczyk_radius": float(r_box),
        "krawczyk_kappa": float(kappa),
        "min_core_inact_strut_d2_gap": float(min_inact_strut_gap),
        "min_core_inact_cable_d2_gap": float(min_inact_cable_gap),
        "t_star_core": t_star,
        "cable_stress_sum": cable_stress_sum,
    }


def solve_one_n(args: tuple[int, int, dict[int, np.ndarray], int, int, int, int]) -> tuple[int, dict[str, Any]]:
    n, seed_int, known, n_random, n_pol, n_hops, pass_id = args
    t0 = time.time()
    rng = np.random.default_rng(seed_int)
    iu, ju = pair_indices(n)

    seeds = build_seeds_cycle8(n, rng, known, n_random=n_random)
    # In Pass 2, also include Pass-1 best directly + small perturbations!
    if n in known:
        P_cur = known[n]
        seeds.insert(0, (f"prev_best_p{pass_id}", P_cur))
        for j in range(6):
            seeds.insert(1, (f"prev_best_pert_{j}", P_cur + rng.normal(0.0, 0.015 * (j + 1), size=P_cur.shape)))

    pool: list[tuple[float, str, np.ndarray]] = []
    for name, P_seed in seeds:
        P1 = stage1_smooth(P_seed, iu, ju)
        _, D1 = normalize_unit_sep(P1)
        pool.append((D1, name, P1))

    pool.sort(key=lambda t: t[0])
    to_pol: list[tuple[str, np.ndarray]] = []
    seen_sigs: list[np.ndarray] = []
    for D1, name, P1 in pool:
        sig = e2_distance_signature(P1)
        if len(to_pol) < n_pol and all(float(np.max(np.abs(sig - s))) > 1.5e-3 for s in seen_sigs):
            to_pol.append((name, P1))
            seen_sigs.append(sig)
        if len(to_pol) >= n_pol:
            break

    polished: list[tuple[np.ndarray, float]] = []
    best_P: np.ndarray | None = None
    best_D = float("inf")
    best_seed = ""

    for name, P1 in to_pol:
        P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=650)
        polished.append((P2, D2))
        if D2 < best_D:
            best_D, best_P, best_seed = D2, P2, name

    assert best_P is not None
    polished_sorted = sorted(polished, key=lambda t: t[1])
    top_basins: list[tuple[np.ndarray, float]] = []
    top_sigs: list[np.ndarray] = []
    for Pcand, Dcand in polished_sorted:
        sig = e2_distance_signature(Pcand)
        if all(float(np.max(np.abs(sig - s))) > 2e-3 for s in top_sigs):
            top_basins.append((Pcand, Dcand))
            top_sigs.append(sig)
        if len(top_basins) >= 4:
            break

    for b_idx, (Pb, Db) in enumerate(top_basins):
        hops_here = n_hops if b_idx == 0 else max(10, n_hops // 2)
        Ph, Dh, hopped = basin_hop_refine(Pb, Db, iu, ju, rng, n_hops=hops_here)
        polished.extend(hopped)
        if Dh < best_D:
            best_D, best_P, best_seed = Dh, Ph, f"{best_seed}+hop{b_idx}"

    best_P, best_D, _ = stage2_polish_slsqp(best_P, iu, ju, maxiter=900)
    polished.append((best_P, best_D))

    diag = analyze_tensegrity(best_P, best_D, active_tol=1e-6)
    min_s_gap, min_c_gap = inactive_gaps(best_P, best_D, active_tol=1e-6)

    # Cluster near-optimal E(2) classes (within 1e-4 of best_D) and re-polish top distinct candidates
    clusters_tight = cluster_e2_classes(polished, best_D, diam_tol=1e-6, sig_tol=2e-4)
    clusters_near = cluster_e2_classes(polished, best_D, diam_tol=2e-4, sig_tol=5e-4)
    near_summary: list[dict[str, Any]] = []
    twin_candidates: list[dict[str, Any]] = []
    for idx_c, cl in enumerate(clusters_near[:5]):
        Pc_rep, Dc_rep, cnt = cl["P"], cl["D"], cl["count"]
        Pc_pol, Dc_pol, _ = stage2_polish_slsqp(Pc_rep, iu, ju, maxiter=700)
        if Dc_pol < best_D - 1e-10:
            best_D, best_P, best_seed = Dc_pol, Pc_pol, f"cluster_rep_{idx_c}"
            diag = analyze_tensegrity(best_P, best_D, active_tol=1e-6)
            min_s_gap, min_c_gap = inactive_gaps(best_P, best_D, active_tol=1e-6)
        dc_info = analyze_tensegrity(Pc_pol, Dc_pol, active_tol=1e-6)
        entry = {
            "D2": Dc_pol * Dc_pol,
            "delta_D2": Dc_pol * Dc_pol - best_D * best_D,
            "sqSum": sq_sum_invariant(Pc_pol),
            "n_rat": len(dc_info["unstressed_vertices"]),
            "n_struts": dc_info["n_struts"],
            "n_cables": dc_info["n_cables"],
            "rank": dc_info["rank"],
            "target_rank": dc_info["target_rank"],
            "tri_comps": unit_triangle_component_sizes(Pc_pol),
            "count": cnt,
            "coords": Pc_pol.tolist(),
        }
        near_summary.append(entry)
        if abs(Dc_pol * Dc_pol - best_D * best_D) < 1e-6:
            twin_candidates.append(entry)

    # De-duplicate twin candidates by E(2) signature after re-polishing
    dedup_twins: list[dict[str, Any]] = []
    twin_sigs: list[np.ndarray] = []
    for tc in sorted(twin_candidates, key=lambda e: e["D2"]):
        sig = e2_distance_signature(np.array(tc["coords"], dtype=np.float64))
        if all(float(np.max(np.abs(sig - s))) > 1e-3 for s in twin_sigs):
            dedup_twins.append(tc)
            twin_sigs.append(sig)

    c_n = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * n) - best_D
    elapsed = time.time() - t0

    return n, {
        "best_seed": best_seed,
        "D_best": best_D,
        "D2_best": best_D * best_D,
        "c_n": c_n,
        "sqSum": sq_sum_invariant(best_P),
        "tri_comps": unit_triangle_component_sizes(best_P),
        "inactive_strut_gap": min_s_gap,
        "inactive_cable_gap": min_c_gap,
        "diagnostics": diag,
        "n_e2_clusters_tight": len(clusters_tight),
        "n_dedup_equal_D2_candidates": len(dedup_twins),
        "equal_D2_candidates": dedup_twins,
        "near_clusters_summary": [{k: v for k, v in e.items() if k != "coords"} for e in near_summary],
        "best_coords": best_P.tolist(),
        "elapsed_sec": round(elapsed, 2),
    }


def run_pass(
    pass_id: int,
    known: dict[int, np.ndarray],
    n_random: int,
    n_pol: int,
    n_hops: int,
    seed_offset: int,
) -> dict[int, dict[str, Any]]:
    print(f"\n=== PASS {pass_id}: n = 51..62 (n_random={n_random}, n_pol={n_pol}, n_hops={n_hops}) ===", flush=True)
    results: dict[int, dict[str, Any]] = {}
    tasks = [(n, seed_offset + 1009 * n, known, n_random, n_pol, n_hops, pass_id) for n in TARGET_NS]
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(solve_one_n, t): t[0] for t in tasks}
        for fut in as_completed(futs):
            n_val, rec = fut.result()
            results[n_val] = rec
            d = rec["diagnostics"]
            n_rat = len(d["unstressed_vertices"])
            print(
                f"  [P{pass_id}] n={n_val:>2} | D^2={rec['D2_best']:10.6f} | c_n={rec['c_n']:.4f} | "
                f"rat={n_rat:>2} | rank={d['rank']:>3}/{d['target_rank']:>3} | "
                f"s={d['n_struts']:>3} c={d['n_cables']:>2} | "
                f"twins={rec['n_dedup_equal_D2_candidates']} | tri={d['n_unit_triangles']:>2} | "
                f"{rec['elapsed_sec']:5.1f}s | {rec['best_seed']}",
                flush=True,
            )
    return results


def main() -> None:
    t_all = time.time()
    known = load_base_optima()

    # Pass 1: Broad discovery across n = 51..62
    res1 = run_pass(pass_id=1, known=known, n_random=14, n_pol=12, n_hops=14, seed_offset=20260801)
    for n, rec in res1.items():
        known[n] = np.array(rec["best_coords"], dtype=np.float64)
    p1_path = Path(__file__).parent / "results" / "cycle08_probe_n51_62_pass1.json"
    p1_path.write_text(json.dumps({str(k): v for k, v in res1.items()}, indent=2))

    # Pass 2: Full cross-seeded refinement across all neighbors n+-1, n+-2
    res2 = run_pass(pass_id=2, known=known, n_random=8, n_pol=14, n_hops=18, seed_offset=20260899)

    # Merge best of Pass 1 and Pass 2
    final_res: dict[int, dict[str, Any]] = {}
    for n in TARGET_NS:
        r1, r2 = res1[n], res2[n]
        chosen = r2 if r2["D2_best"] <= r1["D2_best"] + 1e-11 else r1
        # Combine any distinct equal-D2 twins found across Pass 1 and Pass 2!
        cand_list = list(chosen.get("equal_D2_candidates", []))
        for other in (r1, r2):
            for tc in other.get("equal_D2_candidates", []):
                if abs(tc["D2"] - chosen["D2_best"]) < 1e-6:
                    cand_list.append(tc)
        dedup: list[dict[str, Any]] = []
        sigs: list[np.ndarray] = []
        for tc in sorted(cand_list, key=lambda e: e["D2"]):
            sig = e2_distance_signature(np.array(tc["coords"], dtype=np.float64))
            if all(float(np.max(np.abs(sig - s))) > 1e-3 for s in sigs):
                dedup.append(tc)
                sigs.append(sig)
        chosen["equal_D2_candidates"] = dedup
        chosen["n_dedup_equal_D2_candidates"] = len(dedup)
        final_res[n] = chosen

    # Stage 3: Pocket-inradius verification + 90-digit mpmath Krawczyk certification
    print("\n=== STAGE 3: 90-DIGIT KRAWCZYK CERTIFICATION & CHEBYSHEV POCKET INRADIUS AUDIT ===", flush=True)
    print(
        f"{'n':>2} | {'D^2 (12dp)':>16} | {'c_n':>6} | {'rat':>3} | {'cert':>4} | {'over':>4} | "
        f"{'res_inf':>9} | {'min_rho_j':>10} | {'twins':>5} | {'tri_comps'}"
    )
    print("-" * 112)

    out_payload: dict[str, Any] = {"meta": {"range": [51, 62], "dps": 90}, "results": {}}
    n_rat_pos = 0
    n_cert_ok = 0

    for n in TARGET_NS:
        rec = final_res[n]
        P = np.array(rec["best_coords"], dtype=np.float64)
        pock = analyze_pockets(n, P)
        cert = certify_core_mpmath(P, active_tol=1e-5, dps=90)
        rec["pocket_audit"] = pock
        rec["krawczyk_90dp"] = cert

        # Also certify any secondary equal-D2 twins!
        twin_certs = []
        if len(rec["equal_D2_candidates"]) >= 2:
            for tc in rec["equal_D2_candidates"]:
                P_tc = np.array(tc["coords"], dtype=np.float64)
                twin_certs.append({
                    "sqSum": tc["sqSum"],
                    "n_rat": tc["n_rat"],
                    "tri_comps": tc["tri_comps"],
                    "krawczyk_90dp": certify_core_mpmath(P_tc, active_tol=1e-5, dps=90),
                    "pocket_audit": analyze_pockets(n, P_tc),
                })
        rec["twin_certifications"] = twin_certs

        if pock["n_rat"] > 0:
            n_rat_pos += 1
            min_rho_j = min(p["rho_joint_independent"] for p in pock["pockets"])
            rho_str = f"{min_rho_j:10.3e}"
        else:
            rho_str = "   RIGID  "
        if cert.get("certified"):
            n_cert_ok += 1

        d2_disp = cert.get("D2_hp_40", f"{rec['D2_best']:.12f}")[:16]
        print(
            f"{n:>2} | {d2_disp:>16} | {rec['c_n']:>6.4f} | {pock['n_rat']:>3} | "
            f"{'PASS' if cert.get('certified') else 'FAIL':>4} | {cert.get('overdetermined_by', -1):>4} | "
            f"{cert.get('basis_res_inf', float('nan')):>9.2e} | {rho_str} | "
            f"{rec['n_dedup_equal_D2_candidates']:>5} | {rec['tri_comps']}",
            flush=True,
        )
        out_payload["results"][str(n)] = rec

    out_payload["meta"]["elapsed_sec"] = round(time.time() - t_all, 2)
    out_payload["meta"]["n_rat_pos"] = n_rat_pos
    out_payload["meta"]["n_cert_ok"] = n_cert_ok
    out_path = Path(__file__).parent / "results" / "cycle08_probe_n51_62.json"
    out_path.write_text(json.dumps(out_payload, indent=2))
    print(
        f"\nSaved {out_path} | total={out_payload['meta']['elapsed_sec']}s | "
        f"rattlers={n_rat_pos}/{len(TARGET_NS)} ({100*n_rat_pos/len(TARGET_NS):.1f}%) | "
        f"Krawczyk-certified={n_cert_ok}/{len(TARGET_NS)}",
        flush=True,
    )


if __name__ == "__main__":
    main()
