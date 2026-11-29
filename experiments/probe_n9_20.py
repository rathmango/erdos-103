"""Cycle 2 Diagnostic Computational & Tensegrity Probe for Erdős Problem #103 (n = 7..20).

Implements Sharpened Option C from docs/debates/cycle01_abduction_debate.md:
1. Fast vectorized L-BFGS-B smooth minimax exploration (random + structured seeds)
   followed by exact active-set SLSQP polish with analytic Jacobians (< 1e-13 residual).
2. Tensegrity rigidity matrix rank vs. 2n - 3, Farkas maximum-support equilibrium
   stress LP (measuring |supp(omega)| vs. n to test H5), and first-order flex LP.
3. Explicit nonlinear continuum release certifier (strict feasibility + sqSum shift).
4. Full E(2) congruence clustering (modding out reflections via sorted pairwise distances).
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.spatial import ConvexHull


# ---------------------------------------------------------------------------
# Basic geometry & E(2) invariants
# ---------------------------------------------------------------------------

def pair_indices(n: int) -> tuple[np.ndarray, np.ndarray]:
    return np.triu_indices(n, k=1)


def pairwise_dists(P: np.ndarray) -> np.ndarray:
    diff = P[:, None, :] - P[None, :, :]
    d2 = np.sum(diff * diff, axis=-1)
    iu, ju = pair_indices(len(P))
    return np.sqrt(np.maximum(d2[iu, ju], 0.0))


def normalize_unit_sep(P: np.ndarray) -> tuple[np.ndarray, float]:
    """Scale P so min pairwise distance is identically 1.0, return (P_norm, diam)."""
    P = P - np.mean(P, axis=0)
    d = pairwise_dists(P)
    dmin = float(np.min(d))
    if dmin <= 0:
        return P, float("inf")
    Pn = P / dmin
    dn = pairwise_dists(Pn)
    return Pn, float(np.max(dn))


def unordered_sqsum(P: np.ndarray) -> float:
    d = pairwise_dists(P)
    return float(np.sum(d * d))


def e2_distance_signature(P: np.ndarray) -> np.ndarray:
    """Sorted pairwise distances: invariant under full E(2) (rotations + reflections)."""
    return np.sort(pairwise_dists(P))


# ---------------------------------------------------------------------------
# Structured geometric seeds (A2 lattice, Fodor 1+6+12, rings, Reuleaux, etc.)
# ---------------------------------------------------------------------------

def regular_ring(k: int, R: float, phase: float = 0.0) -> np.ndarray:
    if k == 0:
        return np.zeros((0, 2))
    ang = 2.0 * math.pi * np.arange(k) / k + phase
    return np.column_stack([R * np.cos(ang), R * np.sin(ang)])


def a2_lattice_points(radius_bound: float = 6.0) -> np.ndarray:
    pts = []
    e1 = np.array([1.0, 0.0])
    e2 = np.array([0.5, math.sqrt(3.0) / 2.0])
    m = int(math.ceil(radius_bound * 1.5)) + 2
    for i in range(-m, m + 1):
        for j in range(-m, m + 1):
            p = i * e1 + j * e2
            if np.linalg.norm(p) <= radius_bound:
                pts.append(p)
    return np.array(pts)


def fodor_n19_seed() -> np.ndarray:
    """Fodor (1999) 1 + 6 + 12 curved configuration with exact diameter sqrt(6) + sqrt(2)."""
    R12 = 1.0 / (2.0 * math.sin(math.pi / 12.0))  # (sqrt(6)+sqrt(2))/2
    p0 = np.zeros((1, 2))
    p1 = regular_ring(6, 1.0, phase=0.0)
    ang12 = np.array([math.radians(60.0 * k + s) for k in range(6) for s in (-15.0, 15.0)])
    p2 = np.column_stack([R12 * np.cos(ang12), R12 * np.sin(ang12)])
    return np.vstack([p0, p1, p2])


def generate_seeds(n: int, rng: np.random.Generator, n_random: int, prev_best: np.ndarray | None = None) -> list[tuple[str, np.ndarray]]:
    seeds: list[tuple[str, np.ndarray]] = []
    # 1. A2 lattice disk cuts with various center shifts (origin, edge midpoint, triangle center, random)
    lat = a2_lattice_points(max(4.0, 1.2 * math.sqrt(n)))
    shifts = [
        np.array([0.0, 0.0]),
        np.array([0.5, 0.0]),
        np.array([0.5, math.sqrt(3.0) / 6.0]),
        np.array([0.25, math.sqrt(3.0) / 12.0]),
        np.array([0.33, 0.19]),
        np.array([0.15, 0.41]),
    ]
    for idx, sh in enumerate(shifts):
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:n]].copy()
        seeds.append((f"a2_cut_{idx}", P))
        # Perturbed A2 cut (breaks flat hexagonal symmetry)
        seeds.append((f"a2_pert_{idx}", P + rng.normal(0, 0.08, size=P.shape)))

    # 2. Concentric ring decompositions: outer k + inner (n - k)
    est_R = 0.52 * math.sqrt(n)
    for k_out in range(max(3, int(round(2.5 * math.sqrt(n)))), min(n, int(round(4.0 * math.sqrt(n))) + 2) + 1):
        R_out = max(est_R, 1.0 / (2.0 * math.sin(math.pi / k_out)))
        outer = regular_ring(k_out, R_out)
        rem = n - k_out
        if rem == 0:
            seeds.append((f"ring_{k_out}", outer))
        elif rem == 1:
            seeds.append((f"ring_{k_out}_1", np.vstack([outer, [[0.0, 0.0]]])))
        elif rem <= 7:
            R_in = 0.0 if rem == 1 else max(0.55, 1.0 / (2.0 * math.sin(math.pi / rem)))
            for ph in (0.0, math.pi / k_out):
                inner = regular_ring(rem, R_in, phase=ph)
                seeds.append((f"ring_{k_out}_{rem}_{ph:.2f}", np.vstack([outer, inner])))
        else:
            # 3-shell guess: 1 + mid + out
            k_mid = rem - 1
            R_mid = max(1.0, 1.0 / (2.0 * math.sin(math.pi / k_mid)))
            for ph in (0.0, math.pi / k_out):
                P = np.vstack([[[0.0, 0.0]], regular_ring(k_mid, R_mid), regular_ring(k_out, max(R_out, R_mid + 0.92), phase=ph)])
                seeds.append((f"ring3_1_{k_mid}_{k_out}_{ph:.2f}", P))

    # 3. Special crucial seeds for n = 19, 20 (Fodor 1+6+12 and perturbations)
    if n == 19:
        f19 = fodor_n19_seed()
        seeds.append(("fodor_19_exact", f19))
        for j in range(12):
            # Odd/Reinhardt-type harmonic perturbations (m=3, 5, 7) + random noise
            ang = np.arctan2(f19[:, 1], f19[:, 0])
            r = np.linalg.norm(f19, axis=1)
            m = [3, 5, 7, 3, 5, 7][j % 6]
            eps = 0.05 if j < 6 else 0.14
            dr = eps * np.cos(m * ang + 0.3 * j) * (r > 0.5)
            pert = f19 + np.column_stack([dr * np.cos(ang), dr * np.sin(ang)]) + rng.normal(0, 0.04, size=f19.shape)
            seeds.append((f"fodor_19_reinhardt_{j}", pert))
    if n == 20:
        f19 = fodor_n19_seed()
        for j in range(10):
            # Insert a 20th point near center / mid-ring / boundary
            ang = rng.uniform(0, 2 * math.pi)
            rad = rng.choice([0.15, 0.8, 1.45, 2.0])
            extra = np.array([[rad * math.cos(ang), rad * math.sin(ang)]])
            seeds.append((f"fodor19_plus1_{j}", np.vstack([f19 + rng.normal(0, 0.05, size=f19.shape), extra])))

    # 4. Cascade from previous n-1 best optimum
    if prev_best is not None and len(prev_best) == n - 1:
        rad_prev = float(np.max(np.linalg.norm(prev_best, axis=1)))
        for j in range(12):
            ang = 2.0 * math.pi * j / 12.0 + rng.uniform(-0.1, 0.1)
            r = rng.choice([0.05, 0.5 * rad_prev, rad_prev * 0.95, rad_prev * 1.05])
            extra = np.array([[r * math.cos(ang), r * math.sin(ang)]])
            seeds.append((f"cascade_{j}", np.vstack([prev_best + rng.normal(0, 0.03, size=prev_best.shape), extra])))

    # 5. Random disk starts
    R_init = 0.55 * math.sqrt(n)
    for j in range(n_random):
        u = rng.uniform(0.0, 1.0, size=n)
        th = rng.uniform(0.0, 2.0 * math.pi, size=n)
        r = R_init * np.sqrt(u)
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"rand_{j}", P))

    return seeds


# ---------------------------------------------------------------------------
# Stage 1: Fast vectorized L-BFGS-B smooth minimax exploration
# ---------------------------------------------------------------------------

def stage1_smooth(P0: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> np.ndarray:
    n = len(P0)
    x = P0.astype(np.float64).ravel().copy()

    # Continuation schedule on log-sum-exp sharpness beta and separation penalty mu
    schedule = [
        (8.0, 150.0, 120),
        (30.0, 1500.0, 150),
        (120.0, 15000.0, 200),
    ]
    for beta, mu, maxiter in schedule:
        def fun_and_grad(vec: np.ndarray) -> tuple[float, np.ndarray]:
            P = vec.reshape(n, 2)
            diff = P[iu] - P[ju]  # (m, 2)
            d2 = np.sum(diff * diff, axis=1)  # (m,)

            # Soft-max of d2: (1/beta) log sum exp(beta * d2)
            d2_max = float(np.max(d2))
            ex = np.exp(beta * (d2 - d2_max))
            s_ex = float(np.sum(ex))
            f_max = d2_max + math.log(s_ex) / beta
            w_max = ex / s_ex  # d(f_max)/d(d2)

            # Separation penalty: mu * sum max(0, 1 - d2)^2
            viol = np.maximum(0.0, 1.0 - d2)
            f_pen = mu * float(np.sum(viol * viol))
            w_pen = -2.0 * mu * viol  # d(f_pen)/d(d2)

            w = 2.0 * (w_max + w_pen)  # d(f)/d(diff) = 2 * w_d2 * diff
            g_pairs = w[:, None] * diff
            G = np.zeros((n, 2), dtype=np.float64)
            np.add.at(G, iu, g_pairs)
            np.add.at(G, ju, -g_pairs)
            return f_max + f_pen, G.ravel()

        res = minimize(fun_and_grad, x, method="L-BFGS-B", jac=True, options={"maxiter": maxiter, "ftol": 1e-12, "gtol": 1e-8})
        x = res.x

    P, _ = normalize_unit_sep(x.reshape(n, 2))
    return P


# ---------------------------------------------------------------------------
# Stage 2: Exact SLSQP minimax polish with analytic Jacobian (gauge-fixed)
# ---------------------------------------------------------------------------

def gauge_fix(P: np.ndarray) -> np.ndarray:
    """Translate p0 -> (0,0) and rotate so p1 lies on positive x-axis."""
    P = P - P[0]
    v = P[1]
    ang = math.atan2(v[1], v[0])
    c, s = math.cos(-ang), math.sin(-ang)
    R = np.array([[c, -s], [s, c]])
    Q = P @ R.T
    Q[0] = 0.0
    Q[1, 1] = 0.0
    return Q


def unpack_gauge(z: np.ndarray, n: int) -> tuple[np.ndarray, float]:
    """z = [x1, x2, y2, ..., x_{n-1}, y_{n-1}, s] of length 2n - 2."""
    P = np.zeros((n, 2), dtype=np.float64)
    P[1, 0] = z[0]
    P[2:, :] = z[1:-1].reshape(n - 2, 2)
    return P, float(z[-1])


def pack_gauge(P: np.ndarray, s: float) -> np.ndarray:
    Q = gauge_fix(P)
    return np.concatenate([[Q[1, 0]], Q[2:, :].ravel(), [s]])


def stage2_polish_slsqp(P0: np.ndarray, iu: np.ndarray, ju: np.ndarray, maxiter: int = 400) -> tuple[np.ndarray, float, bool]:
    n = len(P0)
    m = len(iu)
    P0n, D0 = normalize_unit_sep(P0)
    z0 = pack_gauge(P0n, D0 * D0)
    dim = len(z0)  # 2n - 2

    # Mapping from (vertex i, coord c) -> index in z (or -1 if gauge-fixed)
    idx_map = np.full((n, 2), -1, dtype=np.int64)
    idx_map[1, 0] = 0
    for i in range(2, n):
        idx_map[i, 0] = 1 + 2 * (i - 2)
        idx_map[i, 1] = 2 + 2 * (i - 2)

    def obj(z: np.ndarray) -> float:
        return float(z[-1])

    def obj_jac(z: np.ndarray) -> np.ndarray:
        g = np.zeros(dim, dtype=np.float64)
        g[-1] = 1.0
        return g

    # Constraints:
    # c1: d2 - 1 >= 0  (m rows)
    # c2: s - d2 >= 0  (m rows)
    def cons_fun(z: np.ndarray) -> np.ndarray:
        P, s = unpack_gauge(z, n)
        diff = P[iu] - P[ju]
        d2 = np.sum(diff * diff, axis=1)
        return np.concatenate([d2 - 1.0, s - d2])

    def cons_jac(z: np.ndarray) -> np.ndarray:
        P, _ = unpack_gauge(z, n)
        diff = P[iu] - P[ju]
        J1 = np.zeros((m, dim), dtype=np.float64)
        rows = np.arange(m)
        for c in (0, 1):
            ci = idx_map[iu, c]
            cj = idx_map[ju, c]
            mi = ci >= 0
            mj = cj >= 0
            J1[rows[mi], ci[mi]] += 2.0 * diff[mi, c]
            J1[rows[mj], cj[mj]] -= 2.0 * diff[mj, c]
        J2 = -J1
        J2[:, -1] = 1.0
        return np.vstack([J1, J2])

    # Run SLSQP twice (second pass tightened) for < 1e-13 precision
    z = z0
    ok = False
    for tol in (1e-12, 1e-15):
        res = minimize(
            obj, z, method="SLSQP", jac=obj_jac,
            constraints=[{"type": "ineq", "fun": cons_fun, "jac": cons_jac}],
            options={"maxiter": maxiter, "ftol": tol},
        )
        z = res.x
        ok = bool(res.success)

    P, _ = unpack_gauge(z, n)
    P_norm, D_exact = normalize_unit_sep(P)
    return P_norm, D_exact, ok


# ---------------------------------------------------------------------------
# Diagnostics: Active sets, Hull, Tensegrity Stress LP, Flex LP, Continuum Certifier
# ---------------------------------------------------------------------------

def build_rigidity_matrix(P: np.ndarray, struts: list[tuple[int, int]], cables: list[tuple[int, int]]) -> np.ndarray:
    """Rows for struts (+diff) and cables (-diff). Equilibrium stress: R^T w = 0, w >= 0.
    First-order feasible velocity: R v >= 0 (non-contracting struts, non-expanding cables)."""
    n = len(P)
    m = len(struts) + len(cables)
    R = np.zeros((m, 2 * n), dtype=np.float64)
    row = 0
    for i, j in struts:
        e = P[i] - P[j]
        R[row, 2 * i : 2 * i + 2] = e
        R[row, 2 * j : 2 * j + 2] = -e
        row += 1
    for i, j in cables:
        e = P[i] - P[j]
        R[row, 2 * i : 2 * i + 2] = -e
        R[row, 2 * j : 2 * j + 2] = e
        row += 1
    return R


def trivial_motion_basis(P: np.ndarray) -> np.ndarray:
    """Orthonormal basis (3 x 2n) of planar rigid-body velocities (tx, ty, rot)."""
    n = len(P)
    B = np.zeros((3, 2 * n), dtype=np.float64)
    B[0, 0::2] = 1.0
    B[1, 1::2] = 1.0
    B[2, 0::2] = -P[:, 1]
    B[2, 1::2] = P[:, 0]
    # QR orthonormalize
    Q, _ = np.linalg.qr(B.T)
    return Q.T  # (3, 2n)


def analyze_tensegrity(P: np.ndarray, D: float, active_tol: float = 1e-6) -> dict[str, Any]:
    n = len(P)
    iu, ju = pair_indices(n)
    d = pairwise_dists(P)
    struts = [(int(iu[k]), int(ju[k])) for k in range(len(d)) if d[k] <= 1.0 + active_tol]
    cables = [(int(iu[k]), int(ju[k])) for k in range(len(d)) if d[k] >= D - active_tol]
    members = struts + cables
    m = len(members)

    # Convex hull & diametral partners of hull vertices
    hull = ConvexHull(P)
    hull_verts = set(int(v) for v in hull.vertices)
    cable_verts = set()
    for i, j in cables:
        cable_verts.add(i)
        cable_verts.add(j)
    hull_without_diam = sorted(hull_verts - cable_verts)

    R = build_rigidity_matrix(P, struts, cables)
    svals = np.linalg.svd(R, compute_uv=False) if m > 0 else np.array([])
    rank = int(np.sum(svals > 1e-7)) if len(svals) > 0 else 0
    target_rank = 2 * n - 3

    # Farkas LP: find MAXIMUM-SUPPORT equilibrium stress w >= 0, R^T w = 0.
    # For each member k, maximize w_k subject to R^T w = 0, w >= 0, sum(w) <= 1.
    w_sum = np.zeros(m, dtype=np.float64)
    stress_member_flags = [False] * m
    if m > 0:
        A_eq = R.T  # (2n, m)
        b_eq = np.zeros(2 * n, dtype=np.float64)
        A_ub = np.ones((1, m), dtype=np.float64)
        b_ub = np.array([1.0], dtype=np.float64)
        bounds = [(0.0, 1.0)] * m
        for k in range(m):
            c = np.zeros(m, dtype=np.float64)
            c[k] = -1.0
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            if res.success and res.x is not None and res.x[k] > 1e-6:
                stress_member_flags[k] = True
                w_sum += res.x

    stressed_members = [members[k] for k in range(m) if stress_member_flags[k]]
    stressed_struts = [members[k] for k in range(len(struts)) if stress_member_flags[k]]
    stressed_cables = [members[k] for k in range(len(struts), m) if stress_member_flags[k]]
    stressed_verts = set()
    for i, j in stressed_members:
        stressed_verts.add(i)
        stressed_verts.add(j)
    unstressed_verts = sorted(set(range(n)) - stressed_verts)

    # First-order flex test: is there v orthogonal to rigid motions with R v >= 0 and ||v||_inf = 1?
    # Specifically check both strict gain (R v >= eps) and nontrivial non-strict flex (e.g., max |v_coord|).
    B_triv = trivial_motion_basis(P)
    flex_vectors: list[np.ndarray] = []
    # Check nullspace of R (exact infinitesimal mechanisms keeping active constraints stationary)
    if m > 0:
        _, S, Vt = np.linalg.svd(R, full_matrices=True)
        null_dim = 2 * n - rank
        if null_dim > 3:
            V_null = Vt[rank:, :]  # (null_dim, 2n)
            # Project out trivial rigid motions
            V_proj = V_null - (V_null @ B_triv.T) @ B_triv
            for row_v in V_proj:
                nv = np.linalg.norm(row_v)
                if nv > 1e-6:
                    flex_vectors.append(row_v / nv)

    # Also test unilateral first-order flex (R v >= 0, B_triv v = 0, v != 0) via random objective LPs
    rng_lp = np.random.default_rng(1030 + n)
    unilateral_flex_found = False
    for _ in range(16):
        c_dir = rng_lp.normal(size=2 * n)
        res_f = linprog(
            c_dir,
            A_ub=-R if m > 0 else None,
            b_ub=np.zeros(m) if m > 0 else None,
            A_eq=B_triv,
            b_eq=np.zeros(3),
            bounds=[(-1.0, 1.0)] * (2 * n),
            method="highs",
        )
        if res_f.success and res_f.x is not None and np.linalg.norm(res_f.x) > 1e-4:
            # Verify R v >= -1e-9
            if m == 0 or float(np.min(R @ res_f.x)) >= -1e-9:
                unilateral_flex_found = True
                flex_vectors.append(res_f.x / np.linalg.norm(res_f.x))
                break

    # Nonlinear continuum release certifier:
    # Try moving unstressed vertices or moving along flex_vectors to get a strictly feasible X'
    # with min_d >= 1.0, max_d <= D + 1e-13 (actually <= D after exact check!), and |sqSum' - sqSum| > 1e-6.
    base_sqsum = unordered_sqsum(P)
    continuum_cert: dict[str, Any] = {"certified": False}

    # Test A: Single unstressed vertex perturbation (exact rattler check!)
    for v_idx in unstressed_verts:
        for ang_deg in range(0, 360, 15):
            ang = math.radians(ang_deg)
            u = np.array([math.cos(ang), math.sin(ang)])
            for step in (1e-2, 3e-3, 1e-3, 3e-4, 1e-4):
                Q = P.copy()
                Q[v_idx] += step * u
                dq = pairwise_dists(Q)
                if float(np.min(dq)) >= 1.0 - 1e-15 and float(np.max(dq)) <= D + 1e-15:
                    # Rescale strictly if min slightly below 1 (by <1e-15)
                    Qn, Dn = normalize_unit_sep(Q)
                    if Dn <= D + 1e-14:
                        sq_diff = abs(unordered_sqsum(Qn) - base_sqsum)
                        if sq_diff > 1e-6:
                            continuum_cert = {
                                "certified": True,
                                "mechanism": "single_vertex_rattler",
                                "vertex": v_idx,
                                "step": step,
                                "angle_deg": ang_deg,
                                "D_base": D,
                                "D_perturbed": Dn,
                                "delta_D": Dn - D,
                                "sqSum_base": base_sqsum,
                                "sqSum_perturbed": unordered_sqsum(Qn),
                                "delta_sqSum": sq_diff,
                            }
                            break
            if continuum_cert["certified"]:
                break
        if continuum_cert["certified"]:
            break

    # Test B: Multi-vertex flex vector perturbation (if Test A did not certify)
    if not continuum_cert["certified"] and flex_vectors:
        for fv in flex_vectors:
            V = fv.reshape(n, 2)
            for sign in (1.0, -1.0):
                for step in (1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5):
                    Q = P + (sign * step) * V
                    Qn, Dn = normalize_unit_sep(Q)
                    if Dn <= D + 1e-13:
                        sq_diff = abs(unordered_sqsum(Qn) - base_sqsum)
                        if sq_diff > 1e-6:
                            continuum_cert = {
                                "certified": True,
                                "mechanism": "collective_flex",
                                "step": sign * step,
                                "D_base": D,
                                "D_perturbed": Dn,
                                "delta_D": Dn - D,
                                "sqSum_base": base_sqsum,
                                "sqSum_perturbed": unordered_sqsum(Qn),
                                "delta_sqSum": sq_diff,
                            }
                            break
                if continuum_cert["certified"]:
                    break
            if continuum_cert["certified"]:
                break

    # Check if every vertex has unit degree (in active struts)
    unit_deg = [0] * n
    for i, j in struts:
        unit_deg[i] += 1
        unit_deg[j] += 1

    # Check if any unit equilateral triangle exists (Erdős #99 diagnostic!)
    adj = [set() for _ in range(n)]
    for i, j in struts:
        adj[i].add(j)
        adj[j].add(i)
    n_unit_triangles = 0
    for i in range(n):
        for j in adj[i]:
            if j > i:
                for k in adj[i].intersection(adj[j]):
                    if k > j:
                        n_unit_triangles += 1

    return {
        "n": n,
        "D": D,
        "D_sq": D * D,
        "sqSum_unordered": base_sqsum,
        "n_struts": len(struts),
        "n_cables": len(cables),
        "rank": rank,
        "target_rank": target_rank,
        "rank_deficient": rank < target_rank,
        "n_stressed_struts": len(stressed_struts),
        "n_stressed_cables": len(stressed_cables),
        "n_stressed_vertices": len(stressed_verts),
        "unstressed_vertices": unstressed_verts,
        "n_rattlers_or_passengers": len(unstressed_verts),
        "hull_size": len(hull_verts),
        "hull_without_diam_partner": hull_without_diam,
        "unilateral_flex_found": unilateral_flex_found,
        "continuum_cert": continuum_cert,
        "n_unit_triangles": n_unit_triangles,
        "min_unit_deg": min(unit_deg),
        "max_unit_deg": max(unit_deg),
    }


# ---------------------------------------------------------------------------
# Basin-hopping refinement around the best found configuration
# ---------------------------------------------------------------------------

def basin_hop_refine(P_best: np.ndarray, D_best: float, iu: np.ndarray, ju: np.ndarray, rng: np.random.Generator, n_hops: int) -> tuple[np.ndarray, float, list[tuple[np.ndarray, float]]]:
    """Perturb P_best repeatedly to search for strictly lower D or distinct equal-D basins."""
    collected: list[tuple[np.ndarray, float]] = [(P_best, D_best)]
    cur_P, cur_D = P_best.copy(), D_best
    for h in range(n_hops):
        sigma = 0.08 if h % 3 == 0 else (0.18 if h % 3 == 1 else 0.35)
        P_kick = cur_P + rng.normal(0.0, sigma, size=cur_P.shape)
        P1 = stage1_smooth(P_kick, iu, ju)
        P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=450)
        collected.append((P2, D2))
        if D2 < cur_D - 1e-10:
            cur_P, cur_D = P2, D2
    return cur_P, cur_D, collected


def cluster_e2_classes(candidates: list[tuple[np.ndarray, float]], D_best: float, diam_tol: float = 1e-7, sig_tol: float = 1e-4) -> list[dict[str, Any]]:
    """Cluster all candidates within diam_tol of D_best by full E(2) sorted distance signature."""
    near_opt = [(P, D) for P, D in candidates if D <= D_best + diam_tol]
    near_opt.sort(key=lambda t: t[1])
    clusters: list[dict[str, Any]] = []
    for P, D in near_opt:
        sig = e2_distance_signature(P)
        matched = False
        for cl in clusters:
            if float(np.max(np.abs(sig - cl["sig"]))) <= sig_tol:
                cl["count"] += 1
                if D < cl["D"]:
                    cl["D"] = D
                    cl["P"] = P
                    cl["sig"] = sig
                matched = True
                break
        if not matched:
            clusters.append({"P": P, "D": D, "sig": sig, "count": 1})
    return clusters


# ---------------------------------------------------------------------------
# Main driver for n = 7..20
# ---------------------------------------------------------------------------

def run_probe() -> None:
    t_start = time.time()
    rng = np.random.default_rng(20261130)
    out_dir = Path(__file__).parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Effort schedule: extra starts & hops on crucial calibration/test n (9, 10, 16, 19, 20)
    crucial = {9, 10, 16, 19, 20}
    summary: dict[str, Any] = {"run_timestamp": time.strftime("%Y-%m-%d %H:%M:%S"), "results": {}}

    prev_best: np.ndarray | None = None
    print(f"{'n':>2} | {'D_best':>14} | {'D^2':>13} | {'str':>3} | {'cab':>3} | {'rk/2n-3':>7} | {'supp/n':>6} | {'h_nol':>5} | {'flex':>4} | {'cert':>4} | {'cls':>3} | {'tri':>3} | {'sec':>5}")
    print("-" * 116)

    for n in range(7, 21):
        t0 = time.time()
        iu, ju = pair_indices(n)
        n_random = 160 if n in crucial else 90
        n_polish_top = 45 if n in crucial else 28
        n_hops = 35 if n in crucial else 15

        seeds = generate_seeds(n, rng, n_random=n_random, prev_best=prev_best)
        stage1_pool: list[tuple[float, str, np.ndarray]] = []
        for name, P_seed in seeds:
            P1 = stage1_smooth(P_seed, iu, ju)
            _, D1 = normalize_unit_sep(P1)
            stage1_pool.append((D1, name, P1))

        stage1_pool.sort(key=lambda t: t[0])

        # Select top distinct Stage 1 candidates + always keep named special seeds (like fodor_19_exact)
        to_polish: list[tuple[str, np.ndarray]] = []
        seen_sigs: list[np.ndarray] = []
        for D1, name, P1 in stage1_pool:
            if name in ("fodor_19_exact",) or len(to_polish) < n_polish_top:
                sig = e2_distance_signature(P1)
                if name == "fodor_19_exact" or all(float(np.max(np.abs(sig - s))) > 1e-3 for s in seen_sigs):
                    to_polish.append((name, P1))
                    seen_sigs.append(sig)
            if len(to_polish) >= n_polish_top + 10:
                break

        polished: list[tuple[np.ndarray, float]] = []
        best_P: np.ndarray | None = None
        best_D = float("inf")
        best_seed = ""

        for name, P1 in to_polish:
            P2, D2, _ = stage2_polish_slsqp(P1, iu, ju, maxiter=450)
            polished.append((P2, D2))
            if D2 < best_D:
                best_D = D2
                best_P = P2
                best_seed = name

        assert best_P is not None
        # Basin-hop refinement around best_P
        best_P, best_D, hopped = basin_hop_refine(best_P, best_D, iu, ju, rng, n_hops=n_hops)
        polished.extend(hopped)

        # Also directly polish Fodor 19 exact seed untouched for reference at n = 19
        extra_notes: dict[str, Any] = {}
        if n == 19:
            f19_exact, f19_D = normalize_unit_sep(fodor_n19_seed())
            extra_notes["fodor_19_exact_D"] = f19_D
            extra_notes["fodor_19_exact_tensegrity"] = analyze_tensegrity(f19_exact, f19_D)
            extra_notes["beat_fodor_19"] = bool(best_D < f19_D - 1e-9)
            extra_notes["delta_vs_fodor_19"] = best_D - f19_D

        if n == 16:
            ae_D = math.sqrt(12.889266112)
            extra_notes["alphaevolve_2025_D"] = ae_D
            extra_notes["alphaevolve_2025_D_sq"] = 12.889266112
            extra_notes["delta_vs_alphaevolve"] = best_D - ae_D

        clusters = cluster_e2_classes(polished, best_D, diam_tol=1e-7, sig_tol=1e-4)
        diag = analyze_tensegrity(best_P, best_D)

        # If multiple distinct E(2) clusters exist at D_best, analyze top 5 clusters too
        cluster_summaries = []
        for idx_c, cl in enumerate(clusters[:5]):
            d_cl = analyze_tensegrity(cl["P"], cl["D"])
            cluster_summaries.append({
                "cluster_id": idx_c,
                "hits": cl["count"],
                "D": cl["D"],
                "D_sq": cl["D"] ** 2,
                "sqSum_unordered": d_cl["sqSum_unordered"],
                "n_struts": d_cl["n_struts"],
                "n_cables": d_cl["n_cables"],
                "rank": d_cl["rank"],
                "n_stressed_vertices": d_cl["n_stressed_vertices"],
                "continuum_certified": d_cl["continuum_cert"]["certified"],
                "coords": cl["P"].tolist(),
            })

        elapsed = time.time() - t0
        prev_best = best_P

        print(
            f"{n:>2} | {best_D:>14.10f} | {best_D**2:>13.9f} | "
            f"{diag['n_struts']:>3} | {diag['n_cables']:>3} | "
            f"{diag['rank']:>2}/{diag['target_rank']:<4} | "
            f"{diag['n_stressed_vertices']:>2}/{n:<3} | "
            f"{len(diag['hull_without_diam_partner']):>5} | "
            f"{'Y' if diag['unilateral_flex_found'] else 'N':>4} | "
            f"{'Y' if diag['continuum_cert']['certified'] else 'N':>4} | "
            f"{len(clusters):>3} | {diag['n_unit_triangles']:>3} | {elapsed:>5.1f}"
        )

        summary["results"][str(n)] = {
            "best_seed": best_seed,
            "diagnostics": diag,
            "n_e2_clusters_near_opt": len(clusters),
            "top_clusters": cluster_summaries,
            "best_coords": best_P.tolist(),
            "extra_notes": extra_notes,
            "elapsed_sec": round(elapsed, 2),
        }

    summary["total_elapsed_sec"] = round(time.time() - t_start, 2)
    out_path = out_dir / "cycle02_probe_n9_20.json"
    out_path.write_text(json.dumps(summary, indent=2))
    print(f"\nSaved full Cycle 2 probe data to {out_path} in {summary['total_elapsed_sec']}s.")


if __name__ == "__main__":
    run_probe()
