"""Cycle 14 Phase 1 Gates 1B, 1C, and P1 Numerical Verification Suite.

Three crisp diagnostic tests before committing to Cycle 14 Lean formalization:
  1. P1 Verification (Unconditional Global Tensegrity Self-Stress, 2x2 Virial Tensor,
     and Stiemke Strictly-Positive Pinned-Interior Stress on saved optima n = 7, 10, 43, 48, 56, 61, 127).
  2. Gate 1B (Paradigm P3 — Erdos #99 <-> #103 Adversarial Triangle-Free Polycrystal Test):
     Tests 1-grain, 3-grain, and 6-grain sheared-rhombus polycrystals (and random seeds) at
     n = 19, 37, 61, 127 under strict triangle-freeness (min 3rd side of unit cherries >= 1 + delta),
     checking both diameter vs D_Thue(n), pinned rigidity (ker Phi_I), and unpinned global shear stability.
  3. Gate 1C (Paradigm P5 / [U5] — Odd-Reuleaux + u_deg(E)=3 + 5<=u_deg(I)<=6 Realizability):
     Tests both exact geometric construction and constrained nonlinear feasibility across
     m in {7, 9, 11} and |Y| in [10, 26] for tightened Plateau collapse conditions.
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

from probe_n9_20 import normalize_unit_sep, pair_indices

THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
RESULTS_PATH = Path("experiments/results/cycle14_gates_p1_bc.json")


def exact_n7() -> np.ndarray:
    pts = [[0.0, 0.0]]
    for k in range(6):
        th = k * math.pi / 3.0
        pts.append([math.cos(th), math.sin(th)])
    return np.array(pts, dtype=np.float64)


def verify_p1_on_config(name: str, P: np.ndarray, tol: float = 1e-6) -> dict[str, Any]:
    """Verify P1.2 (unconditional global stress + 2x2 virial tensor) and P1.3 (Stiemke pinned-I)."""
    n = len(P)
    P, D = normalize_unit_sep(P)
    iu, ju = pair_indices(n)
    diff = P[iu] - P[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])
    struts = np.nonzero(d <= 1.0 + tol)[0]
    cables = np.nonzero(d >= D - tol)[0]
    ns, nc = len(struts), len(cables)

    # Build global equilibrium matrix M * [s; c] = 0 with sum(c) = 1, s >= 0, c >= 0
    # Node p equation: sum_{q in N1(p)} s_{pq}(p - q) - sum_{q in ND(p)} c_{pq}(p - q) = 0
    A_eq = np.zeros((2 * n + 1, ns + nc), dtype=np.float64)
    for k, idx in enumerate(struts):
        i, j = int(iu[idx]), int(ju[idx])
        v = P[i] - P[j]
        A_eq[2 * i : 2 * i + 2, k] += v
        A_eq[2 * j : 2 * j + 2, k] -= v
    for k, idx in enumerate(cables):
        i, j = int(iu[idx]), int(ju[idx])
        v = P[i] - P[j]
        A_eq[2 * i : 2 * i + 2, ns + k] -= v
        A_eq[2 * j : 2 * j + 2, ns + k] += v
    A_eq[2 * n, ns:] = 1.0
    b_eq = np.zeros(2 * n + 1, dtype=np.float64)
    b_eq[2 * n] = 1.0

    # Solve feasibility LP with HiGHS (maximize sum of slack or zero objective)
    res = linprog(np.zeros(ns + nc), A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    p12_ok = bool(res.success)
    virial_scalar_err = None
    virial_tensor_err = None
    force_res = None
    if p12_ok:
        w = res.x
        s_vec, c_vec = w[:ns], w[ns:]
        force_res = float(np.max(np.abs(A_eq[: 2 * n] @ w)))
        virial_scalar_err = float(abs(np.sum(s_vec) - D * D))
        T_s = np.zeros((2, 2), dtype=np.float64)
        for k, idx in enumerate(struts):
            v = P[iu[idx]] - P[ju[idx]]
            T_s += s_vec[k] * np.outer(v, v)
        T_c = np.zeros((2, 2), dtype=np.float64)
        for k, idx in enumerate(cables):
            v = P[iu[idx]] - P[ju[idx]]
            T_c += c_vec[k] * np.outer(v, v)
        virial_tensor_err = float(np.linalg.norm(T_s - T_c, ord="fro"))

    # P1.3: Pinned interior Maxwell & Stiemke strictly-positive stress on S = I
    hull = ConvexHull(P)
    ext_set = set(hull.vertices.tolist())
    I_list = sorted(i for i in range(n) if i not in ext_set)
    I_idx_map = {v: pos for pos, v in enumerate(I_list)}
    inc_struts = [idx for idx in struts if (int(iu[idx]) in I_idx_map or int(ju[idx]) in I_idx_map)]
    ni = len(I_list)
    ne_inc = len(inc_struts)

    Phi = np.zeros((ne_inc, 2 * ni), dtype=np.float64)
    for row, idx in enumerate(inc_struts):
        i, j = int(iu[idx]), int(ju[idx])
        v = P[i] - P[j]
        if i in I_idx_map:
            pi = I_idx_map[i]
            Phi[row, 2 * pi : 2 * pi + 2] += v
        if j in I_idx_map:
            pj = I_idx_map[j]
            Phi[row, 2 * pj : 2 * pj + 2] -= v

    if ni > 0 and ne_inc > 0:
        sv = np.linalg.svd(Phi, compute_uv=False)
        rank_I = int(np.sum(sv > 1e-7))
        nullity_I = 2 * ni - rank_I
        # Stiemke LP: maximize t s.t. Phi^T lam = 0, sum(lam) = 1, lam_e - t >= 0
        c_lp = np.zeros(ne_inc + 1)
        c_lp[-1] = -1.0
        A_eq_s = np.zeros((2 * ni + 1, ne_inc + 1))
        A_eq_s[: 2 * ni, :ne_inc] = Phi.T
        A_eq_s[2 * ni, :ne_inc] = 1.0
        b_eq_s = np.zeros(2 * ni + 1)
        b_eq_s[2 * ni] = 1.0
        A_ub_s = np.zeros((ne_inc, ne_inc + 1))
        for r in range(ne_inc):
            A_ub_s[r, r] = -1.0
            A_ub_s[r, -1] = 1.0
        b_ub_s = np.zeros(ne_inc)
        bounds_s = [(0.0, None)] * ne_inc + [(0.0, 1.0)]
        r_st = linprog(c_lp, A_ub=A_ub_s, b_ub=b_ub_s, A_eq=A_eq_s, b_eq=b_eq_s, bounds=bounds_s, method="highs")
        stiemke_t = float(r_st.x[-1]) if r_st.success else 0.0
    else:
        rank_I, nullity_I, stiemke_t = 0, 0, 0.0

    return {
        "name": name,
        "n": n,
        "D": D,
        "n_struts": ns,
        "n_cables": nc,
        "p12_lp_feasible": p12_ok,
        "p12_force_res": force_res,
        "p12_virial_scalar_err": virial_scalar_err,
        "p12_virial_tensor_2x2_err": virial_tensor_err,
        "n_ext": len(ext_set),
        "n_int": ni,
        "n_inc_struts_I": ne_inc,
        "maxwell_excess_I": ne_inc - (2 * ni + 1) if ni > 0 else None,
        "nullity_Phi_I": nullity_I,
        "stiemke_min_lambda": stiemke_t,
    }


def make_sheared_rhombic_disk(n: int, angle_deg: float, shift: tuple[float, float] = (0.0, 0.0)) -> np.ndarray:
    """Single-grain sheared rhombic lattice disk (basis angle > 60 deg -> 100% triangle-free!)."""
    th = math.radians(angle_deg)
    e1 = np.array([1.0, 0.0])
    e2 = np.array([math.cos(th), math.sin(th)])
    R = int(math.ceil(math.sqrt(n) * 1.5)) + 4
    pts = []
    sh = np.array(shift)
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            p = a * e1 + b * e2 - sh
            pts.append(p)
    arr = np.array(pts, dtype=np.float64)
    idx = np.argsort(np.sum(arr * arr, axis=1))[:n]
    return arr[idx].copy()


def make_3grain_sheared_rhombic(n: int, alpha_deg: float) -> np.ndarray:
    """3-sector polycrystal of sheared rhombi (acute angle 60+alpha, obtuse 120-alpha):
    3 obtuse sectors of 120-alpha meet at origin leaving 3*alpha seam gaps (triangle-free!)."""
    th = math.radians(60.0 + alpha_deg)
    obt = math.radians(120.0 - alpha_deg)
    # In each sector k=0,1,2, span angles [k*120, k*120 + (120 - alpha)] using unit vectors u_k, v_k at angle obt!
    # Wait: a rhombus generated by u, v at angle 120-alpha has short diagonal 2 sin((60+alpha)/2) > 1!
    R = int(math.ceil(math.sqrt(n) * 1.3)) + 4
    pts = [[0.0, 0.0]]
    for k in range(3):
        base = math.radians(120.0 * k)
        u = np.array([math.cos(base), math.sin(base)])
        v = np.array([math.cos(base + obt), math.sin(base + obt)])
        for a in range(0, R + 1):
            for b in range(0, R + 1):
                if a == 0 and b == 0:
                    continue
                if a == 0 and k > 0:
                    # keep seam rays separated by alpha_deg (don't collapse)
                    pass
                p = a * u + b * v
                pts.append(p.tolist())
    arr = np.array(pts, dtype=np.float64)
    # Deduplicate points closer than 0.999 by keeping closer to origin first
    order = np.argsort(np.sum(arr * arr, axis=1))
    kept = []
    for i in order:
        p = arr[i]
        if all(np.linalg.norm(p - q) >= 1.0 - 1e-9 for q in kept):
            kept.append(p)
            if len(kept) == n:
                break
    return np.array(kept, dtype=np.float64)


def make_6grain_sheared_rhombic(n: int, alpha_deg: float) -> np.ndarray:
    """6-sector polycrystal of sheared (60+alpha) rhombi pushed radially out to eliminate overlap."""
    th = math.radians(60.0 + alpha_deg)
    # Start each sector at radius r0 so adjacent sectors don't overlap even at 6*(60+alpha) > 360:
    # Actually to avoid overlap with 6 sectors of angle (60+alpha), shift origin outward? No:
    # Two rays diverging at angle (60+alpha) > 60 WILL collide at large R unless sector width is clipped to 60 deg!
    # Clipping each sheared-rhombus sector to polar wedge [k*60, (k+1)*60) creates a 6-grain sheared polycrystal!
    R = int(math.ceil(math.sqrt(n) * 1.5)) + 5
    pts = [[0.0, 0.0]]
    for k in range(6):
        base = math.radians(60.0 * k)
        e1 = np.array([math.cos(base), math.sin(base)])
        e2 = np.array([math.cos(base + th), math.sin(base + th)])
        for a in range(1, R + 1):
            for b in range(0, R + 1):
                p = a * e1 + b * e2
                ang = (math.atan2(p[1], p[0]) - base) % (2.0 * math.pi)
                if 0.0 <= ang < math.radians(60.0) - 1e-6:
                    pts.append(p.tolist())
    arr = np.array(pts, dtype=np.float64)
    order = np.argsort(np.sum(arr * arr, axis=1))
    kept = []
    for i in order:
        p = arr[i]
        if all(np.linalg.norm(p - q) >= 1.0 - 1e-9 for q in kept):
            kept.append(p)
            if len(kept) == n:
                break
    return np.array(kept, dtype=np.float64)


def count_unit_triangles(P: np.ndarray, tol: float = 1e-3) -> tuple[int, float]:
    """Count triangles with max side <= 1 + tol, and return min over all triples of max(d_ij, d_jk, d_ik)."""
    n = len(P)
    Dmat = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2)
    adj = [np.nonzero((Dmat[i] > 1e-9) & (Dmat[i] <= 1.0 + tol))[0] for i in range(n)]
    n_tri = 0
    min_tri_max_side = 999.0
    # Also scan cherries with two sides <= 1 + 0.05 to find closest-to-equilateral triple
    adj_wide = [np.nonzero((Dmat[i] > 1e-9) & (Dmat[i] <= 1.08))[0] for i in range(n)]
    for i in range(n):
        nb = adj[i]
        for a_idx in range(len(nb)):
            j = nb[a_idx]
            if j <= i:
                continue
            for b_idx in range(a_idx + 1, len(nb)):
                k = nb[b_idx]
                if k <= j:
                    continue
                if Dmat[j, k] <= 1.0 + tol:
                    n_tri += 1
        nbw = adj_wide[i]
        for a_idx in range(len(nbw)):
            j = nbw[a_idx]
            for b_idx in range(a_idx + 1, len(nbw)):
                k = nbw[b_idx]
                m3 = max(Dmat[i, j], Dmat[i, k], Dmat[j, k])
                if m3 < min_tri_max_side:
                    min_tri_max_side = float(m3)
    return n_tri, min_tri_max_side


def optimize_triangle_free(P0: np.ndarray, tri_gap: float = 0.005) -> tuple[np.ndarray, float]:
    """Optimize pairwise diameter while strongly penalizing any triangle with max side < 1 + tri_gap."""
    n = len(P0)
    iu, ju = pair_indices(n)
    x = P0.astype(np.float64).ravel().copy()
    target2 = (1.0 + tri_gap) ** 2

    # Smooth minimax diameter + unit separation + triangle-free penalty on near-cherries
    for beta, mu_sep, mu_tri, maxiter in [
        (12.0, 400.0, 600.0, 140),
        (45.0, 4000.0, 6000.0, 180),
        (140.0, 30000.0, 40000.0, 220),
    ]:
        # Refresh candidate near-triangle triples once per stage
        Q0 = x.reshape(n, 2)
        Dmat = np.linalg.norm(Q0[:, None, :] - Q0[None, :, :], axis=2)
        triples = []
        for i in range(n):
            nb = np.nonzero((Dmat[i] > 1e-9) & (Dmat[i] <= 1.28))[0]
            for a_i in range(len(nb)):
                j = nb[a_i]
                if j <= i:
                    continue
                for b_i in range(a_i + 1, len(nb)):
                    k = nb[b_i]
                    if k <= j:
                        continue
                    if Dmat[j, k] <= 1.28:
                        triples.append((i, j, k))
        tri_arr = np.array(triples, dtype=np.int64) if triples else np.zeros((0, 3), dtype=np.int64)

        def fun_and_grad(vec: np.ndarray) -> tuple[float, np.ndarray]:
            Q = vec.reshape(n, 2)
            diff = Q[iu] - Q[ju]
            d2 = np.sum(diff * diff, axis=1)
            mx = float(np.max(d2))
            ex = np.exp(beta * (d2 - mx))
            s_ex = float(np.sum(ex))
            f_max = mx + math.log(s_ex) / beta
            w_max = ex / s_ex

            viol = np.maximum(0.0, 1.0 - d2)
            f_sep = mu_sep * float(np.sum(viol * viol))
            w_sep = -2.0 * mu_sep * viol

            w = 2.0 * (w_max + w_sep)
            G = np.zeros((n, 2), dtype=np.float64)
            gp = w[:, None] * diff
            np.add.at(G, iu, gp)
            np.add.at(G, ju, -gp)

            f_tri = 0.0
            if len(tri_arr) > 0:
                ti, tj, tk = tri_arr[:, 0], tri_arr[:, 1], tri_arr[:, 2]
                d_ij = Q[ti] - Q[tj]
                d_jk = Q[tj] - Q[tk]
                d_ki = Q[tk] - Q[ti]
                s_ij = np.sum(d_ij * d_ij, axis=1)
                s_jk = np.sum(d_jk * d_jk, axis=1)
                s_ki = np.sum(d_ki * d_ki, axis=1)
                # Penalize smooth min(0, max(s_ij, s_jk, s_ki) - target2)^2 -> push largest side >= target2
                # Exact subgradient on argmax side is clean and fast!
                S3 = np.stack([s_ij, s_jk, s_ki], axis=1)
                amax = np.argmax(S3, axis=1)
                smax = S3[np.arange(len(tri_arr)), amax]
                tv = np.maximum(0.0, target2 - smax)
                act = tv > 0.0
                if np.any(act):
                    f_tri = mu_tri * float(np.sum(tv[act] ** 2))
                    coeff = -4.0 * mu_tri * tv
                    m0 = act & (amax == 0)
                    if np.any(m0):
                        g0 = coeff[m0, None] * d_ij[m0]
                        np.add.at(G, ti[m0], g0)
                        np.add.at(G, tj[m0], -g0)
                    m1 = act & (amax == 1)
                    if np.any(m1):
                        g1 = coeff[m1, None] * d_jk[m1]
                        np.add.at(G, tj[m1], g1)
                        np.add.at(G, tk[m1], -g1)
                    m2 = act & (amax == 2)
                    if np.any(m2):
                        g2 = coeff[m2, None] * d_ki[m2]
                        np.add.at(G, tk[m2], g2)
                        np.add.at(G, ti[m2], -g2)
            return f_max + f_sep + f_tri, G.ravel()

        res = minimize(fun_and_grad, x, method="L-BFGS-B", jac=True, options={"maxiter": maxiter, "ftol": 1e-12})
        x = res.x

    Q, D = normalize_unit_sep(x.reshape(n, 2))
    return Q, D


def run_gate_1b() -> dict[str, Any]:
    """Gate 1B: Adversarial triangle-free test for Paradigm P3 (Erdos #99 <-> #103)."""
    print("\n=== GATE 1B: ADVERSARIAL TRIANGLE-FREE POLYCRYSTAL TEST (P3: Erdos #99 <-> #103) ===", flush=True)
    out: dict[str, Any] = {"shear_rhombic_diagnostics": [], "optimized_trifree": []}

    # Part 1: Exact pinned vs unpinned analysis of sheared (60+alpha) rhombic disks (alpha = 0.05 deg, 1 deg)
    for n in (37, 61, 127):
        for alpha in (0.05, 1.0):
            P = make_sheared_rhombic_disk(n, 60.0 + alpha)
            diag = verify_p1_on_config(f"rhombic_n{n}_a{alpha}", P, tol=1e-6)
            ntri, mside = count_unit_triangles(P, tol=1e-4)
            diag["c_n"] = THUE_COEFF * math.sqrt(n) - diag["D"]
            diag["n_tri"] = ntri
            diag["min_tri_max_side"] = mside
            out["shear_rhombic_diagnostics"].append(diag)
            print(
                f"  [pure rhombic] n={n:3d} a={alpha:4.2f}deg | D={diag['D']:.5f} c_n={diag['c_n']:+.4f} "
                f"| tri={ntri} (min3={mside:.5f}) | P1.2_global_eq={diag['p12_lp_feasible']} "
                f"| P1.3_nullI={diag['nullity_Phi_I']} stiemke={diag['stiemke_min_lambda']:.2e} "
                f"maxwell_ex={diag['maxwell_excess_I']}",
                flush=True,
            )

    # Part 2: Optimize 1-grain, 3-grain, 6-grain sheared polycrystals under strict triangle-freeness
    rng = np.random.default_rng(1414)
    for n in (19, 37, 61, 127):
        seeds = [
            ("1grain_61", make_sheared_rhombic_disk(n, 61.0)),
            ("1grain_63", make_sheared_rhombic_disk(n, 63.0)),
            ("1grain_75", make_sheared_rhombic_disk(n, 75.0)),
            ("3grain_1", make_3grain_sheared_rhombic(n, 1.0)),
            ("3grain_3", make_3grain_sheared_rhombic(n, 3.0)),
            ("6grain_1", make_6grain_sheared_rhombic(n, 1.0)),
            ("6grain_3", make_6grain_sheared_rhombic(n, 3.0)),
        ]
        best_entry = None
        for label, P0 in seeds:
            if len(P0) != n:
                continue
            P_opt, D_opt = optimize_triangle_free(P0 + rng.normal(0.0, 0.01, size=P0.shape), tri_gap=0.005)
            ntri, mside = count_unit_triangles(P_opt, tol=1e-3)
            c_n = THUE_COEFF * math.sqrt(n) - D_opt
            # Check active graph & pinned rigidity at tol=1e-3 (soft L-BFGS) and 1e-4
            p1_d = verify_p1_on_config(f"tf_{n}_{label}", P_opt, tol=1e-3)
            entry = {
                "n": n,
                "seed": label,
                "D": D_opt,
                "D_thue": THUE_COEFF * math.sqrt(n),
                "c_n": c_n,
                "ratio_to_thue": D_opt / (THUE_COEFF * math.sqrt(n)),
                "n_tri_tol1e3": ntri,
                "min_tri_max_side": mside,
                "p12_lp_feasible_1e3": p1_d["p12_lp_feasible"],
                "nullity_Phi_I_1e3": p1_d["nullity_Phi_I"],
                "stiemke_1e3": p1_d["stiemke_min_lambda"],
                "n_int": p1_d["n_int"],
                "n_inc_struts_I": p1_d["n_inc_struts_I"],
            }
            if ntri == 0 and (best_entry is None or entry["D"] < best_entry["D"]):
                best_entry = entry
            out["optimized_trifree"].append(entry)
        if best_entry:
            print(
                f"  [BEST tri-free n={n:3d}] seed={best_entry['seed']:10s} | D={best_entry['D']:.5f} "
                f"(Thue={best_entry['D_thue']:.5f}, c_n={best_entry['c_n']:+.4f}, ratio={best_entry['ratio_to_thue']:.5f}) "
                f"| min3={best_entry['min_tri_max_side']:.5f} | nullI={best_entry['nullity_Phi_I_1e3']} "
                f"| stiemke={best_entry['stiemke_1e3']:.2e} | P1.2={best_entry['p12_lp_feasible_1e3']}",
                flush=True,
            )
    return out


def run_gate_1c() -> dict[str, Any]:
    """Gate 1C: Metric realizability test for tightened Paradigm P5 ([U5]):
    frontier(Y) = ext(Y), m >= 7 odd, c_deg(E) = 2 (odd Reuleaux star-cycle),
    u_deg(E) = 3 identically (middle strut inside cable cone), 5 <= u_deg(I) <= 6."""
    print("\n=== GATE 1C: TIGHTENED PLATEAU [U5] REALIZABILITY TEST (P5) ===", flush=True)
    # Test two concrete families directly:
    # (1) Can a regular/perturbed odd Reuleaux m-gon (m=7, 9, 11) with unit boundary edges (edge length = 1)
    #     accommodate interior points ALL of degree 5 or 6 while EVERY boundary vertex has u_deg = 3
    #     (2 boundary edges + 1 inward edge)?
    # Note: If boundary edge length = 1 on a regular m-gon, circumradius R = 1/(2 sin(pi/m)),
    #       and the interior of the unit-edge m-gon has radius ~ R - 1 = 1/(2 sin(pi/m)) - 1!
    # Check exact geometry for m = 7, 9, 11, 13, 15, 17, 19, 21:
    geom_checks = []
    for m in (7, 9, 11, 13, 15, 17, 19, 21):
        # Regular unit-edge odd m-gon: diameter D = 1 / (2 sin(pi / (2m)))
        D_reg = 1.0 / (2.0 * math.sin(math.pi / (2.0 * m)))
        R_circ = 1.0 / (2.0 * math.sin(math.pi / m))
        inrad = 1.0 / (2.0 * math.tan(math.pi / m))
        # For every boundary vertex v_k to have u_deg(v_k) = 3 with 2 unit boundary neighbors v_{k-1}, v_{k+1}
        # and 1 inward neighbor w_k at distance 1 inside the cable cone [psi_1, psi_2]:
        # In the regular m-gon, the cable cone is centered radially inward with half-angle pi/(2m)!
        # So w_k lies near radius R_circ - 1! The distance between consecutive w_k, w_{k+1} on radius R_circ - 1 is:
        chord_inner = 2.0 * (R_circ - 1.0) * math.sin(math.pi / m)  # = 1 - 2 sin(pi/m)!
        geom_checks.append({
            "m": m,
            "D_reg_unit_mgon": D_reg,
            "R_circ": R_circ,
            "R_minus_1": R_circ - 1.0,
            "consecutive_inward_neighbor_chord_if_distinct": chord_inner,
            "angle_ext_deg": 180.0 * (m - 2) / m,
            "cable_cone_deg": 180.0 / m,
        })
        print(
            f"  [reg odd m={m:2d}] D={D_reg:.4f}, R={R_circ:.4f}, R-1={R_circ-1:.4f}, "
            f"chord(w_k, w_{{k+1}} if distinct)=1-2sin(pi/m)={chord_inner:.4f} (< 1 ALWAYS!)",
            flush=True,
        )

    # WHOA! Look at that algebra: 2 * (R_circ - 1) * sin(pi/m) = 1 - 2 sin(pi/m) < 1 ALWAYS!
    # That means consecutive boundary vertices CANNOT have distinct radially inward unit neighbors at radius R-1
    # if the boundary edge has length 1! Instead, either:
    #   (a) adjacent boundary vertices SHARE an inward unit neighbor (forming equilateral triangles along the rim!),
    #       which makes the inward rim edge angle = 60 deg (so if TWO consecutive boundary edges have length 1
    #       AND share an equilateral triangle, the angle between them is 60+60 = 120 deg -> wait, if a boundary vertex
    #       touches BOTH shared neighbors plus 2 boundary neighbors that's u_deg = 4 > 3, FORBIDDEN!), OR
    #   (b) boundary edges have length > 1 (not unit struts!), so the 3 struts at v_k are NOT along the boundary!
    # Let's test BOTH (a) and (b) directly via unconstrained NLP search for Y (|Y| = 10..24, m = 7, 9, 11)!
    rng = np.random.default_rng(555)
    nlp_results = []
    for m, n_int in [(7, 3), (7, 5), (7, 7), (9, 5), (9, 7), (9, 9), (9, 12), (11, 9), (11, 14)]:
        N = m + n_int
        iu, ju = pair_indices(N)
        # Try 12 random + structured starts maximizing satisfaction of P5 constraints
        best_res = None
        for trial in range(12):
            # Seed: odd regular m-gon at radius R_seed (try both unit-edge and wider edge > 1)
            scale = 1.0 + 0.15 * (trial % 5)
            R_out = scale / (2.0 * math.sin(math.pi / m))
            E_pts = np.array([[R_out * math.cos(2 * math.pi * k / m), R_out * math.sin(2 * math.pi * k / m)] for k in range(m)])
            # Interior points in ring(s)
            I_pts = []
            for k in range(n_int):
                r_in = R_out * (0.35 + 0.35 * ((k % 2)))
                ang = 2 * math.pi * k / max(1, n_int) + rng.uniform(-0.2, 0.2)
                I_pts.append([r_in * math.cos(ang), r_in * math.sin(ang)])
            P0 = np.vstack([E_pts, np.array(I_pts)]) + rng.normal(0.0, 0.08, size=(N, 2))
            D0 = float(np.max(np.linalg.norm(P0[iu] - P0[ju], axis=1)))
            # Odd star-cycle cables on first m vertices: (k, (k + (m-1)//2)%m) and (k, (k + (m+1)//2)%m)
            star_edges = []
            h1 = (m - 1) // 2
            for k in range(m):
                j = (k + h1) % m
                a, b = (k, j) if k < j else (j, k)
                star_edges.append((a, b))
            star_edges = sorted(set(star_edges))
            si_c = np.array([e[0] for e in star_edges], dtype=np.int64)
            sj_c = np.array([e[1] for e in star_edges], dtype=np.int64)

            # Smooth penalty enforcing:
            # 1) d >= 1, d <= D
            # 2) exact cables on star_edges (d = D)
            # 3) each vertex v in 0..m-1 has 3 closest distances == 1
            # 4) each interior vertex z in m..N-1 has 5 closest distances == 1
            x0 = np.concatenate([P0.ravel(), [D0]])

            def pen(xv: np.ndarray) -> float:
                Q = xv[:-1].reshape(N, 2)
                Dv = xv[-1]
                diff = Q[iu] - Q[ju]
                d = np.hypot(diff[:, 0], diff[:, 1])
                # separation & diameter
                loss = 500.0 * float(np.sum(np.maximum(0.0, 1.0 - d) ** 2))
                loss += 500.0 * float(np.sum(np.maximum(0.0, d - Dv) ** 2))
                # star cables = D
                dc = np.hypot(*(Q[si_c] - Q[sj_c]).T)
                loss += 200.0 * float(np.sum((dc - Dv) ** 2))
                # nearest-neighbor unit contact targets
                Dmat = np.linalg.norm(Q[:, None, :] - Q[None, :, :], axis=2)
                np.fill_diagonal(Dmat, 1e9)
                sd = np.sort(Dmat, axis=1)
                # E: 3 unit contacts; I: 5 unit contacts
                loss += 50.0 * float(np.sum((sd[:m, :3] - 1.0) ** 2))
                loss += 50.0 * float(np.sum((sd[m:, :5] - 1.0) ** 2))
                return loss

            r = minimize(pen, x0, method="Powell", options={"maxiter": 600, "ftol": 1e-8})
            Q = r.x[:-1].reshape(N, 2)
            Q, D_f = normalize_unit_sep(Q)
            Dmat = np.linalg.norm(Q[:, None, :] - Q[None, :, :], axis=2)
            np.fill_diagonal(Dmat, 1e9)
            sd = np.sort(Dmat, axis=1)
            # Check max error across all conditions
            e_u3_err = float(np.max(np.abs(sd[:m, :3] - 1.0)))
            i_u5_err = float(np.max(np.abs(sd[m:, :5] - 1.0)))
            dc = np.hypot(*(Q[si_c] - Q[sj_c]).T)
            c_err = float(np.max(np.abs(dc - D_f)))
            tot_err = max(e_u3_err, i_u5_err, c_err)
            if best_res is None or tot_err < best_res["max_constraint_err"]:
                best_res = {
                    "m": m,
                    "n_int": n_int,
                    "N": N,
                    "D": D_f,
                    "loss": float(r.fun),
                    "e_u3_err": e_u3_err,
                    "i_u5_err": i_u5_err,
                    "c_star_err": c_err,
                    "max_constraint_err": tot_err,
                }
        nlp_results.append(best_res)
        print(
            f"  [NLP m={m:2d}, I={n_int:2d}, N={N:2d}] max_err={best_res['max_constraint_err']:.5f} "
            f"(E_u3={best_res['e_u3_err']:.4f}, I_u5={best_res['i_u5_err']:.4f}, C_star={best_res['c_star_err']:.4f})",
            flush=True,
        )

    return {"regular_mgon_geometry": geom_checks, "nlp_search": nlp_results}


def main() -> None:
    t0 = time.time()
    print("=== TEST 1: P1 UNCONDITIONAL VIRIAL & STIEMKE PINNED-INTERIOR VERIFICATION ===", flush=True)
    p1_results = []
    # Load saved configurations
    configs: list[tuple[str, np.ndarray]] = [("n7_exact", exact_n7())]
    d2 = json.load(open("experiments/results/cycle02_refined_n9_20.json"))
    for k in ("10", "11"):
        if k in d2["results"] and "best_coords" in d2["results"][k]:
            configs.append((f"n{k}_c02", np.array(d2["results"][k]["best_coords"], dtype=np.float64)))
        elif k in d2["results"] and "coords" in d2["results"][k]:
            configs.append((f"n{k}_c02", np.array(d2["results"][k]["coords"], dtype=np.float64)))
    d6 = json.load(open("experiments/results/cycle06_probe_n43_50.json"))
    for k in ("43", "48"):
        configs.append((f"n{k}_c06", np.array(d6["results"][k]["best_coords"], dtype=np.float64)))
    d8 = json.load(open("experiments/results/cycle08_probe_n51_62.json"))
    for k in ("56", "61"):
        entry = d8["results"][k]
        coords = entry.get("best_coords") or entry.get("coords")
        if coords is not None:
            configs.append((f"n{k}_c08", np.array(coords, dtype=np.float64)))
    d10 = json.load(open("experiments/results/cycle10_n127_crossover.json"))
    configs.append(("n127_r3_rattlers", np.array(d10["opus_audit_record_r3"]["coords"], dtype=np.float64)))

    for name, P in configs:
        r = verify_p1_on_config(name, P, tol=1e-5)
        p1_results.append(r)
        print(
            f"  {name:18s} | P1.2_ok={r['p12_lp_feasible']} force={r['p12_force_res']} "
            f"vir_sc={r['p12_virial_scalar_err']} vir_2x2={r['p12_virial_tensor_2x2_err']} "
            f"| I={r['n_int']:3d} inc={r['n_inc_struts_I']:3d} ex={r['maxwell_excess_I']} "
            f"nullI={r['nullity_Phi_I']} stiemke={r['stiemke_min_lambda']:.2e}",
            flush=True,
        )

    gate1b = run_gate_1b()
    gate1c = run_gate_1c()

    out = {
        "meta": {"date": "2026-12-01", "cycle": 14, "elapsed_sec": time.time() - t0},
        "p1_verification": p1_results,
        "gate_1b_trifree": gate1b,
        "gate_1c_plateau_u5": gate1c,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    with open(RESULTS_PATH, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved Gates P1/1B/1C results to {RESULTS_PATH} in {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
