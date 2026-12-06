#!/usr/bin/env python3
"""
Cycle 30 Option 1 — Pre-Registered H2 (n = 11) Diagnostic Kill-Test (Spec 005 v2)
Specs:
  - v1: research/specs/005-cycle30-h2-killtest.spec.md (preserved)
  - v2: research/specs/005-cycle30-h2-killtest-v2.spec.md (stratified exact-budget + hard-root Knuth)
Seals:
  - research/seals/005-cycle30-h2-killtest.seal.json
  - research/seals/005-cycle30-h2-killtest-v2.seal.json
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import itertools
import json
import math
import os
import random
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy.optimize as opt
import sympy as sp

RESULTS_JSON = Path("papers_local/huang_2026/zenodo_v1/ppl083_results.json")
EXPECTED_RESULTS_SHA = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"
OUT_JSON = Path("experiments/results/cycle30_h2_killtest.json")

U = 1 << 25  # 33,554,432 (Huang grid scale)
U2 = U * U

POP8 = [bin(i).count("1") for i in range(256)]


def popcount(x: int) -> int:
    c = 0
    while x:
        c += POP8[x & 255]
        x >>= 8
    return c


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def load_huang_results() -> dict:
    sha = sha256_file(RESULTS_JSON)
    assert sha == EXPECTED_RESULTS_SHA, f"SHA mismatch: {sha} != {EXPECTED_RESULTS_SHA}"
    return json.loads(RESULTS_JSON.read_text())


def packing_by_n(data: dict, n: int) -> dict:
    for p in data["packings"]:
        if p["n"] == n:
            return p
    raise KeyError(f"n={n} not found in packings")


# ---------------------------------------------------------------------------
# Gate 1A helpers
# ---------------------------------------------------------------------------

def eisenstein_to_cartesian_mp(u: mp.mpf, v: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    return (u + v / 2, v * mp.sqrt(3) / 2)


def build_packing_system_sympy(p: dict):
    forms = [[sp.Rational(str(c)) for c in row] for row in p["forms"]]
    d = len(p["center"])
    xs = [sp.Symbol(f"x{k}") for k in range(1, d)]
    z = sp.Symbol("z")
    vars_all = xs + [z]
    coords_eisen = []
    for i in range(p["n"]):
        u = forms[2 * i][0] + sum(forms[2 * i][k] * xs[k - 1] for k in range(1, d))
        v = forms[2 * i + 1][0] + sum(forms[2 * i + 1][k] * xs[k - 1] for k in range(1, d))
        coords_eisen.append((u, v))
    eqs = []
    for i, j, k in p["equations"]:
        du = coords_eisen[i][0] - coords_eisen[j][0]
        dv = coords_eisen[i][1] - coords_eisen[j][1]
        dsq = sp.expand(du**2 + du * dv + dv**2)
        eqs.append(sp.expand(dsq - (1 if k == 1 else z)))
    return vars_all, coords_eisen, eqs


def refine_packing_mp(p: dict, dps: int = 280) -> tuple[list[mp.mpf], list[tuple[mp.mpf, mp.mpf]], mp.mpf]:
    mp.mp.dps = dps
    forms = [[mp.mpf(Fraction(c).numerator) / mp.mpf(Fraction(c).denominator) for c in row] for row in p["forms"]]
    d = len(p["center"])
    vec = [mp.mpf(Fraction(c).numerator) / mp.mpf(Fraction(c).denominator) for c in p["center"]]
    eqs = p["equations"]

    def eval_fg(v):
        eisen = []
        for idx in range(p["n"]):
            u = forms[2 * idx][0] + sum(forms[2 * idx][k] * v[k - 1] for k in range(1, d))
            w = forms[2 * idx + 1][0] + sum(forms[2 * idx + 1][k] * v[k - 1] for k in range(1, d))
            eisen.append((u, w))
        f = mp.matrix(d, 1)
        J = mp.matrix(d, d)
        for r, (i, j, kind) in enumerate(eqs):
            du = eisen[i][0] - eisen[j][0]
            dv = eisen[i][1] - eisen[j][1]
            dsq = du * du + du * dv + dv * dv
            f[r, 0] = dsq - (mp.mpf(1) if kind == 1 else v[d - 1])
            for k in range(1, d):
                ddu = forms[2 * i][k] - forms[2 * j][k]
                ddv = forms[2 * i + 1][k] - forms[2 * j + 1][k]
                J[r, k - 1] = (2 * du + dv) * ddu + (du + 2 * dv) * ddv
            J[r, d - 1] = mp.mpf(0) if kind == 1 else mp.mpf(-1)
        return f, J, eisen

    for _ in range(12):
        f, J, eisen = eval_fg(vec)
        res = max(abs(f[r, 0]) for r in range(d))
        if res < mp.mpf(10) ** (-(dps - 25)):
            break
        delta = mp.lu_solve(J, f)
        vec = [vec[k] - delta[k, 0] for k in range(d)]

    f, _, eisen = eval_fg(vec)
    final_res = max(abs(f[r, 0]) for r in range(d))
    assert final_res < mp.mpf(10) ** (-(dps - 30)), f"Newton did not converge: res={final_res}"
    pts = [eisenstein_to_cartesian_mp(u, w) for u, w in eisen]
    return vec, pts, final_res


def find_minimal_polynomial_n11(p11: dict, z_mp: mp.mpf) -> dict:
    t0 = time.time()
    vars_all, _, eqs = build_packing_system_sympy(p11)
    xs = vars_all[:-1]
    z = vars_all[-1]

    gb_poly = None
    gb_time = None
    gb_error = None
    try:
        t_gb = time.time()
        gb = sp.groebner(eqs, *xs, z, order="lex")
        uni_z = [sp.Poly(poly.as_expr(), z, domain="QQ") for poly in gb.polys if poly.as_expr().free_symbols <= {z}]
        gb_time = time.time() - t_gb
        if uni_z:
            mp.mp.dps = 120
            candidates = []
            for up in uni_z:
                _, facs = sp.factor_list(up.as_expr(), z)
                for fac_expr, _ in facs:
                    fac_p = sp.Poly(sp.primitive(fac_expr)[1], z, domain="ZZ")
                    if fac_p.LC() < 0:
                        fac_p = -fac_p
                    coeffs = [mp.mpf(int(c)) for c in fac_p.all_coeffs()]
                    val = mp.polyval(coeffs, z_mp)
                    candidates.append((abs(val), fac_p))
            candidates.sort(key=lambda t: t[0])
            if candidates and candidates[0][0] < mp.mpf("1e-80"):
                gb_poly = candidates[0][1]
    except Exception as e:
        gb_time = time.time() - t0
        gb_error = str(e)

    if gb_poly is None:
        return {"status": "unresolved", "gb_time_sec": gb_time, "gb_error": gb_error}

    coeffs_hi_to_lo = [int(c) for c in gb_poly.all_coeffs()]
    deg = gb_poly.degree()
    is_irred_Q = bool(gb_poly.is_irreducible)
    c_z = Fraction(p11["center"][-1])
    r_z = Fraction(p11["radius"])
    lo_q = sp.Rational(c_z.numerator, c_z.denominator) - sp.Rational(r_z.numerator, r_z.denominator)
    hi_q = sp.Rational(c_z.numerator, c_z.denominator) + sp.Rational(r_z.numerator, r_z.denominator)
    sturm_count = int(gb_poly.count_roots(lo_q, hi_q))
    sign_change = bool(gb_poly.eval(lo_q) * gb_poly.eval(hi_q) < 0)

    mp.mp.dps = 260
    p_at_z = abs(mp.polyval([mp.mpf(c) for c in coeffs_hi_to_lo], z_mp))
    return {
        "status": "exact_groebner",
        "degree": int(deg),
        "coeffs_hi_to_lo": coeffs_hi_to_lo,
        "coeffs_lo_to_hi": list(reversed(coeffs_hi_to_lo)),
        "is_irreducible_Q": is_irred_Q,
        "sturm_roots_in_c029_box": sturm_count,
        "sign_change_on_c029_box": sign_change,
        "abs_P_at_z_260dps": mp.nstr(p_at_z, 12),
        "gb_time_sec": round(gb_time, 4) if gb_time is not None else None,
        "gb_error": gb_error,
    }


def normalize_to_frame_mp(pts_mp: list[tuple[mp.mpf, mp.mpf]], a: int, b: int) -> list[tuple[mp.mpf, mp.mpf]]:
    ax, ay = pts_mp[a]
    bx, by = pts_mp[b]
    vx, vy = bx - ax, by - ay
    v2 = vx * vx + vy * vy
    out = []
    for px, py in pts_mp:
        dx, dy = px - ax, py - ay
        out.append(((dx * vx + dy * vy) / v2, (-dx * vy + dy * vx) / v2))
    return out


def certify_lemma31_rigidity(
    pts_mp: list[tuple[mp.mpf, mp.mpf]],
    core_indices: list[int],
    unit_edges: list[tuple[int, int]],
    diam_edges: list[tuple[int, int]],
    z_mp: mp.mpf,
) -> dict:
    mp.mp.dps = 80
    idx_map = {orig: local for local, orig in enumerate(core_indices)}
    m = len(core_indices)
    core_pts = [pts_mp[i] for i in core_indices]
    u_edges = [(idx_map[i], idx_map[j]) for (i, j) in unit_edges if i in idx_map and j in idx_map]
    d_edges = [(idx_map[i], idx_map[j]) for (i, j) in diam_edges if i in idx_map and j in idx_map]

    n_e = len(u_edges) + len(d_edges)
    R_mat = np.zeros((n_e, 2 * m), dtype=np.float64)
    for r, (i, j) in enumerate(u_edges):
        dx, dy = float(core_pts[i][0] - core_pts[j][0]), float(core_pts[i][1] - core_pts[j][1])
        R_mat[r, 2 * i], R_mat[r, 2 * i + 1] = -2.0 * dx, -2.0 * dy
        R_mat[r, 2 * j], R_mat[r, 2 * j + 1] = 2.0 * dx, 2.0 * dy
    for k, (i, j) in enumerate(d_edges):
        r = len(u_edges) + k
        dx, dy = float(core_pts[i][0] - core_pts[j][0]), float(core_pts[i][1] - core_pts[j][1])
        R_mat[r, 2 * i], R_mat[r, 2 * i + 1] = 2.0 * dx, 2.0 * dy
        R_mat[r, 2 * j], R_mat[r, 2 * j + 1] = -2.0 * dx, -2.0 * dy

    sv = np.linalg.svd(R_mat, compute_uv=False)
    rank = int(np.sum(sv > 1e-8))
    d_f = (2 * m - 3) - rank
    spec_gap = float(sv[rank - 1] / sv[rank]) if rank < len(sv) and sv[rank] > 0 else float("inf")

    c_st = np.zeros(n_e + 1)
    c_st[-1] = -1.0
    A_eq_st = np.zeros((2 * m + 1, n_e + 1))
    A_eq_st[: 2 * m, :n_e] = R_mat.T
    A_eq_st[2 * m, :n_e] = 1.0
    b_eq_st = np.zeros(2 * m + 1)
    b_eq_st[2 * m] = 1.0
    A_ub_st = np.zeros((n_e, n_e + 1))
    for e in range(n_e):
        A_ub_st[e, e] = -1.0
        A_ub_st[e, n_e] = 1.0
    res_st = opt.linprog(c_st, A_ub=A_ub_st, b_ub=np.zeros(n_e), A_eq=A_eq_st, b_eq=b_eq_st, bounds=(0, None), method="highs")
    if res_st.success:
        w_st = res_st.x[:n_e]
        t_stiemke = float(res_st.x[-1])
        stiemke_ratio = float(np.min(w_st) / np.max(w_st)) if np.max(w_st) > 0 else 0.0
        stiemke_res = float(np.linalg.norm(R_mat.T @ w_st, ord=np.inf))
    else:
        t_stiemke, stiemke_ratio, stiemke_res = 0.0, 0.0, float("inf")

    frames_out = []
    min_R_cert_all = float("inf")
    min_R_sup_all = float("inf")
    for f_idx, (a_loc, b_loc) in enumerate(d_edges):
        norm_pts = normalize_to_frame_mp(core_pts, a_loc, b_loc)
        moving = [k for k in range(m) if k != a_loc and k != b_loc]
        mov_pos = {k: pos for pos, k in enumerate(moving)}
        dim = 2 * len(moving)

        active = [("unit", i, j) for (i, j) in u_edges] + [
            ("diam", i, j) for (i, j) in d_edges if (i, j) != (a_loc, b_loc) and (j, i) != (a_loc, b_loc)
        ]
        n_act = len(active)
        A_mp = [[mp.mpf(0) for _ in range(n_act)] for _ in range(dim)]
        A_np = np.zeros((dim, n_act), dtype=np.float64)
        for col, (kind, i, j) in enumerate(active):
            sign = mp.mpf(-2) if kind == "unit" else mp.mpf(2)
            dx, dy = norm_pts[i][0] - norm_pts[j][0], norm_pts[i][1] - norm_pts[j][1]
            if i in mov_pos:
                p_i = 2 * mov_pos[i]
                A_mp[p_i][col], A_mp[p_i + 1][col] = sign * dx, sign * dy
                A_np[p_i, col], A_np[p_i + 1, col] = float(sign * dx), float(sign * dy)
            if j in mov_pos:
                p_j = 2 * mov_pos[j]
                A_mp[p_j][col], A_mp[p_j + 1][col] = -sign * dx, -sign * dy
                A_np[p_j, col], A_np[p_j + 1, col] = float(-sign * dx), float(-sign * dy)

        max_sum_w_lp = 0.0
        worst_R_cert = float("inf")
        worst_R_cert_unit_only = float("inf")
        max_E_cert = 0.0
        lp_all_ok = True
        scale_den = 10**12
        is_unit_mask = [1 if kind == "unit" else 0 for (kind, _, _) in active]

        for coord in range(dim):
            for sgn in (1.0, -1.0):
                rhs = np.zeros(dim, dtype=np.float64)
                rhs[coord] = sgn
                res = opt.linprog(np.ones(n_act), A_eq=A_np, b_eq=rhs, bounds=(0, None), method="highs")
                if not res.success:
                    lp_all_ok = False
                    worst_R_cert = 0.0
                    continue
                w_fl = np.maximum(res.x, 0.0)
                max_sum_w_lp = max(max_sum_w_lp, float(np.sum(w_fl)))
                w_mp = [mp.mpf(max(0, int(round(float(val) * scale_den)))) / mp.mpf(scale_den) for val in w_fl]
                sum_w = sum(w_mp)
                sum_w_u = sum(w_mp[c] for c in range(n_act) if is_unit_mask[c])
                E_k = mp.mpf(0)
                for row in range(dim):
                    acc = mp.fsum(A_mp[row][c] * w_mp[c] for c in range(n_act))
                    E_k += abs(acc - (mp.mpf(sgn) if row == coord else mp.mpf(0)))
                E_hi = E_k + mp.mpf("1e-40")
                max_E_cert = max(max_E_cert, float(E_hi))
                if E_hi >= 1:
                    R_k, R_k_u = 0.0, 0.0
                else:
                    R_k = float((mp.mpf(1) - E_hi) / (mp.mpf(8) * sum_w))
                    R_k_u = float((mp.mpf(1) - E_hi) / (mp.mpf(8) * sum_w_u)) if sum_w_u > 0 else float("inf")
                worst_R_cert = min(worst_R_cert, R_k)
                worst_R_cert_unit_only = min(worst_R_cert_unit_only, R_k_u)

        R_sup = (1.0 / (8.0 * max_sum_w_lp)) if (lp_all_ok and max_sum_w_lp > 0) else 0.0
        R_cert = worst_R_cert * 0.999 if lp_all_ok else 0.0
        min_R_cert_all = min(min_R_cert_all, R_cert)
        min_R_sup_all = min(min_R_sup_all, R_sup)
        frames_out.append(
            {
                "frame_idx": f_idx,
                "anchor_orig": [core_indices[a_loc], core_indices[b_loc]],
                "lp_all_ok": lp_all_ok,
                "max_sum_w_all": round(max_sum_w_lp, 6),
                "max_E_cert": max_E_cert,
                "R_sup_norm": R_sup,
                "R_cert_norm": R_cert,
                "R_cert_grid_U25": int(math.floor(R_cert * U)),
                "R_cert_unit_only_norm": worst_R_cert_unit_only * 0.999 if lp_all_ok else 0.0,
            }
        )

    return {
        "n_core": m,
        "n_unit_edges": len(u_edges),
        "n_diam_edges": len(d_edges),
        "rigidity_rank": rank,
        "d_f": d_f,
        "spectral_gap": spec_gap,
        "stiemke_t_star": t_stiemke,
        "stiemke_min_over_max": stiemke_ratio,
        "stiemke_eq_residual": stiemke_res,
        "min_R_sup_norm": min_R_sup_all,
        "min_R_cert_norm": min_R_cert_all,
        "min_R_cert_grid_U25": int(math.floor(min_R_cert_all * U)),
        "frames": frames_out,
    }


def certify_rattler_open_ball(
    pts_mp: list[tuple[mp.mpf, mp.mpf]],
    core_indices: list[int],
    rattler_idx: int,
    D_mp: mp.mpf,
) -> dict:
    mp.mp.dps = 80
    core_f = np.array([[float(pts_mp[i][0]), float(pts_mp[i][1])] for i in core_indices], dtype=np.float64)
    p0_f = np.array([float(pts_mp[rattler_idx][0]), float(pts_mp[rattler_idx][1])], dtype=np.float64)
    D_f = float(D_mp)

    def clearance_mp(px: mp.mpf, py: mp.mpf):
        dmin, dmax = mp.mpf("1e9"), mp.mpf("1e9")
        for i in core_indices:
            qx, qy = pts_mp[i]
            dist = mp.hypot(px - qx, py - qy)
            dmin = min(dmin, dist - mp.mpf(1))
            dmax = min(dmax, D_mp - dist)
        return dmin, dmax, min(dmin, dmax)

    dmin0, dmax0, eps0 = clearance_mp(pts_mp[rattler_idx][0], pts_mp[rattler_idx][1])

    def neg_clear(xy):
        dists = np.linalg.norm(core_f - xy[None, :], axis=1)
        return -min(float(np.min(dists - 1.0)), float(np.min(D_f - dists)))

    xs = np.linspace(p0_f[0] - 0.6, p0_f[0] + 0.6, 241)
    ys = np.linspace(p0_f[1] - 0.6, p0_f[1] + 0.6, 241)
    step = float(xs[1] - xs[0])
    XX, YY = np.meshgrid(xs, ys)
    grid_pts = np.stack([XX.ravel(), YY.ravel()], axis=1)
    dists = np.linalg.norm(grid_pts[:, None, :] - core_f[None, :, :], axis=2)
    feas = ((np.min(dists, axis=1) >= 1.0) & (np.max(dists, axis=1) <= D_f)).reshape(XX.shape)
    clear_grid = np.minimum(np.min(dists - 1.0, axis=1), np.min(D_f - dists, axis=1))
    best_start = grid_pts[int(np.argmax(clear_grid))]

    i0 = int(round((p0_f[1] - ys[0]) / step))
    j0 = int(round((p0_f[0] - xs[0]) / step))
    comp_pts = []
    if 0 <= i0 < feas.shape[0] and 0 <= j0 < feas.shape[1] and feas[i0, j0]:
        visited = np.zeros_like(feas, dtype=bool)
        stack = [(i0, j0)]
        visited[i0, j0] = True
        while stack:
            ci, cj = stack.pop()
            comp_pts.append((xs[cj], ys[ci]))
            for di, dj in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                ni, nj = ci + di, cj + dj
                if 0 <= ni < feas.shape[0] and 0 <= nj < feas.shape[1] and feas[ni, nj] and not visited[ni, nj]:
                    visited[ni, nj] = True
                    stack.append((ni, nj))
    comp_area_approx = len(comp_pts) * (step * step)
    if comp_pts:
        arr = np.array(comp_pts)
        sub = arr[:: max(1, len(arr) // 500)]
        comp_diam_approx = float(np.max(np.linalg.norm(sub[:, None, :] - sub[None, :, :], axis=2)))
    else:
        comp_diam_approx = 0.0

    best_xy, best_val = best_start, -neg_clear(best_start)
    for start in (p0_f, best_start):
        r = opt.minimize(neg_clear, start, method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-12, "maxiter": 2000})
        if -r.fun > best_val:
            best_val, best_xy = -r.fun, r.x

    den = 10**6
    px_num = int(round(float(best_xy[0]) * den))
    py_num = int(round(float(best_xy[1]) * den))
    dmin_c, dmax_c, eps_c = clearance_mp(mp.mpf(px_num) / mp.mpf(den), mp.mpf(py_num) / mp.mpf(den))
    eps_cert = max(mp.mpf(0), eps_c - mp.mpf("1e-10"))

    return {
        "rattler_vertex_idx": rattler_idx,
        "json_rattler_clearance_min_unit": float(dmin0),
        "json_rattler_clearance_max_diam": float(dmax0),
        "json_rattler_eps": float(eps0),
        "opt_center_rational": [f"{px_num}/{den}", f"{py_num}/{den}"],
        "opt_clearance_min_unit": float(dmin_c),
        "opt_clearance_max_diam": float(dmax_c),
        "eps_cert": float(eps_cert),
        "component_area_approx": round(comp_area_approx, 6),
        "component_diam_approx": round(comp_diam_approx, 6),
    }


def run_gate_1a(data: dict) -> dict:
    t0 = time.time()
    p11 = packing_by_n(data, 11)
    vec11, pts11, res11 = refine_packing_mp(p11, dps=280)
    z11 = vec11[-1]
    D11 = mp.sqrt(z11)

    u11 = [(i, j) for (i, j, k) in p11["edges"] if k == 1]
    d11 = [(i, j) for (i, j, k) in p11["edges"] if k == 2]
    deg = [0] * 11
    for i, j, _ in p11["edges"]:
        deg[i] += 1
        deg[j] += 1
    assert [i for i in range(11) if deg[i] == 0] == [2]
    core10 = [i for i in range(11) if i != 2]

    mp.mp.dps = 260
    max_active_err = mp.mpf(0)
    min_inactive_unit_gap = mp.mpf("1e9")
    min_inactive_diam_gap = mp.mpf("1e9")
    active_map = {(i, j): k for (i, j, k) in p11["edges"]}
    for a, b in itertools.combinations(core10, 2):
        key = (min(a, b), max(a, b))
        dx, dy = pts11[a][0] - pts11[b][0], pts11[a][1] - pts11[b][1]
        dsq = dx * dx + dy * dy
        if key in active_map:
            max_active_err = max(max_active_err, abs(dsq - (mp.mpf(1) if active_map[key] == 1 else z11)))
        else:
            min_inactive_unit_gap = min(min_inactive_unit_gap, dsq - mp.mpf(1))
            min_inactive_diam_gap = min(min_inactive_diam_gap, z11 - dsq)

    poly11 = find_minimal_polynomial_n11(p11, z11)
    rig11 = certify_lemma31_rigidity(pts11, core10, u11, d11, z11)
    rat11 = certify_rattler_open_ball(pts11, core10, 2, D11)

    p10 = packing_by_n(data, 10)
    vec10, pts10, _ = refine_packing_mp(p10, dps=120)
    rig10 = certify_lemma31_rigidity(
        pts10, list(range(10)), [(i, j) for (i, j, k) in p10["edges"] if k == 1], [(i, j) for (i, j, k) in p10["edges"] if k == 2], vec10[-1]
    )

    p12 = packing_by_n(data, 12)
    vec12, pts12, _ = refine_packing_mp(p12, dps=120)
    rig12 = certify_lemma31_rigidity(
        pts12, list(range(12)), [(i, j) for (i, j, k) in p12["edges"] if k == 1], [(i, j) for (i, j, k) in p12["edges"] if k == 2], vec12[-1]
    )

    gate1a_pass = (
        rig11["d_f"] == 0
        and rig11["stiemke_t_star"] > 0
        and rig11["min_R_cert_norm"] >= 1e-4
        and rat11["eps_cert"] >= 1e-3
    )

    mp.mp.dps = 80
    core_pts11 = [pts11[i] for i in core10]
    idx_map = {orig: loc for loc, orig in enumerate(core10)}
    d11_loc = [(idx_map[i], idx_map[j]) for (i, j) in d11]
    frame_templates_11 = []
    for f_idx, (a_loc, b_loc) in enumerate(d11_loc):
        norm_pts = normalize_to_frame_mp(core_pts11, a_loc, b_loc)
        grid_pts = [[int(round(float(x * U))), int(round(float(y * U)))] for (x, y) in norm_pts]
        frame_templates_11.append(
            {
                "frame_idx": f_idx,
                "anchor_loc": [a_loc, b_loc],
                "centers_grid": grid_pts,
                "radius_grid": rig11["frames"][f_idx]["R_cert_grid_U25"],
            }
        )

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "gate_1a_pass": gate1a_pass,
        "n11_z_50digits": mp.nstr(z11, 50),
        "n11_D_50digits": mp.nstr(D11, 50),
        "n11_inv_z": float(mp.mpf(1) / z11),
        "n11_L_grid_U25": int(mp.floor(mp.mpf(U2) / z11)),
        "n11_newton_res_280dps": mp.nstr(res11, 10),
        "n11_core_max_active_err_260dps": mp.nstr(max_active_err, 10),
        "n11_core_min_inactive_unit_gap": float(min_inactive_unit_gap),
        "n11_core_min_inactive_diam_gap": float(min_inactive_diam_gap),
        "n11_minimal_polynomial": poly11,
        "n11_core_B10_rigidity": rig11,
        "n11_rattler_open_ball": rat11,
        "n10_rigidity": rig10,
        "n12_rigidity": rig12,
        "n11_frame_templates": frame_templates_11,
        "_pts11_mp": pts11,
        "_core10": core10,
        "_d11": d11,
    }


# ---------------------------------------------------------------------------
# Gate 1B exact B&B engine, stratified budget census & hard-root Knuth
# ---------------------------------------------------------------------------

def gap_i(a: tuple[int, int], b: tuple[int, int]) -> int:
    return max(0, a[0] - b[1], b[0] - a[1])


def reach_i(a: tuple[int, int], b: tuple[int, int]) -> int:
    return max(a[1] - b[0], b[1] - a[0])


def possible_box(p, q, lo: int, hi: int) -> bool:
    nx = gap_i(p[0], q[0])
    ny = gap_i(p[1], q[1])
    if nx * nx + ny * ny > hi:
        return False
    fx = reach_i(p[0], q[0])
    fy = reach_i(p[1], q[1])
    return fx * fx + fy * fy >= lo


def ceil_isqrt(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1


def narrow_axis(interval: tuple[int, int], other: tuple[int, int], min_o: int, max_o: int, lo: int, hi: int) -> tuple[int, int]:
    a, b = interval
    c, d = other
    rem_hi = hi - min_o * min_o
    if rem_hi < 0:
        return 1, 0
    upper = ceil_isqrt(rem_hi)
    u = a if a >= c - upper else c - upper
    v = b if b <= d + upper else d + upper
    z = lo - max_o * max_o
    if z > 0:
        lower = math.isqrt(z)
        if b - c < lower and d - lower < v:
            v = d - lower
        if d - a < lower and c + lower > u:
            u = c + lower
    return u, v


def propagate_exact(boxes, lo: int, hi: int = U2):
    pts = list(boxes)
    n = len(pts)
    for _ in range(5):
        changed = False
        for i in range(1, n):
            for j in range(i):
                px, py = pts[i]
                qx, qy = pts[j]
                nx = max(0, px[0] - qx[1], qx[0] - px[1])
                ny = max(0, py[0] - qy[1], qy[0] - py[1])
                if nx * nx + ny * ny > hi:
                    return None
                fx = max(px[1] - qx[0], qx[1] - px[0])
                fy = max(py[1] - qy[0], qy[1] - py[0])
                if fx * fx + fy * fy < lo:
                    return None
                npx = narrow_axis(px, qx, ny, fy, lo, hi)
                if npx[0] > npx[1]:
                    return None
                npy = narrow_axis(py, qy, nx, fx, lo, hi)
                if npy[0] > npy[1]:
                    return None
                nqx = narrow_axis(qx, px, ny, fy, lo, hi)
                if nqx[0] > nqx[1]:
                    return None
                nqy = narrow_axis(qy, py, nx, fx, lo, hi)
                if nqy[0] > nqy[1]:
                    return None
                newp = (npx, npy)
                newq = (nqx, nqy)
                if newp != pts[i]:
                    pts[i] = newp
                    changed = True
                if newq != pts[j]:
                    pts[j] = newq
                    changed = True
        if not changed:
            break
    return pts


def farkas_prunable_exact(pts, lo: int) -> bool:
    n = len(pts)
    n_free = n - 2
    n_vars = 2 * n_free
    x0 = [pts[i][0][0] for i in range(n)]
    y0 = [pts[i][1][0] for i in range(n)]
    wx = [pts[i][0][1] - pts[i][0][0] for i in range(n)]
    wy = [pts[i][1][1] - pts[i][1][0] for i in range(n)]

    rows_raw = []
    A_list = []
    b_list = []
    inv_U2 = 1.0 / float(U2)
    inv_U = 1.0 / float(U)

    for i in range(n):
        for j in range(i + 1, n):
            if i == 0 and j == 1:
                continue
            ax = pts[i][0][0] - pts[j][0][1]
            bx = pts[i][0][1] - pts[j][0][0]
            ay = pts[i][1][0] - pts[j][1][1]
            by = pts[i][1][1] - pts[j][1][0]
            sx = ax + bx
            sy = ay + by

            rhs_lo = -(lo + ax * bx + ay * by)
            base_lo = -sx * (x0[i] - x0[j]) - sy * (y0[i] - y0[j])
            b_u_lo = rhs_lo - base_lo
            max_u_lo = 0
            min_u_lo = 0
            if i >= 2:
                if -sx > 0:
                    max_u_lo += (-sx) * wx[i]
                else:
                    min_u_lo += (-sx) * wx[i]
                if -sy > 0:
                    max_u_lo += (-sy) * wy[i]
                else:
                    min_u_lo += (-sy) * wy[i]
            if j >= 2:
                if sx > 0:
                    max_u_lo += sx * wx[j]
                else:
                    min_u_lo += sx * wx[j]
                if sy > 0:
                    max_u_lo += sy * wy[j]
                else:
                    min_u_lo += sy * wy[j]
            if min_u_lo > b_u_lo:
                return True
            if max_u_lo >= b_u_lo:
                row = [0.0] * (n_vars + 1)
                if i >= 2:
                    row[2 * (i - 2)] = -sx * inv_U
                    row[2 * (i - 2) + 1] = -sy * inv_U
                if j >= 2:
                    row[2 * (j - 2)] = sx * inv_U
                    row[2 * (j - 2) + 1] = sy * inv_U
                row[n_vars] = -1.0
                A_list.append(row)
                b_list.append(b_u_lo * inv_U2)
                rows_raw.append((i, j, 0, -sx, -sy, rhs_lo))

            rhs_hi = 4 * U2 + sx * sx + sy * sy
            base_hi = 4 * sx * (x0[i] - x0[j]) + 4 * sy * (y0[i] - y0[j])
            b_u_hi = rhs_hi - base_hi
            max_u_hi = 0
            min_u_hi = 0
            if i >= 2:
                if sx > 0:
                    max_u_hi += 4 * sx * wx[i]
                else:
                    min_u_hi += 4 * sx * wx[i]
                if sy > 0:
                    max_u_hi += 4 * sy * wy[i]
                else:
                    min_u_hi += 4 * sy * wy[i]
            if j >= 2:
                if -sx > 0:
                    max_u_hi += (-4 * sx) * wx[j]
                else:
                    min_u_hi += (-4 * sx) * wx[j]
                if -sy > 0:
                    max_u_hi += (-4 * sy) * wy[j]
                else:
                    min_u_hi += (-4 * sy) * wy[j]
            if min_u_hi > b_u_hi:
                return True
            if max_u_hi >= b_u_hi:
                row = [0.0] * (n_vars + 1)
                if i >= 2:
                    row[2 * (i - 2)] = sx * inv_U
                    row[2 * (i - 2) + 1] = sy * inv_U
                if j >= 2:
                    row[2 * (j - 2)] = -sx * inv_U
                    row[2 * (j - 2) + 1] = -sy * inv_U
                row[n_vars] = -1.0
                A_list.append(row)
                b_list.append(0.25 * b_u_hi * inv_U2)
                rows_raw.append((i, j, 1, 4 * sx, 4 * sy, rhs_hi))

    if not A_list:
        return False

    c = np.zeros(n_vars + 1, dtype=np.float64)
    c[n_vars] = 1.0
    bounds = []
    for i in range(2, n):
        bounds.append((0.0, wx[i] * inv_U))
        bounds.append((0.0, wy[i] * inv_U))
    bounds.append((0.0, None))

    res = opt.linprog(c, A_ub=np.array(A_list, dtype=np.float64), b_ub=np.array(b_list, dtype=np.float64), bounds=bounds, method="highs")
    if not res.success or res.fun is None or res.fun <= 1e-11:
        return False

    marg = res.ineqlin.marginals
    if marg is None:
        return False
    w_fl = np.maximum(-marg, 0.0)
    scale = 10**8
    coef = [[0, 0] for _ in range(n)]
    rhs_tot = 0
    for idx, (i, j, is_up, cx, cy, rhs_r) in enumerate(rows_raw):
        wf = float(w_fl[idx]) * (0.25 if is_up else 1.0)
        wi = int(round(wf * scale))
        if wi <= 0:
            continue
        coef[i][0] += wi * cx
        coef[i][1] += wi * cy
        coef[j][0] -= wi * cx
        coef[j][1] -= wi * cy
        rhs_tot += wi * rhs_r

    minimum = 0
    for i in range(n):
        cx_i, cy_i = coef[i]
        minimum += cx_i * (pts[i][0][0] if cx_i >= 0 else pts[i][0][1])
        minimum += cy_i * (pts[i][1][0] if cy_i >= 0 else pts[i][1][1])
    return minimum > rhs_tot


def build_frame_orientations(frames_list: list[dict], n_core: int):
    orientations = []
    for f in frames_list:
        a, b = f["anchor_loc"] if "anchor_loc" in f else f["anchor"]
        centers = f["centers_grid"] if "centers_grid" in f else f["centers"]
        radius = f["radius_grid"] if "radius_grid" in f else f["radius"]
        moving_c = [centers[k] for k in range(n_core) if k != a and k != b]
        for sx in (0, 1):
            for sy in (0, 1):
                pts_o = [(U - cx if sx else cx, -cy if sy else cy) for cx, cy in moving_c]
                orientations.append((radius - 1, pts_o))
    return orientations


def matches_rigidity_core(pts, orientations) -> bool:
    moving = pts[2:]
    for R_eff, tpl in orientations:
        m_tpl = len(tpl)
        adj = []
        ok = True
        for cx, cy in tpl:
            lo_x, hi_x = cx - R_eff, cx + R_eff
            lo_y, hi_y = cy - R_eff, cy + R_eff
            cands = [bi for bi, ((bx0, bx1), (by0, by1)) in enumerate(moving) if bx0 >= lo_x and bx1 <= hi_x and by0 >= lo_y and by1 <= hi_y]
            if not cands:
                ok = False
                break
            adj.append(cands)
        if not ok:
            continue

        def bt(ti: int, used_mask: int) -> bool:
            if ti == m_tpl:
                return True
            for bi in adj[ti]:
                bit = 1 << bi
                if not (used_mask & bit) and bt(ti + 1, used_mask | bit):
                    return True
            return False

        if bt(0, 0):
            return True
    return False


def solve_root_budgeted(bs_post_d0, lo: int, orientations, b_cap: int = 500):
    """
    Exact full-tree DFS starting from a root ALREADY known to require splitting at depth 0
    (already contracted by propagate_exact, not rigidity-matched, not Farkas-pruned).
    Aborts immediately once `leaves_done + len(stack) > b_cap` (guaranteed > b_cap leaves!).
    Returns (closed: bool, leaves_or_lb: int, counts_dict, max_depth: int).
    """
    w, idx, axis = max((p[k][1] - p[k][0], i, k) for i, p in enumerate(bs_post_d0) for k in (0, 1))
    lo_c, hi_c = bs_post_d0[idx][axis]
    cut = (lo_c + hi_c) // 2
    left = list(bs_post_d0)
    right = list(bs_post_d0)
    if axis == 0:
        left[idx] = ((lo_c, cut), bs_post_d0[idx][1])
        right[idx] = ((cut, hi_c), bs_post_d0[idx][1])
    else:
        left[idx] = (bs_post_d0[idx][0], (lo_c, cut))
        right[idx] = (bs_post_d0[idx][0], (cut, hi_c))

    stack = [(right, 1), (left, 1)]
    leaves = 0
    counts = {"interval": 0, "dual": 0, "local": 0, "split": 1}
    max_d = 1

    while stack:
        if leaves + len(stack) > b_cap:
            return False, leaves + len(stack), counts, max_d
        bs, d = stack.pop()
        if d > max_d:
            max_d = d
        bs = propagate_exact(bs, lo, U2)
        if bs is None:
            leaves += 1
            counts["interval"] += 1
            continue
        if matches_rigidity_core(bs, orientations):
            leaves += 1
            counts["local"] += 1
            continue
        if farkas_prunable_exact(bs, lo):
            leaves += 1
            counts["dual"] += 1
            continue
        w, idx, axis = max((p[k][1] - p[k][0], i, k) for i, p in enumerate(bs) for k in (0, 1))
        if w <= 1:
            return False, b_cap + 1, counts, max_d
        lo_c, hi_c = bs[idx][axis]
        cut = (lo_c + hi_c) // 2
        left = list(bs)
        right = list(bs)
        if axis == 0:
            left[idx] = ((lo_c, cut), bs[idx][1])
            right[idx] = ((cut, hi_c), bs[idx][1])
        else:
            left[idx] = (bs[idx][0], (lo_c, cut))
            right[idx] = (bs[idx][0], (cut, hi_c))
        counts["split"] += 1
        stack.append((right, d + 1))
        stack.append((left, d + 1))

    return True, leaves, counts, max_d


def _budget_worker_chunk(args):
    chunk, lo, orientations, b_cap = args
    res = []
    for root_idx, bs in chunk:
        closed, n_leaves, counts, max_d = solve_root_budgeted(bs, lo, orientations, b_cap=b_cap)
        res.append((root_idx, closed, n_leaves, counts, max_d))
    return res


def knuth_random_walk_from_split_root(bs_post_d0, lo: int, orientations, rng: random.Random, d_max: int = 60):
    """
    Knuth (1975) unbiased walk starting at a root ALREADY known to split at depth 0.
    So depth starts at 1 after the first coin-flip split.
    """
    bs = list(bs_post_d0)
    depth = 0
    while True:
        if depth > 0:
            bs = propagate_exact(bs, lo, U2)
            if bs is None:
                return depth, "interval"
            if matches_rigidity_core(bs, orientations):
                return depth, "local"
            if farkas_prunable_exact(bs, lo):
                return depth, "dual"
        if depth >= d_max:
            return depth, "depth_capped"
        w, idx, axis = max((p[k][1] - p[k][0], i, k) for i, p in enumerate(bs) for k in (0, 1))
        if w <= 1:
            return depth, "unresolved_unit_box"
        lo_c, hi_c = bs[idx][axis]
        cut = (lo_c + hi_c) // 2
        go_right = rng.randrange(2)
        if axis == 0:
            bs[idx] = ((cut, hi_c) if go_right else (lo_c, cut), bs[idx][1])
        else:
            bs[idx] = (bs[idx][0], (cut, hi_c) if go_right else (lo_c, cut))
        depth += 1


def _knuth_worker_chunk(args):
    hard_roots_bs, lo, orientations, n_walks_chunk, seed_chunk, d_max = args
    rng = random.Random(seed_chunk)
    m = len(hard_roots_bs)
    out = []
    for _ in range(n_walks_chunk):
        bs = hard_roots_bs[rng.randrange(m)]
        out.append(knuth_random_walk_from_split_root(bs, lo, orientations, rng, d_max=d_max))
    return out


def enumerate_grid_roots_exact(nx: int, ny: int, ymax_num: int, ymax_den: int, k_free: int, lo: int):
    t0 = time.time()
    assert (U % nx == 0) and ((2 * ymax_num * U) % (ymax_den * ny) == 0)
    dx = U // nx
    dy = (2 * ymax_num * U) // (ymax_den * ny)
    ymax_U = (ymax_num * U) // ymax_den
    diag2 = dx * dx + dy * dy
    assert diag2 < lo

    ends = (((0, 0), (0, 0)), ((U, U), (0, 0)))
    cells = [
        ((ix * dx, (ix + 1) * dx), (-ymax_U + iy * dy, -ymax_U + (iy + 1) * dy))
        for ix in range(nx)
        for iy in range(ny)
    ]
    pool = [i for i, c in enumerate(cells) if all(possible_box(c, e, lo, U2) for e in ends)]
    m = len(pool)
    compat = [0] * m
    incompat_pairs = 0
    for a in range(m):
        for b in range(a + 1, m):
            if possible_box(cells[pool[a]], cells[pool[b]], lo, U2):
                compat[a] |= 1 << b
                compat[b] |= 1 << a
            else:
                incompat_pairs += 1

    half_y = ny // 2
    need_upper = (k_free + 1) // 2
    is_upper = [1 if (pool[a] % ny) >= half_y else 0 for a in range(m)]
    idx_to_pos = {pool[a]: a for a in range(m)}
    mirror_pos = [idx_to_pos[ny * ((nx - 1) - pool[a] // ny) + (pool[a] % ny)] for a in range(m)]

    total_cliques = 0
    upper_ok = 0
    roots_list = []
    chosen = [0] * k_free

    def dfs(depth: int, avail: int, ucnt: int):
        nonlocal total_cliques, upper_ok
        need = k_free - depth
        if depth == k_free:
            total_cliques += 1
            if ucnt >= need_upper:
                upper_ok += 1
                mir = sorted(mirror_pos[x] for x in chosen)
                if mir >= chosen:
                    roots_list.append(tuple(chosen))
            return
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if popcount(nxt) >= need - 1:
                chosen[depth] = v
                dfs(depth + 1, nxt, ucnt + is_upper[v])

    dfs(0, (1 << m) - 1, 0)
    return {
        "valid_cells": m,
        "incompat_pairs": incompat_pairs,
        "diag2_over_U2": diag2 / float(U2),
        "total_cliques": total_cliques,
        "upper_ok": upper_ok,
        "canon_roots": len(roots_list),
        "elapsed_sec": round(time.time() - t0, 3),
        "roots_list": roots_list,
        "cells": cells,
        "pool": pool,
        "ends": ends,
        "dx": dx,
        "dy": dy,
        "ymax_U": ymax_U,
        "nx": nx,
        "ny": ny,
        "idx_to_pos": idx_to_pos,
        "mirror_pos": mirror_pos,
    }


def run_stratified_census_and_knuth(
    label: str,
    grid_info: dict,
    lo: int,
    orientations,
    b_cap: int,
    n_hard_walks: int,
    seed: int,
    d_max: int = 60,
    n_workers: int = 8,
) -> dict:
    t0 = time.time()
    roots_list = grid_info["roots_list"]
    cells = grid_info["cells"]
    pool = grid_info["pool"]
    ends = grid_info["ends"]
    n_roots = len(roots_list)

    # Step 1: Exact depth-0 partition
    n_d0_iv = 0
    n_d0_rig = 0
    n_d0_dual = 0
    s_split = []  # list of (root_idx, bs_post_d0)
    for idx, r_tuple in enumerate(roots_list):
        boxes = list(ends) + [cells[pool[v]] for v in r_tuple]
        bs = propagate_exact(boxes, lo, U2)
        if bs is None:
            n_d0_iv += 1
        elif matches_rigidity_core(bs, orientations):
            n_d0_rig += 1
        elif farkas_prunable_exact(bs, lo):
            n_d0_dual += 1
        else:
            s_split.append((idx, bs))

    t_d0 = time.time() - t0
    n_d0_total = n_d0_iv + n_d0_rig + n_d0_dual
    print(
        f"  [{label}] Depth-0 ({t_d0:.2f}s): total={n_roots:,}, d0_iv={n_d0_iv:,}, d0_rig={n_d0_rig}, "
        f"d0_dual={n_d0_dual:,}, S_split={len(s_split):,}",
        flush=True,
    )

    # Step 2: Exact budgeted full-tree census (B_cap) across 100% of S_split in parallel
    t1 = time.time()
    n_workers_eff = min(n_workers, max(1, os.cpu_count() or 4))
    chunk_size = max(1, (len(s_split) + n_workers_eff * 4 - 1) // (n_workers_eff * 4))
    chunks = [(s_split[i : i + chunk_size], lo, orientations, b_cap) for i in range(0, len(s_split), chunk_size)]

    easy_leaves_sum = 0
    easy_count = 0
    easy_max_d = 0
    easy_counts_agg = {"interval": 0, "dual": 0, "local": 0, "split": 0}
    hard_root_indices = []
    bs_by_idx = dict(s_split)

    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers_eff) as ex:
        for res_chunk in ex.map(_budget_worker_chunk, chunks):
            for r_idx, closed, n_leaves, cdict, md in res_chunk:
                if closed:
                    easy_count += 1
                    easy_leaves_sum += n_leaves
                    if md > easy_max_d:
                        easy_max_d = md
                    for k in easy_counts_agg:
                        easy_counts_agg[k] += cdict[k]
                else:
                    hard_root_indices.append(r_idx)

    hard_root_indices.sort()
    n_hard = len(hard_root_indices)
    exact_lb = n_d0_total + easy_leaves_sum + (b_cap + 1) * n_hard
    t_bud = time.time() - t1
    print(
        f"  [{label}] Budget B_cap={b_cap} census ({t_bud:.2f}s): S_easy={easy_count:,} (exact_leaves={easy_leaves_sum:,}, max_d={easy_max_d}), "
        f"S_hard={n_hard:,}, EXACT_LB={exact_lb:,}",
        flush=True,
    )

    # Step 3: Targeted Knuth random walks on S_hard
    if n_hard == 0:
        return {
            "label": label,
            "n_roots": n_roots,
            "b_cap": b_cap,
            "d0": {"interval": n_d0_iv, "local": n_d0_rig, "dual": n_d0_dual, "total": n_d0_total, "elapsed_sec": round(t_d0, 3)},
            "s_split_count": len(s_split),
            "s_easy_count": easy_count,
            "s_easy_exact_leaves": easy_leaves_sum,
            "s_easy_counts": easy_counts_agg,
            "s_easy_max_depth": easy_max_d,
            "s_hard_count": 0,
            "exact_lower_bound": exact_lb,
            "est_total_leaves": float(exact_lb),
            "est_total_leaves_sci": f"{float(exact_lb):.4e}",
            "boot_ci95_lo": float(exact_lb),
            "boot_ci95_lo_sci": f"{float(exact_lb):.4e}",
            "boot_ci95_hi": float(exact_lb),
            "boot_ci95_hi_sci": f"{float(exact_lb):.4e}",
            "lb_hard_median": float(exact_lb),
            "lb_hard_median_sci": f"{float(exact_lb):.4e}",
            "n_depth_capped": 0,
            "frac_depth_capped": 0.0,
            "elapsed_total_sec": round(time.time() - t0, 3),
        }

    t2 = time.time()
    hard_bs_list = [bs_by_idx[i] for i in hard_root_indices]
    per_w = [n_hard_walks // n_workers_eff + (1 if k < n_hard_walks % n_workers_eff else 0) for k in range(n_workers_eff)]
    k_args = [(hard_bs_list, lo, orientations, per_w[k], seed + 1009 * k, d_max) for k in range(n_workers_eff) if per_w[k] > 0]
    walk_res = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers_eff) as ex:
        for chunk_out in ex.map(_knuth_worker_chunk, k_args):
            walk_res.extend(chunk_out)

    depths = [d for d, _ in walk_res]
    ltypes = {"interval": 0, "dual": 0, "local": 0, "depth_capped": 0, "unresolved_unit_box": 0}
    for _, lt in walk_res:
        ltypes[lt] = ltypes.get(lt, 0) + 1

    # Exact integer sum of 2^d (no overflow!)
    sum_2d_int = sum(1 << d for d in depths)
    mean_2d = sum_2d_int / float(n_hard_walks)
    est_hard = n_hard * mean_2d
    est_total = n_d0_total + easy_leaves_sum + est_hard

    # Deterministic bootstrap 95% CI on S_hard
    rng_b = random.Random(seed + 77777)
    weights = [1 << d for d in depths]
    boot_totals = []
    for _ in range(2000):
        s = sum(weights[rng_b.randrange(n_hard_walks)] for _ in range(n_hard_walks))
        boot_totals.append(n_d0_total + easy_leaves_sum + n_hard * (s / float(n_hard_walks)))
    boot_totals.sort()
    ci_lo = boot_totals[int(0.025 * len(boot_totals))]
    ci_hi = boot_totals[int(0.975 * len(boot_totals))]

    depths_sorted = sorted(depths)
    def pct(arr, q):
        return arr[min(len(arr) - 1, int(q * len(arr)))]
    med_d = pct(depths_sorted, 0.50)
    lb_hard_med = n_d0_total + easy_leaves_sum + n_hard * 0.5 * (2.0 ** med_d)
    t_kn = time.time() - t2

    print(
        f"  [{label}] Hard-root Knuth ({n_hard_walks} walks over {n_hard:,} hard roots, {t_kn:.2f}s): "
        f"est_total={est_total:.4e}, CI95=[{ci_lo:.4e}, {ci_hi:.4e}], "
        f"med_d={med_d}, p75={pct(depths_sorted,0.75)}, p90={pct(depths_sorted,0.90)}, max_d={depths_sorted[-1]}, "
        f"capped={ltypes['depth_capped']}/{n_hard_walks} ({ltypes['depth_capped']/n_hard_walks:.2%}), lb_med={lb_hard_med:.4e}",
        flush=True,
    )

    return {
        "label": label,
        "seed": seed,
        "n_roots": n_roots,
        "b_cap": b_cap,
        "d_max": d_max,
        "d0": {"interval": n_d0_iv, "local": n_d0_rig, "dual": n_d0_dual, "total": n_d0_total, "elapsed_sec": round(t_d0, 3)},
        "s_split_count": len(s_split),
        "s_easy_count": easy_count,
        "s_easy_exact_leaves": easy_leaves_sum,
        "s_easy_counts": easy_counts_agg,
        "s_easy_max_depth": easy_max_d,
        "s_hard_count": n_hard,
        "s_hard_root_indices_sample": hard_root_indices[:30],
        "exact_lower_bound": exact_lb,
        "hard_knuth": {
            "n_walks": n_hard_walks,
            "elapsed_sec": round(t_kn, 3),
            "leaf_counts": ltypes,
            "n_depth_capped": ltypes["depth_capped"],
            "frac_depth_capped": ltypes["depth_capped"] / float(n_hard_walks),
            "depth_quantiles": {
                "p10": pct(depths_sorted, 0.10),
                "p25": pct(depths_sorted, 0.25),
                "median": med_d,
                "p75": pct(depths_sorted, 0.75),
                "p90": pct(depths_sorted, 0.90),
                "p95": pct(depths_sorted, 0.95),
                "max": depths_sorted[-1],
            },
            "mean_leaves_per_hard_root": mean_2d,
            "est_hard_leaves": est_hard,
            "est_hard_leaves_sci": f"{est_hard:.4e}",
        },
        "est_total_leaves": est_total,
        "est_total_leaves_sci": f"{est_total:.4e}",
        "boot_ci95_lo": ci_lo,
        "boot_ci95_lo_sci": f"{ci_lo:.4e}",
        "boot_ci95_hi": ci_hi,
        "boot_ci95_hi_sci": f"{ci_hi:.4e}",
        "lb_hard_median": lb_hard_med,
        "lb_hard_median_sci": f"{lb_hard_med:.4e}",
        "n_depth_capped": ltypes["depth_capped"],
        "frac_depth_capped": ltypes["depth_capped"] / float(n_hard_walks),
        "elapsed_total_sec": round(time.time() - t0, 3),
    }


def audit_b10_rattler_roots(data: dict, res_1a: dict, g11_B: dict, L11: int, orientations) -> dict:
    """
    1B-v2.4: Check exact placements of B_10* U {p_11^cert} (interior rattler) AND
    n = 11 (figure) (boundary diameter-touching rattler) in Grid B:
      (i) non-exclusion soundness across all canonical roots containing them;
      (ii) whether B_{R_10}(B_10*) x R^2 closes those roots within B_cap = 500 or blows up!
    """
    mp.mp.dps = 80
    pts11 = list(res_1a["_pts11_mp"])
    # Replace vertex 2 with opt Chebyshev rational center
    num_x, den_x = map(int, res_1a["n11_rattler_open_ball"]["opt_center_rational"][0].split("/"))
    num_y, den_y = map(int, res_1a["n11_rattler_open_ball"]["opt_center_rational"][1].split("/"))
    pts11_cheb = list(pts11)
    pts11_cheb[2] = (mp.mpf(num_x) / mp.mpf(den_x), mp.mpf(num_y) / mp.mpf(den_y))

    # Also build n=11 (figure) placement if present in data["illustrated"]
    pts11_fig = None
    d11_fig = None
    for row in data.get("illustrated", []):
        if row.get("n") == 11 and "forms" in row:
            _, pts11_fig, _ = refine_packing_mp(row, dps=80)
            d11_fig = [(i, j) for (i, j, k) in row["edges"] if k == 2]
            break

    dx, dy, ymax_U = g11_B["dx"], g11_B["dy"], g11_B["ymax_U"]
    idx_to_pos = g11_B["idx_to_pos"]
    mirror_pos = g11_B["mirror_pos"]
    roots_set = set(g11_B["roots_list"])
    cells = g11_B["cells"]
    pool = g11_B["pool"]
    ends = g11_B["ends"]

    def check_placement_family(name: str, pts_mp, diam_pairs):
        found_roots = set()
        false_excl = 0
        non_anchor_b10_frames = 0
        for a, b in diam_pairs:
            if name == "n11_figure" and (a == 2 or b == 2):
                non_anchor_b10_frames += 1
            norm = normalize_to_frame_mp(pts_mp, a, b)
            for sx in (0, 1):
                for sy in (0, 1):
                    mov_pos_list = []
                    valid_ok = True
                    for idx_p, (px, py) in enumerate(norm):
                        if idx_p in (a, b):
                            continue
                        x_u = float((mp.mpf(1) - px if sx else px) * U)
                        y_u = float((-py if sy else py) * U)
                        ix = min(3, max(0, int(math.floor(x_u / dx))))
                        iy = min(7, max(0, int(math.floor((y_u + ymax_U) / dy))))
                        cid = 8 * ix + iy
                        if cid not in idx_to_pos:
                            valid_ok = False
                            break
                        mov_pos_list.append(idx_to_pos[cid])
                    if not valid_ok or len(set(mov_pos_list)) != 9:
                        continue
                    tup = tuple(sorted(mov_pos_list))
                    if tup in roots_set:
                        found_roots.add((tup, a, b, sx, sy))
                    else:
                        # Check mirror
                        mir = tuple(sorted(mirror_pos[x] for x in tup))
                        if mir in roots_set:
                            found_roots.add((mir, a, b, sx, sy))

        unique_roots = sorted({t[0] for t in found_roots})
        root_reports = []
        for tup in unique_roots:
            boxes = list(ends) + [cells[pool[v]] for v in tup]
            bs = propagate_exact(boxes, L11, U2)
            if bs is None:
                false_excl += 1
                root_reports.append({"status": "FALSE_EXCL_INTERVAL"})
                continue
            if matches_rigidity_core(bs, orientations):
                root_reports.append({"status": "CLOSED_D0_LOCAL", "leaves": 1})
                continue
            if farkas_prunable_exact(bs, L11):
                false_excl += 1
                root_reports.append({"status": "FALSE_EXCL_FARKAS"})
                continue
            closed, n_l, cdict, md = solve_root_budgeted(bs, L11, orientations, b_cap=500)
            # Also run 100 Knuth walks on this specific root if not closed at B_cap=500
            kn_sample = None
            if not closed:
                rng = random.Random(30119)
                ws = [knuth_random_walk_from_split_root(bs, L11, orientations, rng, d_max=60) for _ in range(100)]
                ds = sorted(d for d, _ in ws)
                kn_sample = {
                    "est_leaves_sci": f"{sum(1 << d for d in ds) / 100.0:.3e}",
                    "med_d": ds[50],
                    "p90_d": ds[90],
                    "max_d": ds[-1],
                    "capped": sum(1 for _, lt in ws if lt == "depth_capped"),
                    "local_hits": sum(1 for _, lt in ws if lt == "local"),
                }
            root_reports.append(
                {
                    "closed_within_500": closed,
                    "leaves_or_lb": n_l,
                    "counts": cdict,
                    "max_d": md,
                    "knuth_100": kn_sample,
                }
            )
        return {
            "family": name,
            "unique_canonical_roots_hit": len(unique_roots),
            "false_exclusions_at_d0": false_excl,
            "n_closed_within_500": sum(1 for r in root_reports if r.get("closed_within_500") or r.get("status") == "CLOSED_D0_LOCAL"),
            "root_reports": root_reports,
        }

    out = {
        "B10_plus_cheb_rattler": check_placement_family("B10_cheb", pts11_cheb, res_1a["_d11"]),
    }
    if pts11_fig is not None:
        out["n11_figure_diam_touching"] = check_placement_family("n11_figure", pts11_fig, d11_fig)
    return out


def count_grid_A_5x10(L11: int) -> dict:
    tA = time.time()
    dxA, dyA = Fraction(1, 5), Fraction(1, 5)
    L11_frac = Fraction(L11, U2)
    cellsA = [((ix * dxA, (ix + 1) * dxA), (-1 + iy * dyA, -1 + (iy + 1) * dyA)) for ix in range(5) for iy in range(10)]
    endsA = (((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))), ((Fraction(1), Fraction(1)), (Fraction(0), Fraction(0))))
    def poss_frac(p, q):
        nx = max(Fraction(0), p[0][0] - q[0][1], q[0][0] - p[0][1])
        ny = max(Fraction(0), p[1][0] - q[1][1], q[1][0] - p[1][1])
        if nx * nx + ny * ny > 1:
            return False
        fx = max(p[0][1] - q[0][0], q[0][1] - p[0][0])
        fy = max(p[1][1] - q[1][0], q[1][1] - p[1][0])
        return fx * fx + fy * fy >= L11_frac
    poolA = [i for i, c in enumerate(cellsA) if all(poss_frac(c, e) for e in endsA)]
    mA = len(poolA)
    compatA = [0] * mA
    incompatA = 0
    for a in range(mA):
        for b in range(a + 1, mA):
            if poss_frac(cellsA[poolA[a]], cellsA[poolA[b]]):
                compatA[a] |= 1 << b
                compatA[b] |= 1 << a
            else:
                incompatA += 1
    is_upA = [1 if (poolA[a] % 10) >= 5 else 0 for a in range(mA)]
    idxA = {poolA[a]: a for a in range(mA)}
    mirA = [idxA[10 * (4 - poolA[a] // 10) + (poolA[a] % 10)] for a in range(mA)]
    c_code_A = f"""
#include <stdio.h>
#include <stdint.h>
static const int M = {mA};
static const int K = 9;
static const uint64_t COMPAT[{mA}] = {{{",".join(str(c) + "ULL" for c in compatA)}}};
static const int IS_UP[{mA}] = {{{",".join(str(x) for x in is_upA)}}};
static const int MIR[{mA}] = {{{",".join(str(x) for x in mirA)}}};
static uint64_t total_cliques = 0, upper_ok = 0, canon_roots = 0;
static int chosen[9];
static void dfs(int depth, uint64_t avail, int ucnt) {{
    int need = K - depth;
    if (depth == K) {{
        total_cliques++;
        if (ucnt >= 5) {{
            upper_ok++;
            int mir[9];
            for (int i = 0; i < 9; i++) mir[i] = MIR[chosen[i]];
            for (int i = 1; i < 9; i++) {{
                int key = mir[i], j = i - 1;
                while (j >= 0 && mir[j] > key) {{ mir[j+1] = mir[j]; j--; }}
                mir[j+1] = key;
            }}
            int ge = 1;
            for (int i = 0; i < 9; i++) {{
                if (mir[i] != chosen[i]) {{ ge = (mir[i] > chosen[i]); break; }}
            }}
            if (ge) canon_roots++;
        }}
        return;
    }}
    while (avail) {{
        int v = __builtin_ctzll(avail);
        avail &= (avail - 1);
        uint64_t nxt = avail & COMPAT[v];
        if (__builtin_popcountll(nxt) >= need - 1) {{
            chosen[depth] = v;
            dfs(depth + 1, nxt, ucnt + IS_UP[v]);
        }}
    }}
}}
int main(void) {{
    dfs(0, (1ULL << M) - 1ULL, 0);
    printf("%llu %llu %llu\\n", (unsigned long long)total_cliques, (unsigned long long)upper_ok, (unsigned long long)canon_roots);
    return 0;
}}
"""
    with tempfile.TemporaryDirectory() as td:
        cp, bp = Path(td) / "countA.c", Path(td) / "countA"
        cp.write_text(c_code_A)
        subprocess.run(["cc", "-O3", str(cp), "-o", str(bp)], check=True)
        totA, upA, canA = map(int, subprocess.check_output([str(bp)], text=True).strip().split())
    return {
        "grid_spec": "5x10 square on [0,1]x[-1,1], dx=1/5, dy=1/5",
        "valid_cells": mA,
        "incompat_pairs": incompatA,
        "diag2_over_U2": 0.08,
        "total_cliques": totA,
        "upper_ok": upA,
        "canon_roots": canA,
        "elapsed_sec": round(time.time() - tA, 3),
    }


def run_gate_1b_v2(data: dict, res_1a: dict) -> dict:
    t0 = time.time()
    L9 = data["global_tree"]["lower_squared_grid"]
    L11 = res_1a["n11_L_grid_U25"]

    print("[1B-v2.1] Exact grid enumerations (n=9, n=11 Grid A 5x10, n=11 Grid B 4x8 rect 7/32)...", flush=True)
    g9 = enumerate_grid_roots_exact(4, 8, 1, 1, 7, L9)
    assert g9["canon_roots"] == 15873
    g11_A = count_grid_A_5x10(L11)
    g11_B = enumerate_grid_roots_exact(4, 8, 7, 8, 9, L11)
    print(f"  n=11 Grid A (5x10 sq): valid={g11_A['valid_cells']}, canon_roots={g11_A['canon_roots']:,}", flush=True)
    print(f"  n=11 Grid B (4x8 rect): valid={g11_B['valid_cells']}, canon_roots={g11_B['canon_roots']:,}", flush=True)

    print("[1B-v2.2] Running n=9 v2 stratified calibration (B_cap=500, 2,000 hard-root walks, seed=30092)...", flush=True)
    orient9 = build_frame_orientations(data["local_frames"], n_core=9)
    cal9 = run_stratified_census_and_knuth(
        "n9_v2_cal", g9, L9, orient9, b_cap=500, n_hard_walks=2000, seed=30092, d_max=60
    )
    rel_our = (cal9["est_total_leaves"] - 27005.0) / 27005.0
    rel_huang = (cal9["est_total_leaves"] - 27132.0) / 27132.0
    cal9["true_our_engine_leaves"] = 27005
    cal9["true_huang_leaves"] = 27132
    cal9["rel_error_vs_our_27005"] = round(rel_our, 5)
    cal9["rel_error_vs_huang_27132"] = round(rel_huang, 5)
    cal9["calibration_pass"] = abs(rel_our) <= 0.10 and abs(rel_huang) <= 0.10 and cal9["n_depth_capped"] == 0
    print(
        f"  n=9 v2 cal PASS={cal9['calibration_pass']}: est={cal9['est_total_leaves']:,.1f} "
        f"(vs our 27,005: {rel_our:+.2%}, vs Huang 27,132: {rel_huang:+.2%})",
        flush=True,
    )

    print("[1B-v2.3] Running n=11 Grid B stratified exact-budget (B_cap=500) + hard-root Knuth (4,000 walks, seed=30112)...", flush=True)
    orient11 = build_frame_orientations(res_1a["n11_frame_templates"], n_core=10)
    res11 = run_stratified_census_and_knuth(
        "n11_gridB_v2", g11_B, L11, orient11, b_cap=500, n_hard_walks=4000, seed=30112, d_max=60
    )

    print("[1B-v2.4] Running explicit B_10* U {p_11*} & n=11 (figure) non-exclusion + closure audit...", flush=True)
    b10_audit = audit_b10_rattler_roots(data, res_1a, g11_B, L11, orient11)
    for k, v in b10_audit.items():
        print(
            f"  [{k}] canonical_roots_hit={v['unique_canonical_roots_hit']}, false_excl={v['false_exclusions_at_d0']}, "
            f"closed_within_500={v['n_closed_within_500']}",
            flush=True,
        )

    # Pre-registered PASS / KILL gates (thresholds identical to v1)
    any_false_excl = any(v["false_exclusions_at_d0"] > 0 for v in b10_audit.values())
    kill_external = (
        res11["exact_lower_bound"] > 10**7
        or (
            res11["est_total_leaves"] > 10**7
            and (
                res11["boot_ci95_lo"] > 10**7
                or (res11["s_hard_count"] > 0 and res11["frac_depth_capped"] >= 0.01)
                or res11["lb_hard_median"] > 10**7
            )
        )
    )
    kill_lean = kill_external or res11["est_total_leaves"] > 10**5 or res11["n_depth_capped"] > 0

    if any_false_excl:
        verdict = "SOUNDNESS_FAILURE_FALSE_EXCLUSION"
    elif not cal9["calibration_pass"]:
        verdict = "CALIBRATION_FAILED_UNKNOWN"
    elif kill_external:
        verdict = "HARD_KILL_H2_ENTIRELY"
    elif kill_lean:
        verdict = "PASS_EXTERNAL_ONLY_KILL_LEAN"
    else:
        verdict = "PASS_LEAN_AND_EXTERNAL"

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "verdict_1b": verdict,
        "v1_uniform_knuth_disclosure": {
            "n9_v1_est": 17365.1,
            "n9_v1_rel_err": -0.36,
            "reason_failed": "95.8% depth-0 zero inflation (15,211/15,873 trivial roots) starved the 28 heavy-tail roots; exact full-tree replay of our engine on all 15,873 roots gave 27,005 leaves (exact 21,032 interval, 13 local, max_d=53).",
        },
        "n11_grid_A_5x10_square": g11_A,
        "n11_grid_B_4x8_rect_7_32": {
            "grid_spec": "4x8 rectangular on [0,1]x[-7/8,7/8], dx=1/4, dy=7/32",
            "valid_cells": g11_B["valid_cells"],
            "incompat_pairs": g11_B["incompat_pairs"],
            "diag2_over_U2": g11_B["diag2_over_U2"],
            "total_cliques": g11_B["total_cliques"],
            "upper_ok": g11_B["upper_ok"],
            "canon_roots": g11_B["canon_roots"],
            "elapsed_sec": g11_B["elapsed_sec"],
        },
        "n9_v2_calibration": cal9,
        "n11_gridB_v2_stratified": res11,
        "n11_b10_rattler_audit": b10_audit,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=["1a", "v2"], default="v2")
    args = parser.parse_args()
    data = load_huang_results()
    res_1a = run_gate_1a(data)
    res_1a_pub = {k: v for k, v in res_1a.items() if not k.startswith("_") and k != "n11_frame_templates"}
    payload = {
        "spec_v1": "research/specs/005-cycle30-h2-killtest.spec.md",
        "spec_v2": "research/specs/005-cycle30-h2-killtest-v2.spec.md",
        "input_results_sha256": EXPECTED_RESULTS_SHA,
        "evaluated_confirm_sizes": [],
        "gate_1a": res_1a_pub,
    }
    if args.phase == "v2":
        res_1b = run_gate_1b_v2(data, res_1a)
        payload["gate_1b_v2"] = res_1b
        payload["n_unknown"] = {
            "gate_1a_poly11": 0 if res_1a["n11_minimal_polynomial"]["status"] == "exact_groebner" else 1,
            "gate_1b_n9_depth_capped": res_1b["n9_v2_calibration"]["n_depth_capped"],
            "gate_1b_n11_hard_depth_capped": res_1b["n11_gridB_v2_stratified"]["n_depth_capped"],
        }
        payload["overall_verdict"] = (
            "HARD_KILL_H2_GATE_1A" if not res_1a["gate_1a_pass"] else res_1b["verdict_1b"]
        )
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print(f"\n=== OVERALL VERDICT (Spec 005 v2): {payload.get('overall_verdict')} ===", flush=True)


if __name__ == "__main__":
    main()
