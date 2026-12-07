#!/usr/bin/env python3
"""
Generator for the complete self-contained exact computer-assisted proof certificate of:
    D(11) = sqrt(z_11*)  and  h(11) = infinity
where z_11* is the unique root in (8.22, 8.23) of
    P_11(z) = 9 z^4 - 90 z^3 + 132 z^2 - 6 z + 19.

Spec: research/specs/006-cycle30-n11-full-certificate.spec.md
Seal: research/seals/006-cycle30-n11-full-certificate.seal.json

Outputs:
  - proofs/n11_exact/n11_certificate.json.gz
"""

from __future__ import annotations

import concurrent.futures
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy.optimize as opt
import sympy as sp

# Reuse exact core helpers from experiments/
REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "experiments"))

from cycle30_h2_killtest import (
    EXPECTED_RESULTS_SHA,
    U,
    U2,
    build_packing_system_sympy,
    enumerate_grid_roots_exact,
    load_huang_results,
    normalize_to_frame_mp,
    packing_by_n,
    propagate_exact,
    refine_packing_mp,
)
from cycle30_h2_v3_closure import anchor_active_cone_prune_exact

OUT_CERT_GZ = REPO_ROOT / "proofs/n11_exact/n11_certificate.json.gz"


# ---------------------------------------------------------------------------
# 1. Exact Q(z_11*) Algebraic Core B_10* + Exact Pure-Integer 6-Frame Lemma 3.1
# ---------------------------------------------------------------------------

def build_exact_b10_algebra(data: dict) -> dict:
    p11 = packing_by_n(data, 11)
    vars_all, coords_eisen, eqs = build_packing_system_sympy(p11)
    x1, x2, x3, x4, z = vars_all
    P11_expr = 9 * z**4 - 90 * z**3 + 132 * z**2 - 6 * z + 19
    P11_poly = sp.Poly(P11_expr, z, domain="ZZ")

    gb = sp.groebner(eqs + [P11_expr], x1, x2, x3, x4, z, order="lex")
    # Extract exact cubic rational expressions x_k(z) in Q(z)
    subs_map = {}
    for poly in gb.polys:
        ex = poly.as_expr()
        for sym in (x1, x2, x3, x4):
            if sym in ex.free_symbols and ex.free_symbols <= {sym, z}:
                sol = sp.solve(ex, sym)[0]
                subs_map[sym] = sp.expand(sol)
    assert len(subs_map) == 4, f"Expected 4 variable eliminations, got {subs_map}"

    # Core indices: drop rattler vertex 2 -> relabel 0..9 in sorted original order
    core_orig = [i for i in range(11) if i != 2]
    orig_to_core = {orig: loc for loc, orig in enumerate(core_orig)}
    unit_edges = sorted([orig_to_core[i], orig_to_core[j]] for (i, j, k) in p11["edges"] if k == 1)
    diam_edges = sorted([orig_to_core[i], orig_to_core[j]] for (i, j, k) in p11["edges"] if k == 2)
    assert len(unit_edges) == 12 and len(diam_edges) == 6

    eisen_polys = []
    for orig in core_orig:
        u_expr = sp.Poly(sp.expand(coords_eisen[orig][0].subs(subs_map)), z, domain="QQ")
        v_expr = sp.Poly(sp.expand(coords_eisen[orig][1].subs(subs_map)), z, domain="QQ")
        # Store coefficients lo-to-hi [c0, c1, c2, c3] as exact rational strings
        def coeffs_lo_hi(poly_q):
            deg = poly_q.degree()
            out = []
            for d in range(4):
                c = poly_q.nth(d) if d <= deg else sp.Rational(0)
                out.append(f"{c.p}/{c.q}" if c.q != 1 else str(c.p))
            return out
        eisen_polys.append([coeffs_lo_hi(u_expr), coeffs_lo_hi(v_expr)])

    # Exact rational bisection bracket [z_lo, z_hi] of width <= 10^-65 around z_11*
    lo_q = Fraction(822, 100)
    hi_q = Fraction(823, 100)
    def peval_f(q: Fraction) -> Fraction:
        return (((9 * q - 90) * q + 132) * q - 6) * q + 19
    s_lo = peval_f(lo_q) > 0
    assert (peval_f(hi_q) > 0) != s_lo
    for _ in range(220):
        mid = (lo_q + hi_q) / 2
        if (peval_f(mid) > 0) == s_lo:
            lo_q = mid
        else:
            hi_q = mid
    assert hi_q - lo_q < Fraction(1, 10**65)
    L11 = (U2 * lo_q.denominator) // lo_q.numerator
    # Verify exact outward floor using hi_q
    L11 = (U2 * hi_q.denominator) // hi_q.numerator
    assert L11 * hi_q <= U2 and (L11 + 1) * lo_q > U2

    # High-precision Cartesian coordinates of B_10* for LP search (untrusted search,
    # verified in 100% pure integers below and in verify_n11_certificate.py)
    vec11, pts11_mp, _ = refine_packing_mp(p11, dps=120)
    core_pts_mp = [pts11_mp[orig] for orig in core_orig]

    return {
        "polynomial_lo_to_hi": [19, -6, 132, -90, 9],
        "z_bracket": [f"{lo_q.numerator}/{lo_q.denominator}", f"{hi_q.numerator}/{hi_q.denominator}"],
        "D_digits_30": [2867454500369003359448492764825, 2867454500369003359448492764826],
        "L_11": int(L11),
        "core_eisenstein_polys": eisen_polys,
        "unit_edges": unit_edges,
        "diam_edges": diam_edges,
        "rattler_disk": {
            "center_cartesian": ["451103/1000000", "950717/1000000"],
            "radius": "1/20",
        },
        "_core_pts_mp": core_pts_mp,
    }


def build_exact_integer_frames(b10: dict) -> list[dict]:
    """
    Build 100% pure-integer Huang-style Lemma 3.1 certificates for all 6 diameter frames of B_10*,
    strictly satisfying:
        residual(c) + (16 + 8 * radius) * sum(w) < U * weight_scale
    for all 32 coordinate directions +-e_k.
    """
    mp.mp.dps = 80
    core_pts = b10["_core_pts_mp"]
    unit_edges = [tuple(e) for e in b10["unit_edges"]]
    diam_edges = [tuple(e) for e in b10["diam_edges"]]
    weight_scale = 10**10

    frames = []
    for f_idx, (a, b) in enumerate(diam_edges):
        norm_pts = normalize_to_frame_mp(core_pts, a, b)
        centers = [[int(round(float(x * U))), int(round(float(y * U)))] for (x, y) in norm_pts]
        centers[a] = [0, 0]
        centers[b] = [U, 0]
        # Verify |U*norm_pt - c| <= 1
        for i, (x, y) in enumerate(norm_pts):
            assert abs(x * U - centers[i][0]) < mp.mpf("0.51")
            assert abs(y * U - centers[i][1]) < mp.mpf("0.51")

        moving = [j for j in range(10) if j not in (a, b)]
        mov_pos = {j: pos for pos, j in enumerate(moving)}
        edges = [(i, j, -1) for (i, j) in unit_edges] + [
            (i, j, 1) for (i, j) in diam_edges if (i, j) != (a, b)
        ]
        assert len(edges) == 17 and len(moving) == 8

        # Build float Jacobian at integer centers c (normalized by U) for LP search
        A_np = np.zeros((16, 17), dtype=np.float64)
        for col, (i, j, sgn) in enumerate(edges):
            dx = (centers[i][0] - centers[j][0]) / float(U)
            dy = (centers[i][1] - centers[j][1]) / float(U)
            if i in mov_pos:
                p_i = 2 * mov_pos[i]
                A_np[p_i, col] = 2.0 * sgn * dx
                A_np[p_i + 1, col] = 2.0 * sgn * dy
            if j in mov_pos:
                p_j = 2 * mov_pos[j]
                A_np[p_j, col] = -2.0 * sgn * dx
                A_np[p_j + 1, col] = -2.0 * sgn * dy

        weights_int = []
        r_bound = U
        for k in range(32):
            rhs = np.zeros(16, dtype=np.float64)
            rhs[k // 2] = 1.0 if k % 2 == 0 else -1.0
            res = opt.linprog(np.ones(17), A_eq=A_np, b_eq=rhs, bounds=(0, None), method="highs")
            assert res.success, f"Frame {f_idx} LP {k} failed"
            w_i = [max(0, int(round(float(val) * weight_scale))) for val in res.x]
            weights_int.append(w_i)

            # Exact pure-integer residual computation (identical to verifier!)
            residual = 0
            for col_c in range(16):
                pt = moving[col_c // 2]
                d_ax = col_c % 2
                total = 0
                for coeff, (ei, ej, sgn) in zip(w_i, edges):
                    if pt == ei or pt == ej:
                        delta = centers[pt][d_ax] - centers[ei + ej - pt][d_ax]
                        total += coeff * sgn * 2 * delta
                target = (1 if k % 2 == 0 else -1) if col_c == k // 2 else 0
                residual += abs(total - U * weight_scale * target)
            sw = sum(w_i)
            # Need residual + (16 + 8*R)*sw < U * weight_scale
            rem = U * weight_scale - residual - 16 * sw
            assert rem > 0
            r_k = (rem - 1) // (8 * sw)
            r_bound = min(r_bound, r_k)

        radius = int(r_bound) - 2  # conservative margin of 2 grid units
        # Final pure-integer assertion
        for k, w_i in enumerate(weights_int):
            residual = 0
            for col_c in range(16):
                pt = moving[col_c // 2]
                d_ax = col_c % 2
                total = 0
                for coeff, (ei, ej, sgn) in zip(w_i, edges):
                    if pt == ei or pt == ej:
                        delta = centers[pt][d_ax] - centers[ei + ej - pt][d_ax]
                        total += coeff * sgn * 2 * delta
                target = (1 if k % 2 == 0 else -1) if col_c == k // 2 else 0
                residual += abs(total - U * weight_scale * target)
            assert residual + (16 + 8 * radius) * sum(w_i) < U * weight_scale

        frames.append(
            {
                "anchor": [a, b],
                "centers": centers,
                "radius": radius,
                "weight_scale": weight_scale,
                "weights": weights_int,
            }
        )
    return frames


# ---------------------------------------------------------------------------
# 2. Exact Certificate-Emitting B&B Solver
# ---------------------------------------------------------------------------

def farkas_certificate_exact(pts, lo: int):
    """
    Like farkas_prunable_exact, but returns the exact integer certificate
    ["F", [[code, w], ...]] verified in 100% exact integer arithmetic (minimum > rhs),
    or None if no certificate found.
    Code encoding: code = 2 * (11 * i + j) + is_upper  (0 <= i < j < 11).
    """
    n = len(pts)
    assert n == 11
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
            code_base = 2 * (11 * i + j)
            ax = pts[i][0][0] - pts[j][0][1]
            bx = pts[i][0][1] - pts[j][0][0]
            ay = pts[i][1][0] - pts[j][1][1]
            by = pts[i][1][1] - pts[j][1][0]
            sx = ax + bx
            sy = ay + by

            # Lower bound (even): -sx*(xi-xj) - sy*(yi-yj) <= -(lo + ax*bx + ay*by)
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
                return ["F", [[code_base, 1]]]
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
                rows_raw.append((code_base, i, j, 0, -sx, -sy, rhs_lo))

            # Upper bound (odd): 4*sx*(xi-xj) + 4*sy*(yi-yj) <= 4*U2 + sx^2 + sy^2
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
                return ["F", [[code_base + 1, 1]]]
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
                rows_raw.append((code_base + 1, i, j, 1, 4 * sx, 4 * sy, rhs_hi))

    if not A_list:
        return None

    c = np.zeros(n_vars + 1, dtype=np.float64)
    c[n_vars] = 1.0
    bounds = [(0.0, wx[i] * inv_U) if d == 0 else (0.0, wy[i] * inv_U) for i in range(2, n) for d in (0, 1)] + [(0.0, None)]
    res = opt.linprog(c, A_ub=np.array(A_list, dtype=np.float64), b_ub=np.array(b_list, dtype=np.float64), bounds=bounds, method="highs")
    if not res.success or res.fun is None or res.fun <= 1e-11:
        return None
    marg = res.ineqlin.marginals
    if marg is None:
        return None
    w_fl = np.maximum(-marg, 0.0)
    scale = 10**8
    coef = [[0, 0] for _ in range(n)]
    rhs_tot = 0
    cert_pairs = []
    for idx, (code, i, j, is_up, cx, cy, rhs_r) in enumerate(rows_raw):
        wf = float(w_fl[idx]) * (0.25 if is_up else 1.0)
        wi = int(round(wf * scale))
        if wi <= 0:
            continue
        coef[i][0] += wi * cx
        coef[i][1] += wi * cy
        coef[j][0] -= wi * cx
        coef[j][1] -= wi * cy
        rhs_tot += wi * rhs_r
        cert_pairs.append([code, wi])

    if not cert_pairs:
        return None
    # Reduce weights by their GCD for compactness!
    g = math.gcd(*[w for _, w in cert_pairs])
    if g > 1:
        cert_pairs = [[code, w // g] for code, w in cert_pairs]
        rhs_tot //= g
        for i in range(n):
            coef[i][0] //= g
            coef[i][1] //= g

    minimum = 0
    for i in range(n):
        cx_i, cy_i = coef[i]
        minimum += cx_i * (pts[i][0][0] if cx_i >= 0 else pts[i][0][1])
        minimum += cy_i * (pts[i][1][0] if cy_i >= 0 else pts[i][1][1])
    if minimum > rhs_tot:
        return ["F", cert_pairs]
    return None


def build_orientations_with_meta(frames: list[dict]):
    """Build 24 orientations carrying (frame_idx, sx, sy, anchor_a, anchor_b, moving_core_ids, R_eff, pts_o)."""
    out = []
    for f_idx, f in enumerate(frames):
        a, b = f["anchor"]
        centers = f["centers"]
        radius = f["radius"]
        mov_core = [k for k in range(10) if k != a and k != b]
        for sx in (0, 1):
            for sy in (0, 1):
                pts_o = [(U - centers[k][0] if sx else centers[k][0], -centers[k][1] if sy else centers[k][1]) for k in mov_core]
                out.append((f_idx, sx, sy, a, b, mov_core, radius - 1, pts_o))
    return out


def match_local_certificate(pts, orientations_meta):
    """
    Return ["L", [frame_idx, sx, sy], labels_10] where labels_10[core_k] is the distinct slot
    in 0..10 assigned to core vertex core_k (with labels_10[a]=0, labels_10[b]=1 if sx==0 else 1,0),
    and every moving core box fits strictly inside center +- (radius - 1).
    """
    moving = pts[2:]
    for f_idx, sx, sy, a, b, mov_core, R_eff, tpl in orientations_meta:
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

        assigned = [-1] * 8
        def bt(ti: int, used_mask: int) -> bool:
            if ti == 8:
                return True
            for bi in adj[ti]:
                bit = 1 << bi
                if not (used_mask & bit):
                    assigned[ti] = bi
                    if bt(ti + 1, used_mask | bit):
                        return True
            return False

        if bt(0, 0):
            labels_10 = [-1] * 10
            labels_10[a] = 1 if sx else 0
            labels_10[b] = 0 if sx else 1
            for ti, core_k in enumerate(mov_core):
                labels_10[core_k] = assigned[ti] + 2
            assert len(set(labels_10)) == 10 and all(0 <= v < 11 for v in labels_10)
            return ["L", [f_idx, sx, sy], labels_10]
    return None


def choose_split_core_priority_meta(pts, orientations_meta) -> tuple[int, int, int]:
    moving = pts[2:]
    for mult in (1, 9):
        for _, _, _, _, _, _, R_eff, tpl in orientations_meta:
            W_cap = mult * R_eff
            adj = []
            ok = True
            for cx, cy in tpl:
                lo_x, hi_x = cx - W_cap, cx + W_cap
                lo_y, hi_y = cy - W_cap, cy + W_cap
                cands = [
                    bi
                    for bi, ((bx0, bx1), (by0, by1)) in enumerate(moving)
                    if bx0 <= hi_x and bx1 >= lo_x and by0 <= hi_y and by1 >= lo_y
                ]
                if not cands:
                    ok = False
                    break
                adj.append(cands)
            if not ok:
                continue

            assigned = [-1] * 8
            def bt(ti: int, used_mask: int) -> bool:
                if ti == 8:
                    return True
                for bi in adj[ti]:
                    bit = 1 << bi
                    if not (used_mask & bit):
                        assigned[ti] = bi
                        if bt(ti + 1, used_mask | bit):
                            return True
                return False

            if bt(0, 0):
                best = (0, -1, -1)
                for ti, bi in enumerate(assigned):
                    cx, cy = tpl[ti]
                    (bx0, bx1), (by0, by1) = moving[bi]
                    if bx0 < cx - R_eff or bx1 > cx + R_eff:
                        w = bx1 - bx0
                        if w > best[0]:
                            best = (w, bi + 2, 0)
                    if by0 < cy - R_eff or by1 > cy + R_eff:
                        w = by1 - by0
                        if w > best[0]:
                            best = (w, bi + 2, 1)
                if best[0] > 1:
                    return best
                for bi in assigned:
                    for axis in (0, 1):
                        w = moving[bi][axis][1] - moving[bi][axis][0]
                        if w > best[0]:
                            best = (w, bi + 2, axis)
                if best[0] > 1:
                    return best
    return max((p[k][1] - p[k][0], i, k) for i, p in enumerate(pts) for k in (0, 1))


def build_tree_for_root(root_boxes, lo: int, orientations_meta):
    counts = {"interval": 0, "local": 0, "cone": 0, "dual": 0, "split": 0}
    max_d = 0

    def visit(bs, d: int):
        nonlocal max_d
        if d > max_d:
            max_d = d
        bs = propagate_exact(bs, lo, U2)
        if bs is None:
            counts["interval"] += 1
            return 0
        cert = match_local_certificate(bs, orientations_meta)
        if cert is not None:
            counts["local"] += 1
            return cert
        cone = anchor_active_cone_prune_exact(bs)
        if cone is not None:
            counts["cone"] += 1
            return ["C", cone[0], cone[1], cone[2]]
        fark = farkas_certificate_exact(bs, lo)
        if fark is not None:
            counts["dual"] += 1
            return fark
        w, idx, axis = choose_split_core_priority_meta(bs, orientations_meta)
        if w <= 1:
            raise RuntimeError(f"Unresolved unit box at depth {d}")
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
        return [idx, axis, cut, visit(left, d + 1), visit(right, d + 1)]

    node = visit(list(root_boxes), 0)
    return node, counts, max_d


def _worker_solve_root(args):
    r_idx, root_boxes, lo, orientations_meta = args
    t0 = time.time()
    node, counts, md = build_tree_for_root(root_boxes, lo, orientations_meta)
    return r_idx, node, counts, md, round(time.time() - t0, 3)


def main():
    t0 = time.time()
    print("[1/4] Building exact Q(z_11*) algebra for B_10* and 6 pure-integer Lemma 3.1 frames...", flush=True)
    data = load_huang_results()
    b10 = build_exact_b10_algebra(data)
    frames = build_exact_integer_frames(b10)
    L11 = b10["L_11"]
    print(f"  L_11 = {L11}, exact pure-integer frame radii = {[f['radius'] for f in frames]}", flush=True)

    print("[2/4] Enumerating exact Grid B (4x8 rect dx=1/4, dy=7/32) canonical roots...", flush=True)
    g11_B = enumerate_grid_roots_exact(4, 8, 7, 8, 9, L11)
    assert g11_B["canon_roots"] == 75790
    cells, pool, ends, rlist = g11_B["cells"], g11_B["pool"], g11_B["ends"], g11_B["roots_list"]
    orient_meta = build_orientations_with_meta(frames)

    # Fast depth-0 interval filter in main process (71,841 of 75,790 close immediately!)
    print("[3/4] Running depth-0 interval filter + parallel full-forest certificate generation...", flush=True)
    t_gen = time.time()
    total_counts = {"interval": 0, "local": 0, "cone": 0, "dual": 0, "split": 0}
    nontrivial = {}
    todo = []
    for idx, tup in enumerate(rlist):
        boxes = list(ends) + [cells[pool[v]] for v in tup]
        if propagate_exact(boxes, L11, U2) is None:
            total_counts["interval"] += 1
        else:
            todo.append((idx, boxes, L11, orient_meta))
    print(f"  Depth-0 interval closed: {total_counts['interval']:,} / 75,790; solving {len(todo):,} remaining roots in parallel...", flush=True)

    # Sort todo with known hardest roots first for optimal multi-core load balancing!
    hard_first = {23791: 0, 23766: 1, 24347: 2, 67181: 3, 23840: 4, 24262: 5, 29776: 6, 29547: 7, 27732: 8, 67152: 9}
    todo.sort(key=lambda item: (hard_first.get(item[0], 100), item[0]))

    n_w = min(8, os.cpu_count() or 4)
    max_depth = 0
    done_cnt = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_w) as ex:
        for r_idx, node, counts, md, el in ex.map(_worker_solve_root, todo, chunksize=1):
            done_cnt += 1
            if node != 0:
                nontrivial[str(r_idx)] = node
            for k in total_counts:
                total_counts[k] += counts[k]
            if md > max_depth:
                max_depth = md
            if el >= 15.0 or done_cnt % 1000 == 0 or done_cnt == len(todo):
                print(
                    f"  progress {done_cnt:,}/{len(todo):,} (root {r_idx}: leaves={counts['interval']+counts['local']+counts['cone']+counts['dual']:,}, "
                    f"loc={counts['local']}, cone={counts['cone']}, d={md}, {el}s)",
                    flush=True,
                )

    total_leaves = total_counts["interval"] + total_counts["local"] + total_counts["cone"] + total_counts["dual"]
    assert total_leaves == 75790 + total_counts["split"], "Partition identity failed!"
    print(
        f"[4/4] ALL 75,790 ROOTS CERTIFIED in {time.time()-t_gen:.1f}s! "
        f"total_leaves={total_leaves:,}, counts={total_counts}, max_depth={max_depth}",
        flush=True,
    )

    # Sort nontrivial keys numerically for canonical deterministic JSON
    nontrivial_sorted = {str(k): nontrivial[str(k)] for k in sorted(int(k) for k in nontrivial)}
    cert = {
        "schema": "erdos103_n11_exact_certificate_v1",
        "theorem": "D(11) = sqrt(z_11*) and h(11) = infinity",
        "core_algebra": {k: v for k, v in b10.items() if not k.startswith("_")},
        "local_frames": frames,
        "global_tree": {
            "n": 11,
            "grid_U": U,
            "nx": 4,
            "ny": 8,
            "ymax_num": 7,
            "ymax_den": 8,
            "lower_squared_grid": L11,
            "roots": 75790,
            "nontrivial_count": len(nontrivial_sorted),
            "counts": total_counts,
            "total_leaves": total_leaves,
            "depth": max_depth,
            "nontrivial": nontrivial_sorted,
        },
    }

    OUT_CERT_GZ.parent.mkdir(parents=True, exist_ok=True)
    raw_bytes = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    with open(OUT_CERT_GZ, "wb") as fh:
        with gzip.GzipFile(filename="", mode="wb", compresslevel=6, fileobj=fh, mtime=0) as gz:
            gz.write(raw_bytes)
    gz_sha = hashlib.sha256(OUT_CERT_GZ.read_bytes()).hexdigest()
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    print(
        f"Wrote {OUT_CERT_GZ} ({OUT_CERT_GZ.stat().st_size:,} B gzipped, {len(raw_bytes):,} B raw; "
        f"gz_sha256={gz_sha}, raw_sha256={raw_sha}, total_elapsed={time.time()-t0:.1f}s)",
        flush=True,
    )


if __name__ == "__main__":
    main()
