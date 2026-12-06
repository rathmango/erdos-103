#!/usr/bin/env python3
"""
Cycle 30 — Spec 005 v3 Exact Deterministic Closure Test (Refined Card-1)
Spec: research/specs/005-cycle30-h2-killtest-v3.spec.md
Seal: research/seals/005-cycle30-h2-killtest-v3.seal.json

Implements:
  - Extremal diameter-multiplicity WLOG reduction (`A* in argmin m(A)`) ->
    Exact Integer Anchor Active-Cone Pruning (`anchor_active_cone_prune_exact`,
    explicit certified integer witness h != 0, degree-<3 shortcut OMITTED).
  - Core-Priority Rattler Freeze branching (soundness-neutral).
  - Stage 3A: Closed-arc `|c - p| <= 8/25` interval proof, 41/41 `(p_11, v_4)` arc
    inflated-box & deterministic descent tests, `n = 9` exact full-tree (`27,126` baseline
    + cone check + 12 `S*` walks), and `m = 6` `B_10* U {p_11^cert}` + `n = 11` figure
    (`row["packing"]`) zero-false-exclusion descents.
  - Stage 3B: Exact deterministic closure across ALL 37 open Grid B roots at
    `B_cap = 50,000` leaves/root, plus unified full 75,790-root exact pass if 37/37 close.
"""

from __future__ import annotations

import concurrent.futures
import json
import math
import os
import time
from pathlib import Path

import mpmath as mp
import numpy as np

from cycle30_h2_killtest import (
    EXPECTED_RESULTS_SHA,
    U,
    U2,
    build_frame_orientations,
    enumerate_grid_roots_exact,
    farkas_prunable_exact,
    load_huang_results,
    matches_rigidity_core,
    normalize_to_frame_mp,
    propagate_exact,
    refine_packing_mp,
    run_gate_1a,
)

OUT_JSON = Path("experiments/results/cycle30_h2_v3_closure.json")

# Exact 37 open Grid B roots at B_cap = 5,000 from Audit 006 §4.2
OPEN_37_ROOTS = [
    7943, 7948, 23742, 23766, 23785, 23791, 23792, 23815, 23817, 23837,
    23840, 23909, 23932, 24163, 24262, 24263, 24344, 24347, 24348, 25107,
    27726, 27732, 28220, 29161, 29547, 29552, 29586, 29776, 29778, 33913,
    33960, 34045, 67152, 67155, 67178, 67181, 68444,
]

# Exact 7 rattler-anchored (p_11, v_4) arc roots from Audit 006 §5.2
ARC_7_ROOTS = [23791, 23817, 23840, 23909, 24347, 29776, 34045]


# ---------------------------------------------------------------------------
# Refined Card-1 Core Rules: Exact Integer Anchor Active-Cone Pruning +
# Core-Priority Rattler Freeze
# ---------------------------------------------------------------------------

def anchor_active_cone_prune_exact(pts) -> tuple[int, int, int] | None:
    """
    Sound exact-integer pruning for minimum-diameter-edge-count global minimizers
    A* in argmin_{A in Omega(D*)} m(A).
    Returns certified integer witness (anchor_idx, hx, hy) if strictly prunable, else None.
    NO degree-<3 shortcut is used; every prune requires an explicit exact-integer h != (0,0)
    verified uniformly over all box endpoints.
    """
    n = len(pts)
    # Exact integer upper bound S_max >= s* = (U / D*)^2 for any global minimizer in pts
    s_max = None
    for i in range(n):
        ix0, ix1 = pts[i][0]
        iy0, iy1 = pts[i][1]
        for j in range(i + 1, n):
            jx0, jx1 = pts[j][0]
            jy0, jy1 = pts[j][1]
            dx_max = max(ix1 - jx0, jx1 - ix0)
            dy_max = max(iy1 - jy0, jy1 - iy0)
            d2_max = dx_max * dx_max + dy_max * dy_max
            if s_max is None or d2_max < s_max:
                s_max = d2_max

    for a in (0, 1):
        ax = 0 if a == 0 else U
        ay = 0
        cand_u = []
        cand_d = []
        for j in range(n):
            if j == a:
                continue
            bx0, bx1 = pts[j][0]
            by0, by1 = pts[j][1]
            dx_min = max(0, ax - bx1, bx0 - ax)
            dy_min = max(0, ay - by1, by0 - ay)
            if dx_min * dx_min + dy_min * dy_min <= s_max:
                cand_u.append(j)
            dx_max = max(ax - bx0, bx1 - ax)
            dy_max = max(ay - by0, by1 - ay)
            if dx_max * dx_max + dy_max * dy_max >= U2:
                cand_d.append(j)

        # Build corner direction vectors w requiring w . h > 0:
        #   j in cand_u: (p_a - q) . h > 0
        #   j in cand_d: (q - p_a) . h > 0
        angles = []
        zero_vec = False
        for j in cand_u:
            bx0, bx1 = pts[j][0]
            by0, by1 = pts[j][1]
            for qx in (bx0, bx1):
                for qy in (by0, by1):
                    vx, vy = ax - qx, ay - qy
                    if vx == 0 and vy == 0:
                        zero_vec = True
                        break
                    angles.append(math.atan2(float(vy), float(vx)))
                if zero_vec:
                    break
            if zero_vec:
                break
        if zero_vec:
            continue

        for j in cand_d:
            bx0, bx1 = pts[j][0]
            by0, by1 = pts[j][1]
            for qx in (bx0, bx1):
                for qy in (by0, by1):
                    vx, vy = qx - ax, qy - ay
                    if vx == 0 and vy == 0:
                        zero_vec = True
                        break
                    angles.append(math.atan2(float(vy), float(vx)))
                if zero_vec:
                    break
            if zero_vec:
                break
        if zero_vec or not angles:
            continue

        angles.sort()
        m_ang = len(angles)
        best_gap = -1.0
        best_mid = 0.0
        for k in range(m_ang):
            if k + 1 < m_ang:
                g = angles[k + 1] - angles[k]
                mid = angles[k] + 0.5 * g
            else:
                g = (angles[0] + 2.0 * math.pi) - angles[k]
                mid = angles[k] + 0.5 * g
            if g > best_gap:
                best_gap = g
                best_mid = mid

        if best_gap <= math.pi + 1e-12:
            continue

        theta_h = best_mid + math.pi
        hx = int(round(math.cos(theta_h) * 1_000_000))
        hy = int(round(math.sin(theta_h) * 1_000_000))
        if hx == 0 and hy == 0:
            continue

        # 100% EXACT INTEGER VERIFICATION (zero float trust!)
        ok = True
        for j in cand_u:
            bx0, bx1 = pts[j][0]
            by0, by1 = pts[j][1]
            min_dot = min((ax - bx0) * hx, (ax - bx1) * hx) + min((ay - by0) * hy, (ay - by1) * hy)
            if min_dot <= 0:
                ok = False
                break
        if not ok:
            continue
        for j in cand_d:
            bx0, bx1 = pts[j][0]
            by0, by1 = pts[j][1]
            max_dot = max((ax - bx0) * hx, (ax - bx1) * hx) + max((ay - by0) * hy, (ay - by1) * hy)
            if max_dot >= 0:
                ok = False
                break
        if ok:
            return (a, hx, hy)
    return None


def choose_split_core_priority(pts, orientations, enable_freeze: bool = True) -> tuple[int, int, int]:
    """
    Soundness-neutral branching selector.
    When `enable_freeze` is True and 8 of 9 moving boxes overlap a B_10* orientation
    within +-R_eff (or +-9*R_eff coarse capture window) with at least one of those 8
    boxes not yet strictly inside +-R_eff, pick the widest coordinate among those
    non-contained core boxes (withholding splits on the 9th rattler box).
    Otherwise fall back to standard widest-coordinate split.
    """
    if enable_freeze and len(pts) == 11:
        moving = pts[2:]
        for mult in (1, 9):
            for R_eff, tpl in orientations:
                W_cap = mult * R_eff
                m_tpl = len(tpl)  # 8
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

                assigned = [-1] * m_tpl
                def bt(ti: int, used_mask: int) -> bool:
                    if ti == m_tpl:
                        return True
                    for bi in adj[ti]:
                        bit = 1 << bi
                        if not (used_mask & bit):
                            assigned[ti] = bi
                            if bt(ti + 1, used_mask | bit):
                                return True
                    return False

                if bt(0, 0):
                    # First prefer splitting core boxes that still protrude outside +-R_eff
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
                    # Otherwise widest among all 8 matched core boxes
                    for bi in assigned:
                        for axis in (0, 1):
                            w = moving[bi][axis][1] - moving[bi][axis][0]
                            if w > best[0]:
                                best = (w, bi + 2, axis)
                    if best[0] > 1:
                        return best

    return max((p[k][1] - p[k][0], i, k) for i, p in enumerate(pts) for k in (0, 1))


def solve_root_v3(
    root_boxes,
    lo: int,
    orientations,
    b_cap: int = 50_000,
    enable_cone: bool = True,
    enable_freeze: bool = True,
):
    """
    Exact deterministic B&B solver with:
      propagate_exact -> matches_rigidity_core -> anchor_active_cone_prune_exact -> farkas_prunable_exact -> split.
    Returns dict with exact closed status, leaf breakdown, max_depth, hit_w1, and deepest open box if unclosed.
    """
    stack = [(list(root_boxes), 0)]
    leaves = 0
    counts = {"interval": 0, "local": 0, "cone": 0, "dual": 0, "split": 0}
    max_d = 0
    deepest_open = (-1, None)

    while stack:
        if leaves + len(stack) > b_cap:
            return {
                "closed": False,
                "hit_w1": False,
                "leaves_or_lb": leaves + len(stack),
                "counts": counts,
                "max_d": max_d,
                "deepest_open": deepest_open,
            }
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
        if enable_cone and anchor_active_cone_prune_exact(bs) is not None:
            leaves += 1
            counts["cone"] += 1
            continue
        if farkas_prunable_exact(bs, lo):
            leaves += 1
            counts["dual"] += 1
            continue

        if d > deepest_open[0]:
            deepest_open = (d, bs)

        w, idx, axis = choose_split_core_priority(bs, orientations, enable_freeze=enable_freeze)
        if w <= 1:
            return {
                "closed": False,
                "hit_w1": True,
                "leaves_or_lb": leaves + len(stack) + 1,
                "counts": counts,
                "max_d": max_d,
                "deepest_open": (d, bs),
            }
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

    return {
        "closed": True,
        "hit_w1": False,
        "leaves_or_lb": leaves,
        "counts": counts,
        "max_d": max_d,
        "deepest_open": None,
    }


def _v3_worker_roots(args):
    items, lo, orientations, b_cap, enable_cone, enable_freeze = args
    out = []
    for r_idx, root_boxes in items:
        t0 = time.time()
        r = solve_root_v3(
            root_boxes, lo, orientations, b_cap=b_cap, enable_cone=enable_cone, enable_freeze=enable_freeze
        )
        r["root_idx"] = r_idx
        r["elapsed_sec"] = round(time.time() - t0, 3)
        out.append(r)
    return out


# ---------------------------------------------------------------------------
# Stage 3A: Exact closed-arc bound, 41 arc descents, n=9 & m=6 non-exclusion
# ---------------------------------------------------------------------------

def circle_intersections_mp(c1, r1, c2, r2):
    """Exact high-precision intersections of two circles."""
    dx = c2[0] - c1[0]
    dy = c2[1] - c1[1]
    d = mp.hypot(dx, dy)
    a = (r1 * r1 - r2 * r2 + d * d) / (2 * d)
    h = mp.sqrt(r1 * r1 - a * a)
    xm = c1[0] + a * dx / d
    ym = c1[1] + a * dy / d
    rx = -dy * h / d
    ry = dx * h / d
    return [(xm + rx, ym + ry), (xm - rx, ym - ry)]


def compute_exact_diam4_arc_mp(res_1a: dict):
    """
    Compute the exact closed diam(4) arc endpoints (end A = unit(10) cap diam(4)
    or unit(1) cap unit(10) cap diam(4), end B = unit(0) cap diam(4)) in B_10*
    unit-separation coordinates, and certify rigorously with mpmath.iv that
    max_{p on arc} |c - p| <= 8/25 = 0.32.
    """
    mp.mp.dps = 80
    pts11 = res_1a["_pts11_mp"]
    core10 = res_1a["_core10"]
    D11 = mp.mpf(res_1a["n11_D_50digits"])
    v4 = pts11[4]
    v0 = pts11[0]
    v10 = pts11[10]
    p_json = pts11[2]

    # Find exact arc endpoints: circle(v4, D11) intersected with unit circles of v0 and v10
    def pick_near_pocket(cands):
        return min(cands, key=lambda q: mp.hypot(q[0] - p_json[0], q[1] - p_json[1]))

    end_u10 = pick_near_pocket(circle_intersections_mp(v4, D11, v10, mp.mpf(1)))
    end_u0 = pick_near_pocket(circle_intersections_mp(v4, D11, v0, mp.mpf(1)))

    phi_10 = mp.atan2(end_u10[1] - v4[1], end_u10[0] - v4[0])
    phi_0 = mp.atan2(end_u0[1] - v4[1], end_u0[0] - v4[0])
    phi_lo, phi_hi = (phi_10, phi_0) if phi_10 < phi_0 else (phi_0, phi_10)

    # Check feasibility of both endpoints against all 10 core points
    for name, ep in (("end_u10", end_u10), ("end_u0", end_u0)):
        dmin = min(mp.hypot(ep[0] - pts11[i][0], ep[1] - pts11[i][1]) for i in core10)
        dmax = max(mp.hypot(ep[0] - pts11[i][0], ep[1] - pts11[i][1]) for i in core10)
        assert dmin >= mp.mpf(1) - mp.mpf("1e-50"), f"{name} violates unit sep: {dmin}"
        assert dmax <= D11 + mp.mpf("1e-50"), f"{name} violates diam: {dmax}"

    # Rigorous interval upper bound on |c - p(phi)| across the ENTIRE closed [phi_lo, phi_hi]
    mp.iv.dps = 50
    num_x, den_x = map(int, res_1a["n11_rattler_open_ball"]["opt_center_rational"][0].split("/"))
    num_y, den_y = map(int, res_1a["n11_rattler_open_ball"]["opt_center_rational"][1].split("/"))
    cx_iv = mp.iv.mpf(num_x) / mp.iv.mpf(den_x)
    cy_iv = mp.iv.mpf(num_y) / mp.iv.mpf(den_y)
    v4x_iv = mp.iv.mpf([v4[0] - mp.mpf("1e-55"), v4[0] + mp.mpf("1e-55")])
    v4y_iv = mp.iv.mpf([v4[1] - mp.mpf("1e-55"), v4[1] + mp.mpf("1e-55")])
    D_iv = mp.iv.mpf([D11 - mp.mpf("1e-55"), D11 + mp.mpf("1e-55")])

    n_sub = 200
    max_dist_hi = mp.mpf(0)
    span = phi_hi - phi_lo
    for s in range(n_sub):
        a_s = phi_lo + span * s / n_sub - mp.mpf("1e-40")
        b_s = phi_lo + span * (s + 1) / n_sub + mp.mpf("1e-40")
        phi_iv = mp.iv.mpf([a_s, b_s])
        px_iv = v4x_iv + D_iv * mp.iv.cos(phi_iv)
        py_iv = v4y_iv + D_iv * mp.iv.sin(phi_iv)
        d_iv = mp.iv.sqrt((px_iv - cx_iv) ** 2 + (py_iv - cy_iv) ** 2)
        if mp.mpf(d_iv.b) > max_dist_hi:
            max_dist_hi = mp.mpf(d_iv.b)

    return {
        "phi_lo": float(phi_lo),
        "phi_hi": float(phi_hi),
        "arc_angle_rad": float(phi_hi - phi_lo),
        "arc_length_unit_scale": float((phi_hi - phi_lo) * D11),
        "rigorous_max_dist_c_to_arc_hi": float(max_dist_hi),
        "le_8_over_25": bool(max_dist_hi <= mp.mpf(8) / mp.mpf(25)),
        "_phi_lo_mp": phi_lo,
        "_phi_hi_mp": phi_hi,
        "_v4_mp": v4,
        "_D11_mp": D11,
    }


def deterministic_descent_test(
    pts_mp,
    a: int,
    b: int,
    lo: int,
    g_info: dict,
    orientations,
    enable_cone: bool,
    enable_freeze: bool,
    expect_outcome: str,
):
    """
    Find all canonical Grid B (or n=9) roots containing a normalized placement of pts_mp
    anchored at (a, b) across (sx, sy) in {0,1}^2, and descend deterministically following
    the exact feasible point under the v3 engine.
    """
    mp.mp.dps = 80
    norm = normalize_to_frame_mp(pts_mp, a, b)
    dx, dy, ymax_U = g_info["dx"], g_info["dy"], g_info["ymax_U"]
    nx, ny = g_info["nx"], g_info["ny"]
    idx_to_pos, mirror_pos = g_info["idx_to_pos"], g_info["mirror_pos"]
    roots_set = set(g_info["roots_list"])
    cells, pool, ends = g_info["cells"], g_info["pool"], g_info["ends"]
    n_pts = len(pts_mp)

    outcomes = []
    seen_canonical = set()
    for sx in (0, 1):
        for sy in (0, 1):
            mov = []
            ok = True
            for idx_p, (px, py) in enumerate(norm):
                if idx_p in (a, b):
                    continue
                x_u = float((mp.mpf(1) - px if sx else px) * U)
                y_u = float((-py if sy else py) * U)
                ix = min(nx - 1, max(0, int(math.floor(x_u / dx))))
                iy = min(ny - 1, max(0, int(math.floor((y_u + ymax_U) / dy))))
                cid = ny * ix + iy
                if cid not in idx_to_pos:
                    ok = False
                    break
                mov.append((idx_to_pos[cid], x_u, y_u))
            if not ok or len({m[0] for m in mov}) != n_pts - 2:
                continue
            mov.sort(key=lambda t: t[0])
            tup = tuple(m[0] for m in mov)
            if tup not in roots_set:
                continue
            if tup in seen_canonical:
                continue
            seen_canonical.add(tup)

            # Exact root boxes + deterministic descent following true (x_u, y_u)
            bs = list(ends) + [cells[pool[v]] for v in tup]
            coords_u = [(0.0, 0.0), (float(U), 0.0)] + [(m[1], m[2]) for m in mov]
            status = None
            final_d = 0
            for d in range(350):
                final_d = d
                bs = propagate_exact(bs, lo, U2)
                if bs is None:
                    status = "interval"
                    break
                # Verify true point is still inside bs (outward by 1e-6 for float conversion)
                for k in range(2, n_pts):
                    tx, ty = coords_u[k]
                    assert bs[k][0][0] - 1e-3 <= tx <= bs[k][0][1] + 1e-3, f"lost x at d={d}"
                    assert bs[k][1][0] - 1e-3 <= ty <= bs[k][1][1] + 1e-3, f"lost y at d={d}"
                if matches_rigidity_core(bs, orientations):
                    status = "local"
                    break
                if enable_cone and anchor_active_cone_prune_exact(bs) is not None:
                    status = "cone"
                    break
                if farkas_prunable_exact(bs, lo):
                    status = "dual"
                    break
                w, idx, axis = choose_split_core_priority(bs, orientations, enable_freeze=enable_freeze)
                if w <= 1:
                    status = "w1_unresolved"
                    break
                lo_c, hi_c = bs[idx][axis]
                cut = (lo_c + hi_c) // 2
                tval = coords_u[idx][axis]
                if axis == 0:
                    bs[idx] = ((lo_c, cut) if tval <= cut else (cut, hi_c), bs[idx][1])
                else:
                    bs[idx] = (bs[idx][0], (lo_c, cut) if tval <= cut else (cut, hi_c))
            outcomes.append({"status": status, "depth": final_d, "ok": status == expect_outcome})
    return outcomes


def run_stage_3a(data: dict, res_1a: dict, g9: dict, g11_B: dict, L9: int, L11: int, orient9, orient11) -> dict:
    t0 = time.time()
    # 3A.1: Rigorous closed-arc |c - p| <= 8/25 bound
    arc = compute_exact_diam4_arc_mp(res_1a)
    print(
        f"[3A.1] Closed diam(4) arc: angle={arc['arc_angle_rad']:.6f} rad, len={arc['arc_length_unit_scale']:.4f}, "
        f"rigorous max|c-p|={arc['rigorous_max_dist_c_to_arc_hi']:.6f} <= 8/25 ({arc['le_8_over_25']})",
        flush=True,
    )

    # 3A.2: 41 equally spaced placements along the closed diam(4) arc
    mp.mp.dps = 80
    phi_lo, phi_hi = arc["_phi_lo_mp"], arc["_phi_hi_mp"]
    v4, D11 = arc["_v4_mp"], arc["_D11_mp"]
    base_pts = list(res_1a["_pts11_mp"])

    inflated_stats = {str(e): {"pruned": 0, "total": 0} for e in (8, 7, 6)}
    arc_descent_outcomes = []
    arc_roots_seen = set()
    root_idx_map = {tup: idx for idx, tup in enumerate(g11_B["roots_list"])}

    for k in range(41):
        phi = phi_lo + (phi_hi - phi_lo) * mp.mpf(k) / mp.mpf(40)
        pts_k = list(base_pts)
        pts_k[2] = (v4[0] + D11 * mp.cos(phi), v4[1] + D11 * mp.sin(phi))

        # Inflated-box cone pruning check at w = 2^-8, 2^-7, 2^-6 (normalized units)
        norm_k = normalize_to_frame_mp(pts_k, 2, 4)
        mov_k = [norm_k[i] for i in range(11) if i not in (2, 4)]
        for exp in (8, 7, 6):
            half_w = (U >> exp) // 2
            box_k = [((0, 0), (0, 0)), ((U, U), (0, 0))] + [
                (
                    (int(math.floor(float(x * U))) - half_w, int(math.ceil(float(x * U))) + half_w),
                    (int(math.floor(float(y * U))) - half_w, int(math.ceil(float(y * U))) + half_w),
                )
                for (x, y) in mov_k
            ]
            inflated_stats[str(exp)]["total"] += 1
            if anchor_active_cone_prune_exact(box_k) is not None:
                inflated_stats[str(exp)]["pruned"] += 1

        # Deterministic top-down descent from Grid B canonical root (a=2, b=4)
        descs = deterministic_descent_test(
            pts_k, 2, 4, L11, g11_B, orient11, enable_cone=True, enable_freeze=True, expect_outcome="cone"
        )
        assert len(descs) >= 1, f"Arc point {k} missed all Grid B roots!"
        arc_descent_outcomes.extend(descs)

    arc_cone_closed = sum(1 for d in arc_descent_outcomes if d["status"] == "cone")
    arc_max_d = max(d["depth"] for d in arc_descent_outcomes)
    print(
        f"[3A.2] 41 arc placements: inflated cone prune {inflated_stats}; "
        f"top-down descents={arc_cone_closed}/{len(arc_descent_outcomes)} closed by cone (max_d={arc_max_d})",
        flush=True,
    )

    # 3A.3a: n = 9 full-tree verification (WITHOUT cone -> 27,126 exact; WITH cone -> check 0 false excl)
    t9 = time.time()
    n_w = min(8, os.cpu_count() or 4)
    g9_items = [
        (idx, list(g9["ends"]) + [g9["cells"][g9["pool"][v]] for v in tup])
        for idx, tup in enumerate(g9["roots_list"])
    ]
    cs9 = max(1, (len(g9_items) + n_w * 4 - 1) // (n_w * 4))
    n9_no_cone_tot = {"interval": 0, "local": 0, "cone": 0, "dual": 0, "split": 0}
    n9_with_cone_tot = {"interval": 0, "local": 0, "cone": 0, "dual": 0, "split": 0}
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_w) as ex:
        for rc in ex.map(_v3_worker_roots, [(g9_items[i : i + cs9], L9, orient9, 50000, False, False) for i in range(0, len(g9_items), cs9)]):
            for r in rc:
                assert r["closed"]
                for k in n9_no_cone_tot:
                    n9_no_cone_tot[k] += r["counts"][k]
        for rc in ex.map(_v3_worker_roots, [(g9_items[i : i + cs9], L9, orient9, 50000, True, False) for i in range(0, len(g9_items), cs9)]):
            for r in rc:
                assert r["closed"]
                for k in n9_with_cone_tot:
                    n9_with_cone_tot[k] += r["counts"][k]
    n9_leaves_no_cone = n9_no_cone_tot["interval"] + n9_no_cone_tot["local"] + n9_no_cone_tot["dual"]
    n9_leaves_with_cone = n9_with_cone_tot["interval"] + n9_with_cone_tot["local"] + n9_with_cone_tot["cone"] + n9_with_cone_tot["dual"]
    print(
        f"[3A.3a] n=9 full tree ({time.time()-t9:.1f}s): no_cone={n9_leaves_no_cone:,} (expect 27,126, local={n9_no_cone_tot['local']}); "
        f"with_cone={n9_leaves_with_cone:,} (cone={n9_with_cone_tot['cone']:,}, local={n9_with_cone_tot['local']})",
        flush=True,
    )

    # 3A.3b: m = 6 non-exclusion on B_10* U {p_11^cert} (all 6 core diam frames) AND n=11 figure (row["packing"])
    pts11_cheb = list(res_1a["_pts11_mp"])
    num_x, den_x = map(int, res_1a["n11_rattler_open_ball"]["opt_center_rational"][0].split("/"))
    num_y, den_y = map(int, res_1a["n11_rattler_open_ball"]["opt_center_rational"][1].split("/"))
    pts11_cheb[2] = (mp.mpf(num_x) / mp.mpf(den_x), mp.mpf(num_y) / mp.mpf(den_y))

    cheb_descs = []
    for a, b in res_1a["_d11"]:
        cheb_descs.extend(
            deterministic_descent_test(
                pts11_cheb, a, b, L11, g11_B, orient11, enable_cone=True, enable_freeze=True, expect_outcome="local"
            )
        )

    fig11 = data["illustrated"][0]["packing"]
    _, pts11_fig, _ = refine_packing_mp(fig11, dps=80)
    d11_fig = [(i, j) for (i, j, k) in fig11["edges"] if k == 2]
    fig_descs = []
    for a, b in d11_fig:
        fig_descs.extend(
            deterministic_descent_test(
                pts11_fig, a, b, L11, g11_B, orient11, enable_cone=True, enable_freeze=True, expect_outcome="local"
            )
        )

    cheb_ok = all(d["ok"] for d in cheb_descs) and len(cheb_descs) > 0
    fig_ok = all(d["ok"] for d in fig_descs) and len(fig_descs) > 0
    print(
        f"[3A.3b] m=6 non-exclusion descents: B10+cheb {sum(d['ok'] for d in cheb_descs)}/{len(cheb_descs)} local (max_d={max(d['depth'] for d in cheb_descs)}); "
        f"n=11 figure {sum(d['ok'] for d in fig_descs)}/{len(fig_descs)} local (max_d={max(d['depth'] for d in fig_descs)})",
        flush=True,
    )

    stage3a_pass = (
        arc["le_8_over_25"]
        and arc_cone_closed == len(arc_descent_outcomes)
        and n9_leaves_no_cone == 27126
        and n9_with_cone_tot["local"] == 13
        and cheb_ok
        and fig_ok
    )

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "stage_3a_pass": stage3a_pass,
        "closed_arc_bound": {k: v for k, v in arc.items() if not k.startswith("_")},
        "arc_41_inflated_cone": inflated_stats,
        "arc_41_descents": {
            "total": len(arc_descent_outcomes),
            "closed_by_cone": arc_cone_closed,
            "max_depth": arc_max_d,
            "statuses": {s: sum(1 for d in arc_descent_outcomes if d["status"] == s) for s in set(d["status"] for d in arc_descent_outcomes)},
        },
        "n9_verification": {
            "no_cone_leaves": n9_leaves_no_cone,
            "no_cone_counts": n9_no_cone_tot,
            "with_cone_leaves": n9_leaves_with_cone,
            "with_cone_counts": n9_with_cone_tot,
        },
        "m6_cheb_descents": {"count": len(cheb_descs), "all_local": cheb_ok, "max_depth": max(d["depth"] for d in cheb_descs), "details": cheb_descs},
        "m6_figure_descents": {"count": len(fig_descs), "all_local": fig_ok, "max_depth": max(d["depth"] for d in fig_descs), "details": fig_descs},
    }


def inspect_box_summary(bs, D11_f: float) -> dict:
    pts = np.array([[(p[0][0] + p[0][1]) / (2.0 * U), (p[1][0] + p[1][1]) / (2.0 * U)] for p in bs])
    widths = [max(p[0][1] - p[0][0], p[1][1] - p[1][0]) for p in bs]
    dists = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=2)
    np.fill_diagonal(dists, 1e9)
    dmin = float(np.min(dists))
    np.fill_diagonal(dists, 0.0)
    dmax = float(np.max(dists))
    return {
        "center_ratio_dmax_over_dmin": round(dmax / dmin, 8) if dmin > 0 else None,
        "vs_D11_star": round(dmax / dmin - D11_f, 8) if dmin > 0 else None,
        "max_box_width_grid": int(max(widths)),
        "min_free_box_width_grid": int(min(widths[2:])),
    }


def run_stage_3b(res_1a: dict, g11_B: dict, L11: int, orient11, stage_3a: dict) -> dict:
    t0 = time.time()
    n_w = min(8, os.cpu_count() or 4)
    D11_f = float(res_1a["n11_D_50digits"])
    cells, pool, ends = g11_B["cells"], g11_B["pool"], g11_B["ends"]
    roots_list = g11_B["roots_list"]

    # Step 3B.1: Deterministic B_cap = 50,000 test across ALL 37 open roots
    items_37 = [
        (r_idx, list(ends) + [cells[pool[v]] for v in roots_list[r_idx]])
        for r_idx in OPEN_37_ROOTS
    ]
    print(f"[3B.1] Running v3 exact engine (cone + core-priority freeze, B_cap=50,000) on ALL 37 open Grid B roots...", flush=True)
    # 1 root per task for optimal load balancing
    chunks_37 = [([it], L11, orient11, 50_000, True, True) for it in items_37]
    results_37 = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_w) as ex:
        for rc in ex.map(_v3_worker_roots, chunks_37):
            results_37.extend(rc)
    results_37.sort(key=lambda r: r["root_idx"])

    arc_set = set(ARC_7_ROOTS)
    closed_37 = 0
    arc_closed_7 = 0
    arc_w1_hits = 0
    sum_leaves_37 = 0
    agg_37 = {"interval": 0, "local": 0, "cone": 0, "dual": 0, "split": 0}
    open_reports = []
    per_root_table = []

    for r in results_37:
        r_idx = r["root_idx"]
        is_arc = r_idx in arc_set
        if r["closed"]:
            closed_37 += 1
            if is_arc:
                arc_closed_7 += 1
        elif is_arc and r["hit_w1"]:
            arc_w1_hits += 1
        sum_leaves_37 += r["leaves_or_lb"]
        for k in agg_37:
            agg_37[k] += r["counts"][k]
        row = {
            "root_idx": r_idx,
            "is_arc_7": is_arc,
            "closed": r["closed"],
            "hit_w1": r["hit_w1"],
            "leaves_or_lb": r["leaves_or_lb"],
            "counts": r["counts"],
            "max_d": r["max_d"],
            "elapsed_sec": r["elapsed_sec"],
        }
        if not r["closed"] and r["deepest_open"] is not None and r["deepest_open"][1] is not None:
            row["deepest_box_summary"] = inspect_box_summary(r["deepest_open"][1], D11_f)
            open_reports.append(row)
        per_root_table.append(row)
        print(
            f"  root {r_idx:5d} {'[ARC]' if is_arc else '     '}: closed={str(r['closed']):5s} "
            f"leaves={r['leaves_or_lb']:6,d} (iv={r['counts']['interval']}, dual={r['counts']['dual']}, "
            f"cone={r['counts']['cone']}, loc={r['counts']['local']}) max_d={r['max_d']:2d} ({r['elapsed_sec']}s)",
            flush=True,
        )

    print(
        f"[3B.1] Summary ({time.time()-t0:.1f}s): closed={closed_37}/37 (arc={arc_closed_7}/7), "
        f"sum_leaves_37={sum_leaves_37:,}, counts={agg_37}",
        flush=True,
    )

    # Step 3B.2: If 37/37 closed, run ONE unified full-forest exact pass across ALL 75,790 Grid B roots!
    full_forest = None
    if closed_37 == 37:
        t_full = time.time()
        print("[3B.2] 37/37 CLOSED!! Running unified full-forest exact v3 pass across ALL 75,790 Grid B roots...", flush=True)
        # Fast depth-0 filter first in main process, then parallel exact solve on nontrivial roots
        d0_counts = {"interval": 0, "local": 0, "cone": 0, "dual": 0}
        nontriv_items = []
        for idx, tup in enumerate(roots_list):
            boxes = list(ends) + [cells[pool[v]] for v in tup]
            bs = propagate_exact(boxes, L11, U2)
            if bs is None:
                d0_counts["interval"] += 1
            elif matches_rigidity_core(bs, orient11):
                d0_counts["local"] += 1
            elif anchor_active_cone_prune_exact(bs) is not None:
                d0_counts["cone"] += 1
            elif farkas_prunable_exact(bs, L11):
                d0_counts["dual"] += 1
            else:
                nontriv_items.append((idx, boxes))
        print(f"  [3B.2] Depth-0 ({time.time()-t_full:.1f}s): d0={d0_counts}, nontrivial_roots={len(nontriv_items):,}", flush=True)
        cs = max(1, (len(nontriv_items) + n_w * 8 - 1) // (n_w * 8))
        full_counts = {"interval": d0_counts["interval"], "local": d0_counts["local"], "cone": d0_counts["cone"], "dual": d0_counts["dual"], "split": 0}
        full_open = 0
        full_w1 = 0
        full_max_d = 0
        max_root_leaves = (0, -1)
        with concurrent.futures.ProcessPoolExecutor(max_workers=n_w) as ex:
            for rc in ex.map(_v3_worker_roots, [(nontriv_items[i : i + cs], L11, orient11, 50_000, True, True) for i in range(0, len(nontriv_items), cs)]):
                for r in rc:
                    if not r["closed"]:
                        full_open += 1
                        if r["hit_w1"]:
                            full_w1 += 1
                    for k in full_counts:
                        full_counts[k] += r["counts"][k]
                    if r["max_d"] > full_max_d:
                        full_max_d = r["max_d"]
                    if r["leaves_or_lb"] > max_root_leaves[0]:
                        max_root_leaves = (r["leaves_or_lb"], r["root_idx"])
        total_leaves = full_counts["interval"] + full_counts["local"] + full_counts["cone"] + full_counts["dual"]
        full_forest = {
            "n_roots": len(roots_list),
            "d0_counts": d0_counts,
            "nontrivial_roots": len(nontriv_items),
            "n_open_roots": full_open,
            "n_w1_unresolved": full_w1,
            "total_leaves": total_leaves,
            "counts": full_counts,
            "partition_identity_ok": (total_leaves == len(roots_list) + full_counts["split"]) if full_open == 0 else False,
            "max_depth": full_max_d,
            "largest_root_leaves": max_root_leaves[0],
            "largest_root_idx": max_root_leaves[1],
            "elapsed_sec": round(time.time() - t_full, 3),
        }
        print(
            f"  [3B.2] FULL 75,790-ROOT EXACT FOREST COMPLETE ({full_forest['elapsed_sec']}s): "
            f"total_leaves={total_leaves:,}, open={full_open}, w1={full_w1}, counts={full_counts}, "
            f"max_d={full_max_d}, partition_ok={full_forest['partition_identity_ok']}",
            flush=True,
        )

    # Pre-registered verdict
    n_unknown_roots = (full_forest["n_open_roots"] if full_forest is not None else (37 - closed_37))
    exact_lb_all = full_forest["total_leaves"] if full_forest is not None else (334_014 + sum_leaves_37)

    if not stage_3a["stage_3a_pass"] or arc_w1_hits > 0 or exact_lb_all > 10**7:
        verdict = "H2_EXTERNAL_KILL"
    elif full_forest is not None and full_forest["n_open_roots"] == 0 and full_forest["total_leaves"] <= 10**7:
        verdict = "COMPLETE_FINITE_CERTIFICATE_READY"
    elif arc_closed_7 == 7 and n_unknown_roots > 0:
        verdict = "ARC_FIXED_RESIDUAL_OPEN"
    else:
        verdict = "H2_EXTERNAL_KILL"

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "verdict_v3": verdict,
        "open_37_closed_count": closed_37,
        "arc_7_closed_count": arc_closed_7,
        "arc_7_w1_hits": arc_w1_hits,
        "open_37_sum_leaves_or_lb": sum_leaves_37,
        "open_37_counts_agg": agg_37,
        "n_unknown_roots": n_unknown_roots,
        "exact_lb_all_75790": exact_lb_all,
        "per_root_37": per_root_table,
        "still_open_reports": open_reports,
        "unified_full_75790_forest": full_forest,
    }


def main():
    t_start = time.time()
    data = load_huang_results()
    res_1a = run_gate_1a(data)
    L9 = data["global_tree"]["lower_squared_grid"]
    L11 = res_1a["n11_L_grid_U25"]
    g9 = enumerate_grid_roots_exact(4, 8, 1, 1, 7, L9)
    g11_B = enumerate_grid_roots_exact(4, 8, 7, 8, 9, L11)
    orient9 = build_frame_orientations(data["local_frames"], n_core=9)
    orient11 = build_frame_orientations(res_1a["n11_frame_templates"], n_core=10)

    stage_3a = run_stage_3a(data, res_1a, g9, g11_B, L9, L11, orient9, orient11)
    stage_3b = run_stage_3b(res_1a, g11_B, L11, orient11, stage_3a)

    payload = {
        "spec": "research/specs/005-cycle30-h2-killtest-v3.spec.md",
        "seal": "research/seals/005-cycle30-h2-killtest-v3.seal.json",
        "input_results_sha256": EXPECTED_RESULTS_SHA,
        "evaluated_confirm_sizes": [],
        "total_elapsed_sec": round(time.time() - t_start, 3),
        "n_unknown_roots": stage_3b["n_unknown_roots"],
        "overall_verdict": stage_3b["verdict_v3"],
        "stage_3a": stage_3a,
        "stage_3b": stage_3b,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, indent=2))
    print(f"\n=== SPEC 005 v3 VERDICT: {payload['overall_verdict']} (n_unknown_roots={payload['n_unknown_roots']}, elapsed={payload['total_elapsed_sec']}s) ===", flush=True)


if __name__ == "__main__":
    main()
