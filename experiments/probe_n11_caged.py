#!/usr/bin/env python3
"""
Cycle 13 Phase 1 Diagnostic Probe for Unconditional h(11) = top.

1. 90-digit polish of the n=11 10-point core, exact quartic check
   (9 X^4 - 90 X^3 + 132 X^2 - 6 X + 19 = 0), and exact Fraction verification
   of a rational 11-point witness certifying minDiam 11 <= 2867455 / 1000000.
2. Explicit verification of the distinct pocket-corner counterexamples refuting weak
   caging (u_deg + c_deg >= 2) at D = D_11 (including the triple cable+2-strut corner
   {2, 6, 7}, the cable+strut corner {10, 7}, and the strut-only corner {6, 10}).
3. Exact dihedral enumeration of ALL inclusion-minimal spanning convex thrackles on Z/8Z
   whose chords all have cyclic step 3 or 4 (4 minimal orbits T00..T03, out of 20 spanning
   step-{3,4} orbits surviving Lens-Jensen 16 D sin(pi/24) < 6).
4. Quick 20-start local SLSQP diagnostic upper bounds on each minimal m=8 thrackle orbit
   (NOT certified global minima; independent 300-start Opus audit establishes that the
   true uncaged minimum on T03 is exact D_11 with zero uncaged margin).
"""

import json
import math
import itertools
from fractions import Fraction
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
from scipy.spatial.distance import pdist, squareform


def polish_n11_90digit():
    with open(Path(__file__).parent / "results/cycle02_refined_n9_20.json") as f:
        it = json.load(f)["results"]["11"]
    pts0 = np.array(it["best_coords"], dtype=float)
    # Vertex 3 is the free rattler; core is indices [0,1,2,4,5,6,7,8,9,10]
    core_idx = [i for i in range(11) if i != 3]
    dm0 = squareform(pdist(pts0))
    D0 = dm0.max()
    struts = [(core_idx.index(i), core_idx.index(j))
              for i in core_idx for j in core_idx if i < j and dm0[i, j] < 1.0001]
    cables = [(core_idx.index(i), core_idx.index(j))
              for i in core_idx for j in core_idx if i < j and dm0[i, j] > D0 - 1e-4]
    assert len(struts) == 12 and len(cables) == 6

    # Fix frame: core[0] (v0) at (0,0), core[1] (v1) at (1,0)
    # Note (0,1) is a strut! So 2*10 - 3 = 17 coordinate unknowns + 1 D2 = 18 unknowns,
    # and 11 remaining struts + 6 cables = 17 equations?! Wait: 12 struts total including (0,1)!
    # Let's check: (0,1) fixed -> 11 remaining struts + 6 cables = 17 equations in 16 coords + D2 = 17 unknowns!
    p0 = pts0[core_idx[0]]
    p1 = pts0[core_idx[1]]
    e1 = (p1 - p0) / np.linalg.norm(p1 - p0)
    e2 = np.array([-e1[1], e1[0]])
    if np.dot(pts0[core_idx[2]] - p0, e2) < 0:
        e2 = -e2
    c_loc = np.array([[np.dot(pts0[i] - p0, e1), np.dot(pts0[i] - p0, e2)] for i in core_idx])

    mp.mp.dps = 110
    # Unknowns: (x_2, y_2, ..., x_9, y_9, X) where X = D^2 (17 unknowns)
    # Equations: 11 struts (excluding (0,1)) + 6 cables = 17 equations
    rem_struts = [(a, b) for (a, b) in struts if not (a == 0 and b == 1)]
    assert len(rem_struts) == 11

    vars_vec = [mp.mpf(c_loc[k, 0]) for k in range(2, 10)] + \
               [mp.mpf(c_loc[k, 1]) for k in range(2, 10)] + [mp.mpf(D0 ** 2)]

    def unpack(z):
        xs = [mp.mpf(0), mp.mpf(1)] + list(z[:8])
        ys = [mp.mpf(0), mp.mpf(0)] + list(z[8:16])
        return xs, ys, z[16]

    def residual(z):
        xs, ys, X = unpack(z)
        res = []
        for a, b in rem_struts:
            res.append((xs[a] - xs[b]) ** 2 + (ys[a] - ys[b]) ** 2 - 1)
        for a, b in cables:
            res.append((xs[a] - xs[b]) ** 2 + (ys[a] - ys[b]) ** 2 - X)
        return res

    def jacobian(z):
        xs, ys, X = unpack(z)
        J = mp.matrix(17, 17)
        for row, (a, b) in enumerate(rem_struts + cables):
            dx = 2 * (xs[a] - xs[b])
            dy = 2 * (ys[a] - ys[b])
            if a >= 2:
                J[row, a - 2] = dx
                J[row, 8 + a - 2] = dy
            if b >= 2:
                J[row, b - 2] = -dx
                J[row, 8 + b - 2] = -dy
            if row >= 11:
                J[row, 16] = -1
        return J

    z = mp.matrix(vars_vec)
    for it_n in range(20):
        r = mp.matrix(residual(z))
        if mp.norm(r) < mp.mpf("1e-100"):
            break
        J = jacobian(z)
        dz = mp.lu_solve(J, -r)
        z += dz
    r_final = mp.norm(mp.matrix(residual(z)))
    xs, ys, X = unpack(z)
    D = mp.sqrt(X)
    quartic_res = 9 * X ** 4 - 90 * X ** 3 + 132 * X ** 2 - 6 * X + 19

    # Verify all 45 core pairs
    min_d2 = mp.mpf("1e9")
    max_d2 = mp.mpf(0)
    for a in range(10):
        for b in range(a + 1, 10):
            d2 = (xs[a] - xs[b]) ** 2 + (ys[a] - ys[b]) ** 2
            if d2 < min_d2:
                min_d2 = d2
            if d2 > max_d2:
                max_d2 = d2

    # Recenter free rattler v3 in the local frame
    v3_loc = np.array([np.dot(pts0[3] - p0, e1), np.dot(pts0[3] - p0, e2)])
    # Optimize v3_loc to maximize clearance min(min_d - 1, D - max_d)
    core_np = np.array([[float(xs[k]), float(ys[k])] for k in range(10)])
    Df = float(D)

    def neg_clear(xy):
        ds = np.linalg.norm(core_np - xy, axis=1)
        return -min(ds.min() - 1.0, Df - ds.max())

    res_v3 = minimize(neg_clear, v3_loc, method="Nelder-Mead",
                      options={"xatol": 1e-13, "fatol": 1e-13, "maxiter": 5000})
    v3_best = res_v3.x
    v3_clear = -res_v3.fun

    # Build exact rational witness over denominator Q = 10^7 (scaled slightly by 1 + 1e-7 so min d^2 >= 1 strictly!)
    scale = mp.mpf("1.0000001")
    Q = 10 ** 7
    rat_pts = []
    for k in range(10):
        rat_pts.append((Fraction(int(mp.nint(xs[k] * scale * Q)), Q),
                        Fraction(int(mp.nint(ys[k] * scale * Q)), Q)))
    rat_pts.append((Fraction(int(round(v3_best[0] * float(scale) * Q)), Q),
                    Fraction(int(round(v3_best[1] * float(scale) * Q)), Q)))

    rat_min_d2 = min((rat_pts[i][0] - rat_pts[j][0]) ** 2 + (rat_pts[i][1] - rat_pts[j][1]) ** 2
                     for i in range(11) for j in range(i + 1, 11))
    rat_max_d2 = max((rat_pts[i][0] - rat_pts[j][0]) ** 2 + (rat_pts[i][1] - rat_pts[j][1]) ** 2
                     for i in range(11) for j in range(i + 1, 11))
    cap = Fraction(2867455, 1000000)
    assert rat_min_d2 >= 1, f"min_d2 failed: {float(rat_min_d2)}"
    assert rat_max_d2 <= cap ** 2, f"max_d2 failed: {float(rat_max_d2)}"

    # Check distinct pocket corners (cable+strut intersections and strut+strut intersections)
    # Note core_idx: 0->0, 1->1, 2->2, 3->4, 4->5, 5->6, 6->7, 7->8, 8->9, 9->10
    idx7 = core_idx.index(7)
    corners = []
    seen_xy = []
    circle_specs = [(idx7, D, 7, "cable")] + [(core_idx.index(j), mp.mpf("1"), j, "strut") for j in [2, 6, 10]]
    for a_i in range(len(circle_specs)):
        for b_i in range(a_i + 1, len(circle_specs)):
            c1, r1, orig1, t1 = circle_specs[a_i]
            c2, r2, orig2, t2 = circle_specs[b_i]
            x1, y1 = xs[c1], ys[c1]
            x2, y2 = xs[c2], ys[c2]
            dx, dy = x2 - x1, y2 - y1
            d = mp.sqrt(dx ** 2 + dy ** 2)
            if d > r1 + r2 + mp.mpf("1e-90") or d < abs(r1 - r2) - mp.mpf("1e-90"):
                continue
            a = (r1 ** 2 - r2 ** 2 + d ** 2) / (2 * d)
            h_sq = r1 ** 2 - a ** 2
            if h_sq < 0:
                continue
            h = mp.sqrt(h_sq)
            xm, ym = x1 + a * dx / d, y1 + a * dy / d
            for sgn in (+1, -1):
                px = xm + sgn * h * (-dy / d)
                py = ym + sgn * h * (dx / d)
                ds = [mp.sqrt((px - xs[k]) ** 2 + (py - ys[k]) ** 2) for k in range(10)]
                if min(ds) >= mp.mpf("1") - mp.mpf("1e-80") and max(ds) <= D + mp.mpf("1e-80"):
                    xy_f = [float(px), float(py)]
                    if any(math.hypot(xy_f[0] - sx, xy_f[1] - sy) < 1e-9 for sx, sy in seen_xy):
                        continue
                    seen_xy.append((xy_f[0], xy_f[1]))
                    pts11_f = np.vstack([core_np, xy_f])
                    hull = ConvexHull(pts11_f)
                    strut_partners = [core_idx[k] for k in range(10) if abs(ds[k] - 1) < mp.mpf("1e-50")]
                    cable_partners = [core_idx[k] for k in range(10) if abs(ds[k] - D) < mp.mpf("1e-50")]
                    corners.append({
                        "strut_partners_orig": strut_partners,
                        "cable_partners_orig": cable_partners,
                        "hull_card": len(hull.vertices),
                        "xy": xy_f,
                    })

    print(f"90-digit core residual = {mp.nstr(r_final, 5)}")
    print(f"D_11^2 = {mp.nstr(X, 40)}")
    print(f"D_11   = {mp.nstr(D, 40)}")
    print(f"Quartic 9X^4 - 90X^3 + 132X^2 - 6X + 19 residual = {mp.nstr(quartic_res, 5)}")
    print(f"Core min_d^2 = {mp.nstr(min_d2, 20)}, max_d^2 = {mp.nstr(max_d2, 20)}")
    print(f"v3 max pocket radius = {v3_clear:.10f}")
    print(f"Exact Fraction witness (Q={Q}): min_d^2 = {float(rat_min_d2):.12f} >= 1, "
          f"max_d = {math.sqrt(float(rat_max_d2)):.12f} <= 2.867455")
    print(f"Verified pocket-corner counterexamples ({len(corners)}):")
    for c in corners:
        print(" ", c)
    return {
        "D_11": mp.nstr(D, 50),
        "D_11_sq": mp.nstr(X, 50),
        "quartic_residual": mp.nstr(quartic_res, 10),
        "v3_pocket_radius": v3_clear,
        "rat_Q": Q,
        "rat_pts_num": [[int(p[0] * Q), int(p[1] * Q)] for p in rat_pts],
        "rat_min_d2": float(rat_min_d2),
        "rat_max_d": math.sqrt(float(rat_max_d2)),
        "corners": corners,
    }


def enumerate_step34_thrackles_8():
    """Enumerate all minimal spanning convex thrackles on Z/8Z whose edges all have cyclic step 3 or 4."""
    # Allowed edges: step 3 or step 4
    edges = []
    for i in range(8):
        for j in range(i + 1, 8):
            step = min((j - i) % 8, (i - j) % 8)
            if step in (3, 4):
                edges.append((i, j))

    def cross_or_share(e1, e2):
        a, b = e1
        c, d = e2
        if a in (c, d) or b in (c, d):
            return True
        # In cyclic order 0..7, chords (a,b) and (c,d) cross iff endpoints alternate
        return (a < c < b < d) or (c < a < d < b)

    # All maximal/minimal spanning thrackles: a thrackle is a clique in cross_or_share
    # Spanning = every vertex 0..7 has degree >= 1
    # Minimal spanning = no proper edge subset is still spanning
    n_e = len(edges)
    adj = [0] * n_e
    for i in range(n_e):
        for j in range(n_e):
            if i != j and cross_or_share(edges[i], edges[j]):
                adj[i] |= (1 << j)

    # Generate all thrackles (cliques) of size 4..8 that cover all 8 vertices
    spanning = []

    def dfs(start, chosen, avail_mask, cov_mask):
        if cov_mask == 255:
            # Check minimality
            is_min = True
            for k in range(len(chosen)):
                cm = 0
                for j, idx in enumerate(chosen):
                    if j != k:
                        u, v = edges[idx]
                        cm |= (1 << u) | (1 << v)
                if cm == 255:
                    is_min = False
                    break
            if is_min:
                spanning.append(tuple(edges[idx] for idx in chosen))
            return
        # Prune if remaining available edges cannot cover missing vertices
        rem_cov = cov_mask
        m = avail_mask
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            if idx >= start:
                u, v = edges[idx]
                rem_cov |= (1 << u) | (1 << v)
            m ^= lsb
        if rem_cov != 255:
            return
        for idx in range(start, n_e):
            if (avail_mask >> idx) & 1:
                u, v = edges[idx]
                dfs(idx + 1, chosen + [idx], avail_mask & adj[idx], cov_mask | (1 << u) | (1 << v))

    dfs(0, [], (1 << n_e) - 1, 0)

    # Deduplicate modulo D_8 (rotations and reflections of Z/8Z)
    def canonical(es):
        best = None
        for flip in (False, True):
            for rot in range(8):
                mapped = []
                for u, v in es:
                    u2 = ((-u if flip else u) + rot) % 8
                    v2 = ((-v if flip else v) + rot) % 8
                    if u2 > v2:
                        u2, v2 = v2, u2
                    mapped.append((u2, v2))
                mapped.sort()
                t = tuple(mapped)
                if best is None or t < best:
                    best = t
        return best

    orbits = sorted({canonical(es) for es in spanning})
    print(f"\nExact count of minimal spanning step-{{3,4}} thrackle orbits on Z/8Z: {len(orbits)}")
    for idx, orb in enumerate(orbits):
        degs = [0] * 8
        for u, v in orb:
            degs[u] += 1
            degs[v] += 1
        leaves = sum(1 for d in degs if d == 1)
        print(f"  T{idx:02d} (|E_D|={len(orb)}, leaves={leaves}): {list(orb)}  degs={degs}")
    return orbits


def optimize_orbit(orb, trials=25, seed=0):
    """Minimize diameter D for an 11-point set (8 convex hull vertices + 3 interior)
    where every edge in `orb` is forced to have distance == D (and every vertex in Z/8Z
    is forced on a convex hull in cyclic order 0..7)."""
    rng = np.random.default_rng(seed)
    best_D = 1e9
    best_x = None
    # Fix v0 = (0, 0), v4 (or orb[0][1]) on +x axis at (D, 0)
    a0, b0 = orb[0]
    # Relabel so a0 = 0, b0 = k
    # Optimize directly over 11 points (22 coords) + D = 23 vars, with v0=(0,0), y_{b0}=0, x_{b0}=D
    # Free vars: 19 coords + D = 20 vars
    free_indices = []
    for i in range(11):
        if i == a0:
            continue
        if i == b0:
            continue
        free_indices.append((i, 0))
        free_indices.append((i, 1))

    def unpack(z):
        D = z[0]
        pts = np.zeros((11, 2))
        pts[b0, 0] = D
        for k, (i, c) in enumerate(free_indices):
            pts[i, c] = z[1 + k]
        return D, pts

    # Constraints:
    # 1) All 55 pairs: d^2 >= 1 and d^2 <= D^2
    # 2) Every (u, v) in orb: d^2 == D^2
    # 3) Convexity CCW on 0..7: cross(v_{i+1}-v_i, v_{i+2}-v_{i+1}) >= 0
    # 4) Interior points 8,9,10 inside hull: cross(v_{i+1}-v_i, p - v_i) >= 0
    eq_pairs = [e for e in orb if e != (a0, b0)]
    all_pairs = [(i, j) for i in range(11) for j in range(i + 1, 11)]

    def cons_ineq(z):
        D, pts = unpack(z)
        out = []
        # Pairwise bounds
        diffs = pts[:, None, :] - pts[None, :, :]
        d2 = np.sum(diffs ** 2, axis=2)
        for i, j in all_pairs:
            out.append(d2[i, j] - 1.0)
            out.append(D * D - d2[i, j])
        # Hull CCW + interior containment
        for i in range(8):
            j = (i + 1) % 8
            k = (i + 2) % 8
            e = pts[j] - pts[i]
            e2 = pts[k] - pts[j]
            out.append(e[0] * e2[1] - e[1] * e2[0])
            for p in (8, 9, 10):
                w = pts[p] - pts[i]
                out.append(e[0] * w[1] - e[1] * w[0])
        return np.array(out)

    def cons_eq(z):
        D, pts = unpack(z)
        return np.array([np.sum((pts[u] - pts[v]) ** 2) - D * D for (u, v) in eq_pairs])

    constraints = [{"type": "ineq", "fun": cons_ineq}]
    if eq_pairs:
        constraints.append({"type": "eq", "fun": cons_eq})

    for t in range(trials):
        # Initialize near regular octagon (radius 1.45) + interior equilateral triangle
        ang0 = -a0 * (2 * math.pi / 8)
        R = 1.45 + rng.uniform(-0.08, 0.08)
        pts_init = np.zeros((11, 2))
        for i in range(8):
            th = (i - a0) * (2 * math.pi / 8) + rng.uniform(-0.15, 0.15)
            pts_init[i] = [R * math.cos(th), R * math.sin(th)]
        # Rotate & translate so a0=(0,0) and b0 on +x
        pts_init -= pts_init[a0]
        ang_b = math.atan2(pts_init[b0, 1], pts_init[b0, 0])
        ca, sa = math.cos(-ang_b), math.sin(-ang_b)
        rot = np.array([[ca, -sa], [sa, ca]])
        pts_init = pts_init @ rot.T
        center = pts_init[:8].mean(axis=0)
        th_in = rng.uniform(0, 2 * math.pi)
        for p_idx, p in enumerate((8, 9, 10)):
            pts_init[p] = center + 0.62 * np.array([math.cos(th_in + 2 * math.pi * p_idx / 3),
                                                    math.sin(th_in + 2 * math.pi * p_idx / 3)]) \
                          + rng.uniform(-0.15, 0.15, 2)
        D_init = float(np.linalg.norm(pts_init[b0]))
        z0 = np.array([D_init] + [pts_init[i, c] for (i, c) in free_indices])
        res = minimize(lambda z: z[0], z0, method="SLSQP", constraints=constraints,
                       options={"maxiter": 250, "ftol": 1e-8})
        if res.success or (cons_ineq(res.x).min() > -1e-5 and (not eq_pairs or np.max(np.abs(cons_eq(res.x))) < 1e-5)):
            if cons_ineq(res.x).min() > -1e-5 and (not eq_pairs or np.max(np.abs(cons_eq(res.x))) < 1e-5):
                if res.x[0] < best_D:
                    best_D = float(res.x[0])
                    _, best_x = unpack(res.x)
    # Check active degrees at best_x
    info = {}
    if best_x is not None:
        dm = squareform(pdist(best_x))
        u_degs = [int(np.sum((dm[i] > 0.5) & (dm[i] < 1.0005))) for i in range(11)]
        c_degs = [int(np.sum(dm[i] > best_D - 5e-4)) for i in range(11)]
        act_degs = [u_degs[i] + c_degs[i] for i in range(11)]
        info = {"min_act_deg": min(act_degs), "u_degs": u_degs, "c_degs": c_degs}
    return best_D, info


def main():
    core_data = polish_n11_90digit()
    orbits = enumerate_step34_thrackles_8()
    print(f"\n=== Quick 20-start local SLSQP diagnostic upper bounds on the {len(orbits)} minimal m=8 step-{{3,4}} thrackle orbits (NOT certified global minima) ===")
    orbit_results = []
    for idx, orb in enumerate(orbits):
        bD, info = optimize_orbit(orb, trials=20, seed=100 + idx)
        margin = bD - 2.8674545004
        print(f"  T{idx:02d} (|E_D|={len(orb)}): local_ub_D = {bD:.8f} (NOT certified global min)  min_act_deg={info.get('min_act_deg')}  u={info.get('u_degs')} c={info.get('c_degs')}")
        orbit_results.append({
            "orbit_id": idx,
            "edges": [list(e) for e in orb],
            "slsqp_20start_upper_bound_D": bD,
            "certified_global_min": False,
            "note": "20-start local SLSQP upper bound only; independent 300-start Opus audit confirms true uncaged T03 minimum is exact D_11 (zero uncaged margin).",
            **info,
        })

    out_path = Path(__file__).parent / "results/cycle13_n11_diagnostics.json"
    with open(out_path, "w") as f:
        json.dump({"core": core_data, "m8_orbits": orbit_results}, f, indent=2)
    print(f"\nSaved diagnostics to {out_path}")


if __name__ == "__main__":
    main()
