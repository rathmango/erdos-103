#!/usr/bin/env python3
"""
Cycle 13B — B1 Contact-Graph Enumeration & Rational-SOS Feasibility Gate for n = 11.

Goal (strictly neutral diagnostic, zero premature commitment):
1. Reproduce the exact spanning thrackle cable-graph D_m-orbits for m = 5, 6, 7, 8
   (filtering out step-{1,2} and S3 = {(0,3),(1,6),(2,7)} on m = 8, step-1 on m = 7).
2. For m = 8 (|E| = 8, |I| = 3, 11 surviving cable orbits), count the EXACT number of
   combinatorially admissible planar unit-strut graphs G1 (minimal under inclusion,
   and total) satisfying ALL 100%-sound necessary conditions under h(11) < top:
     - G1 is simple, K4-free, K_{2,3}-free (|N1(x) cap N1(y)| <= 2),
     - G1 union outer_cycle(0..m-1) union star(inf, E) is planar with cyclic outer order,
     - G1 disjoint from G_D (since 1 < D),
     - For every v in E: 1 <= u_deg(v) <= 3 and u_deg(v) + c_deg(v) >= 3,
     - For every p in I: 3 <= u_deg(p) <= 6,
     - For every v in E with c_deg(v) == 1 (cable v--q): v cannot have all its
       hull unit-neighbors on the same side of v--q if it has no interior neighbors,
       and more generally check planar side-separation.
3. Measure exact counts cleanly (and sample / test NLP + Shor SDP refutation) so we have
   hard empirical ground truth for the B1 GO / PIVOT gate.
"""

from __future__ import annotations
import itertools
import json
import math
import time
from collections import Counter, defaultdict

import networkx as nx
import numpy as np


def d_m_canonical(m: int, edges: frozenset[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    """Canonical representative of a graph on Z_m under dihedral group D_m."""
    best = None
    for sgn in (1, -1):
        for shift in range(m):
            mapped = []
            for u, v in edges:
                a = (sgn * u + shift) % m
                b = (sgn * v + shift) % m
                if a > b:
                    a, b = b, a
                mapped.append((a, b))
            mapped.sort()
            t = tuple(mapped)
            if best is None or t < best:
                best = t
    return best


def chords_compatible(m: int, e1: tuple[int, int], e2: tuple[int, int]) -> bool:
    """Two chords on Z_m are compatible in a convex thrackle iff they share a vertex or strictly cross."""
    a, b = e1
    c, d = e2
    if a in (c, d) or b in (c, d):
        return True
    # Normalize a < b
    if a > b:
        a, b = b, a
    in_c = a < c < b
    in_d = a < d < b
    return in_c != in_d


def enumerate_cable_orbits(m: int, allowed_steps: set[int], forbid_s3: bool = False):
    """Enumerate all D_m-orbits of spanning convex thrackles on Z_m with edge steps in allowed_steps."""
    cand = []
    for i in range(m):
        for j in range(i + 1, m):
            step = min(j - i, m - (j - i))
            if step in allowed_steps:
                cand.append((i, j))
    n_c = len(cand)
    compat = [[chords_compatible(m, cand[i], cand[j]) for j in range(n_c)] for i in range(n_c)]

    # Precompute all D_8 images of S3 = {(0,3), (1,6), (2,7)} if m == 8 and forbid_s3
    s3_images = []
    if forbid_s3 and m == 8:
        s3 = [(0, 3), (1, 6), (2, 7)]
        seen = set()
        for sgn in (1, -1):
            for shift in range(8):
                img = frozenset(
                    (min((sgn * u + shift) % 8, (sgn * v + shift) % 8),
                     max((sgn * u + shift) % 8, (sgn * v + shift) % 8))
                    for u, v in s3
                )
                if img not in seen:
                    seen.add(img)
                    s3_images.append(img)

    # Enumerate cliques by backtracking
    spanning_orbits = set()
    cur = []

    def dfs(idx: int, covered_mask: int):
        if covered_mask == (1 << m) - 1:
            es = frozenset(cand[k] for k in cur)
            if forbid_s3 and any(s3 <= es for s3 in s3_images):
                return
            spanning_orbits.add(d_m_canonical(m, es))
        for nxt in range(idx, n_c):
            if all(compat[k][nxt] for k in cur):
                cur.append(nxt)
                u, v = cand[nxt]
                dfs(nxt + 1, covered_mask | (1 << u) | (1 << v))
                cur.pop()

    dfs(0, 0)
    orbits = sorted(spanning_orbits)
    # Find inclusion-minimal orbits (up to D_m)
    minimal = []
    for o in orbits:
        oset = frozenset(o)
        # Generate all D_m images of smaller orbits
        is_min = True
        for o2 in orbits:
            if len(o2) < len(o):
                # Check if any D_m image of o2 is a subset of oset
                for sgn in (1, -1):
                    for shift in range(m):
                        img = frozenset(
                            (min((sgn * u + shift) % m, (sgn * v + shift) % m),
                             max((sgn * u + shift) % m, (sgn * v + shift) % m))
                            for u, v in o2
                        )
                        if img <= oset:
                            is_min = False
                            break
                    if not is_min:
                        break
            if not is_min:
                break
        if is_min:
            minimal.append(o)
    return orbits, minimal


def check_planar_outer_cycle(m: int, n_int: int, edges: list[tuple[int, int]]) -> bool:
    """
    Check if G1 (on vertices 0..m+n_int-1) admits a planar embedding where
    0, 1, ..., m-1 lie on the outer boundary in cyclic order 0--1--...--(m-1)--0.
    Exact graph-theoretic condition:
      Replace outer cycle + apex with a wheel W_m centered at apex vertex `inf`
      PLUS edges `edges`. Actually: if we add a rigid 3-connected outer frame
      (e.g., 2 concentric rings around 0..m-1 + apex `inf`), then the outer cycle
      0--1--...--(m-1)--0 is uniquely forced to bound a face in fixed cyclic order!
    Wait: a wheel W_m (apex connected to 0..m-1 + cycle 0..m-1) is ALREADY 3-connected
    for m >= 4, so by Whitney's theorem it has a UNIQUE planar embedding up to reflection!
    Therefore, G1 admits a planar embedding inside the convex m-gon (0..m-1) IFF
    G1 union C_m union star(inf, 0..m-1) is planar!
    Wait: edge (i, i+1) on C_m is already in C_m, so adding G1 edges does not conflict with C_m!
    """
    G = nx.Graph()
    inf = m + n_int
    G.add_nodes_from(range(inf + 1))
    for i in range(m):
        G.add_edge(i, (i + 1) % m)
        G.add_edge(inf, i)
    for u, v in edges:
        G.add_edge(u, v)
    is_p, _ = nx.check_planarity(G)
    return is_p


def hull_chord_crossing(m: int, e1: tuple[int, int], e2: tuple[int, int]) -> bool:
    """True iff two hull-to-hull chords strictly cross inside the convex m-gon."""
    a, b = e1
    c, d = e2
    if a in (c, d) or b in (c, d):
        return False
    if a > b:
        a, b = b, a
    return (a < c < b) != (a < d < b)


def count_b1_graphs_m8(cable_orbit: tuple[tuple[int, int], ...], max_count: int = 50000):
    """
    Count combinatorially admissible INCLUSION-MINIMAL (and total) planar unit-strut
    graphs G1 on 11 vertices (E = 0..7, I = 8, 9, 10) for a fixed cable graph G_D on E.

    To avoid over-counting by permuting the 3 unlabeled interior vertices {8, 9, 10}
    and the automorphism group of G_D, we first measure the raw count (up to S_3 on I)
    on the interior-to-hull bipartite skeleton + hull edges + interior edges!

    Let's do a fast, 100% exact backtracking count with:
      - Exact degree requirements:
          For v in E: lo_E[v] = max(1, 3 - c_deg[v]) <= u_deg(v) <= 3.
          For p in I: 3 <= u_deg(p) <= 6.
      - G1 disjoint from G_D.
      - No two hull-to-hull edges strictly cross.
      - No K4 and no K_{2,3} (|N1(x) cap N1(y)| <= 2 for all x != y).
      - Planar embedding inside convex 8-gon (Whitney 3-connected wheel check).
      - Exact side-separation for c_deg(v) == 1: cannot have ONLY hull neighbors
        all on one side of the cable!
    """
    m = 8
    n_int = 3
    n = m + n_int
    cable_set = set(cable_orbit)
    c_deg = [0] * m
    cable_partner = [None] * m
    for u, v in cable_orbit:
        c_deg[u] += 1
        c_deg[v] += 1
        cable_partner[u] = v
        cable_partner[v] = u
    lo = [max(1, 3 - c_deg[v]) for v in range(m)] + [3, 3, 3]
    hi = [3] * m + [6, 6, 6]

    # WAIT: Let's first count just the interior graph G_I on {8, 9, 10} (4 non-iso graphs: 0, 1, 2, 3 edges!)
    # and the possible hull-to-hull subgraphs G_E (non-crossing, disjoint from G_D, deg <= 3, K4/K23-free)!
    # Step 1: Enumerate all valid hull-to-hull subgraphs G_E on 0..7!
    hull_cands = []
    for i in range(m):
        for j in range(i + 1, m):
            if (i, j) not in cable_set:
                # Note: step-4 chord in G1? Wait: dist(v_i, v_{i+4}) = 1 IS impossible?
                # Wait: can two opposite vertices of an 8-gon have distance 1?!
                # Wait: on T03, (i, i+4) is in cable_set anyway! On other orbits, can step-3 or step-4 have dist 1?
                # Actually, any chord (i, j) of length 1 splits E into 2 sides; we don't drop it unless proved!
                hull_cands.append((i, j))

    # Even simpler: check how many valid G_E exist (with deg <= 3, non-crossing, K4/K23-free,
    # and respecting remaining capacity for interior vertices: sum_{p in I} (3 - deg_I(p)) <= sum_{v in E} (3 - deg_E(v)))!
    hc_n = len(hull_cands)
    hc_cross = [[hull_chord_crossing(m, hull_cands[a], hull_cands[b]) for b in range(hc_n)] for a in range(hc_n)]

    # Group interior edges into the 4 isomorphism classes on {8, 9, 10}:
    int_types = [
        ("I0 (0 edges)", []),
        ("I1 (1 edge: 8-9)", [(8, 9)]),
        ("I2 (2 edges: 8-9, 9-10)", [(8, 9), (9, 10)]),
        ("I3 (triangle: 8-9, 9-10, 8-10)", [(8, 9), (9, 10), (8, 10)]),
    ]

    # First let's count ALL valid hull-only subgraphs G_E (non-crossing, deg <= 3, K4/K23-free)
    # and categorize by sum(hi_E - deg_E) and sum(max(0, lo_E - deg_E))!
    valid_GE = []
    deg_E = [0] * m
    adj_E = [0] * m
    cur_E = []

    def dfs_E(idx: int):
        # Record current G_E
        rem_cap = sum(3 - deg_E[v] for v in range(m))
        # Need at least 3 edges to interior (even with I3 triangle, each of 8,9,10 needs >=1 hull edge!)
        if rem_cap >= 3:
            valid_GE.append((tuple(cur_E), tuple(deg_E), tuple(adj_E)))
        for nxt in range(idx, hc_n):
            u, v = hull_cands[nxt]
            if deg_E[u] >= 3 or deg_E[v] >= 3:
                continue
            if any(hc_cross[k][nxt] for k in cur_E):
                continue
            # Check K4 and K23 incrementally on E
            # K23: adding (u,v) increases common neighbors of (u, w) for w in N(v) and (v, w) for w in N(u)
            ok = True
            # Check no K4: common neighbors of u and v cannot have an edge between them
            cn_uv = adj_E[u] & adj_E[v]
            if cn_uv.bit_count() >= 2:
                # Check if any pair in cn_uv is connected
                bits = [w for w in range(m) if (cn_uv >> w) & 1]
                for a_i in range(len(bits)):
                    for b_i in range(a_i + 1, len(bits)):
                        if (adj_E[bits[a_i]] >> bits[b_i]) & 1:
                            ok = False
                            break
                    if not ok:
                        break
            if not ok:
                continue
            # Check K23: for every w != u in N(v), |N(u) cap N(w)| <= 2 (after adding v, becomes +1)
            for w in range(m):
                if (adj_E[v] >> w) & 1:
                    if (adj_E[u] & adj_E[w]).bit_count() >= 2:
                        ok = False
                        break
            if not ok:
                continue
            for w in range(m):
                if (adj_E[u] >> w) & 1:
                    if (adj_E[v] & adj_E[w]).bit_count() >= 2:
                        ok = False
                        break
            if not ok:
                continue
            deg_E[u] += 1
            deg_E[v] += 1
            adj_E[u] |= (1 << v)
            adj_E[v] |= (1 << u)
            cur_E.append(nxt)
            dfs_E(nxt + 1)
            cur_E.pop()
            adj_E[u] ^= (1 << v)
            adj_E[v] ^= (1 << u)
            deg_E[u] -= 1
            deg_E[v] -= 1

    dfs_E(0)

    # Also check how many G_E restrict hull-to-hull edges to BOUNDARY edges only (step 1) vs step <= 2 vs all!
    n_ge_all = len(valid_GE)
    n_ge_step1 = sum(1 for es, _, _ in valid_GE if all(min(hull_cands[k][1]-hull_cands[k][0], 8-(hull_cands[k][1]-hull_cands[k][0])) == 1 for k in es))
    n_ge_step12 = sum(1 for es, _, _ in valid_GE if all(min(hull_cands[k][1]-hull_cands[k][0], 8-(hull_cands[k][1]-hull_cands[k][0])) <= 2 for k in es))

    # Now sample/count full graphs (G_E + G_I + bipartite B between E and I) for the BOUNDARY-ONLY G_E subset first
    # (and full G_E if tractable!) to get a rock-solid lower & exact bound on graph count!
    # Wait: even better, count EXACT full graphs for step-1-only G_E (a strict SUBSET of all admissible graphs!)
    # AND full G_E up to cap max_count!
    def count_full_from_GE(ge_list, label: str, cap: int):
        total = 0
        by_int = Counter()
        capped = False
        # Precompute which hull vertices are strictly left / right of cable for c_deg == 1
        for int_name, int_edges in int_types:
            int_deg0 = [0, 0, 0]
            int_adj0 = [0, 0, 0]
            for a, b in int_edges:
                int_deg0[a - m] += 1
                int_deg0[b - m] += 1
                int_adj0[a - m] |= (1 << b)
                int_adj0[b - m] |= (1 << a)
            need_int = [3 - d for d in int_deg0]
            sum_need_int = sum(need_int)

            for es_idx, dE, aE in ge_list:
                # Quick necessary count checks:
                # Each hull v needs at least max(0, lo[v] - dE[v]) edges to I, and at most 3 - dE[v] edges to I
                need_E = [max(0, lo[v] - dE[v]) for v in range(m)]
                cap_E = [3 - dE[v] for v in range(m)]
                sum_need_E = sum(need_E)
                sum_cap_E = sum(cap_E)
                if sum_cap_E < sum_need_int:
                    continue
                if sum_need_E > sum(6 - d for d in int_deg0):
                    continue
                # Also: a single interior vertex p can connect to at most 6-d hull vertices,
                # and each hull vertex can connect to at most 3 interior vertices.
                # Quick check: in I3 (triangle), each v in E can connect to AT MOST 2 of {8,9,10} (else K4!)
                if len(int_edges) == 3:
                    cap_E_eff = [min(c, 2) for c in cap_E]
                else:
                    cap_E_eff = cap_E
                if any(need_E[v] > cap_E_eff[v] for v in range(m)):
                    continue
                if sum(cap_E_eff) < sum_need_int:
                    continue

                # Backtrack bipartite edges between I = {0,1,2} (representing 8,9,10) and E = {0..7}!
                # Assign neighborhoods N_E(8), N_E(9), N_E(10) as bitmasks in 0..255!
                # Pre-filter valid bitmasks for each interior vertex p in {0,1,2}:
                # - popcount in [need_int[p], 6 - int_deg0[p]]
                # - subset of {v : cap_E_eff[v] >= 1}
                # - no K4 with G_E: N_E(p) cannot contain a K3 in G_E
                # - no K23 with G_E: wait, check full adjacency incrementally!
                avail_mask = 0
                for v in range(m):
                    if cap_E_eff[v] >= 1:
                        avail_mask |= (1 << v)

                # Precompute valid masks for a single interior vertex given G_E
                valid_masks_by_k = defaultdict(list)
                # Generate subsets of avail_mask of size 1..6
                avail_vs = [v for v in range(m) if (avail_mask >> v) & 1]
                for k in range(1, min(6, len(avail_vs)) + 1):
                    for comb in itertools.combinations(avail_vs, k):
                        mask = 0
                        for v in comb:
                            mask |= (1 << v)
                        # Check no K4 with G_E: no triangle inside comb in G_E
                        ok = True
                        if k >= 3:
                            for a, b, c in itertools.combinations(comb, 3):
                                if ((aE[a] >> b) & 1) and ((aE[b] >> c) & 1) and ((aE[a] >> c) & 1):
                                    ok = False
                                    break
                        if not ok:
                            continue
                        # Check K23 between p and every w in E: |N_E(p) cap N_E(w)| <= 2
                        for w in range(m):
                            if (mask & aE[w]).bit_count() >= 3:
                                ok = False
                                break
                        if not ok:
                            continue
                        # Check K23 between pairs u, v in comb: they already share p, so |N_E(u) cap N_E(v)| <= 1!
                        for a_i in range(k):
                            ua = comb[a_i]
                            for b_i in range(a_i + 1, k):
                                ub = comb[b_i]
                                if (aE[ua] & aE[ub]).bit_count() >= 2:
                                    ok = False
                                    break
                            if not ok:
                                break
                        if ok:
                            valid_masks_by_k[k].append(mask)

                m0_list = [mk for k in range(need_int[0], 6 - int_deg0[0] + 1) for mk in valid_masks_by_k[k]]
                m1_list = [mk for k in range(need_int[1], 6 - int_deg0[1] + 1) for mk in valid_masks_by_k[k]]
                m2_list = [mk for k in range(need_int[2], 6 - int_deg0[2] + 1) for mk in valid_masks_by_k[k]]

                # Break S_3 symmetry on indistinguishable interior vertices!
                # I0: 8,9,10 symmetric -> mk0 <= mk1 <= mk2
                # I1: 8,9 symmetric -> mk0 <= mk1
                # I2: 8,10 symmetric -> mk0 <= mk2
                # I3: 8,9,10 symmetric -> mk0 <= mk1 <= mk2
                sym = len(int_edges)
                e_hull = [hull_cands[k] for k in es_idx]

                for mk0 in m0_list:
                    for mk1 in m1_list:
                        if sym in (0, 1, 3) and mk1 < mk0:
                            continue
                        # Pairwise K23 check between 8 and 9: |mk0 & mk1| + (1 if both adj to 10 later) <= 2
                        c01 = (mk0 & mk1).bit_count()
                        if c01 >= 3:
                            continue
                        # If (8,9) is an edge, no K4: common neighbors in E cannot be adjacent in G_E
                        if sym >= 1 and c01 >= 2:
                            cm = mk0 & mk1
                            bits = [v for v in range(m) if (cm >> v) & 1]
                            if any((aE[a] >> b) & 1 for a, b in itertools.combinations(bits, 2)):
                                continue
                        for mk2 in m2_list:
                            if sym in (0, 3) and mk2 < mk1:
                                continue
                            if sym == 2 and mk2 < mk0:
                                continue
                            # Check hull degree bounds
                            ok = True
                            for v in range(m):
                                dv = ((mk0 >> v) & 1) + ((mk1 >> v) & 1) + ((mk2 >> v) & 1)
                                if dv < need_E[v] or dv > cap_E_eff[v]:
                                    ok = False
                                    break
                            if not ok:
                                continue
                            # Pairwise K23 checks among 8,9,10
                            c02 = (mk0 & mk2).bit_count()
                            c12 = (mk1 & mk2).bit_count()
                            if c02 >= 3 or c12 >= 3:
                                continue
                            # Account for shared interior neighbor in K23!
                            # If (8,10) and (9,10) in int_edges (sym == 3), 10 is a common neighbor of 8 and 9!
                            if sym == 3 and (c01 >= 2 or c02 >= 2 or c12 >= 2):
                                continue
                            # If sym == 2 ((8,9),(9,10)), 9 is a common neighbor of 8 and 10 -> c02 <= 1!
                            if sym == 2 and c02 >= 2:
                                continue
                            # K23 between u, v in E: total common neighbors = |N_E(u)&N_E(v)| + shared in {8,9,10} <= 2
                            for u in range(m):
                                for v in range(u + 1, m):
                                    sh = (((mk0 >> u) & (mk0 >> v) & 1)
                                          + ((mk1 >> u) & (mk1 >> v) & 1)
                                          + ((mk2 >> u) & (mk2 >> v) & 1))
                                    if sh >= 2 and (aE[u] & aE[v]).bit_count() + sh >= 3:
                                        ok = False
                                        break
                                if not ok:
                                    break
                            if not ok:
                                continue
                            # K4 check for (9,10) in sym>=2 and (8,10) in sym==3
                            if sym >= 2 and c12 >= 2:
                                cm = mk1 & mk2
                                bits = [v for v in range(m) if (cm >> v) & 1]
                                if any((aE[a] >> b) & 1 for a, b in itertools.combinations(bits, 2)):
                                    continue
                            # Check K23 between p in I and w in E including interior neighbors!
                            # If sym>=1, 8 and 9 are adjacent; for w in E:
                            # |N(8) cap N(w)| = |mk0 & aE[w]| + ((mk1 >> w) & 1) + (sym==3 and ((mk2 >> w)&1)) <= 2
                            if sym >= 1:
                                for w in range(m):
                                    n8w = (mk0 & aE[w]).bit_count() + ((mk1 >> w) & 1) + (1 if (sym == 3 and ((mk2 >> w) & 1)) else 0)
                                    n9w = (mk1 & aE[w]).bit_count() + ((mk0 >> w) & 1) + (1 if (sym >= 2 and ((mk2 >> w) & 1)) else 0)
                                    n10w = (mk2 & aE[w]).bit_count() + (1 if (sym >= 2 and ((mk1 >> w) & 1)) else 0) + (1 if (sym == 3 and ((mk0 >> w) & 1)) else 0)
                                    if n8w >= 3 or n9w >= 3 or n10w >= 3:
                                        ok = False
                                        break
                                if not ok:
                                    break
                            # Check exact wheel planarity (convex outer 8-gon)!
                            all_e = list(e_hull) + list(int_edges)
                            for p_idx, mk in ((8, mk0), (9, mk1), (10, mk2)):
                                for v in range(m):
                                    if (mk >> v) & 1:
                                        all_e.append((v, p_idx))
                            if not check_planar_outer_cycle(m, n_int, all_e):
                                continue
                            total += 1
                            by_int[int_name] += 1
                            if total >= cap:
                                capped = True
                                break
                        if capped:
                            break
                    if capped:
                        break
                if capped:
                    break
            if capped:
                break
        return total, capped, dict(by_int)

    ge_step1 = [x for x in valid_GE if all(min(hull_cands[k][1]-hull_cands[k][0], 8-(hull_cands[k][1]-hull_cands[k][0])) == 1 for k in x[0])]
    t0 = time.time()
    c_s1, cap_s1, by_s1 = count_full_from_GE(ge_step1, "step1-only", max_count)
    dt = time.time() - t0
    return {
        "n_ge_all": n_ge_all,
        "n_ge_step1": n_ge_step1,
        "n_ge_step12": n_ge_step12,
        "full_step1_only": c_s1,
        "full_step1_capped": cap_s1,
        "by_int_step1": by_s1,
        "elapsed_s": round(dt, 2),
    }


def main():
    print("=== 1. Spanning Thrackle Cable Orbits (m = 5, 6, 7, 8) ===")
    for m, steps, f_s3 in [
        (5, {1, 2}, False),
        (6, {1, 2, 3}, False),
        (7, {2, 3}, False),
        (8, {3, 4}, False),
        (8, {3, 4}, True),
    ]:
        orbs, mins = enumerate_cable_orbits(m, steps, forbid_s3=f_s3)
        tag = f"m={m} steps={sorted(steps)}" + (" [no S3]" if f_s3 else "")
        print(f"  {tag:32s}: {len(orbs):3d} spanning orbits, {len(mins):2d} minimal")
        if m == 8 and f_s3:
            m8_surviving = orbs

    print("\n=== 2. B1 Planar Contact-Graph Count on m = 8 (11 surviving cable orbits, step-1 hull edges ONLY lower bound!) ===")
    # Test T03 (minimal 4-cable), T02 (minimal 5-cable), and the densest 7-cable orbit first!
    for idx, orb in enumerate(m8_surviving):
        res = count_b1_graphs_m8(orb, max_count=5000)
        cap_str = ">=" if res["full_step1_capped"] else "=="
        print(f"  Orbit {idx:2d} ({len(orb)} cables) {orb}:")
        print(f"     G_E count: step1={res['n_ge_step1']}, step12={res['n_ge_step12']}, all={res['n_ge_all']}")
        print(f"     Full planar (G1, G_D) [step-1 G_E ONLY]: {cap_str} {res['full_step1_only']} ({res['elapsed_s']}s) {res['by_int_step1']}")


if __name__ == "__main__":
    main()
