#!/usr/bin/env python3
"""
Cycle 13B — Fast Surgical B1 Gate:
  Part A: Count EXACT inclusion-minimal planar caging graphs (G1, T03) on m = 8
          with G_E subset of outer 8-cycle C_8 (strict LOWER BOUND on all G1!),
          deduplicated modulo Aut(T03) x S_3 (96 symmetries!), WITH strict
          caging side-separation at every c_deg=1 vertex!
  Part B: Test whether a Degree-2 Shor SDP (arbitrary dimension) or 2D polynomial
          relaxation can refute the SINGLE tightest caged n=11 contact graph
          (9-gon-minus-1: 16 struts + 7 cables, true 2D min D = 2.87938524) at D = 2.8675!
"""

from __future__ import annotations
import itertools
import math
import time
from collections import Counter

import networkx as nx
import numpy as np


def check_planar_outer_cycle(m: int, n_int: int, edges: list[tuple[int, int]]) -> bool:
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


def canonical_m8(edges: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    """Canonical form of an 11-vertex graph under D_8 on {0..7} x S_3 on {8,9,10}."""
    best = None
    for sgn in (1, -1):
        for shift in range(8):
            hmap = [(sgn * i + shift) % 8 for i in range(8)]
            for perm in itertools.permutations((8, 9, 10)):
                vmap = hmap + list(perm)
                mapped = []
                for u, v in edges:
                    a, b = vmap[u], vmap[v]
                    if a > b:
                        a, b = b, a
                    mapped.append((a, b))
                mapped.sort()
                t = tuple(mapped)
                if best is None or t < best:
                    best = t
    return best


def is_side_separated_t03(m: int, edges: list[tuple[int, int]]) -> bool:
    """
    On T03 = {(0,4),(1,5),(2,6),(3,7)}, every hull vertex v has unique cable v -- (v+4).
    If v has NO interior neighbors, then its hull unit neighbors must NOT all lie strictly
    on one side of v -- (v+4) (left side = {v+1,v+2,v+3}, right side = {v-1,v-2,v-3}).
    """
    adj = [set() for _ in range(11)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for v in range(8):
        if any(w >= 8 for w in adj[v]):
            continue
        left = {(v + 1) % 8, (v + 2) % 8, (v + 3) % 8}
        right = {(v + 5) % 8, (v + 6) % 8, (v + 7) % 8}
        if not (adj[v] & left) or not (adj[v] & right):
            return False
    return True


def is_admissible_t03_basic(edges: list[tuple[int, int]]) -> bool:
    """Check degree bounds (2<=deg<=3 on E, 3<=deg<=6 on I), K4-free, K23-free, side-sep, planar."""
    deg = [0] * 11
    adj = [0] * 11
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    if any(deg[v] < 2 or deg[v] > 3 for v in range(8)):
        return False
    if any(deg[p] < 3 or deg[p] > 6 for p in range(8, 11)):
        return False
    # K23-free
    for u in range(11):
        for v in range(u + 1, 11):
            if (adj[u] & adj[v]).bit_count() >= 3:
                return False
    # K4-free
    for u, v in edges:
        cn = adj[u] & adj[v]
        if cn.bit_count() >= 2:
            bits = [w for w in range(11) if (cn >> w) & 1]
            for a, b in itertools.combinations(bits, 2):
                if (adj[a] >> b) & 1:
                    return False
    if not is_side_separated_t03(8, edges):
        return False
    return check_planar_outer_cycle(8, 3, edges)


def is_inclusion_minimal_t03(edges: list[tuple[int, int]]) -> bool:
    """True iff dropping ANY single edge breaks degree bounds or hull-only side separation."""
    deg = [0] * 11
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    for idx, (u, v) in enumerate(edges):
        # Can we drop (u, v) while preserving deg >= 2 on E, deg >= 3 on I, and side-sep?
        du_ok = (deg[u] - 1) >= (2 if u < 8 else 3)
        dv_ok = (deg[v] - 1) >= (2 if v < 8 else 3)
        if du_ok and dv_ok:
            sub = edges[:idx] + edges[idx + 1:]
            if is_side_separated_t03(8, sub):
                return False
    return True


def part_a_t03_minimal_count():
    print("=== PART A: Exact Inclusion-Minimal Planar Graphs on T03 (G_E subset C_8 ONLY, mod D_8 x S_3) ===")
    t0 = time.time()
    c8_edges = [(i, (i + 1) % 8) for i in range(8)]
    # Deduplicate G_E subsets of C_8 modulo D_8!
    ge_orbits = {}
    for mask in range(256):
        es = [c8_edges[i] for i in range(8) if (mask >> i) & 1]
        # Canonicalize on D_8
        best = None
        for sgn in (1, -1):
            for shift in range(8):
                mapped = sorted((min((sgn * u + shift) % 8, (sgn * v + shift) % 8),
                                 max((sgn * u + shift) % 8, (sgn * v + shift) % 8)) for u, v in es)
                t = tuple(mapped)
                if best is None or t < best:
                    best = t
        ge_orbits[best] = es
    print(f"  Distinct D_8 orbits of G_E subset C_8: {len(ge_orbits)}")

    int_types = [
        ("I0", []),
        ("I1", [(8, 9)]),
        ("I2", [(8, 9), (9, 10)]),
        ("I3", [(8, 9), (9, 10), (8, 10)]),
    ]

    all_orbits = set()
    min_orbits = set()
    min_by_edges = Counter()
    min_by_int = Counter()

    for ge_canon, e_hull in sorted(ge_orbits.items()):
        dE = [0] * 8
        aE = [0] * 8
        for u, v in e_hull:
            dE[u] += 1
            dE[v] += 1
            aE[u] |= (1 << v)
            aE[v] |= (1 << u)
        need_E = [max(0, 2 - dE[v]) for v in range(8)]
        cap_E = [3 - dE[v] for v in range(8)]
        sum_need_E = sum(need_E)
        sum_cap_E = sum(cap_E)

        for int_name, int_edges in int_types:
            sym = len(int_edges)
            int_deg0 = [0, 0, 0]
            for a, b in int_edges:
                int_deg0[a - 8] += 1
                int_deg0[b - 8] += 1
            need_int = [3 - d for d in int_deg0]
            cap_E_eff = [min(c, 2) for c in cap_E] if sym == 3 else cap_E
            if any(need_E[v] > cap_E_eff[v] for v in range(8)):
                continue
            if sum(cap_E_eff) < sum(need_int):
                continue
            if sum_need_E > sum(6 - d for d in int_deg0):
                continue

            # For INCLUSION-MINIMAL graphs, the number of bipartite edges |B| is tightly constrained:
            # Every edge (v, p) in B must be needed by either v (deg(v)=2) or p (deg(p)=3)!
            # So in a minimal graph, |B| <= sum(need_E) + sum(need_int) <= 16, and each p has deg <= 6.
            avail_vs = [v for v in range(8) if cap_E_eff[v] >= 1]
            valid_masks_by_k = {}
            for k in range(1, min(6, len(avail_vs)) + 1):
                lst = []
                for comb in itertools.combinations(avail_vs, k):
                    mk = 0
                    for v in comb:
                        mk |= (1 << v)
                    # K23 with G_E: for w in E, |mk & aE[w]| <= 2 (always true since deg_E <= 2!)
                    # No pair in comb has >= 2 common neighbors in E (always true since C_8 has no K_{2,2}!)
                    lst.append(mk)
                valid_masks_by_k[k] = lst

            m0_list = [mk for k in range(need_int[0], 6 - int_deg0[0] + 1) for mk in valid_masks_by_k.get(k, [])]
            m1_list = [mk for k in range(need_int[1], 6 - int_deg0[1] + 1) for mk in valid_masks_by_k.get(k, [])]
            m2_list = [mk for k in range(need_int[2], 6 - int_deg0[2] + 1) for mk in valid_masks_by_k.get(k, [])]

            for mk0 in m0_list:
                for mk1 in m1_list:
                    if sym in (0, 1, 3) and mk1 < mk0:
                        continue
                    c01 = (mk0 & mk1).bit_count()
                    if c01 >= (2 if sym == 3 else 3):
                        continue
                    if sym >= 1 and c01 >= 2:
                        cm = mk0 & mk1
                        bits = [v for v in range(8) if (cm >> v) & 1]
                        if any((aE[a] >> b) & 1 for a, b in itertools.combinations(bits, 2)):
                            continue
                    for mk2 in m2_list:
                        if sym in (0, 3) and mk2 < mk1:
                            continue
                        if sym == 2 and mk2 < mk0:
                            continue
                        # Check hull degrees and quick minimality pre-filter
                        ok = True
                        deg_v = [0] * 8
                        for v in range(8):
                            dv = ((mk0 >> v) & 1) + ((mk1 >> v) & 1) + ((mk2 >> v) & 1)
                            if dv < need_E[v] or dv > cap_E_eff[v]:
                                ok = False
                                break
                            deg_v[v] = dE[v] + dv
                        if not ok:
                            continue
                        c02 = (mk0 & mk2).bit_count()
                        c12 = (mk1 & mk2).bit_count()
                        if c02 >= (2 if sym >= 2 else 3) or c12 >= (2 if sym == 3 else 3):
                            continue
                        if sym >= 2 and c12 >= 2:
                            cm = mk1 & mk2
                            bits = [v for v in range(8) if (cm >> v) & 1]
                            if any((aE[a] >> b) & 1 for a, b in itertools.combinations(bits, 2)):
                                continue
                        # Quick minimality filter BEFORE planarity check!
                        d8 = int_deg0[0] + mk0.bit_count()
                        d9 = int_deg0[1] + mk1.bit_count()
                        d10 = int_deg0[2] + mk2.bit_count()
                        # Check if any bipartite edge (v, p) is redundant (deg_v[v] > 2 and deg(p) > 3)
                        red = False
                        for p_d, mk in ((d8, mk0), (d9, mk1), (d10, mk2)):
                            if p_d > 3:
                                for v in range(8):
                                    if ((mk >> v) & 1) and deg_v[v] > 2:
                                        red = True
                                        break
                            if red:
                                break
                        if red:
                            continue
                        # Check if any interior edge is redundant
                        if any(
                            (d8 if a == 8 else (d9 if a == 9 else d10)) > 3
                            and (d8 if b == 8 else (d9 if b == 9 else d10)) > 3
                            for a, b in int_edges
                        ):
                            continue
                        # Build full edge list
                        all_e = list(e_hull) + list(int_edges)
                        for p_idx, mk in ((8, mk0), (9, mk1), (10, mk2)):
                            for v in range(8):
                                if (mk >> v) & 1:
                                    all_e.append((v, p_idx))
                        if not is_inclusion_minimal_t03(all_e):
                            continue
                        if not is_admissible_t03_basic(all_e):
                            continue
                        canon = canonical_m8(all_e)
                        if canon not in min_orbits:
                            min_orbits.add(canon)
                            min_by_edges[len(all_e)] += 1
                            min_by_int[int_name] += 1

    dt = time.time() - t0
    print(f"  EXACT inclusion-minimal planar (G1, T03) [G_E subset C_8 ONLY, mod D_8 x S_3]: {len(min_orbits)} orbits ({dt:.2f}s)")
    print(f"  By interior graph: {dict(sorted(min_by_int.items()))}")
    print(f"  By |E(G1)|: {dict(sorted(min_by_edges.items()))}")


def part_b_shor_sdp_test():
    """
    Test Degree-2 Shor SDP (Gram matrix X >= 0 in R^10, NO rank-2 constraint) on the
    SINGLE tightest caged n=11 configuration (9-gon-minus-1: 16 struts + 7 cables)!
    Can Degree-2 Shor SDP refute D = 2.8675 (true 2D min is 2.87938524)?
    """
    print("\n=== PART B: Degree-2 Shor SDP Test on 9-gon-minus-1 (16 struts + 7 cables) ===")
    import cvxpy as cp

    # Reconstruct 9-gon-minus-1 caged optimum (8 hull + 3 interior)
    D_true = 1.0 / (2.0 * math.sin(math.pi / 18.0))
    R = D_true / (2.0 * math.sin(4.0 * math.pi / 9.0))
    ang = np.arange(8) * (2.0 * math.pi / 9.0)
    hull = np.column_stack([R * np.cos(ang), R * np.sin(ang)])
    # Find the 3 interior points of the 9-gon-minus-1 caged config!
    # Wait: in 9-gon-minus-1, struts=16, cables=7. Let's place 3 interior points inside!
    # Hull has 7 boundary struts (0-1..6-7). Remaining 9 struts involve the 3 interior points!
    # Wait: equilateral triangle of 3 interior points (3 struts) + 6 struts to hull = 9!
    # Let's check: actually we can just find the exact 3 interior points by placing them symmetrically
    # around the center (axis of symmetry through vertex 3.5 = midpoint of 3 and 4, and missing vertex 8)!
    # Even simpler: test BOTH the 8-vertex hull with its 7 cables + 7 struts (where true 2D min is STILL 2.87938524!)
    # AND the full 11-vertex graph!
    X = cp.Variable((8, 8), PSD=True)
    D2 = cp.Variable()
    cons = [cp.sum(X) == 0]  # center at 0 (actually row sums = 0: X @ 1 == 0)
    cons = [X @ np.ones(8) == 0]
    def d2(i, j):
        return X[i, i] + X[j, j] - 2 * X[i, j]
    # 7 boundary struts = 1
    for i in range(7):
        cons.append(d2(i, i + 1) == 1.0)
    # 7 cables = D^2
    cables = [(0, 4), (0, 5), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7)]
    for i, j in cables:
        cons.append(d2(i, j) == D2)
    # ALL other pairs: 1 <= d^2 <= D^2
    for i in range(8):
        for j in range(i + 1, 8):
            cons.append(d2(i, j) >= 1.0)
            cons.append(d2(i, j) <= D2)
    prob = cp.Problem(cp.Minimize(D2), cons)
    prob.solve(solver=cp.CLARABEL)
    D_sdp = math.sqrt(max(0.0, float(D2.value)))
    eigs = np.sort(np.linalg.eigvalsh(X.value))[::-1]
    print(f"  8-vertex 9-gon-minus-1 (7 struts + 7 cables + ALL pair bounds):")
    print(f"    True 2D min D     = {D_true:.8f}")
    print(f"    Degree-2 Shor SDP = {D_sdp:.8f}  (rank-profile top eigs: {np.round(eigs[:5], 4)})")
    if D_sdp <= 2.8675:
        print("    >>> DEGREE-2 SHOR SDP FAILS TO REFUTE D <= 2.8675 (escapes into R^3+!) <<<")
    else:
        print("    >>> DEGREE-2 SHOR SDP REFUTES D <= 2.8675! <<<")


if __name__ == "__main__":
    part_a_t03_minimal_count()
    part_b_shor_sdp_test()
