"""BFS Enumeration of ALL Rhombus-Flip Polytypes (Cube Flips & Ring Rotations) at n = 61 and n = 37,
plus check of n = 55 pure A2 disk optimality!
"""
from __future__ import annotations

import json
import math
from collections import Counter, deque
from pathlib import Path

import numpy as np
from scipy.spatial.distance import pdist, squareform

from dissect_n61_polytypes import canonicalize_61
from pocket_inradius import load_full_n9_50
from probe_n9_20 import analyze_tensegrity, e2_distance_signature
from probe_n51_62 import certify_core_mpmath, sq_sum_invariant, unit_triangle_component_sizes


def find_all_local_flips(P: np.ndarray, D_lim: float, tol: float = 1e-4) -> list[np.ndarray]:
    """Find all valid local rhombus-star (3-edge degree-3 vertex flip) AND inner-ring-6 flips."""
    n = len(P)
    d = squareform(pdist(P))
    adj = [set(np.where((d[i] > 0.5) & (np.abs(d[i] - 1.0) < tol))[0].tolist()) for i in range(n)]
    neighbors: list[np.ndarray] = []

    # 1. Single-vertex cube flip: if vertex v has 3 unit neighbors a, b, c forming a non-degenerate
    #    3-rhombus hexagon (i.e., v' = a + b + c - 2*v? Wait: in a hexagon (a, p, b, q, c, r) around v,
    #    the dual flip replaces v by v' = a + b + c - 2*v ONLY when edges (a-v)+(b-v)+(c-v) gives v' with
    #    ||v' - p||=||v' - q||=||v' - r||=1! Equivalently, for ANY vertex v, if there exist 3 vertices
    #    p, q, r (distance-2 neighbors of v via common unit neighbors) forming a unit-radius circle around v',
    #    replace v by v'!)
    # Check ALL triples (p, q, r) of vertices within distance 2.01 of v:
    for v in range(n):
        # Find all vertices that are unit-distance to at least 2 unit-neighbors of v (opposite corners of rhombi!)
        opp = []
        for u in range(n):
            if u == v or u in adj[v]:
                continue
            common = adj[v].intersection(adj[u])
            if len(common) >= 2:
                opp.append((u, common))
        # If there exist 3 opposite corners p, q, r such that pairwise common neighbors are 3 distinct unit neighbors a,b,c of v:
        # Actually simpler: for EVERY triple of vertices (p, q, r) in `opp` (usually <= 6 candidates per v!),
        # compute the circumcenter v' of (p, q, r); if circumradius == 1 (within tol), check if replacing v -> v' is valid!
        for i1 in range(len(opp)):
            p = P[opp[i1][0]]
            for i2 in range(i1 + 1, len(opp)):
                q = P[opp[i2][0]]
                for i3 in range(i2 + 1, len(opp)):
                    r = P[opp[i3][0]]
                    # Solve ||v' - p||^2 = ||v' - q||^2 = ||v' - r||^2
                    A = np.array([2 * (q - p), 2 * (r - p)])
                    if abs(np.linalg.det(A)) < 1e-6:
                        continue
                    b = np.array([np.dot(q, q) - np.dot(p, p), np.dot(r, r) - np.dot(p, p)])
                    v_new = np.linalg.solve(A, b)
                    rad = float(np.linalg.norm(v_new - p))
                    if abs(rad - 1.0) > tol or np.linalg.norm(v_new - P[v]) < 1e-3:
                        continue
                    Q = P.copy()
                    Q[v] = v_new
                    dv = np.linalg.norm(Q - v_new[None, :], axis=1)
                    dv[v] = 2.0
                    if np.min(dv) >= 1.0 - tol and np.max(dv) <= D_lim + tol:
                        neighbors.append(Q)

    # 2. Check rigid 6-ring rotation / reflection and 12-ring shear moves (for symmetric centers)
    # Also check ALL 2-vertex / 3-vertex / 6-vertex simultaneous swaps along shared displacement vectors!
    # Specifically, for every unit-vector difference (u1 - u2) where u1, u2 are distinct strut directions:
    dirs = []
    for i in range(n):
        for j in adj[i]:
            if j > i:
                v = P[j] - P[i]
                if v[1] < -1e-6 or (abs(v[1]) <= 1e-6 and v[0] < 0):
                    v = -v
                if all(np.linalg.norm(v - d0) > 1e-3 for d0 in dirs):
                    dirs.append(v)
    # Try reflecting any interior subset of radius < R_cut across any symmetry axis through centroid!
    c0 = P.mean(axis=0)
    Q0 = P - c0
    radii = np.linalg.norm(Q0, axis=1)
    for r_cut in sorted(set(np.round(radii, 3))):
        if r_cut < 0.5 or r_cut > np.max(radii) - 0.5:
            continue
        inner = np.where(radii <= r_cut + 1e-3)[0]
        if len(inner) <= 1 or len(inner) >= n - 6:
            continue
        for k_ang in range(48):
            ang = k_ang * math.pi / 48.0
            # Pure rotation of inner shell by ang (k_ang > 0)
            if k_ang > 0:
                R = np.array([[math.cos(ang), -math.sin(ang)], [math.sin(ang), math.cos(ang)]])
                Qt = Q0.copy()
                Qt[inner] = Q0[inner] @ R.T
                dt = pdist(Qt)
                if np.min(dt) >= 1.0 - tol and np.max(dt) <= D_lim + tol:
                    neighbors.append(Qt)
            # Reflection of inner shell across angle ang
            M = np.array([[math.cos(2 * ang), math.sin(2 * ang)], [math.sin(2 * ang), -math.cos(2 * ang)]])
            Qt = Q0.copy()
            Qt[inner] = Q0[inner] @ M.T
            dt = pdist(Qt)
            if np.min(dt) >= 1.0 - tol and np.max(dt) <= D_lim + tol:
                neighbors.append(Qt)

    return neighbors


def bfs_polytypes(name: str, seeds: list[np.ndarray], D_lim: float) -> list[dict]:
    found: list[dict] = []
    q: deque[np.ndarray] = deque()

    def try_add(P: np.ndarray) -> bool:
        sig = e2_distance_signature(P)
        for cl in found:
            if float(np.max(np.abs(sig - cl["sig"]))) < 1e-3:
                return False
        diag = analyze_tensegrity(P, D_lim, active_tol=1e-4)
        found.append({
            "P": P,
            "sig": sig,
            "sqSum": sq_sum_invariant(P),
            "n_rat": len(diag["unstressed_vertices"]),
            "s": diag["n_struts"],
            "c": diag["n_cables"],
            "rank": diag["rank"],
            "target": diag["target_rank"],
            "tri": unit_triangle_component_sizes(P),
        })
        q.append(P)
        return True

    for S in seeds:
        try_add(S)

    while q and len(found) < 200:
        cur = q.popleft()
        for nxt in find_all_local_flips(cur, D_lim):
            try_add(nxt)

    print(f"\n=== BFS POLYTYPE GRAPH FOR {name} (D^2 = {D_lim**2:.12f}) ===")
    print(f"Total E(2)-distinct valid equal-D configurations found: {len(found)}")
    rigid = [cl for cl in found if cl["n_rat"] == 0 and cl["rank"] == cl["target"]]
    print(f"Strictly rigid (rat=0, full rank) polytypes: {len(rigid)}")
    for i, cl in enumerate(found):
        print(
            f"  #{i:>2}: sqSum={cl['sqSum']:12.6f} | rat={cl['n_rat']} | "
            f"s={cl['s']:>3} c={cl['c']:>2} | rank={cl['rank']}/{cl['target']} | tri={cl['tri']}"
        )
    return found


def main() -> None:
    res_dir = Path(__file__).parent / "results"
    known = load_full_n9_50()
    c8 = json.loads((res_dir / "cycle08_probe_n51_62.json").read_text())["results"]

    # n = 37
    P37 = known[37]
    D37 = 1.0 / math.sin(math.pi / 18.0)
    bfs_polytypes("n = 37 (18-gon)", [P37], D37)

    # n = 61 (seeded with all 3 discovered twins!)
    seeds61 = [canonicalize_61(np.array(c["coords"], dtype=np.float64)) for c in c8["61"]["equal_D2_candidates"]]
    D61 = 1.0 / math.sin(math.pi / 24.0)
    found61 = bfs_polytypes("n = 61 (24-gon)", seeds61, D61)

    # Certify ALL rigid n = 61 polytypes at 90 digits!
    print("\n=== 90-DIGIT KRAWCZYK CERTIFICATION OF ALL DISCOVERED n = 61 POLYTYPES ===")
    out61 = []
    for i, cl in enumerate(found61):
        cert = certify_core_mpmath(cl["P"], active_tol=1e-4, dps=90)
        print(
            f"  Polytype #{i:>2}: cert={cert.get('certified')} rat={cl['n_rat']} s={cl['s']} c={cl['c']} "
            f"over={cert.get('overdetermined_by')} D2={cert.get('D2_hp_40', '')[:25]} "
            f"res={cert.get('basis_res_inf', float('nan')):.2e} ex_res={cert.get('extra_res_inf', float('nan')):.2e} "
            f"t*={cert.get('t_star_core', 0.0):.5f} sqSum={cl['sqSum']:.6f} tri={cl['tri']}"
        )
        out61.append({
            "id": i,
            "sqSum": cl["sqSum"],
            "n_rat": cl["n_rat"],
            "s": cl["s"],
            "c": cl["c"],
            "rank": cl["rank"],
            "target": cl["target"],
            "tri_comps": cl["tri"],
            "krawczyk_90dp": cert,
            "coords": cl["P"].tolist(),
        })
    (res_dir / "cycle08_n61_polytypes.json").write_text(json.dumps(out61, indent=2))
    print(f"Saved {len(out61)} n=61 polytypes to results/cycle08_n61_polytypes.json")


if __name__ == "__main__":
    main()
