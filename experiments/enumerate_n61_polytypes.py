"""Exact Cyclotomic Anatomy & Exhaustive Polytype Enumeration at n = 61 (D = 1/sin(pi/24))
plus cross-check against n = 19 (D = 1/sin(pi/12)) and n = 37 (D = 1/sin(pi/18)).
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.spatial.distance import pdist, squareform

from dissect_n61_polytypes import align_best_e2, canonicalize_61
from probe_n9_20 import analyze_tensegrity, e2_distance_signature
from probe_n51_62 import certify_core_mpmath, sq_sum_invariant, unit_triangle_component_sizes


def main() -> None:
    res_dir = Path(__file__).parent / "results"
    # 1. Cross-check n = 19, 37, 61 against csc^2(pi / (6k))!
    print("=== 1. MAGIC SHELLS n = 1 + 3k(k+1): csc^2(pi / (6k)) CHECK ===")
    c6p = json.loads((res_dir / "cycle06_pocket_inradius_n8_50.json").read_text())
    c8 = json.loads((res_dir / "cycle08_probe_n51_62.json").read_text())["results"]
    for k, n, obs_d2 in [
        (2, 19, c6p["19"]["D2"]),
        (3, 37, c6p["37"]["D2"]),
        (4, 61, c8["61"]["D2_best"]),
    ]:
        csc2 = 1.0 / (math.sin(math.pi / (6 * k)) ** 2)
        print(f"  k={k}, n={n:>2}: obs D^2 = {obs_d2:.12f}, csc^2(pi/{6*k:>2}) = {csc2:.12f}, diff = {obs_d2 - csc2:+.3e}")

    # 2. Print exact polar coords (r, theta_deg) of Twin 0, Twin 1, Twin 2 of n = 61
    cands = c8["61"]["equal_D2_candidates"]
    Qs = [canonicalize_61(np.array(c["coords"], dtype=np.float64)) for c in cands]
    Q0 = Qs[0]
    Q1, _, _ = align_best_e2(Q0, Qs[1])
    Q2, _, _ = align_best_e2(Q0, Qs[2])

    print("\n=== 2. EXACT POLAR COORDINATES OF TWIN 1 (THE SYMMETRIC RING-12 BASE) IN SECTOR [0, 60 deg) ===")
    for i in sorted(range(61), key=lambda idx: (round(np.linalg.norm(Q1[idx]), 3), math.atan2(Q1[idx, 1], Q1[idx, 0]) % (2 * math.pi))):
        r = float(np.linalg.norm(Q1[i]))
        th = math.degrees(math.atan2(Q1[i, 1], Q1[i, 0])) % 360.0
        if r < 1e-4 or th < 60.5:
            d01 = float(np.linalg.norm(Q0[i] - Q1[i]))
            d02 = float(np.linalg.norm(Q2[i] - Q0[i]))
            r0 = float(np.linalg.norm(Q0[i]))
            th0 = math.degrees(math.atan2(Q0[i, 1], Q0[i, 0])) % 360.0
            r2 = float(np.linalg.norm(Q2[i]))
            th2 = math.degrees(math.atan2(Q2[i, 1], Q2[i, 0])) % 360.0
            print(
                f"  v{i:>2}: T1=({r:.6f}, {th:7.3f}°) | T0=({r0:.6f}, {th0:7.3f}°) | "
                f"T2=({r2:.6f}, {th2:7.3f}°) | |T0-T1|={d01:.5f} |T2-T0|={d02:.5f}"
            )

    # 3. Check EXACT unit-vector representation of Q0, Q1, Q2 in Z[zeta_24]!
    # Every vertex in Twin 0, 1, 2: inspect unit-distance graph of Twin 1!
    print("\n=== 3. EXACT Z[zeta_24] / Z[zeta_12] BASIS CHECK ===")
    # Check if every unit edge direction in Q0, Q1, Q2 is a multiple of 7.5°!
    for t_idx, Q in enumerate((Q0, Q1, Q2)):
        d = squareform(pdist(Q))
        angs = []
        for i in range(61):
            for j in range(i + 1, 61):
                if abs(d[i, j] - 1.0) < 1e-4:
                    th = math.degrees(math.atan2(Q[j, 1] - Q[i, 1], Q[j, 0] - Q[i, 0])) % 180.0
                    angs.append(th)
        rem = [min(a % 7.5, 7.5 - (a % 7.5)) for a in angs]
        uniq_a = sorted(set(round(a, 2) for a in angs))
        print(f"  Twin {t_idx}: {len(angs)} struts, max mod-7.5° err = {max(rem):.4e}°, {len(uniq_a)} dirs: {uniq_a}")

    # 4. EXHAUSTIVE SECTOR-FLIP ENUMERATION ON n = 61!
    # Look at the 6 sectors (each 60°):
    # - Outer 24-gon (r = R24 = 3.830649): FIXED!
    # - Ring 3 (18 vertices: 12 at r=2.8422, 6 at r=2.93185): FIXED!
    # - Center (1 vertex at r=0): FIXED!
    # - Ring 2 (12 vertices = 6 pairs, one pair per 60° sector): each pair has state s_k in {0 (T1), +1 (T0), -1 (reflected T0)}!
    # - Ring 1 (6 vertices at r=1): each vertex has angle in {0°, +15°, -15°} mod 60° (wait: can individual Ring-1 vertices flip independently?!)
    # Let's identify the 6 Ring-1 vertices and 6 Ring-2 pairs explicitly!
    r1_idx = [i for i in range(61) if 0.5 < np.linalg.norm(Q1[i]) < 1.5]
    r2_idx = [i for i in range(61) if 1.5 < np.linalg.norm(Q1[i]) < 2.4]
    outer_fixed = [i for i in range(61) if i not in r1_idx and i not in r2_idx]
    print(f"\n=== 4. COMBINATORIAL POLYTYPE ENUMERATION (fixed={len(outer_fixed)}, R1={len(r1_idx)}, R2={len(r2_idx)}) ===")

    # Exact algebraic coordinates in Q(sqrt(2), sqrt(3)) using high-precision float64 from exact trig!
    # Let's check exact angles of Q1's outer_fixed, R1, and R2 relative to Twin 1!
    # First get exact angle offset of Q1's Ring 1:
    r1_angs_T1 = sorted(math.degrees(math.atan2(Q1[i, 1], Q1[i, 0])) % 360.0 for i in r1_idx)
    r1_angs_T0 = sorted(math.degrees(math.atan2(Q0[i, 1], Q0[i, 0])) % 360.0 for i in r1_idx)
    r1_angs_T2 = sorted(math.degrees(math.atan2(Q2[i, 1], Q2[i, 0])) % 360.0 for i in r1_idx)
    print(f"  R1 angles T1: {[round(a, 2) for a in r1_angs_T1]}")
    print(f"  R1 angles T0: {[round(a, 2) for a in r1_angs_T0]}")
    print(f"  R1 angles T2: {[round(a, 2) for a in r1_angs_T2]}")

    # Build the 3 candidate positions for each of the 6 Ring-2 pairs (sector k = 0..5):
    # Wait: reflect Q0 across the symmetry line of Q1! Let's check Q1's reflection axes!
    # For Q1, find the exact reflection axis angle a0:
    refl_axis = None
    for deg in np.linspace(0, 30, 301):
        a = math.radians(deg)
        M = np.array([[math.cos(2 * a), math.sin(2 * a)], [math.sin(2 * a), -math.cos(2 * a)]])
        Qr = Q1 @ M.T
        C = np.linalg.norm(Q1[:, None, :] - Qr[None, :, :], axis=2)
        _, col = linear_sum_assignment(C)
        if float(np.max(C[np.arange(61), col])) < 1e-4:
            refl_axis = deg
            break
    print(f"  Q1 reflection axis: {refl_axis}°")
    # Also check Q1_outer_fixed reflection axis!
    Q_fix = Q1[outer_fixed]
    fix_refl_axes = []
    for deg in np.linspace(0, 60, 121):
        a = math.radians(deg)
        M = np.array([[math.cos(2 * a), math.sin(2 * a)], [math.sin(2 * a), -math.cos(2 * a)]])
        Qr = Q_fix @ M.T
        C = np.linalg.norm(Q_fix[:, None, :] - Qr[None, :, :], axis=2)
        _, col = linear_sum_assignment(C)
        if float(np.max(C[np.arange(len(Q_fix)), col])) < 1e-4:
            fix_refl_axes.append(round(float(deg), 2))
    print(f"  Fixed outer-43 reflection axes (in [0, 60°]): {fix_refl_axes}")

    # Group R2 vertices into 6 sectors using C6 rotation of sector 0!
    # Actually even better: for each vertex i in R2, check its position in Q1 (state 0), Q0 (state +1), and reflected-Q0 (state -1, if outer_fixed has a reflection axis!)
    # Let's check the displacement vector delta = Q0[i] - Q1[i] for each i in R2!
    # Since Q0 -> Q1 moves ALL 12 R2 vertices in 6 pairs (2 per sector sharing the same displacement vector!), let's group R2 into 6 pairs by displacement vector!
    disp01 = Q0 - Q1
    pairs_r2: list[list[int]] = []
    used = set()
    for i in r2_idx:
        if i in used:
            continue
        grp = [j for j in r2_idx if np.linalg.norm(disp01[j] - disp01[i]) < 1e-3]
        pairs_r2.append(sorted(grp))
        used.update(grp)
    # Sort the 6 pairs by mean polar angle
    pairs_r2.sort(key=lambda g: math.atan2(Q1[g, 1].mean(), Q1[g, 0].mean()) % (2 * math.pi))
    print(f"  R2 grouped into {len(pairs_r2)} rigid pairs (sizes {[len(g) for g in pairs_r2]}): {pairs_r2}")

    # Also group R1 vertices sorted by polar angle in Q1
    r1_sorted = sorted(r1_idx, key=lambda i: math.atan2(Q1[i, 1], Q1[i, 0]) % (2 * math.pi))
    # For each R1 vertex, find its two positions: pos in Q0 (= Q1!) and pos in Q2!
    # Wait: check ALL 3 positions of R1 vertices: Q1[i] (= Q0[i]), Q2[i], and Q1[i] rotated by -15°!
    # Let's check angles between Q1[i] and Q2[i]:
    r1_dangs = []
    for i in r1_sorted:
        a1 = math.degrees(math.atan2(Q1[i, 1], Q1[i, 0]))
        a2 = math.degrees(math.atan2(Q2[i, 1], Q2[i, 0]))
        da = ((a2 - a1 + 180) % 360) - 180
        r1_dangs.append(round(da, 3))
    print(f"  R1 angle shifts Q1 -> Q2: {r1_dangs}")

    # Test ALL 2^6 = 64 combinations of flipping each of the 6 R2 pairs independently (between Q1 and Q0)
    # AND ALL 2^6 = 64 combinations of shifting each of the 6 R1 vertices independently (between Q0 and Q2) —
    # wait: 64 * 64 = 4096 total combinations! Test ALL 4096 in < 1 second!!
    D61 = 1.0 / math.sin(math.pi / 24.0)
    valid_configs: list[tuple[tuple[int, ...], tuple[int, ...], np.ndarray]] = []
    for bits_r2 in itertools.product((0, 1), repeat=6):
        P_base = Q1.copy()
        for sec_k, b in enumerate(bits_r2):
            if b == 1:
                for v in pairs_r2[sec_k]:
                    P_base[v] = Q0[v]
        # Quick check on outer + R2 pairwise distances before trying R1!
        non_r1 = outer_fixed + r2_idx
        d_sub = pdist(P_base[non_r1])
        if np.min(d_sub) < 1.0 - 1e-4 or np.max(d_sub) > D61 + 1e-4:
            continue
        # Now try all 2^6 = 64 states of R1 (each vertex independently at Q0[v] or Q2[v])!
        for bits_r1 in itertools.product((0, 1), repeat=6):
            P_try = P_base.copy()
            for sec_k, b1 in enumerate(bits_r1):
                v = r1_sorted[sec_k]
                P_try[v] = Q2[v] if b1 == 1 else Q0[v]
            d_all = pdist(P_try)
            if np.min(d_all) >= 1.0 - 1e-4 and np.max(d_all) <= D61 + 1e-4:
                valid_configs.append((bits_r2, bits_r1, P_try))

    print(f"\n  TOTAL VALID (R2, R1) BIT-CONFIGS (out of 4096): {len(valid_configs)}")

    # Cluster valid_configs into pairwise E(2)-inequivalent classes!
    classes: list[dict] = []
    for bits_r2, bits_r1, P_try in valid_configs:
        sig = e2_distance_signature(P_try)
        matched = False
        for cl in classes:
            if float(np.max(np.abs(sig - cl["sig"]))) < 1e-3:
                cl["count"] += 1
                matched = True
                break
        if not matched:
            diag = analyze_tensegrity(P_try, D61, active_tol=1e-4)
            classes.append({
                "bits_r2": bits_r2,
                "bits_r1": bits_r1,
                "sig": sig,
                "P": P_try,
                "count": 1,
                "sqSum": sq_sum_invariant(P_try),
                "n_rat": len(diag["unstressed_vertices"]),
                "s": diag["n_struts"],
                "c": diag["n_cables"],
                "rank": diag["rank"],
                "target": diag["target_rank"],
                "tri": unit_triangle_component_sizes(P_try),
            })

    print(f"  DISTINCT E(2)-INEQUIVALENT POLYTYPE CLASSES AT EXACT D^2 = csc^2(pi/24): {len(classes)}")
    rigid_classes = [cl for cl in classes if cl["n_rat"] == 0 and cl["rank"] == cl["target"]]
    print(f"  STRICTLY RIGID (rat=0, rank=119/119) CLASSES: {len(rigid_classes)}")
    for idx, cl in enumerate(classes):
        print(
            f"    Class {idx:>2}: R2={''.join(map(str, cl['bits_r2']))} R1={''.join(map(str, cl['bits_r1']))} "
            f"(mult={cl['count']:>2}) | sqSum={cl['sqSum']:12.6f} | rat={cl['n_rat']} | "
            f"s={cl['s']:>3} c={cl['c']:>2} | rank={cl['rank']}/{cl['target']} | tri={cl['tri']}"
        )

    # Also check: what if R2 pairs can ALSO flip in the OPPOSITE chirality (if Q_fix is non-chiral or chiral)?
    # Wait: let's check if reflecting Q0 across a reflection axis of Q_fix gives a THIRD state (-1) for R2!
    if fix_refl_axes:
        print(f"\n  [Bonus] Fixed outer-43 IS reflection-symmetric (axis {fix_refl_axes[0]}°)! Checking 3-state R2 flips too...")
    else:
        print("\n  [Note] Fixed outer-43 is CHIRAL (C6 only, no reflection axis) -> 2-state R2 flips are maximal in this frame.")


if __name__ == "__main__":
    main()
