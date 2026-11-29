"""Cycle 7 Stage 7A — Exact Geometric & Symbolic Dissection of the n = 48 Rigid Twins.

Resolves:
1. H13a (rigid 8-vertex block translation) vs H13c (multi-rhombus equal-chord shear)
   by inspecting exact displacement vectors Delta p_i on the 24 moving vertices.
2. Asymmetric sector combinations (+,+,-) and (+,-,-) (and finer sub-block flips):
   is h_cand(48) = 2, 4, or even larger?!
3. Exact algebraic / symbolic mechanism explaining WHY D^2 satisfies the exact same
   irreducible sextic x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096 = 0
   and checking whether the coordinates are clean enough for Erdos103/Twins48.lean!
4. Check n = 24, 27, 45 for similar hidden discrete rigid twins.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.spatial.distance import pdist, squareform

mp.mp.dps = 60


def load_n48_twins() -> tuple[np.ndarray, np.ndarray, float]:
    c6 = json.loads(Path("results/cycle06_probe_n43_50.json").read_text())
    P1 = np.array(c6["results"]["48"]["best_coords"], dtype=np.float64)
    d2 = json.loads(
        Path(
            "/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c6_claude_audit/n48_imgstart_out.json"
        ).read_text()
    )["48"]
    P2 = np.array(d2["coords"], dtype=np.float64)

    def canonicalize(P: np.ndarray) -> tuple[np.ndarray, float]:
        # Center on the C3 center = mean of outer 21 vertices
        P = P - P.mean(axis=0)
        d = squareform(pdist(P))
        min_d = float(np.min(d + np.eye(len(P)) * 10.0))
        P = P / min_d
        radii = np.linalg.norm(P, axis=1)
        outer = np.where(radii > 3.0)[0]
        P = P - P[outer].mean(axis=0)
        radii = np.linalg.norm(P, axis=1)
        top3 = sorted([i for i in range(48) if radii[i] > 3.45], key=lambda i: math.atan2(P[i, 1], P[i, 0]))
        th0 = math.atan2(P[top3[0], 1], P[top3[0], 0])
        c, s = math.cos(-th0), math.sin(-th0)
        R = np.array([[c, -s], [s, c]])
        P = P @ R.T
        D = float(np.max(pdist(P)))
        return P, D

    Q1, D1 = canonicalize(P1)
    Q2, D2 = canonicalize(P2)
    # Check both direct and reflected Q2 to align outer 21 AND inner central triangle!
    # Check central 3 triangle orientation
    c1 = Q1[np.linalg.norm(Q1, axis=1) < 0.8]
    c2 = Q2[np.linalg.norm(Q2, axis=1) < 0.8]
    C_dir = np.linalg.norm(c1[:, None, :] - c2[None, :, :], axis=2)
    c2_ref = c2 * np.array([1.0, -1.0])
    C_ref = np.linalg.norm(c1[:, None, :] - c2_ref[None, :, :], axis=2)
    r1, k1 = linear_sum_assignment(C_dir)
    r2, k2 = linear_sum_assignment(C_ref)
    if C_ref[r2, k2].sum() < C_dir[r1, k1].sum():
        Q2 = Q2 * np.array([1.0, -1.0])
        print("Reflected VanHorn across x-axis to align central 3-triangle + outer D3 shell.")
    return Q1, Q2, D1


def inspect_displacements(Q1: np.ndarray, Q2: np.ndarray, D: float) -> None:
    # Match Q1 and Q2 by Hungarian assignment
    C = np.linalg.norm(Q1[:, None, :] - Q2[None, :, :], axis=2)
    r, c = linear_sum_assignment(C)
    Q2_ord = Q2[c]
    disp = Q2_ord - Q1
    norms = np.linalg.norm(disp, axis=1)
    fixed = np.where(norms < 1e-6)[0]
    moved = np.where(norms >= 1e-6)[0]
    print(f"\n=== 1. EXACT VERTEX DISPLACEMENTS (fixed={len(fixed)}, moved={len(moved)}) ===")
    print(f"Max fixed shift: {np.max(norms[fixed]):.3e}")
    print(f"Moved shift norms min/max: {np.min(norms[moved]):.10f} / {np.max(norms[moved]):.10f}")

    # Group moved vertices by displacement angle (in degrees, mod 360)
    angs = [round(math.degrees(math.atan2(disp[i, 1], disp[i, 0])) % 360.0, 4) for i in moved]
    from collections import Counter
    print("Displacement direction angles (deg, count):", sorted(Counter(angs).items()))

    # Print each moved vertex sorted by polar angle of Q1[i]
    print("\nMoved vertices in sector [0, 120 deg):")
    for i in sorted(moved, key=lambda idx: (math.atan2(Q1[idx, 1], Q1[idx, 0]) % (2 * math.pi))):
        th_p = math.degrees(math.atan2(Q1[i, 1], Q1[i, 0])) % 360.0
        if th_p < 120.0:
            th_d = math.degrees(math.atan2(disp[i, 1], disp[i, 0])) % 360.0
            r1 = np.linalg.norm(Q1[i])
            r2 = np.linalg.norm(Q2_ord[i])
            print(
                f"  v{i:>2}: Q1=({Q1[i,0]:+.6f},{Q1[i,1]:+.6f}) r1={r1:.5f} th={th_p:6.2f}° -> "
                f"Q2=({Q2_ord[i,0]:+.6f},{Q2_ord[i,1]:+.6f}) r2={r2:.5f} | |Δ|={norms[i]:.8f} ∠Δ={th_d:7.3f}°"
            )

    # Check if Q2_ord[moved] is simply a REFLECTION of Q1[moved] across the x-axis (or any line)!!
    print("\n=== CHECK: IS THE MOVED 24-SET (OR INNER 27-SET) RELATED BY ROTATION OR REFLECTION? ===")
    Q1_m = Q1[moved]
    Q2_m = Q2_ord[moved]
    # Test reflection across angle alpha (for alpha in 0..180 every 5 deg, and specifically 0, 30, 60, 90, 120, 150)
    for deg in [0, 30, 60, 90, 120, 150]:
        a = math.radians(deg)
        M = np.array([[math.cos(2 * a), math.sin(2 * a)], [math.sin(2 * a), -math.cos(2 * a)]])
        R_m = Q1_m @ M.T
        C_m = np.linalg.norm(R_m[:, None, :] - Q2_m[None, :, :], axis=2)
        rm, cm = linear_sum_assignment(C_m)
        print(f"  Reflect moved 24 across {deg:>3}°: max_diff = {np.max(C_m[rm, cm]):.3e}")

    # Test pure rotation of moved 24 around origin!
    best_rot = (1e9, 0.0)
    for deg in np.linspace(-30, 30, 6001):
        a = math.radians(deg)
        M = np.array([[math.cos(a), -math.sin(a)], [math.sin(a), math.cos(a)]])
        R_m = Q1_m @ M.T
        C_m = np.linalg.norm(R_m[:, None, :] - Q2_m[None, :, :], axis=2)
        rm, cm = linear_sum_assignment(C_m)
        md = float(np.max(C_m[rm, cm]))
        if md < best_rot[0]:
            best_rot = (md, deg)
    print(f"  Best pure rotation of moved 24: angle={best_rot[1]:.4f}°, max_diff={best_rot[0]:.3e}")

    # CHECK RIGIDITY OF EACH OF THE 3 SECTORS OF 8 MOVED VERTICES!
    print("\n=== 2. SECTOR-BY-SECTOR DECOMPOSITION & ASYMMETRIC FLIPS (+,+,-) / (+,-,-) ===")
    # Partition moved 24 vertices into 3 C3-orbits of 8 vertices (by their displacement direction!)
    # Notice if disp angles fall into 3 clusters separated by 120 deg!
    ang_vals = sorted(set(round(a, 1) for a in angs))
    print("Distinct displacement angle clusters (rounded 0.1 deg):", ang_vals)

    # Group moved vertices into 3 sectors by matching C3 rotation: find 8 representatives with disp angle closest to ang_vals[0]
    sec_verts: list[list[int]] = [[], [], []]
    if len(ang_vals) == 3:
        for i in moved:
            th_d = math.degrees(math.atan2(disp[i, 1], disp[i, 0])) % 360.0
            k = int(np.argmin([min(abs(th_d - a), 360 - abs(th_d - a)) for a in ang_vals]))
            sec_verts[k].append(int(i))
    else:
        # Partition by polar angle of Q1[i] into [0,120), [120,240), [240,360)
        for i in moved:
            th_p = math.degrees(math.atan2(Q1[i, 1], Q1[i, 0])) % 360.0
            sec_verts[int(th_p // 120.0)].append(int(i))
    print("Sector sizes:", [len(s) for s in sec_verts])

    # Check if each sector of 8 moves by an IDENTICAL translation vector!
    for s_idx, s_list in enumerate(sec_verts):
        vecs = disp[s_list]
        spread = float(np.max(np.linalg.norm(vecs - vecs[0], axis=1)))
        print(f"  Sector {s_idx} (size {len(s_list)}): mean Δ=({vecs[:,0].mean():+.8f},{vecs[:,1].mean():+.8f}), spread={spread:.3e}")

    # TEST ALL 8 COMBINATIONS (b0, b1, b2) in {0, 1}^3!
    print("\n=== TESTING ALL 2^3 = 8 SECTOR FLIP COMBINATIONS (b0, b1, b2) ===")
    valid_configs: list[tuple[tuple[int, int, int], np.ndarray, float]] = []
    for mask in range(8):
        bits = ((mask >> 0) & 1, (mask >> 1) & 1, (mask >> 2) & 1)
        P_test = Q1.copy()
        for s_idx in range(3):
            if bits[s_idx] == 1:
                P_test[sec_verts[s_idx]] = Q2_ord[sec_verts[s_idx]]
        ds = pdist(P_test)
        min_d = float(np.min(ds))
        max_d = float(np.max(ds))
        sqsum = float(2.0 * np.sum(ds * ds))
        n_str = int(np.sum(np.abs(ds - 1.0) < 1e-6))
        n_cab = int(np.sum(np.abs(ds - D) < 1e-6))
        ok = (min_d >= 1.0 - 1e-9) and (max_d <= D + 1e-9)
        print(
            f"  bits={bits}: min_d={min_d:.10f} (gap {min_d-1:+.3e}) | max_d^2={max_d*max_d:.10f} (ΔD^2={max_d*max_d - D*D:+.3e}) | "
            f"s={n_str} c={n_cab} | sqSum={sqsum:.6f} | VALID={ok}"
        )
        if ok:
            valid_configs.append((bits, P_test, sqsum))

    # Deduplicate valid configs modulo E(2) (distance signature)
    uniq = []
    for bits, P_t, sq in valid_configs:
        sig = np.sort(pdist(P_t))
        if all(float(np.max(np.abs(sig - u[2]))) > 1e-4 for u in uniq):
            uniq.append((bits, sq, sig, P_t))
    print(f"\n>>> DISTINCT NON-CONGRUENT VALID CONFIGURATIONS AT EXACT SAME D^2: {len(uniq)} <<<")
    for bits, sq, _, _ in uniq:
        print(f"    class bits={bits}, sqSum={sq:.8f}")

    # ALSO CHECK: within each sector of 8, what is the EXACT graph of unit struts?
    # Can an even smaller subset (like 1 vertex, 2 vertices, or 4 vertices) flip?!
    print("\n=== 3. FINE GRAPH & GEOMETRIC ANATOMY OF THE 48-POINT FRAMEWORK ===")
    d1 = squareform(pdist(Q1))
    d2 = squareform(pdist(Q2_ord))
    e1 = set((min(i, j), max(i, j)) for i in range(48) for j in range(i + 1, 48) if abs(d1[i, j] - 1.0) < 1e-5)
    e2 = set((min(i, j), max(i, j)) for i in range(48) for j in range(i + 1, 48) if abs(d2[i, j] - 1.0) < 1e-5)
    common = e1 & e2
    only1 = e1 - e2
    only2 = e2 - e1
    print(f"Struts: |e1|={len(e1)}, |e2|={len(e2)}, |common|={len(common)}, |only1|={len(only1)}, |only2|={len(only2)}")
    print("  Struts ONLY in Ours (broken in VH):")
    for i, j in sorted(only1):
        print(f"    ({i:>2}, {j:>2}) | in_fixed=({i in fixed},{j in fixed}) | d_VH={d2[i,j]:.8f}")
    print("  Struts ONLY in VH (formed in VH):")
    for i, j in sorted(only2):
        print(f"    ({i:>2}, {j:>2}) | in_fixed=({i in fixed},{j in fixed}) | d_Ours={d1[i,j]:.8f}")

    # Check ALL unit-strut vectors in the 48-point configuration: how many DISTINCT unit directions exist?!
    print("\n=== 4. UNIT-STRUT EDGE DIRECTION SPECTRUM (CHECKING EXACT LATTICE/PARALLEL-BAR STRUCTURE!) ===")
    for name, P in [("Ours", Q1), ("VanHorn", Q2_ord)]:
        d = squareform(pdist(P))
        dirs = []
        for i in range(48):
            for j in range(i + 1, 48):
                if abs(d[i, j] - 1.0) < 1e-5:
                    v = P[j] - P[i]
                    ang = math.degrees(math.atan2(v[1], v[0])) % 180.0
                    if ang > 179.999:
                        ang = 0.0
                    dirs.append(round(ang, 4))
        dc = sorted(Counter(dirs).items())
        print(f"  {name}: {len(dc)} distinct strut angles (mod 180°):")
        for a, cnt in dc:
            print(f"    {a:8.4f}° : {cnt:>2} struts")


def symbolic_sextic_check() -> None:
    # Check exact algebraic angle alpha where delta = 2*sin(alpha) = 0.2982...
    # Compute 60-digit D^2 root of P(x) = x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096
    coeffs = [1, -74, 1453, -6944, 13760, -12288, 4096]
    roots = mp.polyroots(coeffs)
    real_roots = sorted([r.real for r in roots if abs(r.imag) < 1e-30])
    D2_exact = real_roots[-1]
    print("\n=== 5. EXACT SEXTIC ROOT ===")
    print("All real roots of sextic:", [mp.nstr(r, 15) for r in real_roots])
    print("D^2 (50 digits):", mp.nstr(D2_exact, 50))
    print("D   (50 digits):", mp.nstr(mp.sqrt(D2_exact), 50))


if __name__ == "__main__":
    Q1, Q2, D = load_n48_twins()
    inspect_displacements(Q1, Q2, D)
    symbolic_sextic_check()
