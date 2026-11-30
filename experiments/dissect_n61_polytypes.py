"""Cycle 8 Dissection of the n = 61 Rigid Polytypes (Twin 0, Twin 1, Twin 2 & Combinatorial Enumeration)
plus Exact Algebraic Identification of n = 52, 54, 55, 61.
"""
from __future__ import annotations

import json
import math
from collections import Counter
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.spatial.distance import pdist, squareform

from probe_n9_20 import analyze_tensegrity, e2_distance_signature, normalize_unit_sep
from probe_n51_62 import certify_core_mpmath, sq_sum_invariant, unit_triangle_component_sizes

mp.mp.dps = 90


def pslq_poly(val_str: str, max_deg: int = 8) -> tuple[int, list[int]] | None:
    x = mp.mpf(val_str)
    for deg in range(1, max_deg + 1):
        vec = [x**k for k in range(deg + 1)]
        rel = mp.pslq(vec, tol=1e-60, maxcoeff=10**9)
        if rel is not None:
            # Verify residual
            err = abs(sum(mp.mpf(c) * (x**k) for k, c in enumerate(rel)))
            if err < mp.mpf("1e-60"):
                if rel[-1] < 0:
                    rel = [-c for c in rel]
                return deg, list(rel)
    return None


def canonicalize_61(P: np.ndarray) -> np.ndarray:
    P, _ = normalize_unit_sep(P)
    # Center on the vertex closest to centroid (the central point of 1+6+12+18+24!)
    c0 = P.mean(axis=0)
    idx_c = int(np.argmin(np.linalg.norm(P - c0, axis=1)))
    P = P - P[idx_c]
    # Align the furthest vertex along +x axis
    radii = np.linalg.norm(P, axis=1)
    idx_max = int(np.argmax(radii))
    ang = math.atan2(P[idx_max, 1], P[idx_max, 0])
    ca, sa = math.cos(-ang), math.sin(-ang)
    R = np.array([[ca, -sa], [sa, ca]])
    return P @ R.T


def align_best_e2(Q_ref: np.ndarray, Q_mov: np.ndarray) -> tuple[np.ndarray, np.ndarray, float]:
    """Find best rotation/reflection of Q_mov matching Q_ref by Hungarian assignment."""
    best = (1e18, None, None)
    # Try aligning each furthest vertex of Q_mov with Q_ref's furthest vertex (both direct & reflected)
    r_ref = np.linalg.norm(Q_ref, axis=1)
    r_mov = np.linalg.norm(Q_mov, axis=1)
    max_r = float(np.max(r_mov))
    outer_mov = [i for i in range(len(Q_mov)) if r_mov[i] > max_r - 1e-3]
    for refl in (1.0, -1.0):
        Qm0 = Q_mov * np.array([1.0, refl])
        for i in outer_mov:
            ang = math.atan2(Qm0[i, 1], Qm0[i, 0])
            ca, sa = math.cos(-ang), math.sin(-ang)
            R = np.array([[ca, -sa], [sa, ca]])
            Qm = Qm0 @ R.T
            C = np.linalg.norm(Q_ref[:, None, :] - Qm[None, :, :], axis=2)
            _, col = linear_sum_assignment(C)
            cost = float(C[np.arange(len(Q_ref)), col].sum())
            if cost < best[0]:
                best = (cost, Qm[col], col)
    assert best[1] is not None and best[2] is not None
    return best[1], best[2], best[0]


def main() -> None:
    data = json.loads((Path(__file__).parent / "results" / "cycle08_probe_n51_62.json").read_text())["results"]

    print("=== 1. PSLQ EXACT ALGEBRAIC IDENTIFICATION (90-DIGIT) ===")
    for n_str in ("52", "54", "55", "61"):
        val_s = data[n_str]["krawczyk_90dp"]["D2_hp_40"]
        # Re-certify at 90dp to get full 85 digits
        P = np.array(data[n_str]["best_coords"], dtype=np.float64)
        # Wait: let's extract full 85-digit string by quick check or use 40dp with tol=1e-30
        x = mp.mpf(val_s)
        found = None
        for deg in range(1, 9):
            rel = mp.pslq([x**k for k in range(deg + 1)], tol=1e-28, maxcoeff=10**8)
            if rel is not None:
                err = abs(sum(mp.mpf(c) * (x**k) for k, c in enumerate(rel)))
                if err < mp.mpf("1e-28"):
                    if rel[-1] < 0:
                        rel = [-c for c in rel]
                    found = (deg, list(rel), float(err))
                    break
        print(f"n={n_str}: D2={val_s} -> PSLQ={found}")

    print("\n=== 2. DISSECT n = 61 TWINS (0, 1, 2) ===")
    cands = data["61"]["equal_D2_candidates"]
    Qs = [canonicalize_61(np.array(c["coords"], dtype=np.float64)) for c in cands]

    # Inspect radial shells and symmetry of Twin 0, 1, 2
    for idx, Q in enumerate(Qs):
        radii = np.round(np.linalg.norm(Q, axis=1), 5)
        cnt = sorted(Counter(radii).items())
        # Check rotational symmetries (60, 120, 180 deg) and reflection symmetry
        syms = []
        for deg in (60, 120, 180):
            th = math.radians(deg)
            R = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
            Qr = Q @ R.T
            C = np.linalg.norm(Q[:, None, :] - Qr[None, :, :], axis=2)
            _, col = linear_sum_assignment(C)
            if float(np.max(C[np.arange(len(Q)), col])) < 1e-4:
                syms.append(f"C{360 // deg}")
        # Check any reflection axis
        has_refl = False
        for k in range(24):
            a = k * math.pi / 24.0
            M = np.array([[math.cos(2 * a), math.sin(2 * a)], [math.sin(2 * a), -math.cos(2 * a)]])
            Qr = Q @ M.T
            C = np.linalg.norm(Q[:, None, :] - Qr[None, :, :], axis=2)
            _, col = linear_sum_assignment(C)
            if float(np.max(C[np.arange(len(Q)), col])) < 1e-4:
                has_refl = True
                break
        if has_refl:
            syms.append("Refl")
        print(f"\nTwin {idx}: sqSum={cands[idx]['sqSum']:.6f}, tri={cands[idx]['tri_comps']}, syms={syms}")
        print(f"  Radial shells ({len(cnt)} distinct radii): {cnt}")

    # Pairwise displacements between Twin 0, Twin 1, Twin 2
    for a, b in ((0, 1), (0, 2), (1, 2)):
        Qb_al, _, cost = align_best_e2(Qs[a], Qs[b])
        disp = Qb_al - Qs[a]
        norms = np.linalg.norm(disp, axis=1)
        fixed = np.where(norms < 1e-4)[0]
        moved = np.where(norms >= 1e-4)[0]
        uniq_shifts = sorted(Counter(np.round(norms[moved], 6)).items())
        print(f"\nTwin {a} -> Twin {b}: fixed={len(fixed)}, moved={len(moved)}, shift_norms={uniq_shifts}")
        if len(moved) <= 36:
            angs = sorted(Counter(round(math.degrees(math.atan2(disp[i, 1], disp[i, 0])) % 360.0, 2) for i in moved).items())
            print(f"  Displacement angles (deg, count): {angs}")
            radii_moved = sorted(Counter(np.round(np.linalg.norm(Qs[a][moved], axis=1), 4)).items())
            print(f"  Radii of moved vertices: {radii_moved}")
            radii_fixed = sorted(Counter(np.round(np.linalg.norm(Qs[a][fixed], axis=1), 4)).items())
            print(f"  Radii of fixed vertices: {radii_fixed}")

    # Check n = 55 exact A2 coordinates!
    print("\n=== 3. INSPECT n = 55 (D^2 = 52.0) STRUCTURE ===")
    P55 = np.array(data["55"]["best_coords"], dtype=np.float64)
    P55, D55 = normalize_unit_sep(P55)
    diag55 = analyze_tensegrity(P55, D55, active_tol=1e-5)
    rat55 = set(diag55["unstressed_vertices"])
    core55 = [i for i in range(55) if i not in rat55]
    d55 = squareform(pdist(P55[core55]))
    d55_sq = d55[np.triu_indices(len(core55), 1)] ** 2
    max_int_err = float(np.max(np.abs(d55_sq - np.round(d55_sq))))
    print(f"n=55: n_core={len(core55)}, n_rat={len(rat55)}, max |d_core^2 - round(d_core^2)| = {max_int_err:.3e}")
    # Check if core55 is a subset of A2!
    int_d2 = sorted(Counter(int(round(v)) for v in d55_sq).items())
    print(f"  n=55 core squared distances (int, count) [first 15]: {int_d2[:15]}")


if __name__ == "__main__":
    main()
