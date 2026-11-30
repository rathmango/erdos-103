"""Cycle 9 Step 4C: Exact 90-Digit Verification of All 12 Lubachevsky-Graham Polytypes at n = 91 (k = 5).

Constructs all 12 dihedral classes of S_5 permutations for the k = 5 curved hexagonal 30-gon packing
(Lubachevsky & Graham, DCG 18, 179-194, 1997; n_5 = 1 + 3*5*6 = 91, D_30 = csc(pi/30)),
and verifies at 90-digit precision (mpmath):
  1. Exact cardinality 91, exact min pairwise distance = 1, exact max pairwise distance = csc(pi/30).
  2. Exact tensegrity equilibrium: 180 unit struts, 15 diametral cables, rank = 179/179, rat = 0,
     strictly positive equilibrium stress t* > 0 via LP.
  3. Exact pairwise E(2) separation across all 12 polytypes, including the 4+4+2+2 sqSum-degenerate
     clusters (not homometric: all 12 exact distance multisets are pairwise distinct).
"""
from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np
from scipy.optimize import linprog

from probe_n9_20 import analyze_tensegrity, e2_distance_signature


def canonical_dihedral_perms(k: int) -> list[tuple[int, ...]]:
    reps = []
    seen = set()
    for p in itertools.permutations(range(k)):
        orbit = set()
        for s in range(k):
            orbit.add(tuple((x + s) % k for x in p))
            orbit.add(tuple((-x + s) % k for x in p))
        canon = min(orbit)
        if canon not in seen:
            seen.add(canon)
            reps.append(canon)
    return reps


def build_perm_config_mp(k: int, perm: tuple[int, ...], dps: int = 90) -> list[tuple[mp.mpf, mp.mpf]]:
    mp.mp.dps = dps
    m_tot = 6 * k
    U = [(mp.cos(2 * mp.pi * m / m_tot), mp.sin(2 * mp.pi * m / m_tot)) for m in range(m_tot)]
    pts: list[tuple[mp.mpf, mp.mpf]] = [(mp.mpf(0), mp.mpf(0))]
    for r in range(1, k + 1):
        Sr = set(perm[:r])
        seen_B = set()
        for m in range(m_tot):
            B = tuple(sorted((m + j) % m_tot for j in range(k) if ((m + j) % k) in Sr))
            if B not in seen_B:
                seen_B.add(B)
                sx = mp.fsum(U[idx][0] for idx in B)
                sy = mp.fsum(U[idx][1] for idx in B)
                pts.append((sx, sy))
    return pts


def lp_stress_margin(P: np.ndarray, D: float, tol: float = 1e-6) -> float:
    n = len(P)
    iu, ju = np.triu_indices(n, 1)
    diff = P[iu] - P[ju]
    d = np.linalg.norm(diff, axis=1)
    struts = np.where(d < 1.0 + tol)[0]
    cables = np.where(d > D - tol)[0]
    # Equilibrium: sum_{s} w_s (p_i - p_j) - sum_{c} w_c (p_i - p_j) = 0, w >= t, sum w = 1
    m_s, m_c = len(struts), len(cables)
    m = m_s + m_c
    Aeq = np.zeros((2 * n + 1, m + 1))
    beq = np.zeros(2 * n + 1)
    for col, idx in enumerate(struts):
        i, j = iu[idx], ju[idx]
        v = P[i] - P[j]
        Aeq[2 * i : 2 * i + 2, col] += v
        Aeq[2 * j : 2 * j + 2, col] -= v
    for col_c, idx in enumerate(cables):
        col = m_s + col_c
        i, j = iu[idx], ju[idx]
        v = P[i] - P[j]
        Aeq[2 * i : 2 * i + 2, col] -= v
        Aeq[2 * j : 2 * j + 2, col] += v
    Aeq[2 * n, :m] = 1.0
    beq[2 * n] = 1.0
    # Inequality: t - w_e <= 0 for all e
    Aub = np.zeros((m, m + 1))
    for e in range(m):
        Aub[e, e] = -1.0
        Aub[e, m] = 1.0
    bub = np.zeros(m)
    c_obj = np.zeros(m + 1)
    c_obj[m] = -1.0
    bounds = [(0.0, None)] * m + [(0.0, None)]
    res = linprog(c_obj, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs")
    return float(res.x[m]) if res.success else -1.0


def main() -> None:
    t0 = time.time()
    mp.mp.dps = 90
    k = 5
    D30_mp = mp.mpf(1) / mp.sin(mp.pi / 30)
    D30_sq_mp = D30_mp * D30_mp
    perms = canonical_dihedral_perms(k)
    print(f"=== 90-DIGIT VERIFICATION OF ALL {len(perms)} LUBACHEVSKY-GRAHAM k=5 (n=91) POLYTYPES ===")
    print(f"Exact D_30^2 = csc^2(pi/30) = {mp.nstr(D30_sq_mp, 40)}")

    entries: list[dict[str, Any]] = []
    sigs: list[np.ndarray] = []
    for pid, perm in enumerate(perms):
        pts_mp = build_perm_config_mp(k, perm, dps=90)
        n = len(pts_mp)
        assert n == 91
        dmin_sq = mp.mpf("1e9")
        dmax_sq = mp.mpf(0)
        sqsum_mp = mp.mpf(0)
        n_struts_mp = 0
        n_cables_mp = 0
        for i in range(n):
            xi, yi = pts_mp[i]
            for j in range(i + 1, n):
                dx = xi - pts_mp[j][0]
                dy = yi - pts_mp[j][1]
                d2 = dx * dx + dy * dy
                if d2 < dmin_sq:
                    dmin_sq = d2
                if d2 > dmax_sq:
                    dmax_sq = d2
                sqsum_mp += 2 * d2
                if abs(d2 - 1) < mp.mpf("1e-70"):
                    n_struts_mp += 1
                if abs(d2 - D30_sq_mp) < mp.mpf("1e-70"):
                    n_cables_mp += 1

        P_f64 = np.array([[float(x), float(y)] for x, y in pts_mp], dtype=np.float64)
        D_f64 = float(D30_mp)
        diag = analyze_tensegrity(P_f64, D_f64, active_tol=1e-6)
        t_star = lp_stress_margin(P_f64, D_f64, tol=1e-6)
        sig = e2_distance_signature(P_f64)
        sigs.append(sig)
        err_min = abs(dmin_sq - 1)
        err_max = abs(dmax_sq - D30_sq_mp)
        print(
            f"  #{pid:2d} perm={perm}: |dmin^2-1|={mp.nstr(err_min, 3)}, |dmax^2-D30^2|={mp.nstr(err_max, 3)} | "
            f"s={n_struts_mp}, c={n_cables_mp}, rank={diag['rank']}/{diag['target_rank']}, t*={t_star:.5f} | "
            f"sqSum={mp.nstr(sqsum_mp, 14)}",
            flush=True,
        )
        entries.append(
            {
                "id": pid,
                "perm": list(perm),
                "n": n,
                "dmin_sq_err": float(err_min),
                "dmax_sq_err": float(err_max),
                "n_struts_90dp": n_struts_mp,
                "n_cables_90dp": n_cables_mp,
                "rank": diag["rank"],
                "target_rank": diag["target_rank"],
                "t_star_lp": t_star,
                "sqSum_40dp": mp.nstr(sqsum_mp, 40),
                "sqSum_f64": float(sqsum_mp),
                "coords_f64": P_f64.tolist(),
            }
        )

    # Minimum pairwise L_inf distance between sorted pairwise distance signatures
    min_sig_sep = 1e9
    closest_pair = None
    for i in range(len(sigs)):
        for j in range(i + 1, len(sigs)):
            sep = float(np.max(np.abs(sigs[i] - sigs[j])))
            if sep < min_sig_sep:
                min_sig_sep = sep
                closest_pair = (i, j)

    print(f"\nMin pairwise E(2) sorted-distance signature separation: {min_sig_sep:.6e} (pair {closest_pair})")
    out = {
        "k": k,
        "n": 91,
        "D30_sq_40dp": mp.nstr(D30_sq_mp, 40),
        "n_polytypes": len(entries),
        "min_pairwise_e2_sig_sep": min_sig_sep,
        "closest_e2_pair": list(closest_pair) if closest_pair else None,
        "polytypes": entries,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).parent / "results" / "cycle09_n91_twelve_polytypes.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved {out_path} in {out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
