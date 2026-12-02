"""Cycle 14 Phase 1 Gate 1A: Post-Crossover Jamming Census (n=125..134) & Large-n c_n Scaling (n=217, 331).

Tests two decisive pre-registered Cycle 14 hypotheses simultaneously:
  1. Paradigm P2 (Skeptical liminf h(n) = 1 vs. Universal Skirt Rattlers h(n) = infinity):
     Multi-seed true pairwise-diameter optimization (strictly unconstrained by 2*R_enc) +
     exact tensegrity LP stress & pocket-inradius certification across 10 consecutive
     post-crossover integers n in [125, 134].
  2. Paradigm P4.3 (Second-Order c_n Asymptotics: limsup c_n > 0 vs. c_n ~ 2 n^{-1/3} -> 0):
     Unconstrained pairwise-diameter relaxation of Reuleaux-A2 + skirt seeds at n = 217, 331
     (and comparison against pure A2 disk/Reuleaux cuts).
"""
from __future__ import annotations

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from pocket_inradius import analyze_pockets
from probe_n9_20 import (
    analyze_tensegrity,
    gauge_fix,
    normalize_unit_sep,
    pack_gauge,
    pair_indices,
    unpack_gauge,
)
from probe_n127_crossover import stage1_diam_smooth, stage2_active_slsqp

THUE_COEFF = math.sqrt(2.0 * math.sqrt(3.0) / math.pi)
RESULTS_PATH = Path("experiments/results/cycle14_gate1a_postcrossover.json")


def a2_grid(rad: float) -> np.ndarray:
    """All A2 lattice vectors within radius rad of origin."""
    R = int(math.ceil(rad / (math.sqrt(3.0) / 2.0))) + 3
    pts = []
    r2_lim = (rad + 1.5) ** 2
    for b in range(-R, R + 1):
        y = b * (math.sqrt(3.0) / 2.0)
        for a in range(-R, R + 1):
            x = a + 0.5 * b
            if x * x + y * y <= r2_lim:
                pts.append((x, y))
    return np.array(pts, dtype=np.float64)


def constant_width_cut_a2(
    n: int,
    shift: tuple[float, float],
    rot: float,
    m_harm: int,
    eps: float,
) -> np.ndarray:
    """Select n points of shifted/rotated A2 minimizing a constant-width support gauge
    r / (1 + eps * cos(m_harm * theta)) (m_harm odd -> Reuleaux-like perturbation)."""
    R_est = 0.5 * THUE_COEFF * math.sqrt(n) + 2.5
    grid = a2_grid(R_est) - np.array(shift, dtype=np.float64)
    c, s = math.cos(rot), math.sin(rot)
    rot_m = np.array([[c, -s], [s, c]], dtype=np.float64)
    pts = grid @ rot_m.T
    r = np.hypot(pts[:, 0], pts[:, 1])
    th = np.arctan2(pts[:, 1], pts[:, 0])
    if m_harm == 0 or eps == 0.0:
        score = r
    else:
        # Constant-width support function h(th) = 1 + eps * cos(m * th) (m odd, |eps| < 1/(m^2-1))
        score = r / (1.0 + eps * np.cos(m_harm * th))
    idx = np.argsort(score)[:n]
    return pts[idx].copy()


def enclosing_diam(P: np.ndarray) -> float:
    """Upper-bound / accurate enclosing circle diameter via minimax L-BFGS-B on center."""
    c0 = P.mean(axis=0)
    def fun(c: np.ndarray) -> float:
        return float(np.max(np.sum((P - c) ** 2, axis=1)))
    # Smooth minimax then Nelder-Mead polish
    c = c0.copy()
    for beta in (10.0, 60.0, 300.0):
        def fg(cv: np.ndarray) -> tuple[float, np.ndarray]:
            diff = cv[None, :] - P
            d2 = np.sum(diff * diff, axis=1)
            mx = float(np.max(d2))
            ex = np.exp(beta * (d2 - mx))
            s = float(np.sum(ex))
            return mx + math.log(s) / beta, (2.0 * ex / s) @ diff
        c = minimize(fg, c, method="L-BFGS-B", jac=True, options={"maxiter": 100}).x
    res = minimize(fun, c, method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-13, "maxiter": 500})
    return 2.0 * math.sqrt(float(res.fun))


def a2_core_alignment(P: np.ndarray, tol_deg: float = 1.0) -> float:
    """Fraction of unit struts aligned within tol_deg of best 60-deg crystal orientation."""
    n = len(P)
    iu, ju = pair_indices(n)
    diff = P[iu] - P[ju]
    d = np.hypot(diff[:, 0], diff[:, 1])
    mask = d <= 1.0 + 1e-4
    if not np.any(mask):
        return 0.0
    ang = np.mod(np.degrees(np.arctan2(diff[mask, 1], diff[mask, 0])), 60.0)
    best = 0.0
    for phi in np.linspace(0.0, 60.0, 120, endpoint=False):
        delta = np.abs(((ang - phi + 30.0) % 60.0) - 30.0)
        frac = float(np.mean(delta <= tol_deg))
        if frac > best:
            best = frac
    return best


def generate_seeds_for_n(n: int, n127_base: np.ndarray | None, rng: np.random.Generator) -> list[tuple[str, np.ndarray]]:
    """Build diverse true-diameter seeds for integer n."""
    seeds: list[tuple[str, np.ndarray]] = []
    # 1. Pure & Reuleaux constant-width A2 cuts
    reuleaux_specs = [
        ("a2_disk_0", (0.0, 0.0), 0.0, 0, 0.0),
        ("a2_disk_mid", (0.5, 0.0), 0.0, 0, 0.0),
        ("a2_disk_tri", (0.5, math.sqrt(3.0) / 6.0), 0.0, 0, 0.0),
        ("a2_disk_qtr", (0.25, 0.25), 0.0, 0, 0.0),
        ("a2_reul3_00", (0.0, 0.0), 0.0, 3, 0.035),
        ("a2_reul3_15", (0.5, math.sqrt(3.0) / 6.0), math.pi / 12.0, 3, 0.045),
        ("a2_reul3_30", (0.25, 0.15), math.pi / 6.0, 3, 0.055),
        ("a2_reul5_00", (0.0, 0.0), 0.0, 5, 0.020),
        ("a2_reul5_18", (0.5, 0.0), math.pi / 10.0, 5, 0.025),
        ("a2_reul7_00", (0.5, math.sqrt(3.0) / 6.0), 0.0, 7, 0.012),
    ]
    for label, sh, rot, mh, eps in reuleaux_specs:
        P = constant_width_cut_a2(n, sh, rot, mh, eps)
        # Small boundary skirt jitter to break rigid lattice symmetry
        P = P + rng.normal(0.0, 0.015, size=P.shape)
        seeds.append((label, P))

    # 2. If n is near 127 and we have the audited n=127 r3 record, derive +/- delta seeds!
    if n127_base is not None and abs(n - 127) <= 10:
        base = n127_base.copy()
        base -= base.mean(axis=0)
        for trial in range(4):
            Q = base.copy()
            if n < 127:
                # Remove outermost or highest-diameter-stress points with slight randomness
                r = np.hypot(Q[:, 0], Q[:, 1]) + rng.normal(0.0, 0.35, size=len(Q))
                keep = np.argsort(r)[:n]
                Q = Q[keep]
            elif n > 127:
                # Add (n - 127) boundary points around perimeter radius
                R_out = float(np.max(np.hypot(Q[:, 0], Q[:, 1]))) + 0.55
                extra = []
                for k in range(n - 127):
                    ang = 2.0 * math.pi * (k + rng.uniform(0.0, 1.0)) / (n - 127)
                    extra.append([R_out * math.cos(ang), R_out * math.sin(ang)])
                Q = np.vstack([Q, np.array(extra, dtype=np.float64)])
            Q = Q + rng.normal(0.0, 0.02 * (trial + 1), size=Q.shape)
            seeds.append((f"from_r3_t{trial}", Q))

    # 3. Random perturbed Reuleaux-3 cuts with larger noise (for skirt reconstruction)
    n_rand = 6 if n <= 140 else 4
    for k in range(n_rand):
        sh = (float(rng.uniform(-0.5, 0.5)), float(rng.uniform(-0.5, 0.5)))
        rot = float(rng.uniform(0.0, math.pi / 3.0))
        eps = float(rng.uniform(0.01, 0.06))
        P = constant_width_cut_a2(n, sh, rot, 3, eps)
        # Stronger jitter on outer shell (r > 0.72 * R_max) to nucleate semi-coherent skirt
        r = np.hypot(P[:, 0], P[:, 1])
        rmax = float(np.max(r))
        sig = np.where(r > 0.72 * rmax, 0.10, 0.015)[:, None]
        P = P + rng.normal(0.0, 1.0, size=P.shape) * sig
        seeds.append((f"skirt_rand_{k}", P))

    return seeds


def safe_normalize(P: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> tuple[np.ndarray, float, float, bool]:
    """Normalize P so min pairwise distance == 1, returning (P_norm, D, min_d, valid)."""
    if not np.isfinite(P).all():
        return P, 1e9, 0.0, False
    diff = P[iu] - P[ju]
    d2 = np.sum(diff * diff, axis=1)
    m2 = float(np.min(d2))
    if not math.isfinite(m2) or m2 < 1e-4:
        return P, 1e9, 0.0, False
    P_n, D = normalize_unit_sep(P)
    if not np.isfinite(P_n).all() or not math.isfinite(D) or D <= 1.0:
        return P, 1e9, 0.0, False
    d2_n = np.sum((P_n[iu] - P_n[ju]) ** 2, axis=1)
    min_d = float(math.sqrt(np.min(d2_n)))
    max_d = float(math.sqrt(np.max(d2_n)))
    return P_n, max_d, min_d, (min_d >= 0.999999)


def run_single_seed(args: tuple[int, str, np.ndarray, bool]) -> dict[str, Any]:
    """Optimize one seed under unconstrained pairwise diameter and return metrics."""
    n, label, P0, fast_large = args
    iu, ju = pair_indices(n)
    t0 = time.time()
    P1 = stage1_diam_smooth(P0, iu, ju)
    P1, D1, md1, ok1 = safe_normalize(P1, iu, ju)
    max_outer = 6 if not fast_large else 4
    maxiter_inner = 280 if not fast_large else 180
    P2_raw, _, ok = stage2_active_slsqp(
        P1, iu, ju,
        max_outer=max_outer,
        maxiter_inner=maxiter_inner,
        strut_cut=1.40,
        cable_margin=3.5 if n <= 150 else 5.0,
    )
    P2, D2, md2, ok2 = safe_normalize(P2_raw, iu, ju)
    if ok2 and D2 <= D1 + 1e-6:
        P_fin, max_d, min_d, valid = P2, D2, md2, True
    else:
        P_fin, max_d, min_d, valid = P1, D1, md1, ok1
        ok = False
    c_n = THUE_COEFF * math.sqrt(n) - max_d if valid else -999.0
    return {
        "n": n,
        "label": label,
        "D": max_d,
        "D2": max_d * max_d,
        "min_d": min_d,
        "c_n": c_n,
        "slsqp_ok": ok,
        "valid": valid,
        "elapsed": time.time() - t0,
        "pts": P_fin.tolist(),
    }


def polish_and_certify(n: int, P_best: np.ndarray) -> dict[str, Any]:
    """Deep polish + tensegrity LP + pocket inradius certification on best candidate for n."""
    iu, ju = pair_indices(n)
    P0, D0, md0, _ = safe_normalize(P_best, iu, ju)
    P_try, _, ok = stage2_active_slsqp(
        P0, iu, ju, max_outer=8, maxiter_inner=400, strut_cut=1.35, cable_margin=4.0
    )
    P1, D1, md1, ok1 = safe_normalize(P_try, iu, ju)
    if ok1 and D1 <= D0 + 1e-9:
        P, max_d, min_d = P1, D1, md1
    else:
        P, max_d, min_d, ok = P0, D0, md0, False
    P = gauge_fix(P)
    c_n = THUE_COEFF * math.sqrt(n) - max_d
    enc_d = enclosing_diam(P)
    align = a2_core_alignment(P, tol_deg=1.0)

    # Tensegrity LP stress analysis & pocket inradius certification (safe if zero stressed vertices)
    t_res = analyze_tensegrity(P, max_d, active_tol=1e-6)
    if t_res["n_stressed_vertices"] == 0:
        t_res = analyze_tensegrity(P, max_d, active_tol=1e-4)
    n_rat_pk = None
    n_core_pk = None
    max_rho = 0.0
    rec_valid = None
    if t_res["n_stressed_vertices"] > 0:
        try:
            p_res = analyze_pockets(n, P)
            n_rat_pk = p_res["n_rat"]
            n_core_pk = p_res["n_core"]
            max_rho = max((pk.get("rho", 0.0) for pk in p_res.get("pockets", [])), default=0.0)
            rec_valid = p_res["recentered_valid"]
        except Exception as exc:
            rec_valid = f"error:{exc}"

    return {
        "n": n,
        "D": max_d,
        "D2": max_d * max_d,
        "min_d": min_d,
        "c_n": c_n,
        "two_R_enc": enc_d,
        "two_R_enc_minus_D": enc_d - max_d,
        "a2_align_1deg": align,
        "slsqp_ok": ok,
        "n_struts": t_res["n_struts"],
        "n_cables": t_res["n_cables"],
        "rank": t_res["rank"],
        "target_rank": 2 * n - 3,
        "rank_deficiency": (2 * n - 3) - t_res["rank"],
        "n_stressed_struts": t_res["n_stressed_struts"],
        "n_stressed_cables": t_res["n_stressed_cables"],
        "n_stressed_vertices": t_res["n_stressed_vertices"],
        "n_unstressed_vertices": len(t_res["unstressed_vertices"]),
        "n_rattlers_or_passengers": t_res["n_rattlers_or_passengers"],
        "unilateral_flex_found": t_res["unilateral_flex_found"],
        "continuum_cert": t_res["continuum_cert"],
        "n_unit_triangles": t_res["n_unit_triangles"],
        "n_rat_pockets": n_rat_pk,
        "n_core_pockets": n_core_pk,
        "rho_max_pocket": max_rho,
        "recentered_valid": rec_valid,
        "pts": P.tolist(),
    }


def pure_a2_best_cn(n: int) -> dict[str, Any]:
    """Best pure A2 subset c_n across circular & Reuleaux shifts (benchmark for P4.1/P4.3)."""
    best_d = 1e9
    best_desc = ""
    iu, ju = pair_indices(n)
    for sh in [(0.0, 0.0), (0.5, 0.0), (0.5, math.sqrt(3.0) / 6.0), (0.25, 0.25), (0.33, 0.17)]:
        for mh, eps in [(0, 0.0), (3, 0.03), (3, 0.05), (5, 0.02)]:
            P = constant_width_cut_a2(n, sh, 0.0, mh, eps)
            diff = P[iu] - P[ju]
            d = float(math.sqrt(np.max(np.sum(diff * diff, axis=1))))
            if d < best_d:
                best_d = d
                best_desc = f"sh={sh},m={mh},eps={eps}"
    return {
        "n": n,
        "D_a2": best_d,
        "c_n_a2": THUE_COEFF * math.sqrt(n) - best_d,
        "desc": best_desc,
    }


def main() -> None:
    t_start = time.time()
    rng = np.random.default_rng(20261201)

    # Load audited n=127 r3 record if available
    n127_base = None
    p127 = Path("experiments/results/cycle10_n127_crossover.json")
    if p127.exists():
        d127 = json.load(open(p127))
        if "opus_audit_record_r3" in d127 and isinstance(d127["opus_audit_record_r3"], dict):
            if "coords" in d127["opus_audit_record_r3"]:
                n127_base = np.array(d127["opus_audit_record_r3"]["coords"], dtype=np.float64)
        if n127_base is None and d127.get("top_distinct_certified"):
            cand = d127["top_distinct_certified"][0]
            if "coords" in cand:
                n127_base = np.array(cand["coords"], dtype=np.float64)
    print(f"Loaded n=127 base: {n127_base is not None}", flush=True)

    max_workers = min(8, os.cpu_count() or 4)
    census_ns = list(range(125, 135))
    large_ns = [217, 331]

    # Run 6 high-diversity seeds per n across n=125..134 in parallel (fast & clean)
    tasks = []
    for n in census_ns:
        all_s = generate_seeds_for_n(n, n127_base, rng)
        pick = [s for s in all_s if s[0] in ("a2_disk_0", "a2_reul3_15", "a2_reul5_00")]
        pick += [s for s in all_s if s[0].startswith("from_r3_")][:2]
        pick += [s for s in all_s if s[0].startswith("skirt_rand_")][:1]
        for label, P0 in pick:
            tasks.append((n, label, P0, False))

    print(f"Launching {len(tasks)} Stage1+Stage2 optimizations across n=125..134 on {max_workers} cores...", flush=True)
    by_n: dict[int, list[dict[str, Any]]] = {n: [] for n in census_ns}
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(run_single_seed, t) for t in tasks]
        done = 0
        for f in as_completed(futs):
            res = f.result()
            if res["valid"]:
                by_n[res["n"]].append(res)
            done += 1
            if done % 15 == 0 or done == len(tasks):
                print(f"  [census] {done}/{len(tasks)} done ({time.time() - t_start:.1f}s)", flush=True)

    # Checkpoint raw best candidates immediately before polishing!
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    raw_best = {str(n): sorted(by_n[n], key=lambda r: r["D"])[0] for n in census_ns if by_n[n]}
    with open(RESULTS_PATH.with_suffix(".raw_ckpt.json"), "w") as f:
        json.dump(raw_best, f)

    census_out = []
    print("\n=== GATE 1A PART 1: POST-CROSSOVER CENSUS (n = 125..134) ===", flush=True)
    for n in census_ns:
        cands = sorted(by_n[n], key=lambda r: r["D"])
        best = cands[0]
        runner_gap = cands[1]["D"] - best["D"] if len(cands) > 1 else None
        cert = polish_and_certify(n, np.array(best["pts"], dtype=np.float64))
        cert["best_seed"] = best["label"]
        cert["n_seeds"] = len(cands)
        cert["runner_up_gap_D"] = runner_gap
        cert["pure_a2"] = pure_a2_best_cn(n)
        census_out.append(cert)
        print(
            f"n={n:3d} | D={cert['D']:.8f} | c_n={cert['c_n']:.5f} (A2={cert['pure_a2']['c_n_a2']:.5f}) "
            f"| 2R-D={cert['two_R_enc_minus_D']:+.4f} | rank={cert['rank']}/{cert['target_rank']} "
            f"| unstressed={cert['n_unstressed_vertices']} | rat_lp={cert['n_rattlers_or_passengers']} "
            f"| rat_pk={cert['n_rat_pockets']} (rho={cert['rho_max_pocket']:.2e}) "
            f"| tri={cert['n_unit_triangles']} | align={cert['a2_align_1deg']:.2f} | seed={best['label']}",
            flush=True,
        )

    # Checkpoint Part 1 immediately before Part 2!
    with open(RESULTS_PATH, "w") as f:
        json.dump({"meta": {"date": "2026-12-01", "cycle": 14, "stage": "part1_done"}, "census_125_134": census_out}, f, indent=2)

    # Part 2: Large-n c_n scaling at n = 217, 331 (3 diverse seeds each)
    large_tasks = []
    for n in large_ns:
        all_l = generate_seeds_for_n(n, None, rng)
        seeds_l = [s for s in all_l if s[0] in ("a2_disk_0", "a2_reul3_15", "skirt_rand_0")]
        for label, P0 in seeds_l:
            large_tasks.append((n, label, P0, True))

    print(f"\nLaunching {len(large_tasks)} large-n optimizations for n={large_ns}...", flush=True)
    by_large: dict[int, list[dict[str, Any]]] = {n: [] for n in large_ns}
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(run_single_seed, t) for t in large_tasks]
        for f in as_completed(futs):
            res = f.result()
            if res["valid"]:
                by_large[res["n"]].append(res)
            print(f"  [large n={res['n']}] {res['label']}: valid={res['valid']} D={res['D']:.6f}, c_n={res['c_n']:.5f} ({res['elapsed']:.1f}s)", flush=True)

    large_out = []
    print("\n=== GATE 1A PART 2: LARGE-n SECOND-ORDER c_n SCALING ===", flush=True)
    for n in large_ns:
        cands = sorted(by_large[n], key=lambda r: r["D"])
        best = cands[0]
        P_b = np.array(best["pts"], dtype=np.float64)
        enc_d = enclosing_diam(P_b)
        a2_ref = pure_a2_best_cn(n)
        t_res = analyze_tensegrity(P_b, best["D"], active_tol=1e-5)
        entry = {
            "n": n,
            "D": best["D"],
            "D2": best["D2"],
            "min_d": best["min_d"],
            "c_n": best["c_n"],
            "pred_n_minus_third": 1.98 * (n ** (-1.0 / 3.0)),
            "two_R_enc": enc_d,
            "two_R_enc_minus_D": enc_d - best["D"],
            "a2_align_1deg": a2_core_alignment(P_b, tol_deg=1.0),
            "pure_a2": a2_ref,
            "best_seed": best["label"],
            "n_struts": t_res["n_struts"],
            "n_cables": t_res["n_cables"],
            "rank": t_res["rank"],
            "target_rank": 2 * n - 3,
            "n_unstressed_vertices": len(t_res["unstressed_vertices"]),
            "n_rattlers_or_passengers": t_res["n_rattlers_or_passengers"],
            "n_unit_triangles": t_res["n_unit_triangles"],
            "pts": P_b.tolist(),
        }
        large_out.append(entry)
        print(
            f"n={n:3d} | D={entry['D']:.6f} | c_n={entry['c_n']:.5f} (pred 1.98 n^-1/3={entry['pred_n_minus_third']:.5f}, "
            f"A2={a2_ref['c_n_a2']:.5f}) | 2R-D={entry['two_R_enc_minus_D']:+.4f} "
            f"| rat_lp={entry['n_rattlers_or_passengers']} | tri={entry['n_unit_triangles']} | align={entry['a2_align_1deg']:.2f}",
            flush=True,
        )

    out = {
        "meta": {
            "date": "2026-12-01",
            "cycle": 14,
            "gate": "1A (P2 + P4.3)",
            "elapsed_sec": time.time() - t_start,
        },
        "census_125_134": census_out,
        "large_n_217_331": large_out,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    with open(RESULTS_PATH, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved Gate 1A results to {RESULTS_PATH} in {time.time() - t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
