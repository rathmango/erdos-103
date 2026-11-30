"""Cycle 10 Crucial Experiment: Surgical k = 6 (n = 127) Crossover & Rattler/Passenger Probe.

Tests Carbon High's falsifiable Cycle 10 prediction at k = 6 (n = 1 + 3*6*7 = 127):
  - The 60 Lubachevsky-Graham S_6 curved-hexagonal 36-gon polytypes (formalized in
    Erdos103/CurvedHex.lean) all attain D_36 = csc(pi/36) = 11.4737132457 (D_36^2 = 131.64609564,
    c_127 = 0.360004) with zero rattlers (rat = 0).
  - Packomania cci127 achieves D <= 11.4615495148 (D^2 <= 131.367117, c_127 >= 0.37217),
    strictly beating the unbroken 36-gon shell!
  - Prediction to test neutrally: Does shattering the closed 36-gon shell at n = 127
    reintroduce free rattlers or zero-stress passengers (rat >= 1, positive joint pocket radius
    => h_cand(127) = infinity), OR is the best n = 127 packing rigid and rattler-free?

Uses fast Stage-0 enclosing-circle + Stage-1 smooth pairwise minimax + iterative active-set
SLSQP (exact global feasibility across all 8,001 pairs to <1e-13) + basin-hopping + 90-digit
mpmath Krawczyk + LP + Chebyshev pocket certification (with safe rounded-down rho_joint).
"""
from __future__ import annotations

import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from pocket_inradius import analyze_pockets
from probe_n9_20 import (
    a2_lattice_points,
    analyze_tensegrity,
    e2_distance_signature,
    gauge_fix,
    normalize_unit_sep,
    pack_gauge,
    pair_indices,
    regular_ring,
    unpack_gauge,
)
from probe_n51_62 import certify_core_mpmath

N = 127
K = 6
D36 = 1.0 / math.sin(math.pi / 36.0)
D36_SQ = D36 * D36
CCI127_D = 11.4615495148
CCI127_D2 = CCI127_D * CCI127_D


def lg_curved_hex_k(k: int, perm: tuple[int, ...]) -> np.ndarray:
    """Exact Lubachevsky-Graham curved hexagonal configuration P_k(perm) (n = 1 + 3k(k+1))."""
    step = math.pi / (3.0 * k)
    u = np.array([[math.cos(m * step), math.sin(m * step)] for m in range(6 * k)], dtype=np.float64)
    pts = [np.zeros(2, dtype=np.float64)]
    for r in range(1, k + 1):
        Sr = set(perm[:r])
        seen: list[np.ndarray] = []
        for m in range(6 * k):
            if (m % k) in Sr:
                v = np.zeros(2, dtype=np.float64)
                for j in range(k):
                    idx = (m + j) % (6 * k)
                    if (idx % k) in Sr:
                        v += u[idx]
                if all(np.linalg.norm(v - q) > 1e-9 for q in seen):
                    seen.append(v)
        pts.extend(seen)
    arr = np.array(pts, dtype=np.float64)
    assert len(arr) == 1 + 3 * k * (k + 1), f"got {len(arr)}"
    return arr


def stage0_circle_smooth(P0: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> np.ndarray:
    """Fast smooth enclosing-circle packer (minimizes soft-max ||p_i||^2 + unit-sep penalty)."""
    n = len(P0)
    P = P0.astype(np.float64).copy()
    P -= P.mean(axis=0)
    x = P.ravel()
    schedule = [
        (6.0, 120.0, 140),
        (25.0, 1200.0, 160),
        (100.0, 12000.0, 200),
    ]
    for beta, mu, maxiter in schedule:
        def fun_and_grad(vec: np.ndarray) -> tuple[float, np.ndarray]:
            Q = vec.reshape(n, 2)
            r2 = np.sum(Q * Q, axis=1)
            r2_max = float(np.max(r2))
            ex = np.exp(beta * (r2 - r2_max))
            s_ex = float(np.sum(ex))
            f_rad = 4.0 * (r2_max + math.log(s_ex) / beta)
            w_rad = (8.0 * ex / s_ex)[:, None] * Q

            diff = Q[iu] - Q[ju]
            d2 = np.sum(diff * diff, axis=1)
            viol = np.maximum(0.0, 1.0 - d2)
            f_pen = mu * float(np.sum(viol * viol))
            w_pen = (-4.0 * mu * viol)[:, None] * diff

            G = w_rad.copy()
            np.add.at(G, iu, w_pen)
            np.add.at(G, ju, -w_pen)
            return f_rad + f_pen, G.ravel()

        res = minimize(fun_and_grad, x, method="L-BFGS-B", jac=True, options={"maxiter": maxiter, "ftol": 1e-12})
        x = res.x
    Q, _ = normalize_unit_sep(x.reshape(n, 2))
    return Q


def stage1_diam_smooth(P0: np.ndarray, iu: np.ndarray, ju: np.ndarray) -> np.ndarray:
    """Smooth pairwise-diameter L-BFGS-B continuation (vectorized over all 8,001 pairs)."""
    n = len(P0)
    x = P0.astype(np.float64).ravel().copy()
    schedule = [
        (10.0, 200.0, 120),
        (40.0, 2000.0, 150),
        (150.0, 20000.0, 220),
    ]
    for beta, mu, maxiter in schedule:
        def fun_and_grad(vec: np.ndarray) -> tuple[float, np.ndarray]:
            Q = vec.reshape(n, 2)
            diff = Q[iu] - Q[ju]
            d2 = np.sum(diff * diff, axis=1)
            d2_max = float(np.max(d2))
            ex = np.exp(beta * (d2 - d2_max))
            s_ex = float(np.sum(ex))
            f_max = d2_max + math.log(s_ex) / beta
            w_max = ex / s_ex

            viol = np.maximum(0.0, 1.0 - d2)
            f_pen = mu * float(np.sum(viol * viol))
            w_pen = -2.0 * mu * viol

            w = 2.0 * (w_max + w_pen)
            g_pairs = w[:, None] * diff
            G = np.zeros((n, 2), dtype=np.float64)
            np.add.at(G, iu, g_pairs)
            np.add.at(G, ju, -g_pairs)
            return f_max + f_pen, G.ravel()

        res = minimize(fun_and_grad, x, method="L-BFGS-B", jac=True, options={"maxiter": maxiter, "ftol": 1e-12})
        x = res.x
    Q, _ = normalize_unit_sep(x.reshape(n, 2))
    return Q


def stage2_active_slsqp(
    P0: np.ndarray,
    iu: np.ndarray,
    ju: np.ndarray,
    max_outer: int = 8,
    maxiter_inner: int = 350,
    strut_cut: float = 1.45,
    cable_margin: float = 3.5,
) -> tuple[np.ndarray, float, bool]:
    """Iterative active-set SLSQP: exact global feasibility over ALL pairs at 30x speed."""
    n = len(P0)
    P, D = normalize_unit_sep(P0)
    z = pack_gauge(P, D * D)
    dim = len(z)

    idx_map = np.full((n, 2), -1, dtype=np.int64)
    idx_map[1, 0] = 0
    for i in range(2, n):
        idx_map[i, 0] = 1 + 2 * (i - 2)
        idx_map[i, 1] = 2 + 2 * (i - 2)

    def obj(zv: np.ndarray) -> float:
        return float(zv[-1])

    def obj_jac(zv: np.ndarray) -> np.ndarray:
        g = np.zeros(dim, dtype=np.float64)
        g[-1] = 1.0
        return g

    # Start working sets from current near-active struts and cables
    Q, s = unpack_gauge(z, n)
    d2_all = np.sum((Q[iu] - Q[ju]) ** 2, axis=1)
    ws_strut = set(np.nonzero(d2_all <= strut_cut)[0].tolist())
    ws_cable = set(np.nonzero(d2_all >= s - cable_margin)[0].tolist())

    ok = False
    for outer in range(max_outer):
        s_idx = np.array(sorted(ws_strut), dtype=np.int64)
        c_idx = np.array(sorted(ws_cable), dtype=np.int64)
        si, sj = iu[s_idx], ju[s_idx]
        ci_p, cj_p = iu[c_idx], ju[c_idx]
        ns, nc = len(s_idx), len(c_idx)

        def cons_fun(zv: np.ndarray) -> np.ndarray:
            Pcur, scur = unpack_gauge(zv, n)
            ds = np.sum((Pcur[si] - Pcur[sj]) ** 2, axis=1) - 1.0
            dc = scur - np.sum((Pcur[ci_p] - Pcur[cj_p]) ** 2, axis=1)
            return np.concatenate([ds, dc])

        def cons_jac(zv: np.ndarray) -> np.ndarray:
            Pcur, _ = unpack_gauge(zv, n)
            J = np.zeros((ns + nc, dim), dtype=np.float64)
            # Struts
            diffs = Pcur[si] - Pcur[sj]
            rows_s = np.arange(ns)
            for c in (0, 1):
                mi = idx_map[si, c]
                mj = idx_map[sj, c]
                vi = mi >= 0
                vj = mj >= 0
                J[rows_s[vi], mi[vi]] += 2.0 * diffs[vi, c]
                J[rows_s[vj], mj[vj]] -= 2.0 * diffs[vj, c]
            # Cables
            diffc = Pcur[ci_p] - Pcur[cj_p]
            rows_c = np.arange(ns, ns + nc)
            for c in (0, 1):
                mi = idx_map[ci_p, c]
                mj = idx_map[cj_p, c]
                vi = mi >= 0
                vj = mj >= 0
                J[rows_c[vi], mi[vi]] -= 2.0 * diffc[vi, c]
                J[rows_c[vj], mj[vj]] += 2.0 * diffc[vj, c]
            J[ns:, -1] = 1.0
            return J

        tol = 1e-12 if outer < max_outer - 2 else 1e-15
        res = minimize(
            obj,
            z,
            method="SLSQP",
            jac=obj_jac,
            constraints=[{"type": "ineq", "fun": cons_fun, "jac": cons_jac}],
            options={"maxiter": maxiter_inner, "ftol": tol},
        )
        if not np.all(np.isfinite(res.x)) or float(np.max(np.abs(res.x))) > 1e4:
            break
        z = res.x
        ok = bool(res.success)
        Q, s = unpack_gauge(z, n)
        d2_all = np.sum((Q[iu] - Q[ju]) ** 2, axis=1)
        new_s = set(np.nonzero(d2_all < 1.0 + 0.08)[0].tolist()) - ws_strut
        new_c = set(np.nonzero(d2_all > s - 0.35)[0].tolist()) - ws_cable
        viol_s = float(np.min(d2_all)) - 1.0
        viol_c = s - float(np.max(d2_all))
        if not new_s and not new_c and viol_s >= -1e-11 and viol_c >= -1e-11:
            if outer >= 1 and tol <= 1e-14:
                break
            # One final tight pass at ftol=1e-15
            res2 = minimize(
                obj,
                z,
                method="SLSQP",
                jac=obj_jac,
                constraints=[{"type": "ineq", "fun": cons_fun, "jac": cons_jac}],
                options={"maxiter": maxiter_inner, "ftol": 1e-15},
            )
            if np.all(np.isfinite(res2.x)) and float(np.max(np.abs(res2.x))) <= 1e4:
                z = res2.x
                ok = bool(res2.success)
            Q, s = unpack_gauge(z, n)
            d2_all = np.sum((Q[iu] - Q[ju]) ** 2, axis=1)
            if float(np.min(d2_all)) >= 1.0 - 1e-11 and float(np.max(d2_all)) <= s + 1e-11:
                break
        ws_strut.update(new_s)
        ws_cable.update(new_c)
        # Re-normalize s to be feasible before next SLSQP pass
        Q_norm, D_norm = normalize_unit_sep(Q)
        z = pack_gauge(Q_norm, D_norm * D_norm)

    P_out, _ = unpack_gauge(z, n)
    P_norm, D_exact = normalize_unit_sep(P_out)
    return P_norm, D_exact, ok


def build_n127_seeds(rng: np.random.Generator) -> list[tuple[str, np.ndarray, bool]]:
    """Build diverse seeds: (name, P0, use_stage0_circle)."""
    seeds: list[tuple[str, np.ndarray, bool]] = []
    lat = a2_lattice_points(14.0)

    # 1. Exact LG S_6 36-gon control baselines (3 distinct dihedral classes)
    lg_perms = [
        (0, 1, 2, 3, 4, 5),
        (0, 1, 3, 2, 4, 5),
        (0, 2, 4, 1, 3, 5),
    ]
    for idx, perm in enumerate(lg_perms):
        P_lg = lg_curved_hex_k(6, perm)
        if idx == 0:
            seeds.append((f"lg36_ctrl_{idx}", P_lg, False))
        # Broken-shell defects on LG S_6: remove 1, 2, or 3 outer vertices & inject into interior/sub-outer ring!
        r = np.linalg.norm(P_lg, axis=1)
        outer = np.argsort(-r)[:36]
        for n_del in (1, 2, 3):
            for rep in range(3):
                chosen = rng.choice(outer, size=n_del, replace=False)
                Q = np.delete(P_lg, chosen, axis=0)
                # Compress remaining outer shell slightly & place n_del points in inner/mid gaps
                ang = rng.uniform(0.0, 2.0 * math.pi, size=n_del)
                rad = rng.uniform(1.2, 4.6, size=n_del)
                ins = np.column_stack([rad * np.cos(ang), rad * np.sin(ang)])
                Q2 = np.vstack([Q, ins]) + rng.normal(0.0, 0.05, size=(N, 2))
                seeds.append((f"lg36_def{n_del}_p{idx}_{rep}", Q2, True))

    # 2. A2 lattice cuts (vertex, triangle, edge, and 15 random off-grid centers, both circle & diam stage)
    centers = [
        ("v", np.array([0.0, 0.0])),
        ("t", np.array([0.5, math.sqrt(3.0) / 6.0])),
        ("e", np.array([0.5, 0.0])),
        ("m1", np.array([0.25, math.sqrt(3.0) / 12.0])),
        ("m2", np.array([0.33, 0.19])),
        ("m3", np.array([0.14, 0.37])),
        ("m4", np.array([0.42, 0.27])),
        ("m5", np.array([0.08, 0.15])),
        ("m6", np.array([0.21, 0.44])),
        ("m7", np.array([0.39, 0.06])),
    ]
    for tag, sh in centers:
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        P = shifted[order[:N]].copy()
        seeds.append((f"a2_{tag}_c", P + rng.normal(0.0, 0.02, size=P.shape), True))
        seeds.append((f"a2_{tag}_p", P + rng.normal(0.0, 0.12, size=P.shape), True))
        seeds.append((f"a2_{tag}_d", P + rng.normal(0.0, 0.05, size=P.shape), False))

    # 3. Hybrid A2 core (91..95 pts) + regular k_out-gon outer ring (36..32 pts) — key Packomania mechanism!
    for sh_tag, sh in [("v", np.array([0.0, 0.0])), ("t", np.array([0.5, math.sqrt(3.0) / 6.0])), ("e", np.array([0.5, 0.0]))]:
        shifted = lat - sh
        order = np.argsort(np.sum(shifted * shifted, axis=1))
        for k_out in (35, 34, 33, 32, 31):
            n_in = N - k_out
            Pin = shifted[order[:n_in]].copy()
            r_in_max = float(np.max(np.linalg.norm(Pin, axis=1)))
            r_out = max(1.0 / (2.0 * math.sin(math.pi / k_out)), r_in_max + 0.85)
            for ph_i, ph in enumerate((0.0, math.pi / k_out)):
                ring = regular_ring(k_out, r_out, phase=ph)
                P = np.vstack([Pin, ring]) + rng.normal(0.0, 0.03, size=(N, 2))
                seeds.append((f"a2{sh_tag}_ring{k_out}_{ph_i}", P, True))

    # 4. Exact n=91 LG 30-gon core + 35-gon + 1 interior / 34-gon + 2 / 33-gon + 3
    P91 = lg_curved_hex_k(5, (0, 1, 2, 3, 4))
    for k_out in (35, 34, 33):
        extra = 36 - k_out
        r_out = max(5.62, 1.0 / (2.0 * math.sin(math.pi / k_out)))
        for ph_i, ph in enumerate((0.0, math.pi / k_out)):
            ring = regular_ring(k_out, r_out, phase=ph)
            ang_ex = np.linspace(0.0, 2.0 * math.pi, extra, endpoint=False) + 0.25
            pts_ex = 5.05 * np.column_stack([np.cos(ang_ex), np.sin(ang_ex)])
            P = np.vstack([0.97 * P91, ring, pts_ex]) + rng.normal(0.0, 0.04, size=(N, 2))
            seeds.append((f"lg91_ring{k_out}_{ph_i}", P, True))

    # 5. Concentric shell presets (35, 34, 33, 32 outer shells, including C_2 / C_3 / C_5 / C_7)
    presets = [
        ("c35a", (1, 6, 12, 18, 25, 30, 35)),
        ("c35b", (1, 6, 13, 18, 24, 30, 35)),
        ("c35c", (2, 8, 14, 20, 24, 24, 35)),
        ("c34a", (1, 6, 12, 19, 25, 30, 34)),
        ("c34b", (1, 7, 13, 19, 24, 29, 34)),
        ("c34c", (3, 9, 15, 21, 22, 23, 34)),
        ("c33a", (1, 7, 13, 19, 25, 29, 33)),
        ("c33b", (3, 9, 15, 21, 27, 19, 33)),
        ("c32a", (1, 7, 14, 20, 25, 28, 32)),
        ("c5_35", (2, 10, 15, 20, 25, 20, 35)),
    ]
    for pname, rings in presets:
        assert sum(rings) == N, f"bad preset {pname}: {sum(rings)}"
        parts = []
        cur_r = 0.0
        for r_i, m_r in enumerate(rings):
            if m_r == 1 and r_i == 0:
                parts.append(np.zeros((1, 2)))
                cur_r = 0.0
            else:
                min_r = 1.0 / (2.0 * math.sin(math.pi / m_r)) if m_r >= 2 else 0.0
                cur_r = max(min_r, cur_r + (1.0 if r_i == 1 and rings[0] == 1 else 0.87))
                parts.append(regular_ring(m_r, cur_r, phase=(math.pi / m_r) * (r_i % 2)))
        P = np.vstack(parts) + rng.normal(0.0, 0.04, size=(N, 2))
        seeds.append((pname, P, True))

    # 6. Polycrystalline twin-grain A2 (two half-disks rotated by 15, 22, 30 deg)
    for deg in (12.0, 20.0, 30.0):
        rad_rot = math.radians(deg)
        Rmat = np.array([[math.cos(rad_rot), -math.sin(rad_rot)], [math.sin(rad_rot), math.cos(rad_rot)]])
        lat_r = lat @ Rmat.T
        left = lat[lat[:, 0] <= 0.1]
        right = lat_r[lat_r[:, 0] > 0.35]
        comb = np.vstack([left, right])
        order = np.argsort(np.sum(comb * comb, axis=1))
        P = comb[order[:N]].copy() + rng.normal(0.0, 0.04, size=(N, 2))
        seeds.append((f"twinA2_{deg:.0f}", P, True))

    # 7. Vogel sunflowers + pure random disk starts
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for scale in (0.48, 0.50, 0.52):
        idx = np.arange(N) + 0.5
        r = scale * np.sqrt(idx)
        th = idx * golden
        P = np.column_stack([r * np.cos(th), r * np.sin(th)])
        seeds.append((f"sun_{scale:.2f}", P, True))
        seeds.append((f"sun_p_{scale:.2f}", P + rng.normal(0.0, 0.09, size=P.shape), True))

    for j in range(18):
        u = rng.uniform(0.0, 1.0, size=N)
        th = rng.uniform(0.0, 2.0 * math.pi, size=N)
        r = 5.65 * np.sqrt(u)
        seeds.append((f"rand_{j}", np.column_stack([r * np.cos(th), r * np.sin(th)]), True))

    return seeds


def worker_stage1(args: tuple[str, np.ndarray, bool]) -> dict[str, Any]:
    name, P0, use_s0 = args
    iu, ju = pair_indices(N)
    P = stage0_circle_smooth(P0, iu, ju) if use_s0 else P0.copy()
    P1 = stage1_diam_smooth(P, iu, ju)
    P1, D1 = normalize_unit_sep(P1)
    return {"name": name, "D1": D1, "D1_sq": D1 * D1, "P1": P1}


def worker_stage2(args: tuple[str, np.ndarray]) -> dict[str, Any]:
    name, P1 = args
    iu, ju = pair_indices(N)
    P2, D2, ok = stage2_active_slsqp(P1, iu, ju, max_outer=8, maxiter_inner=350)
    return {"name": name, "D": D2, "D2": D2 * D2, "ok": ok, "P": P2}


def main() -> None:
    t0 = time.time()
    rng = np.random.default_rng(202610127)
    seeds = build_n127_seeds(rng)
    c_36 = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - D36
    c_cci = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - CCI127_D
    print(
        f"=== CYCLE 10 n = 127 (k = 6) CROSSOVER & RATTLER PROBE ({len(seeds)} seeds) ===\n"
        f"  LG 36-gon exact : D_36 = {D36:.8f}, D_36^2 = {D36_SQ:.8f}, c_127 = {c_36:.5f}\n"
        f"  Packomania cci  : D    = {CCI127_D:.8f}, D^2    = {CCI127_D2:.8f}, c_127 = {c_cci:.5f}",
        flush=True,
    )

    with ProcessPoolExecutor(max_workers=8) as ex:
        s1 = [f.result() for f in as_completed([ex.submit(worker_stage1, s) for s in seeds])]
    s1.sort(key=lambda r: r["D1_sq"])
    print("\nTop 16 Stage-1 seeds:", flush=True)
    for r in s1[:16]:
        c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - r["D1"]
        print(
            f"  {r['name']:>18}: D1^2 = {r['D1_sq']:11.6f} (Δ vs D36^2 = {r['D1_sq']-D36_SQ:+.5f}) | c_127 = {c_val:.5f}",
            flush=True,
        )

    # Polish top 24 distinct basins (plus lg36_ctrl_0 for verification)
    to_pol: list[tuple[str, np.ndarray]] = []
    seen: list[np.ndarray] = []
    for r in s1:
        sig = e2_distance_signature(r["P1"])
        if len(to_pol) < 24 and all(float(np.max(np.abs(sig - s))) > 2e-3 for s in seen):
            to_pol.append((r["name"], r["P1"]))
            seen.append(sig)
    if all(nm != "lg36_ctrl_0" for nm, _ in to_pol):
        for r in s1:
            if r["name"] == "lg36_ctrl_0":
                to_pol.append((r["name"], r["P1"]))
                break

    print(f"\nStage 2 active-set SLSQP polishing {len(to_pol)} distinct basins across 8 workers...", flush=True)
    s2: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        for fut in as_completed([ex.submit(worker_stage2, item) for item in to_pol]):
            r = fut.result()
            s2.append(r)
            c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - r["D"]
            tag = (
                ">>> BEATS cci127!! <<<"
                if r["D2"] < CCI127_D2 - 1e-4
                else (">>> BEATS 36-GON!! <<<" if r["D2"] < D36_SQ - 1e-4 else "above/eq 36-gon")
            )
            print(
                f"  {r['name']:>18}: D^2 = {r['D2']:11.6f} (Δ36 = {r['D2']-D36_SQ:+.5f}, Δcci = {r['D2']-CCI127_D2:+.5f}) | c = {c_val:.5f} | {tag}",
                flush=True,
            )

    s2.sort(key=lambda r: r["D2"])
    # Basin-hop top 3 basins (each with 6 parallel kicks -> active-set SLSQP)
    iu, ju = pair_indices(N)
    hop_tasks: list[tuple[str, np.ndarray]] = []
    for bi, b in enumerate(s2[:3]):
        for ki, sig in enumerate((0.02, 0.04, 0.07, 0.11, 0.03, 0.06)):
            Pk = b["P"] + rng.normal(0.0, sig, size=b["P"].shape)
            hop_tasks.append((f"hop_b{bi}_{ki}", Pk))
    print(f"\nBasin-hopping top 3 basins ({len(hop_tasks)} kicks)...", flush=True)
    with ProcessPoolExecutor(max_workers=8) as ex:
        s1_hops = [f.result() for f in as_completed([ex.submit(worker_stage1, (nm, P, False)) for nm, P in hop_tasks])]
        s1_hops.sort(key=lambda r: r["D1_sq"])
        hop_s2 = [f.result() for f in as_completed([ex.submit(worker_stage2, (r["name"], r["P1"])) for r in s1_hops[:8]])]
    s2.extend(hop_s2)
    s2.sort(key=lambda r: r["D2"])

    # Final high-precision polish + diagnostics + pockets + 90-digit Krawczyk on top 3 distinct basins beating 36-gon (or top 3 overall)
    top_distinct: list[dict[str, Any]] = []
    seen_top: list[np.ndarray] = []
    for r in s2:
        sig = e2_distance_signature(r["P"])
        if len(top_distinct) < 3 and all(float(np.max(np.abs(sig - s))) > 1e-3 for s in seen_top):
            P_fin, D_fin, ok_fin = stage2_active_slsqp(r["P"], iu, ju, max_outer=10, maxiter_inner=500)
            diag = analyze_tensegrity(P_fin, D_fin, active_tol=1e-6)
            pock = analyze_pockets(N, P_fin)
            cert = certify_core_mpmath(P_fin, active_tol=1e-6, dps=90)
            if not cert.get("certified"):
                cert = certify_core_mpmath(P_fin, active_tol=1e-5, dps=90)
            c_val = math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * N) - D_fin
            top_distinct.append({
                "name": r["name"],
                "D": D_fin,
                "D2": D_fin * D_fin,
                "c_127": c_val,
                "delta_vs_D36_sq": D_fin * D_fin - D36_SQ,
                "delta_vs_cci127_sq": D_fin * D_fin - CCI127_D2,
                "beats_36gon": bool(D_fin * D_fin < D36_SQ - 1e-4),
                "ok": ok_fin,
                "diagnostics": diag,
                "pocket_audit": pock,
                "krawczyk_90dp": cert,
                "coords": P_fin.tolist(),
            })
            seen_top.append(e2_distance_signature(P_fin))

    # Also certify LG 36-gon control baseline (exact P_6(id))
    P_lg0 = lg_curved_hex_k(6, (0, 1, 2, 3, 4, 5))
    diag_lg = analyze_tensegrity(P_lg0, D36, active_tol=1e-6)
    pock_lg = analyze_pockets(N, P_lg0)

    n_beat = sum(1 for r in s2 if r["D2"] < D36_SQ - 1e-4)
    print("\n=== CYCLE 10 n = 127 CROSSOVER SUMMARY ===", flush=True)
    print(f"  Basins beating D_36^2 = {D36_SQ:.6f}: {n_beat}/{len(s2)}", flush=True)
    print(f"  LG 36-gon control: D^2={D36_SQ:.8f}, rat={pock_lg['n_rat']}, s={diag_lg['n_struts']}, c={diag_lg['n_cables']}, rank={diag_lg['rank']}/{diag_lg['target_rank']}", flush=True)
    for idx, td in enumerate(top_distinct):
        pock = td["pocket_audit"]
        cert = td["krawczyk_90dp"]
        diag = td["diagnostics"]
        min_rj = min((p["rho_joint_independent_safe"] for p in pock["pockets"]), default=0.0)
        print(
            f"  TOP #{idx} ({td['name']}): D^2 = {td['D2']:.10f} (D = {td['D']:.10f}, Δ36 = {td['delta_vs_D36_sq']:+.6f}, c_127 = {td['c_127']:.5f})\n"
            f"    Structure: n_core={cert.get('n_core')}, rat={pock['n_rat']}, s={diag['n_struts']}, c={diag['n_cables']}, rank={diag['rank']}/{diag['target_rank']}, hull={diag['hull_size']}\n"
            f"    Krawczyk90: cert={cert.get('certified')}, res={cert.get('basis_res_inf')}, D2_hp={str(cert.get('D2_hp_40',''))[:26]}, t*={cert.get('t_star_core')}\n"
            f"    Pockets: n_rat={pock['n_rat']}, min_rho_joint_safe={min_rj:.4e}, valid={pock['recentered_valid']}",
            flush=True,
        )

    out = {
        "n": N,
        "k": K,
        "D36_exact": D36,
        "D36_sq_exact": D36_SQ,
        "cci127_D_ref": CCI127_D,
        "cci127_D2_ref": CCI127_D2,
        "n_seeds_stage1": len(seeds),
        "n_polished_total": len(s2),
        "n_beating_36gon": n_beat,
        "lg36_control": {
            "D2": D36_SQ,
            "diagnostics": diag_lg,
            "n_rat": pock_lg["n_rat"],
        },
        "top_distinct_certified": top_distinct,
        "all_polished_summary": [
            {"name": r["name"], "D2": r["D2"], "D": r["D"], "delta_D36_sq": r["D2"] - D36_SQ}
            for r in s2[:20]
        ],
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).parent / "results" / "cycle10_n127_crossover.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved {out_path} in {out['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
