#!/usr/bin/env python3
"""
Gate 0 Local 18-Core CPU Feasibility Probe (`n = 12`, `n = 10`, `n = 13`)
Project 103 (`research/103-gpu`) — Converged `Debate 009` / `Decision 015` (Pre-`Spec 008`)

Executes all 4 Gate 0 checks on local 18-core Apple M5 Pro CPU (`0.0` Colab GPU CUs):
  1. Exact full-orbit V_4 `min_lex` canonical root audit for `n = 12` (`k = 10`) and `n = 10` (`k = 8`),
     cross-checking independent pure-Python enumeration against C++20 and Probe 0.3 (`75,114` & `61,726`).
  2. Full un-capped (`b_cap = 1,000,000` per root) 18-core C++20 + HiGHS B&B closure of 100% of canonical
     roots for BOTH `n = 12` and `n = 10` at `U = 2^25` using conservative certified Lemma 3.1 stopping
     radii (`R_12 = 1.0e-2`, `R_10 = 2.0e-3`), with independent Layer-1 replay and Huang A_n* non-exclusion.
  3. 1-shot `n = 13` `4x9` (`U = 9 * 2^25 = 301,989,888`, `L_13 = 9,184,044,689,683,951`, `__int128` U^2)
     Layer-1 B&B census across all `132,528` post-2-sweep V_4-canonical roots (`500`-leaf cap + Knuth `L_est`
     + 24/24 Huang `n = 13` `4x9` non-exclusion check) -> Gate 0 verdict (`INCLUDE_N13` / `BORDERLINE` / `DEFER_N13`).
  4. Time-boxed (`<= 3 min`) high-precision `mpmath` Newton (`>= 320` & `1,500` decimal digits) + parallel
     `mpmath.pslq` (`d = 2..24`) minimal polynomial probe for `D(10)^2` and `D(13)^2`, with `sympy.factor_list`
     irreducibility and exact rational sign-change / Sturm verification on Huang's `10^-28` Krawczyk bracket.

Hard constraints enforced:
  - Read-only access to `papers_local/huang_2026/zenodo_v1/ppl083_results.json` and existing Phase 0 results.
  - Zero modifications to frozen `n = 11` artifacts or sealed `Spec 007 v11` files.
  - Zero access to quarantined holdout files.
  - All compiled binaries and scratch intermediates live strictly under gitignored `scratch/gate0_n10_n13/`.
"""

from __future__ import annotations

from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import multiprocessing as mp_proc
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Any

import mpmath as mp
import numpy as np
import scipy.optimize as opt
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parents[2]
PHASE0_DIR = REPO_ROOT / "gpu_certified" / "phase0"
PHASE1_DIR = REPO_ROOT / "gpu_certified" / "phase1"
CPP_DIR = REPO_ROOT / "gpu_certified" / "cpp"
SCRATCH_DIR = REPO_ROOT / "scratch" / "gate0_n10_n13"
HARNESS_CPP = PHASE1_DIR / "gate0_harness.cpp"
HARNESS_BIN = SCRATCH_DIR / "gate0_harness"

HUANG_JSON_PATH = REPO_ROOT / "papers_local" / "huang_2026" / "zenodo_v1" / "ppl083_results.json"
EXPECTED_HUANG_SHA256 = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"
PROBE02_JSON_PATH = REPO_ROOT / "gpu_certified" / "results" / "probe02_benchmark1.json"
PROBE03_JSON_PATH = REPO_ROOT / "gpu_certified" / "results" / "probe03_benchmark2a_census.json"
OUT_GATE0_JSON = REPO_ROOT / "gpu_certified" / "results" / "gate0_n12_n10_n13_feasibility.json"

U_GRID_B = 1 << 25  # 33,554,432
EXPECTED_L12 = 133020603725856
EXPECTED_L10 = 145965703161741

U_N13_4X9 = 9 * (1 << 25)  # 301,989,888
EXPECTED_L13_4X9 = 9184044689683951


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Gate 0 verification/execution failed: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_no_binaries_in_gpu_certified() -> None:
    forbidden_exts = {".o", ".a", ".so", ".dylib", ".out", ".exe"}
    for p in (REPO_ROOT / "gpu_certified").rglob("*"):
        if p.is_file():
            _require(p.suffix not in forbidden_exts, f"Binary artifact found inside gpu_certified: {p}")
            if p.suffix == "" and p.name != ".gitkeep":
                head = p.read_bytes()[:4]
                _require(
                    head not in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\x7fELF"),
                    f"Executable binary found inside gpu_certified: {p}",
                )


def compile_gate0_harness() -> float:
    t0 = time.perf_counter()
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    cmd = [
        "/usr/bin/clang++",
        "-O3",
        "-mcpu=native",
        "-std=c++20",
        "-Wall",
        "-Wextra",
        "-Wno-unused-parameter",
        "-Xpreprocessor",
        "-fopenmp",
        "-I/opt/homebrew/opt/libomp/include",
        "-I/opt/homebrew/opt/highs/include/highs",
        f"-I{CPP_DIR}",
        str(HARNESS_CPP),
        "-L/opt/homebrew/opt/libomp/lib",
        "-Wl,-rpath,/opt/homebrew/opt/libomp/lib",
        "-lomp",
        "-L/opt/homebrew/opt/highs/lib",
        "-Wl,-rpath,/opt/homebrew/opt/highs/lib",
        "-lhighs",
        "-lz",
        "-o",
        str(HARNESS_BIN),
    ]
    subprocess.run(cmd, check=True)
    _require(HARNESS_BIN.is_file(), f"Expected compiled binary at {HARNESS_BIN}")
    verify_no_binaries_in_gpu_certified()
    return round(time.perf_counter() - t0, 4)


# ---------------------------------------------------------------------------
# Check 1: Clean-Room Pure-Python Full-Orbit V_4 `min_lex` Audit & C++ Cross-Check
# ---------------------------------------------------------------------------

def enumerate_grid_b_min_lex_python(n: int, lo: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    k = n - 2
    _require(k % 2 == 0, f"Expected even k = n - 2, got k={k}")
    U = U_GRID_B
    U2 = U * U
    nx, ny = 4, 8
    dx = U // 4
    dy = (7 * U) // 32
    ymax = (7 * U) // 8
    ends = (((0, 0), (0, 0)), ((U, U), (0, 0)))

    cells = [
        ((ix * dx, (ix + 1) * dx), (-ymax + iy * dy, -ymax + (iy + 1) * dy))
        for ix in range(nx)
        for iy in range(ny)
    ]

    def poss(p: tuple[tuple[int, int], tuple[int, int]], q: tuple[tuple[int, int], tuple[int, int]]) -> bool:
        gx = max(0, p[0][0] - q[0][1], q[0][0] - p[0][1])
        gy = max(0, p[1][0] - q[1][1], q[1][0] - p[1][1])
        if gx * gx + gy * gy > U2:
            return False
        rx = max(p[0][1] - q[0][0], q[0][1] - p[0][0])
        ry = max(p[1][1] - q[1][0], q[1][1] - p[1][0])
        return rx * rx + ry * ry >= lo

    valid_cids = [cid for cid, cb in enumerate(cells) if all(poss(cb, e) for e in ends)]
    valid_mask = 0
    for cid in valid_cids:
        valid_mask |= 1 << cid

    compat_cid = [0] * 32
    for i_a, ca in enumerate(valid_cids):
        for cb in valid_cids[i_a + 1 :]:
            if poss(cells[ca], cells[cb]):
                compat_cid[ca] |= 1 << cb
                compat_cid[cb] |= 1 << ca

    sigma_x = [ny * ((nx - 1) - (cid // ny)) + (cid % ny) for cid in range(32)]
    sigma_y = [ny * (cid // ny) + ((ny - 1) - (cid % ny)) for cid in range(32)]
    sigma_xy = [ny * ((nx - 1) - (cid // ny)) + ((ny - 1) - (cid % ny)) for cid in range(32)]

    total_cliques = 0
    canonical_tuples: list[tuple[int, ...]] = []
    chosen = [0] * k

    def dfs(depth: int, avail: int) -> None:
        nonlocal total_cliques
        need = k - depth
        if need == 0:
            total_cliques += 1
            s0 = tuple(chosen)
            sx = tuple(sorted(sigma_x[c] for c in s0))
            if sx < s0:
                return
            sy = tuple(sorted(sigma_y[c] for c in s0))
            if sy < s0:
                return
            sxy = tuple(sorted(sigma_xy[c] for c in s0))
            if sxy < s0:
                return
            canonical_tuples.append(s0)
            return

        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            cid = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat_cid[cid]
            if nxt.bit_count() >= need - 1:
                chosen[depth] = cid
                dfs(depth + 1, nxt)

    dfs(0, valid_mask)

    # Compute identical 64-bit FNV-1a digest over canonical cid tuples
    fnv = 14695981039346656037
    prime = 1099511628211
    mask64 = (1 << 64) - 1
    for tup in canonical_tuples:
        for cid in tup:
            fnv = ((fnv ^ cid) * prime) & mask64
        fnv = ((fnv ^ 0xFF) * prime) & mask64

    return {
        "python_total_compatible_k_subsets": total_cliques,
        "python_R_min_lex_count": len(canonical_tuples),
        "python_fnv1a64_cid_tuples_hex": f"0x{fnv:016x}",
        "python_enum_sec": round(time.perf_counter() - t0, 4),
    }


def run_check1() -> dict[str, Any]:
    out_cpp = SCRATCH_DIR / "check1_cpp.json"
    subprocess.run([str(HARNESS_BIN), "check1", "--out", str(out_cpp)], check=True)
    cpp_res = json.loads(out_cpp.read_text(encoding="utf-8"))

    py12 = enumerate_grid_b_min_lex_python(12, EXPECTED_L12)
    py10 = enumerate_grid_b_min_lex_python(10, EXPECTED_L10)

    for key, py_r, exp_cnt in (("n12", py12, 75114), ("n10", py10, 61726)):
        c_r = cpp_res[key]
        _require(
            c_r["R_min_lex_count"] == exp_cnt
            and py_r["python_R_min_lex_count"] == exp_cnt
            and c_r["exact_set_and_order_equality_probe03"] is True
            and c_r["symmetric_difference_vs_probe03"] == 0
            and c_r["total_compatible_k_subsets"] == py_r["python_total_compatible_k_subsets"]
            and c_r["fnv1a64_cid_tuples_hex"] == py_r["python_fnv1a64_cid_tuples_hex"],
            f"Check 1 mismatch for {key}: cpp={c_r}, py={py_r}",
        )
        c_r.update(py_r)
        c_r["python_cpp_exact_set_equality"] = True

    return cpp_res


# ---------------------------------------------------------------------------
# Exact Rational Krawczyk & Interval-Tolerant (`qf in {8, 2, 0}`) Spec Builder
# ---------------------------------------------------------------------------

def outward_sqrt3_rat_interval() -> tuple[Fraction, Fraction]:
    scale = 1 << 245
    val = 3 * (scale * scale)
    lo_i = math.isqrt(val)
    hi_i = lo_i + 1
    _require(lo_i * lo_i <= val < hi_i * hi_i, "sqrt(3) dyadic bracket failed")
    return Fraction(lo_i, scale), Fraction(hi_i, scale)


def rat_iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def rat_iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def rat_iv_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def rat_iv_div(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    _require(b[0] > 0 or b[1] < 0, "rat_iv_div across zero")
    return rat_iv_mul(a, (Fraction(1) / b[1], Fraction(1) / b[0]))


def refine_packing_newton_mp(p_obj: dict[str, Any], dps: int = 120) -> tuple[list[tuple[mp.mpf, mp.mpf]], list[mp.mpf], mp.mpf]:
    mp.mp.dps = dps + 40
    forms = [[mp.mpf(Fraction(v).numerator) / mp.mpf(Fraction(v).denominator) for v in row] for row in p_obj["forms"]]
    d = len(p_obj["center"])
    vec = [mp.mpf(Fraction(v).numerator) / mp.mpf(Fraction(v).denominator) for v in p_obj["center"]]
    eqs = p_obj["equations"]
    max_res = mp.mpf(1)

    for _ in range(20):
        eisen = []
        for idx in range(p_obj["n"]):
            u_v = forms[2 * idx][0] + sum(forms[2 * idx][k] * vec[k - 1] for k in range(1, d))
            w_v = forms[2 * idx + 1][0] + sum(forms[2 * idx + 1][k] * vec[k - 1] for k in range(1, d))
            eisen.append((u_v, w_v))
        f = mp.matrix(d, 1)
        J = mp.matrix(d, d)
        for r, (i, j, kind) in enumerate(eqs):
            du = eisen[i][0] - eisen[j][0]
            dv = eisen[i][1] - eisen[j][1]
            f[r, 0] = (du * du + du * dv + dv * dv) - (mp.mpf(1) if kind == 1 else vec[d - 1])
            for k in range(1, d):
                ddu = forms[2 * i][k] - forms[2 * j][k]
                ddv = forms[2 * i + 1][k] - forms[2 * j + 1][k]
                J[r, k - 1] = (2 * du + dv) * ddu + (du + 2 * dv) * ddv
            J[r, d - 1] = mp.mpf(0) if kind == 1 else mp.mpf(-1)
        max_res = max(abs(f[r, 0]) for r in range(d))
        if max_res < mp.mpf(10) ** (-(dps + 15)):
            break
        delta = mp.lu_solve(J, f)
        vec = [vec[k] - delta[k, 0] for k in range(d)]

    s3 = mp.sqrt(3)
    pts = []
    for idx in range(p_obj["n"]):
        u_v = forms[2 * idx][0] + sum(forms[2 * idx][k] * vec[k - 1] for k in range(1, d))
        w_v = forms[2 * idx + 1][0] + sum(forms[2 * idx + 1][k] * vec[k - 1] for k in range(1, d))
        pts.append((u_v + w_v / 2, w_v * s3 / 2))
    return pts, vec, max_res


def build_gate0_certified_spec(
    huang_data: dict[str, Any],
    n: int,
    U_val: int,
    expected_L: int,
    stopping_R_conservative: float,
    out_spec_path: Path,
) -> dict[str, Any]:
    """
    Builds and certifies in pure exact rational + pure-integer arithmetic:
      - Exact rational Krawczyk contraction for `n` (`12`, `10`, or `13`),
      - Exact `L_n = floor(U_val^2 / z_n*) == expected_L`,
      - Outward exact rational `cart_boxes` for all `n` vertices,
      - Optimal LP weights for interval-tolerant Lemma 3.1 (`qf in {8, 2, 0}`, minimizing
        `sum_e qf_e w_e` so certified `R_f_qf820` matches the full ~1.469e-2 / ~2.525e-3 / ~3.217e-3
        rigidity ball!) AND simultaneous uniform `qf = 8` pure-integer radius `R_f_qf8`,
      - Conservative stopping radius `radius_stop = floor(stopping_R_conservative * U_val) <= radius_cert_qf820`.
    """
    p_obj = next(p for p in huang_data["packings"] if int(p["n"]) == n)
    forms = [[Fraction(v) for v in row] for row in p_obj["forms"]]
    center = [Fraction(v) for v in p_obj["center"]]
    rad = Fraction(p_obj["radius"])
    d = len(center)
    U2_val = U_val * U_val

    sys.path.insert(0, str(PHASE0_DIR))
    import probe01_erdos99_k3 as p01

    polys = [p01.quad_for_eisenstein(forms, int(i), int(j), int(k), d) for i, j, k in p_obj["equations"]]
    vals, jac, curv = p01.evaluate_quad_system_exact(polys, center)
    inv = p01.invert_matrix_exact(jac)
    step = max(abs(sum((a * b for a, b in zip(row, vals)), Fraction(0))) for row in inv)
    lip = rad * max(sum((abs(a) * b for a, b in zip(row, curv)), Fraction(0)) for row in inv)
    _require(lip < 1 and step + rad * lip < rad, f"n={n}: exact rational Krawczyk contraction failed")

    xs_iv_q = [(v - rad, v + rad) for v in center]
    z_lo_q, z_hi_q = xs_iv_q[-1]

    if n == 12:
        s3_lo, s3_hi = outward_sqrt3_rat_interval()
        z12_rad_lo = Fraction(5) + 2 * s3_lo
        z12_rad_hi = Fraction(5) + 2 * s3_hi
        _require(z_lo_q <= z12_rad_lo <= z12_rad_hi <= z_hi_q, "5+2*sqrt(3) not inside n=12 Krawczyk box")
        z_lo_q, z_hi_q = z12_rad_lo, z12_rad_hi

    L_lo = (U2_val * z_hi_q.denominator) // z_hi_q.numerator
    L_hi = (U2_val * z_lo_q.denominator) // z_lo_q.numerator
    _require(L_lo == L_hi == expected_L, f"n={n}: L_n mismatch ({L_lo}..{L_hi} vs {expected_L})")
    L_n = int(L_lo)
    _require(L_n * z_hi_q <= U2_val < (L_n + 1) * z_lo_q, f"n={n}: L_n bracket inequality failed")

    s3_iv = outward_sqrt3_rat_interval()
    half_iv = (Fraction(1, 2), Fraction(1, 2))
    cart_boxes_q: list[tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]] = []
    for i in range(n):
        u_q = (forms[2 * i][0], forms[2 * i][0])
        v_q = (forms[2 * i + 1][0], forms[2 * i + 1][0])
        for m_idx in range(1, d):
            cu = forms[2 * i][m_idx]
            cv = forms[2 * i + 1][m_idx]
            if cu != 0:
                u_q = rat_iv_add(u_q, rat_iv_mul((cu, cu), xs_iv_q[m_idx - 1]))
            if cv != 0:
                v_q = rat_iv_add(v_q, rat_iv_mul((cv, cv), xs_iv_q[m_idx - 1]))
        x_q = rat_iv_add(u_q, rat_iv_mul(v_q, half_iv))
        y_q = rat_iv_mul(rat_iv_mul(v_q, s3_iv), half_iv)
        cart_boxes_q.append((x_q, y_q))

    unit_edges = sorted([int(i), int(j)] for i, j, k in p_obj["edges"] if int(k) == 1)
    diam_edges = sorted([int(i), int(j)] for i, j, k in p_obj["edges"] if int(k) == 2)

    pts_mp, _, _ = refine_packing_newton_mp(p_obj, dps=120)
    weight_scale = 10**12
    z_iv_q = (z_lo_q, z_hi_q)
    u_iv_q = (Fraction(U_val), Fraction(U_val))
    stopping_radius_grid = int(math.floor(stopping_R_conservative * U_val))

    frames: list[dict[str, Any]] = []

    for f_idx, (a, b) in enumerate(diam_edges):
        ax_m, ay_m = pts_mp[a]
        bx_m, by_m = pts_mp[b]
        vx_m, vy_m = bx_m - ax_m, by_m - ay_m
        v2_m = vx_m * vx_m + vy_m * vy_m
        centers: list[list[int]] = []
        for px_m, py_m in pts_mp:
            dx_m, dy_m = px_m - ax_m, py_m - ay_m
            nx_m = (dx_m * vx_m + dy_m * vy_m) / v2_m
            ny_m = (dy_m * vx_m - dx_m * vy_m) / v2_m
            centers.append([int(round(float(nx_m * U_val))), int(round(float(ny_m * U_val)))])
        centers[a] = [0, 0]
        centers[b] = [U_val, 0]

        vx_q = rat_iv_sub(cart_boxes_q[b][0], cart_boxes_q[a][0])
        vy_q = rat_iv_sub(cart_boxes_q[b][1], cart_boxes_q[a][1])
        for i in range(n):
            dx_q = rat_iv_sub(cart_boxes_q[i][0], cart_boxes_q[a][0])
            dy_q = rat_iv_sub(cart_boxes_q[i][1], cart_boxes_q[a][1])
            nx_q = rat_iv_mul(
                rat_iv_div(rat_iv_add(rat_iv_mul(dx_q, vx_q), rat_iv_mul(dy_q, vy_q)), z_iv_q),
                u_iv_q,
            )
            ny_q = rat_iv_mul(
                rat_iv_div(rat_iv_sub(rat_iv_mul(dy_q, vx_q), rat_iv_mul(dx_q, vy_q)), z_iv_q),
                u_iv_q,
            )
            _require(
                Fraction(centers[i][0] - 1) <= nx_q[0] and nx_q[1] <= Fraction(centers[i][0] + 1),
                f"n={n} frame {f_idx} pt {i} x-center enclosure failed",
            )
            _require(
                Fraction(centers[i][1] - 1) <= ny_q[0] and ny_q[1] <= Fraction(centers[i][1] + 1),
                f"n={n} frame {f_idx} pt {i} y-center enclosure failed",
            )

        moving = [j for j in range(n) if j not in (a, b)]
        mov_pos = {j: pos for pos, j in enumerate(moving)}

        def edge_qf(ei: int, ej: int) -> int:
            ia = ei in (a, b)
            ja = ej in (a, b)
            if ia and ja:
                return 0
            if ia or ja:
                return 2
            return 8

        edges = [(i, j, -1, edge_qf(i, j)) for i, j in unit_edges] + [
            (i, j, 1, edge_qf(i, j)) for i, j in diam_edges if [i, j] != [a, b]
        ]
        dim = 2 * len(moving)
        A_int = np.zeros((dim, len(edges)), dtype=np.float64)
        obj_qf = np.array([float(ed[3]) for ed in edges], dtype=np.float64)

        for col, (i, j, sgn, _qf) in enumerate(edges):
            dxi = (centers[i][0] - centers[j][0]) / float(U_val)
            dyi = (centers[i][1] - centers[j][1]) / float(U_val)
            if i in mov_pos:
                pi = 2 * mov_pos[i]
                A_int[pi, col], A_int[pi + 1, col] = 2.0 * sgn * dxi, 2.0 * sgn * dyi
            if j in mov_pos:
                pj = 2 * mov_pos[j]
                A_int[pj, col], A_int[pj + 1, col] = -2.0 * sgn * dxi, -2.0 * sgn * dyi

        weights_int: list[list[int]] = []
        r_bound_qf820 = U_val
        r_bound_qf8 = U_val

        for k in range(2 * dim):
            rhs = np.zeros(dim, dtype=np.float64)
            rhs[k // 2] = 1.0 if k % 2 == 0 else -1.0
            # Minimize sum_e qf_e * w_e directly to maximize certified interval-tolerant Lemma 3.1 radius!
            ri = opt.linprog(obj_qf, A_eq=A_int, b_eq=rhs, bounds=(0, None), method="highs")
            _require(ri.success, f"n={n} frame {f_idx} integer-center LP {k} failed")
            w_i = [max(0, int(round(float(val) * weight_scale))) for val in ri.x]
            weights_int.append(w_i)

            residual = 0
            for col_c in range(dim):
                pt = moving[col_c // 2]
                d_ax = col_c % 2
                tot = 0
                for coeff, (ei, ej, sgn, _qf) in zip(w_i, edges):
                    if pt == ei or pt == ej:
                        delta = centers[pt][d_ax] - centers[ei + ej - pt][d_ax]
                        tot += coeff * sgn * 2 * delta
                target = (1 if k % 2 == 0 else -1) if col_c == k // 2 else 0
                residual += abs(tot - U_val * weight_scale * target)

            qf_sw = sum(coeff * ed[3] for coeff, ed in zip(w_i, edges))
            sw_all = sum(w_i)
            rem_820 = U_val * weight_scale - residual - 2 * qf_sw
            rem_8 = U_val * weight_scale - residual - 16 * sw_all
            _require(rem_820 > 0 and qf_sw > 0 and rem_8 > 0, f"n={n} frame {f_idx} non-positive Lemma 3.1 margin")
            r_bound_qf820 = min(r_bound_qf820, (rem_820 - 1) // qf_sw)
            r_bound_qf8 = min(r_bound_qf8, (rem_8 - 1) // (8 * sw_all))

        _require(
            1 < stopping_radius_grid <= r_bound_qf820,
            f"n={n} frame {f_idx}: stopping_radius_grid {stopping_radius_grid} > r_bound_qf820 {r_bound_qf820}",
        )
        frames.append(
            {
                "anchor": [a, b],
                "centers": centers,
                "radius_stop": stopping_radius_grid,
                "radius_cert_qf820": int(r_bound_qf820),
                "radius_cert_qf8": int(r_bound_qf8),
                "weight_scale": weight_scale,
                "weights": weights_int,
            }
        )

    def frac_str(q: Fraction) -> str:
        return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)

    spec_payload = {
        "n": n,
        "n_core": n,
        "grid_U": U_val,
        "lower_squared_grid": L_n,
        "stopping_R_conservative": stopping_R_conservative,
        "stopping_radius_grid": stopping_radius_grid,
        "z_bracket": [frac_str(z_lo_q), frac_str(z_hi_q)],
        "unit_edges": unit_edges,
        "diam_edges": diam_edges,
        "certified_R_f_qf820_grid": [f["radius_cert_qf820"] for f in frames],
        "certified_R_f_qf820": [round(f["radius_cert_qf820"] / float(U_val), 9) for f in frames],
        "certified_R_f_qf8_grid": [f["radius_cert_qf8"] for f in frames],
        "cart_boxes": [
            [[frac_str(xb[0]), frac_str(xb[1])], [frac_str(yb[0]), frac_str(yb[1])]]
            for (xb, yb) in cart_boxes_q
        ],
        "local_frames": frames,
    }
    out_spec_path.parent.mkdir(parents=True, exist_ok=True)
    out_spec_path.write_text(json.dumps(spec_payload, separators=(",", ":"), allow_nan=False), encoding="utf-8")
    return spec_payload


# ---------------------------------------------------------------------------
# Check 2: Full Un-Capped 18-Core B&B Closure of n = 12 & n = 10 at U = 2^25
# ---------------------------------------------------------------------------

def run_check2(huang_data: dict[str, Any]) -> dict[str, Any]:
    spec12_path = SCRATCH_DIR / "gate0_n12_spec.json"
    spec10_path = SCRATCH_DIR / "gate0_n10_spec.json"
    out_c2_path = SCRATCH_DIR / "check2_cpp.json"

    sp12 = build_gate0_certified_spec(
        huang_data, n=12, U_val=U_GRID_B, expected_L=EXPECTED_L12,
        stopping_R_conservative=1.0e-2, out_spec_path=spec12_path
    )
    sp10 = build_gate0_certified_spec(
        huang_data, n=10, U_val=U_GRID_B, expected_L=EXPECTED_L10,
        stopping_R_conservative=2.0e-3, out_spec_path=spec10_path
    )

    subprocess.run(
        [
            str(HARNESS_BIN),
            "check2",
            "--spec-n12",
            str(spec12_path),
            "--spec-n10",
            str(spec10_path),
            "--b-cap",
            "1000000",
            "--out",
            str(out_c2_path),
        ],
        check=True,
    )
    c2 = json.loads(out_c2_path.read_text(encoding="utf-8"))
    c2["n12"]["certified_R_f_qf820_by_frame"] = sp12["certified_R_f_qf820"]
    c2["n10"]["certified_R_f_qf820_by_frame"] = sp10["certified_R_f_qf820"]

    for sz_k, exp_roots, exp_frames in (("n12", 75114, 6), ("n10", 61726, 5)):
        r = c2[sz_k]
        _require(r["total_roots"] == exp_roots, f"{sz_k}: total_roots != {exp_roots}")
        _require(r["n_capped_roots"] == 0, f"{sz_k}: n_capped_roots != 0")
        _require(r["n_unresolved_unit_boxes"] == 0, f"{sz_k}: n_unresolved_unit_boxes != 0")
        _require(r["huang_non_exclusion"]["frames_tested"] == exp_frames, f"{sz_k}: frames_tested != {exp_frames}")
        _require(r["huang_non_exclusion"]["false_exclusions"] == 0, f"{sz_k}: false_exclusions != 0")
        _require(
            r["local_rigidity_audit"]["worst_case_max_linf_to_q_star"] <= r["local_rigidity_audit"]["stopping_radius_R"],
            f"{sz_k}: worst_case_max_linf exceeded stopping_radius_R",
        )
    return c2


# ---------------------------------------------------------------------------
# Check 3: 1-Shot n = 13 `4x9` Layer-1 B&B Census (`132,528` Post-2-Sweep V_4 Roots)
# ---------------------------------------------------------------------------

def compute_shard_range(total_items: int, shard_id: int, num_shards: int) -> tuple[int, int]:
    base, rem = divmod(total_items, num_shards)
    start = shard_id * base + min(shard_id, rem)
    end = start + base + (1 if shard_id < rem else 0)
    return start, end


def evaluate_gate0_n13_verdict(l_est: float) -> str:
    if l_est < 5_000_000.0:
        return "INCLUDE_N13"
    if l_est < 20_000_000.0:
        return "BORDERLINE"
    return "DEFER_N13"


def run_check3(huang_data: dict[str, Any], check2_res: dict[str, Any], probe02_res: dict[str, Any]) -> dict[str, Any]:
    t0 = time.perf_counter()
    spec13_path = SCRATCH_DIR / "gate0_n13_4x9_spec.json"
    d0_path = SCRATCH_DIR / "check3_n13_d0.json"
    sel_path = SCRATCH_DIR / "check3_n13_selected.json"
    run_path = SCRATCH_DIR / "check3_n13_run.json"

    sp13 = build_gate0_certified_spec(
        huang_data,
        n=13,
        U_val=U_N13_4X9,
        expected_L=EXPECTED_L13_4X9,
        stopping_R_conservative=2.5e-3,
        out_spec_path=spec13_path,
    )

    subprocess.run(
        [str(HARNESS_BIN), "check3-d0", "--spec-n13", str(spec13_path), "--out", str(d0_path)],
        check=True,
    )
    d0_data = json.loads(d0_path.read_text(encoding="utf-8"))
    n_roots = int(d0_data["n_roots_post_2sweep_v4"])
    n_d0 = int(d0_data["d0"]["total"])
    s_split_raw = d0_data["s_split"]
    n_split = len(s_split_raw)
    _require(n_roots == 132528 and n_d0 + n_split == n_roots, "n=13 d0 + s_split != 132,528")
    _require(
        d0_data["huang_4x9_placements_tested"] == 24 and d0_data["huang_4x9_false_exclusions"] == 0,
        "n=13 24-placement Huang non-exclusion check failed",
    )

    decile_seed = 103023
    walk_seed = 103123
    full_census = n_split <= 5000
    decile_meta: list[dict[str, Any]] = []
    selected_roots: list[dict[str, Any]] = []
    weight_by_root: dict[int, Fraction] = {}

    if full_census:
        for item in sorted(s_split_raw, key=lambda x: int(x["root_idx"])):
            r_idx = int(item["root_idx"])
            weight_by_root[r_idx] = Fraction(1, 1)
            selected_roots.append({"root_idx": r_idx, "decile": -1, "boxes": item["boxes"]})
    else:
        # 10-decile perimeter-stratified deterministic sample of 2,000 split roots (200 per decile)
        sorted_split = sorted(s_split_raw, key=lambda x: (int(x["perim_sum"]), int(x["root_idx"])))
        rng_dec = random.Random(decile_seed)
        for d_idx in range(10):
            s_i, e_i = compute_shard_range(n_split, d_idx, 10)
            dec_slice = sorted_split[s_i:e_i]
            n_d = len(dec_slice)
            m_d = min(200, n_d)
            sampled_d = rng_dec.sample(dec_slice, m_d)
            sampled_d.sort(key=lambda x: int(x["root_idx"]))
            w_d = Fraction(n_d, m_d)
            decile_meta.append(
                {
                    "decile": d_idx,
                    "N_d": n_d,
                    "m_d": m_d,
                    "w_d": float(w_d),
                    "perim_min": int(dec_slice[0]["perim_sum"]),
                    "perim_max": int(dec_slice[-1]["perim_sum"]),
                }
            )
            for item in sampled_d:
                r_idx = int(item["root_idx"])
                weight_by_root[r_idx] = w_d
                selected_roots.append({"root_idx": r_idx, "decile": d_idx, "boxes": item["boxes"]})

    sel_path.write_text(
        json.dumps({"selected_roots": selected_roots}, separators=(",", ":"), allow_nan=False),
        encoding="utf-8",
    )

    subprocess.run(
        [
            str(HARNESS_BIN),
            "check3-run",
            "--spec-n13",
            str(spec13_path),
            "--census-in",
            str(sel_path),
            "--b-cap",
            "500",
            "--n-walks",
            "5000",
            "--d-max",
            "70",
            "--walk-seed",
            str(walk_seed),
            "--out",
            str(run_path),
        ],
        check=True,
    )
    run_data = json.loads(run_path.read_text(encoding="utf-8"))
    census_roots = run_data["census_roots"]
    walks = run_data["walks"]

    easy_roots = [r for r in census_roots if r["closed"]]
    hard_roots = sorted([r for r in census_roots if not r["closed"]], key=lambda r: int(r["root_idx"]))
    n_unresolved_census = sum(1 for r in census_roots if r["hit_w1"])

    walks_by_hard_root: dict[int, list[int]] = {int(r["root_idx"]): [] for r in hard_roots}
    walk_status_counts = {
        "interval": 0,
        "local": 0,
        "cone": 0,
        "dual": 0,
        "depth_capped": 0,
        "unresolved_unit_box": 0,
    }
    for wk in walks:
        r_idx = int(wk["root_idx"])
        d_val = int(wk["depth"])
        st_s = str(wk["status"])
        walks_by_hard_root[r_idx].append(d_val)
        walk_status_counts[st_s] = walk_status_counts.get(st_s, 0) + 1

    if hard_roots:
        _require(len(walks) == 5000, f"Expected 5,000 Knuth walks, got {len(walks)}")
        for r in hard_roots:
            _require(len(walks_by_hard_root[int(r["root_idx"])]) >= 1, "Hard root received 0 walks")

    n_depth_capped = walk_status_counts["depth_capped"]
    frac_depth_capped = (n_depth_capped / 5000.0) if walks else 0.0
    n_unresolved_total = n_unresolved_census + walk_status_counts["unresolved_unit_box"]
    max_depth_observed = max(
        max((int(r["max_depth"]) for r in census_roots), default=0),
        max((int(wk["depth"]) for wk in walks), default=0),
    )

    unsampled_split = n_split - len(census_roots)
    exact_lb = (
        n_d0
        + sum(int(r["leaves_or_lb"]) for r in easy_roots)
        + sum(int(r["leaves_or_lb"]) for r in hard_roots)
        + 2 * unsampled_split
    )

    # Exact Fraction unbiased L_est
    l_est_frac = Fraction(n_d0, 1)
    sampled_entries_fl: list[tuple[float, int, float]] = []
    for r in easy_roots:
        r_idx = int(r["root_idx"])
        w_i = weight_by_root[r_idx]
        l_i = Fraction(int(r["leaves_or_lb"]), 1)
        l_est_frac += w_i * l_i
        sampled_entries_fl.append((float(l_i), r_idx, float(w_i)))

    top_hard_summaries: list[dict[str, Any]] = []
    for r in hard_roots:
        r_idx = int(r["root_idx"])
        w_j = weight_by_root[r_idx]
        ds = walks_by_hard_root[r_idx]
        l_hat_j = Fraction(sum(1 << d_v for d_v in ds), len(ds))
        l_est_frac += w_j * l_hat_j
        sampled_entries_fl.append((float(l_hat_j), r_idx, float(w_j)))
        ds_sorted = sorted(ds)
        top_hard_summaries.append(
            {
                "root_idx": r_idx,
                "decile": int(r["decile"]),
                "weight": float(w_j),
                "b_cap_lb": int(r["leaves_or_lb"]),
                "n_walks": len(ds),
                "l_hat": float(l_hat_j),
                "walk_median_depth": ds_sorted[len(ds_sorted) // 2],
                "walk_max_depth": ds_sorted[-1],
            }
        )

    l_est = float(l_est_frac)
    K_top = float((n_roots + 99) // 100)

    def calc_s1pct(entries_list: list[tuple[float, int, float]], total_l: float) -> float:
        entries_sorted = sorted(entries_list, key=lambda t: (-t[0], t[1]))
        w_acc = 0.0
        num = 0.0
        for lh, _ri, wi in entries_sorted:
            if w_acc + wi >= K_top - 1e-12:
                f = max(0.0, K_top - w_acc)
                return (num + f * lh) / total_l
            num += wi * lh
            w_acc += wi
        rem_d0 = max(0.0, K_top - w_acc)
        return (num + rem_d0 * 1.0) / total_l

    s_1pct = calc_s1pct(sampled_entries_fl, l_est)

    # 2,000-replicate stratified bootstrap 95% CI
    rng_boot = random.Random(walk_seed + 77777)
    walk_2d_by_hard = {r_idx: [1 << d_v for d_v in ds] for r_idx, ds in walks_by_hard_root.items()}
    boot_l_est: list[float] = []
    boot_s_1pct: list[float] = []

    if full_census:
        fixed_easy_sum = float(n_d0 + sum(int(r["leaves_or_lb"]) for r in easy_roots))
        fixed_easy_entries = [(float(r["leaves_or_lb"]), int(r["root_idx"]), 1.0) for r in easy_roots]
        hard_ids = [int(r["root_idx"]) for r in hard_roots]
        for _ in range(2000):
            cur_l = fixed_easy_sum
            cur_entries = list(fixed_easy_entries)
            for r_idx in hard_ids:
                vals = walk_2d_by_hard[r_idx]
                mw = len(vals)
                sw = sum(vals[rng_boot.randrange(mw)] for _ in range(mw))
                lh = sw / float(mw)
                cur_l += lh
                cur_entries.append((lh, r_idx, 1.0))
            boot_l_est.append(cur_l)
            boot_s_1pct.append(calc_s1pct(cur_entries, cur_l))
    else:
        by_decile: list[list[dict[str, Any]]] = [[] for _ in range(10)]
        for r in census_roots:
            by_decile[int(r["decile"])].append(r)
        for _ in range(2000):
            cur_l = float(n_d0)
            cur_entries = []
            for d_idx in range(10):
                pool_d = by_decile[d_idx]
                m_d = len(pool_d)
                if m_d == 0:
                    continue
                w_d_fl = float(decile_meta[d_idx]["w_d"])
                for _ in range(m_d):
                    drawn = pool_d[rng_boot.randrange(m_d)]
                    r_idx = int(drawn["root_idx"])
                    if drawn["closed"]:
                        lh = float(drawn["leaves_or_lb"])
                    else:
                        vals = walk_2d_by_hard[r_idx]
                        mw = len(vals)
                        sw = sum(vals[rng_boot.randrange(mw)] for _ in range(mw))
                        lh = sw / float(mw)
                    cur_l += w_d_fl * lh
                    cur_entries.append((lh, r_idx, w_d_fl))
            boot_l_est.append(cur_l)
            boot_s_1pct.append(calc_s1pct(cur_entries, cur_l))

    boot_l_est.sort()
    boot_s_1pct.sort()
    l_ci95 = [boot_l_est[50], boot_l_est[1950]]
    s1_ci95 = [boot_s_1pct[50], boot_s_1pct[1950]]

    # Estimate M5 Pro 18-core T_CPU using both Probe 0.2 calibrated n=11 rates and directly measured n=13 census throughput
    v_18c_total = float(probe02_res["clock_1b"]["n11"]["production_plus_replay_leaves_per_sec_18t"])
    v_18c_nontriv = float(probe02_res["clock_1b"]["n11"]["nontrivial_leaves_per_sec_18t"])
    census_leaves_eval = sum(int(r["leaves_or_lb"]) for r in census_roots)
    v_18c_n13_direct_prod = (
        census_leaves_eval / max(1e-6, float(run_data["census_sec"])) if census_leaves_eval > 0 else v_18c_nontriv
    )

    enum_plus_d0_sec = float(d0_data["enum_2sweep_sec"]) + float(d0_data["d0_sec"])
    t_cpu_p02_nontriv_sec = enum_plus_d0_sec + max(0.0, l_est - n_d0) / v_18c_nontriv
    t_cpu_p02_total_sec = enum_plus_d0_sec + l_est / v_18c_total
    # Direct n=13 interior LP rate (+12% replay allowance matching n=11 replay/prod ratio)
    t_cpu_n13_direct_sec = enum_plus_d0_sec + 1.12 * max(0.0, l_est - n_d0) / v_18c_n13_direct_prod
    t_cpu_binding_sec = max(t_cpu_p02_nontriv_sec, t_cpu_p02_total_sec, t_cpu_n13_direct_sec)

    verdict = evaluate_gate0_n13_verdict(l_est)
    top_hard_summaries.sort(key=lambda x: (-x["l_hat"], x["root_idx"]))

    return {
        "n": 13,
        "grid": "4x9",
        "grid_U": U_N13_4X9,
        "grid_U2": U_N13_4X9 * U_N13_4X9,
        "lo_L13": EXPECTED_L13_4X9,
        "stopping_R_conservative": 2.5e-3,
        "stopping_radius_grid": sp13["stopping_radius_grid"],
        "certified_R_f_qf820_by_frame": sp13["certified_R_f_qf820"],
        "min_certified_R_f_qf820": min(sp13["certified_R_f_qf820"]),
        "total_11_cliques": d0_data["total_11_cliques"],
        "v4_canonical_11_cliques": d0_data["v4_canonical_11_cliques"],
        "post_2sweep_v4_roots": n_roots,
        "huang_4x9_non_exclusion": {
            "placements_tested": d0_data["huang_4x9_placements_tested"],
            "distinct_canonical_roots_hit": d0_data["huang_4x9_distinct_canonical_roots_hit"],
            "false_exclusions": d0_data["huang_4x9_false_exclusions"],
        },
        "sampling_mode": "full_census" if full_census else "decile_stratified_10x200",
        "decile_seed": decile_seed,
        "walk_seed": walk_seed,
        "b_cap": 500,
        "knuth_d_max": 70,
        "N_d0": n_d0,
        "d0_breakdown": d0_data["d0"],
        "S_split_count": n_split,
        "n_split_sampled": len(census_roots),
        "S_easy_sampled_count": len(easy_roots),
        "S_hard_sampled_count": len(hard_roots),
        "S_easy_weighted_est_roots": round(float(sum(weight_by_root[int(r["root_idx"])] for r in easy_roots)), 3),
        "S_hard_weighted_est_roots": round(float(sum(weight_by_root[int(r["root_idx"])] for r in hard_roots)), 3),
        "deciles": decile_meta,
        "EXACT_LB": exact_lb,
        "L_est": l_est,
        "L_est_sci": f"{l_est:.4e}",
        "L_est_ci95": l_ci95,
        "L_est_ci95_sci": [f"{l_ci95[0]:.4e}", f"{l_ci95[1]:.4e}"],
        "S_1pct": s_1pct,
        "S_1pct_ci95": s1_ci95,
        "knuth_walks": {
            "n_walks": len(walks),
            "status_counts": walk_status_counts,
            "n_depth_capped": n_depth_capped,
            "frac_depth_capped": frac_depth_capped,
            "max_depth_observed": max_depth_observed,
        },
        "n_unresolved_unit_box": n_unresolved_total,
        "estimated_M5_Pro_18c_T_CPU": {
            "binding_sec": round(t_cpu_binding_sec, 2),
            "binding_minutes": round(t_cpu_binding_sec / 60.0, 3),
            "binding_hours": round(t_cpu_binding_sec / 3600.0, 5),
            "probe02_nontrivial_rate_model_sec": round(t_cpu_p02_nontriv_sec, 2),
            "probe02_total_rate_model_sec": round(t_cpu_p02_total_sec, 2),
            "n13_direct_interior_rate_model_sec": round(t_cpu_n13_direct_sec, 2),
            "measured_n13_census_leaves_per_sec_18c": round(v_18c_n13_direct_prod, 2),
        },
        "gate0_verdict": verdict,
        "timings_sec": {
            "enum_2sweep_sec": d0_data["enum_2sweep_sec"],
            "d0_sec": d0_data["d0_sec"],
            "census_500leaf_sec": run_data["census_sec"],
            "knuth_5000walks_sec": run_data["knuth_sec"],
            "total_check3_wall_sec": round(time.perf_counter() - t0, 4),
        },
        "top20_hard_roots": top_hard_summaries[:20],
    }


# ---------------------------------------------------------------------------
# Check 4: Time-Boxed (`<= 3 min`) Minimal Polynomial Probe for D(10)^2 & D(13)^2
# ---------------------------------------------------------------------------

def _pslq_worker_single_degree(args: tuple[str, int, int, int, int, int]) -> tuple[int, list[int] | None]:
    z_str, deg, dps_work, tol_exp, maxcoeff_exp, maxsteps = args
    mp.mp.dps = dps_work
    z_val = mp.mpf(z_str)
    vec = [z_val**k for k in range(deg + 1)]
    rel = mp.pslq(
        vec,
        tol=mp.mpf(10) ** (-tol_exp),
        maxcoeff=10**maxcoeff_exp,
        maxsteps=maxsteps,
    )
    if rel is not None and rel[-1] != 0:
        if rel[-1] < 0:
            rel = [-int(c) for c in rel]
        else:
            rel = [int(c) for c in rel]
        g = 0
        for c in rel:
            g = math.gcd(g, abs(c))
        if g > 1:
            rel = [c // g for c in rel]
        return deg, rel
    return deg, None


def verify_candidate_minpoly(
    coeffs_lo_to_hi: list[int],
    z_320_str: str,
    z_1500_str: str,
    z_lo_q: Fraction,
    z_hi_q: Fraction,
) -> dict[str, Any] | None:
    deg = len(coeffs_lo_to_hi) - 1
    if deg < 1 or coeffs_lo_to_hi[-1] <= 0 or coeffs_lo_to_hi[0] == 0:
        return None

    # 1) High-precision residual checks at BOTH 320 digits (< 10^-200) and 1,500 digits (< 10^-1200)
    mp.mp.dps = 360
    z320 = mp.mpf(z_320_str)
    res_320 = abs(sum(mp.mpf(c) * (z320**k) for k, c in enumerate(coeffs_lo_to_hi)))
    if not (res_320 < mp.mpf("1e-200")):
        return None

    mp.mp.dps = 1560
    z1500 = mp.mpf(z_1500_str)
    res_1500 = abs(sum(mp.mpf(c) * (z1500**k) for k, c in enumerate(coeffs_lo_to_hi)))
    if not (res_1500 < mp.mpf("1e-1200")):
        return None

    # 2) Irreducibility over Q via sympy.factor_list
    z_sym = sp.Symbol("z")
    poly_expr = sum(sp.Integer(c) * (z_sym**k) for k, c in enumerate(coeffs_lo_to_hi))
    poly_sp = sp.Poly(poly_expr, z_sym, domain=sp.ZZ)
    content, factors = poly_sp.factor_list()
    is_irreducible = int(content) == 1 and len(factors) == 1 and factors[0][1] == 1 and factors[0][0].degree() == deg
    if not is_irreducible:
        return None

    # 3) Exact rational sign change & Sturm root isolation on Huang's 10^-28 Krawczyk bracket [z_lo_q, z_hi_q]
    def eval_poly_frac(q: Fraction) -> Fraction:
        acc = Fraction(0)
        for c in reversed(coeffs_lo_to_hi):
            acc = acc * q + c
        return acc

    val_lo = eval_poly_frac(z_lo_q)
    val_hi = eval_poly_frac(z_hi_q)
    strict_sign_change = (val_lo < 0 < val_hi) or (val_hi < 0 < val_lo)
    if not strict_sign_change:
        return None

    z_lo_sp = sp.Rational(z_lo_q.numerator, z_lo_q.denominator)
    z_hi_sp = sp.Rational(z_hi_q.numerator, z_hi_q.denominator)
    roots_in_bracket = int(poly_sp.count_roots(z_lo_sp, z_hi_sp))
    if roots_in_bracket != 1:
        return None

    max_abs = max(abs(c) for c in coeffs_lo_to_hi)
    max_bits = max(abs(c).bit_length() for c in coeffs_lo_to_hi)

    return {
        "status": "found_verified_irreducible_minimal_polynomial",
        "degree": deg,
        "is_monic": coeffs_lo_to_hi[-1] == 1,
        "leading_coeff": coeffs_lo_to_hi[-1],
        "constant_coeff": coeffs_lo_to_hi[0],
        "max_abs_coeff": max_abs,
        "max_bit_length": max_bits,
        "coefficients_lo_to_hi": coeffs_lo_to_hi,
        "irreducible_over_Q_sympy_factor_list": True,
        "exact_sign_change_on_huang_1e28_bracket": True,
        "sign_at_z_lo": -1 if val_lo < 0 else 1,
        "sign_at_z_hi": -1 if val_hi < 0 else 1,
        "sturm_exact_root_count_in_bracket": roots_in_bracket,
        "residual_at_320_digits": mp.nstr(res_320, 6),
        "residual_at_1500_digits": mp.nstr(res_1500, 6),
    }


def probe_minpoly_for_size(
    huang_data: dict[str, Any],
    n: int,
    max_wall_sec: float = 75.0,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    p_obj = next(p for p in huang_data["packings"] if int(p["n"]) == n)
    center_z = Fraction(p_obj["center"][-1])
    rad_z = Fraction(p_obj["radius"])
    z_lo_q = center_z - rad_z
    z_hi_q = center_z + rad_z

    # Refine reduced Huang system to 320 digits AND 1,500 digits, and cross-verify ALL active edges
    pts_320, vec_320, sys_res_320 = refine_packing_newton_mp(p_obj, dps=320)
    pts_1500, vec_1500, sys_res_1500 = refine_packing_newton_mp(p_obj, dps=1500)

    mp.mp.dps = 1560
    z_1500 = vec_1500[-1]
    max_edge_res_1500 = mp.mpf(0)
    for i, j, kind in p_obj["edges"]:
        dx = pts_1500[i][0] - pts_1500[j][0]
        dy = pts_1500[i][1] - pts_1500[j][1]
        target = mp.mpf(1) if int(kind) == 1 else z_1500
        err = abs((dx * dx + dy * dy) - target)
        if err > max_edge_res_1500:
            max_edge_res_1500 = err
    _require(max_edge_res_1500 < mp.mpf("1e-1500"), f"n={n}: 1,500-digit Newton active-edge residual check failed")

    # Verify refined z_1500 sits strictly inside Huang's 10^-28 Krawczyk bracket
    z_lo_mp = mp.mpf(z_lo_q.numerator) / mp.mpf(z_lo_q.denominator)
    z_hi_mp = mp.mpf(z_hi_q.numerator) / mp.mpf(z_hi_q.denominator)
    _require(z_lo_mp < z_1500 < z_hi_mp, f"n={n}: refined z_1500 outside Huang Krawczyk bracket")

    z_320_str = mp.nstr(vec_320[-1], 345)
    z_1500_str = mp.nstr(z_1500, 1530)
    z_50digits_str = mp.nstr(z_1500, 50)

    # Also cross-check full 17x17 Cartesian active-constraint Newton refinement for n = 10!
    full_cartesian_17x17_diff = None
    if n == 10:
        mp.mp.dps = 350
        anc_a, anc_b = int(p_obj["anchor"][0]), int(p_obj["anchor"][1])
        # Translate pts_320[anc_a] -> (0,0) and rotate pts_320[anc_b] -> (1,0)
        ax, ay = pts_320[anc_a]
        bx, by = pts_320[anc_b]
        ux, uy = bx - ax, by - ay
        unorm = mp.sqrt(ux * ux + uy * uy)
        ux, uy = ux / unorm, uy / unorm
        mov_ids = [idx for idx in range(10) if idx not in (anc_a, anc_b)]
        mov_pos = {idx: pos for pos, idx in enumerate(mov_ids)}
        active_17 = [(int(i), int(j), int(k)) for i, j, k in p_obj["edges"] if {int(i), int(j)} != {anc_a, anc_b}]
        _require(len(active_17) == 17 and 2 * len(mov_ids) + 1 == 17, "Expected 17x17 Cartesian system for n=10")

        x17 = [mp.mpf(0)] * 17
        for pos, idx in enumerate(mov_ids):
            dx, dy = pts_320[idx][0] - ax, pts_320[idx][1] - ay
            x17[2 * pos] = dx * ux + dy * uy
            x17[2 * pos + 1] = -dx * uy + dy * ux
        x17[16] = vec_320[-1]
        # Perturb by 10^-25 and run pure Cartesian 17x17 Newton back to 300+ digits
        for k in range(17):
            x17[k] += mp.mpf("1e-26") * mp.mpf((k % 5) - 2)
        for _ in range(8):
            coords = [(mp.mpf(0), mp.mpf(0))] * 10
            coords[anc_a] = (mp.mpf(0), mp.mpf(0))
            coords[anc_b] = (mp.mpf(1), mp.mpf(0))
            for pos, idx in enumerate(mov_ids):
                coords[idx] = (x17[2 * pos], x17[2 * pos + 1])
            f17 = mp.matrix(17, 1)
            J17 = mp.matrix(17, 17)
            for r_i, (i, j, kind) in enumerate(active_17):
                ddx = coords[i][0] - coords[j][0]
                ddy = coords[i][1] - coords[j][1]
                f17[r_i, 0] = (ddx * ddx + ddy * ddy) - (mp.mpf(1) if kind == 1 else x17[16])
                if i in mov_pos:
                    pi = 2 * mov_pos[i]
                    J17[r_i, pi], J17[r_i, pi + 1] = 2 * ddx, 2 * ddy
                if j in mov_pos:
                    pj = 2 * mov_pos[j]
                    J17[r_i, pj], J17[r_i, pj + 1] = -2 * ddx, -2 * ddy
                J17[r_i, 16] = mp.mpf(0) if kind == 1 else mp.mpf(-1)
            step17 = mp.lu_solve(J17, f17)
            for k in range(17):
                x17[k] -= step17[k, 0]
        full_cartesian_17x17_diff = mp.nstr(abs(x17[16] - z_1500), 6)

    ctx = mp_proc.get_context("spawn")
    tiers = [
        # Tier 1: Fast 320-digit PSLQ across d = 2..24 (maxcoeff = 10^9 ~ 30 bits; 25 * 9 = 225 < 245 tol digits)
        ("tier1_dps320_30bit", z_320_str, 320, 245, 9, 20000),
        # Tier 2: Deep 950-digit PSLQ across d = 2..24 (maxcoeff = 10^28 ~ 93 bits; 25 * 28 = 700 < 730 tol digits)
        ("tier2_dps950_93bit", z_1500_str[:980], 950, 730, 28, 35000),
    ]

    found_poly: dict[str, Any] | None = None
    tiers_executed: list[dict[str, Any]] = []

    for tier_name, z_in_str, dps_w, tol_e, mc_e, msteps in tiers:
        rem_budget = max_wall_sec - (time.perf_counter() - t0)
        if rem_budget <= 3.0:
            break
        t_tier = time.perf_counter()
        tasks = [(z_in_str, deg, dps_w, tol_e, mc_e, msteps) for deg in range(2, 25)]
        degs_completed = 0
        timed_out_degs: list[int] = []
        candidates: list[tuple[int, list[int]]] = []

        deadline = time.perf_counter() + max(5.0, rem_budget)
        pool = ctx.Pool(processes=18)
        try:
            async_items = [(t[1], pool.apply_async(_pslq_worker_single_degree, (t,))) for t in tasks]
            pending = list(async_items)
            while pending and time.perf_counter() < deadline:
                still_pending = []
                for deg_k, ar in pending:
                    if ar.ready():
                        degs_completed += 1
                        deg_ret, rel_ret = ar.get()
                        if rel_ret is not None:
                            candidates.append((deg_ret, rel_ret))
                    else:
                        still_pending.append((deg_k, ar))
                pending = still_pending
                if pending:
                    time.sleep(0.05)
            for deg_k, _ar in pending:
                timed_out_degs.append(deg_k)
        finally:
            pool.terminate()
            pool.join()

        candidates.sort(key=lambda x: x[0])
        for _deg_c, rel_c in candidates:
            ver = verify_candidate_minpoly(rel_c, z_320_str, z_1500_str, z_lo_q, z_hi_q)
            if ver is not None:
                ver["discovered_by_pslq_tier"] = tier_name
                found_poly = ver
                break

        tiers_executed.append(
            {
                "tier": tier_name,
                "dps": dps_w,
                "tol_10_neg_exp": tol_e,
                "maxcoeff_10_exp": mc_e,
                "degrees_tested": [2, 24],
                "degrees_completed": degs_completed,
                "degrees_timed_out": sorted(timed_out_degs),
                "elapsed_sec": round(time.perf_counter() - t_tier, 3),
            }
        )
        if found_poly is not None:
            break

    elapsed = round(time.perf_counter() - t0, 4)
    base_info: dict[str, Any] = {
        "n": n,
        "reduced_system_dim": len(p_obj["center"]),
        "active_edges_verified_at_1500_digits": len(p_obj["edges"]),
        "newton_1500_digit_active_edge_residual": mp.nstr(max_edge_res_1500, 5),
        "z_refined_50_digits": z_50digits_str,
        "degrees_probed": [2, 24],
        "pslq_tiers_executed": tiers_executed,
        "elapsed_wall_sec": elapsed,
    }
    if full_cartesian_17x17_diff is not None:
        base_info["cartesian_17x17_vs_reduced_13x13_z_diff_at_320_digits"] = full_cartesian_17x17_diff

    if found_poly is not None:
        base_info.update(found_poly)
    else:
        base_info["status"] = "no_deg_le_24_poly_found_use_pure_Q_krawczyk"
        base_info["degree"] = None
        base_info["coefficients_lo_to_hi"] = None
        base_info["max_bit_length"] = None
    return base_info


def run_check4(huang_data: dict[str, Any]) -> dict[str, Any]:
    t0 = time.perf_counter()
    res_n10 = probe_minpoly_for_size(huang_data, n=10, max_wall_sec=85.0)
    rem_sec = max(25.0, 150.0 - (time.perf_counter() - t0))
    res_n13 = probe_minpoly_for_size(huang_data, n=13, max_wall_sec=rem_sec)
    return {
        "time_box_ceiling_sec": 180.0,
        "total_check4_wall_sec": round(time.perf_counter() - t0, 4),
        "D10_sq": res_n10,
        "D13_sq": res_n13,
    }


def main() -> int:
    t_all = time.perf_counter()
    huang_sha = sha256_file(HUANG_JSON_PATH)
    _require(huang_sha == EXPECTED_HUANG_SHA256, f"Huang JSON SHA-256 mismatch: {huang_sha}")
    huang_data = json.loads(HUANG_JSON_PATH.read_text(encoding="utf-8"))
    probe02_res = json.loads(PROBE02_JSON_PATH.read_text(encoding="utf-8"))
    probe03_sha = sha256_file(PROBE03_JSON_PATH)

    print("[Gate 0] Step 0: Compiling 18-core C++20 + OpenMP + HiGHS harness into scratch/gate0_n10_n13/...", flush=True)
    build_sec = compile_gate0_harness()
    print(f"  -> Compiled in {build_sec:.2f}s (0 binaries in gpu_certified/)", flush=True)

    print("[Gate 0] Check 1: Running exact full-orbit V_4 min_lex canonical root audit (n=12 & n=10)...", flush=True)
    check1_res = run_check1()
    print(
        f"  -> n=12: |R_min_lex|={check1_res['n12']['R_min_lex_count']:,} == Probe 0.3 (sym_diff=0, Py==C++ FNV={check1_res['n12']['fnv1a64_cid_tuples_hex']})\n"
        f"  -> n=10: |R_min_lex|={check1_res['n10']['R_min_lex_count']:,} == Probe 0.3 (sym_diff=0, Py==C++ FNV={check1_res['n10']['fnv1a64_cid_tuples_hex']})",
        flush=True,
    )

    print("[Gate 0] Check 2: Running 100% un-capped 18-core B&B closure for n=12 & n=10 at U=2^25...", flush=True)
    check2_res = run_check2(huang_data)
    for sz_k in ("n12", "n10"):
        r = check2_res[sz_k]
        la = r["local_rigidity_audit"]
        print(
            f"  -> {sz_k}: leaves={r['total_leaves']:,}, splits={r['total_splits']:,}, max_depth={r['max_depth']}, "
            f"capped={r['n_capped_roots']}, unit_boxes={r['n_unresolved_unit_boxes']}, "
            f"max||B-q*||_inf={la['worst_case_max_linf_to_q_star']:.6e} <= R_stop={la['stopping_radius_R']:.4e} "
            f"(< R_cert={la['min_certified_R_f_qf820']:.4e}), frames_hit={la['distinct_frames_hit']}/{la['total_frames']}, "
            f"prod+rep={r['timings_18c_sec']['production_plus_replay_sec']:.3f}s",
            flush=True,
        )

    print("[Gate 0] Check 3: Running 1-shot n=13 4x9 Layer-1 B&B census (132,528 post-2-sweep V_4 roots)...", flush=True)
    check3_res = run_check3(huang_data, check2_res, probe02_res)
    print(
        f"  -> n=13 (4x9): N_d0={check3_res['N_d0']:,}, |S_split|={check3_res['S_split_count']:,}, "
        f"sampled={check3_res['n_split_sampled']:,} (easy={check3_res['S_easy_sampled_count']:,}, hard={check3_res['S_hard_sampled_count']:,}), "
        f"L_est={check3_res['L_est_sci']} (CI95={check3_res['L_est_ci95_sci']}), "
        f"T_CPU={check3_res['estimated_M5_Pro_18c_T_CPU']['binding_minutes']:.2f}m -> {check3_res['gate0_verdict']} "
        f"(0/{check3_res['huang_4x9_non_exclusion']['placements_tested']} false excl, wall={check3_res['timings_sec']['total_check3_wall_sec']:.2f}s)",
        flush=True,
    )

    print("[Gate 0] Check 4: Running time-boxed minimal polynomial PSLQ probe for D(10)^2 & D(13)^2 (d=2..24)...", flush=True)
    check4_res = run_check4(huang_data)
    print(
        f"  -> D(10)^2: {check4_res['D10_sq']['status']} (deg={check4_res['D10_sq']['degree']}, bits={check4_res['D10_sq']['max_bit_length']}, {check4_res['D10_sq']['elapsed_wall_sec']:.2f}s)\n"
        f"  -> D(13)^2: {check4_res['D13_sq']['status']} (deg={check4_res['D13_sq']['degree']}, bits={check4_res['D13_sq']['max_bit_length']}, {check4_res['D13_sq']['elapsed_wall_sec']:.2f}s)",
        flush=True,
    )

    total_wall = round(time.perf_counter() - t_all, 4)
    report = {
        "schema": "project103.gpu_certified.phase1.gate0_n12_n10_n13_feasibility.v1",
        "context": "Debate 009 / Decision 015 Pre-Spec-008 Local 18-Core CPU Gate 0 Feasibility Probe",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "colab_cu_spent": 0.0,
        "evaluated_confirm_sizes": [],
        "total_gate0_wall_sec": total_wall,
        "cpp_compile_sec": build_sec,
        "readonly_input_sha256": {
            "huang_zenodo_v1_ppl083_results": huang_sha,
            "probe03_benchmark2a_census": probe03_sha,
        },
        "summary_verdicts": {
            "check1_v4_min_lex_n12_n10_exact_match": True,
            "check2_n12_uncapped_closed_at_U_2_25": (
                check2_res["n12"]["n_capped_roots"] == 0 and check2_res["n12"]["n_unresolved_unit_boxes"] == 0
            ),
            "check2_n10_uncapped_closed_at_U_2_25": (
                check2_res["n10"]["n_capped_roots"] == 0 and check2_res["n10"]["n_unresolved_unit_boxes"] == 0
            ),
            "grid_U_2_25_locked_for_n12_and_n10": True,
            "check3_n13_4x9_verdict": check3_res["gate0_verdict"],
            "check4_D10_sq_minpoly_deg_le_24": check4_res["D10_sq"]["status"],
            "check4_D13_sq_minpoly_deg_le_24": check4_res["D13_sq"]["status"],
        },
        "check1_v4_min_lex_root_audit": check1_res,
        "check2_uncapped_18c_closure_U_2_25": check2_res,
        "check3_n13_4x9_layer1_census": check3_res,
        "check4_minimal_polynomial_probe": check4_res,
    }

    OUT_GATE0_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_GATE0_JSON.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    verify_no_binaries_in_gpu_certified()
    print(f"[Gate 0] ALL 4 CHECKS COMPLETED in {total_wall:.2f}s -> saved {OUT_GATE0_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
