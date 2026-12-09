#!/usr/bin/env python3
"""
Spec 008 Unified Build, Dual-Verification, Peak-RSS/UBSan, & 8/8 Adversarial Tamper Driver
for Exact Global Optimality & Strict Congruence Uniqueness (`n = 12`, `n = 10`, `n = 13`).

Spec: `research/specs/008-cpu-direct-n12-n10-n13-exact-certification.spec.md`

Executes in strict pre-registered order (`n = 12` -> `n = 10` -> `n = 13`):
  1. Compiles `gpu_certified/phase1/cert_engine.cpp` into gitignored `scratch/cert_n12_n10_n13/`
     in BOTH `-O3 -mcpu=native` and `-O1 -g -fsanitize=undefined -fno-sanitize-recover=undefined` builds.
  2. Constructs exact Lock 3 & Lock 4 headers (`Q(sqrt(3))` for `n = 12`; `17x17` rational Krawczyk +
     Kronecker RUR in `Q[z]/(P_10)` for `n = 10`; `7x7` Eisenstein Krawczyk + `23x23` Frame-0 Krawczyk +
     Kronecker RUR in `Q[z]/(P_13)` for `n = 13`; plus interval-tolerant `qf in {8, 2, 0}` Lemma 3.1 weights).
  3. Generates compact gzipped certificates `proofs/n{12,10,13}_exact/n{12,10,13}_certificate.json.gz`
     and verifies 0 false exclusions across all V_4-reflected Huang diameter-frame placements.
  4. Replays every certificate independently across:
       - `python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py` (writing per-size receipt JSON)
       - Standalone `cert_engine_o3 verify` (1 thread & 18 threads)
       - Standalone `cert_engine_ubsan verify` (1 thread & 18 threads)
     enforcing `tol = 0` count parity, standalone `wait4` peak RSS `< 50.0 MiB` on all 4 C++ modes,
     and `0` UBSan diagnostics.
  5. Executes the full 8/8 adversarial tamper suite against ALL 5 verifier modes (`verify_exact_cert.py`
     + `-O3` 1t/18t + UBSan 1t/18t = 40 tamper runs per size) and writes sanitized summary
     `gpu_certified/results/spec008_n12_n10_n13_certification_summary.json`.
"""

from __future__ import annotations

import argparse
from collections import Counter
import copy
from datetime import datetime, timezone
from fractions import Fraction as F
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
PHASE1_DIR = REPO_ROOT / "gpu_certified" / "phase1"
CPP_DIR = REPO_ROOT / "gpu_certified" / "cpp"
RESULTS_DIR = REPO_ROOT / "gpu_certified" / "results"
SCRATCH_DIR = REPO_ROOT / "scratch" / "cert_n12_n10_n13"

CERT_ENGINE_CPP = PHASE1_DIR / "cert_engine.cpp"
VERIFY_PY = PHASE1_DIR / "verify_exact_cert.py"
ENGINE_O3_BIN = SCRATCH_DIR / "cert_engine_o3"
ENGINE_UBSAN_BIN = SCRATCH_DIR / "cert_engine_ubsan"

HUANG_JSON_PATH = REPO_ROOT / "papers_local" / "huang_2026" / "zenodo_v1" / "ppl083_results.json"
EXPECTED_HUANG_SHA256 = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"
GATE0_JSON_PATH = RESULTS_DIR / "gate0_n12_n10_n13_feasibility.json"
SUMMARY_OUT_PATH = RESULTS_DIR / "spec008_n12_n10_n13_certification_summary.json"

LOCKED_PARAMS = {
    12: {"U": 1 << 25, "nx": 4, "ny": 8, "L_n": 133020603725856, "R_f": F(1, 100), "rabin_p": 5},
    10: {"U": 1 << 25, "nx": 4, "ny": 8, "L_n": 145965703161741, "R_f": F(1, 500), "rabin_p": 5},
    13: {"U": 9 * (1 << 25), "nx": 4, "ny": 9, "L_n": 9184044689683951, "R_f": F(1, 400), "rabin_p": 23},
}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Spec 008 build/audit failed: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def frac_str(q: F) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def verify_no_binaries_in_tracked_dirs() -> None:
    forbidden_exts = {".o", ".a", ".so", ".dylib", ".out", ".exe"}
    for sub in ("gpu_certified", "proofs"):
        base = REPO_ROOT / sub
        if not base.exists():
            continue
        for p in base.rglob("*"):
            if p.is_file():
                _require(p.suffix not in forbidden_exts, f"Binary artifact found in {sub}: {p.name}")
                if p.suffix == "" and p.name != ".gitkeep":
                    head = p.read_bytes()[:4]
                    _require(
                        head not in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\x7fELF"),
                        f"Executable binary found in {sub}: {p.name}",
                    )


def compile_cert_engine_binaries() -> dict[str, float]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    common_inc = [
        "-std=c++20",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wno-unused-parameter",
        "-Xpreprocessor",
        "-fopenmp",
        "-I/opt/homebrew/opt/libomp/include",
        "-I/opt/homebrew/opt/highs/include/highs",
        f"-I{CPP_DIR}",
        str(CERT_ENGINE_CPP),
        "-L/opt/homebrew/opt/libomp/lib",
        "-Wl,-rpath,/opt/homebrew/opt/libomp/lib",
        "-lomp",
        "-L/opt/homebrew/opt/highs/lib",
        "-Wl,-rpath,/opt/homebrew/opt/highs/lib",
        "-lhighs",
        "-lz",
    ]
    t0 = time.perf_counter()
    subprocess.run(["/usr/bin/clang++", "-O3", "-mcpu=native", *common_inc, "-o", str(ENGINE_O3_BIN)], check=True)
    o3_sec = round(time.perf_counter() - t0, 4)

    t1 = time.perf_counter()
    subprocess.run(
        [
            "/usr/bin/clang++",
            "-O1",
            "-g",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=undefined",
            *common_inc,
            "-o",
            str(ENGINE_UBSAN_BIN),
        ],
        check=True,
    )
    ubsan_sec = round(time.perf_counter() - t1, 4)
    verify_no_binaries_in_tracked_dirs()
    return {"compile_o3_sec": o3_sec, "compile_ubsan_sec": ubsan_sec}


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Arbitrary-Precision Rational Newton, Bareiss LLL, & Header Builder
# ---------------------------------------------------------------------------

def outward_sqrt3_bracket() -> tuple[F, F]:
    scale = 1 << 245
    val = 3 * (scale * scale)
    lo_i = math.isqrt(val)
    hi_i = lo_i + 1
    _require(lo_i * lo_i < val < hi_i * hi_i, "strict sqrt(3) dyadic bracket failed")
    return F(lo_i, scale), F(hi_i, scale)


def iv_add(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_div(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    _require(b[0] > 0 or b[1] < 0, "iv_div across zero")
    return iv_mul(a, (F(1) / b[1], F(1) / b[0]))


def round_rat_dyadic(q: F, bits: int) -> F:
    S = 1 << bits
    return F((q.numerator * S) // q.denominator, S)


def solve_eisenstein_newton_exact(pk: dict[str, Any], scale_bits: int = 1600) -> list[F]:
    forms = [[F(v) for v in row] for row in pk["forms"]]
    d = len(pk["center"])
    vec = [F(v) for v in pk["center"]]
    eqs = [(int(i), int(j), int(k)) for i, j, k in pk["equations"]]
    n = int(pk["n"])
    S = 1 << scale_bits

    def rnd(q: F) -> F:
        return F((q.numerator * S) // q.denominator, S)

    for _ in range(10):
        eisen = [
            (
                forms[2 * idx][0] + sum(forms[2 * idx][k] * vec[k - 1] for k in range(1, d)),
                forms[2 * idx + 1][0] + sum(forms[2 * idx + 1][k] * vec[k - 1] for k in range(1, d)),
            )
            for idx in range(n)
        ]
        f_val: list[F] = []
        J: list[list[F]] = []
        for i, j, kind in eqs:
            du = eisen[i][0] - eisen[j][0]
            dv = eisen[i][1] - eisen[j][1]
            f_val.append(rnd((du * du + du * dv + dv * dv) - (F(1) if kind == 1 else vec[d - 1])))
            row = [
                rnd(
                    (2 * du + dv) * (forms[2 * i][k] - forms[2 * j][k])
                    + (du + 2 * dv) * (forms[2 * i + 1][k] - forms[2 * j + 1][k])
                )
                for k in range(1, d)
            ]
            row.append(F(0) if kind == 1 else F(-1))
            J.append(row)

        aug = [row[:] + [fv] for row, fv in zip(J, f_val)]
        for i in range(d):
            piv = max(range(i, d), key=lambda r: abs(aug[r][i]))
            aug[i], aug[piv] = aug[piv], aug[i]
            pv = aug[i][i]
            aug[i] = [rnd(v / pv) for v in aug[i]]
            for r in range(d):
                if r != i and aug[r][i] != 0:
                    fac = aug[r][i]
                    aug[r] = [rnd(a - fac * b) for a, b in zip(aug[r], aug[i])]
        vec = [rnd(v - aug[i][d]) for i, v in enumerate(vec)]
    return vec


def invert_approx_scaled(J: list[list[F]], Y_scale: int, work_bits: int = 160) -> list[list[int]]:
    dim = len(J)
    S = 1 << work_bits

    def rnd(q: F) -> F:
        return F((q.numerator * S) // q.denominator, S)

    aug = [[rnd(v) for v in J[r]] + [F(int(r == c)) for c in range(dim)] for r in range(dim)]
    for i in range(dim):
        piv = max(range(i, dim), key=lambda r: abs(aug[r][i]))
        _require(aug[piv][i] != 0, "Singular Jacobian in preconditioner inversion")
        aug[i], aug[piv] = aug[piv], aug[i]
        pv = aug[i][i]
        aug[i] = [rnd(v / pv) for v in aug[i]]
        for r in range(dim):
            if r != i and aug[r][i] != 0:
                fac = aug[r][i]
                aug[r] = [rnd(a - fac * b) for a, b in zip(aug[r], aug[i])]

    Y_int: list[list[int]] = []
    for r in range(dim):
        row_out: list[int] = []
        for c in range(dim):
            q = aug[r][dim + c] * Y_scale
            # Nearest integer rounding
            num = 2 * q.numerator + q.denominator
            den = 2 * q.denominator
            row_out.append(num // den)
        Y_int.append(row_out)
    return Y_int


def bareiss_integer_lll_relation(vals_scaled: list[int]) -> tuple[list[int], int]:
    """Exact pure-integer de Weger / Cohen Algorithm 2.6.7 LLL relation finder."""
    m = len(vals_scaled)
    B = [[int(i == j) for j in range(m)] + [vals_scaled[i]] for i in range(m)]

    def dot(u: list[int], v: list[int]) -> int:
        return sum(a * b for a, b in zip(u, v))

    k = 1
    kmax = 0
    d_det = [1] * (m + 1)
    d_det[1] = dot(B[0], B[0])
    lam = [[0] * m for _ in range(m)]

    def red(kk: int, ll: int) -> None:
        if 2 * abs(lam[kk][ll]) > d_det[ll + 1]:
            q = (2 * lam[kk][ll] + d_det[ll + 1]) // (2 * d_det[ll + 1])
            for j in range(m + 1):
                B[kk][j] -= q * B[ll][j]
            lam[kk][ll] -= q * d_det[ll + 1]
            for i in range(ll):
                lam[kk][i] -= q * lam[ll][i]

    def swapi(kk: int) -> None:
        B[kk], B[kk - 1] = B[kk - 1], B[kk]
        if kk > 1:
            for j in range(kk - 1):
                lam[kk][j], lam[kk - 1][j] = lam[kk - 1][j], lam[kk][j]
        L = lam[kk][kk - 1]
        B_det = (d_det[kk - 1] * d_det[kk + 1] + L * L) // d_det[kk]
        for i in range(kk + 1, kmax + 1):
            t = lam[i][kk]
            lam[i][kk] = (d_det[kk + 1] * lam[i][kk - 1] - L * t) // d_det[kk]
            lam[i][kk - 1] = (B_det * t + L * lam[i][kk]) // d_det[kk + 1]
        d_det[kk] = B_det
        lam[kk][kk - 1] = L

    while k < m:
        if k > kmax:
            kmax = k
            for j in range(k + 1):
                u = dot(B[k], B[j])
                for i in range(j):
                    u = (d_det[i + 1] * u - lam[k][i] * lam[j][i]) // d_det[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d_det[k + 1] = u
        red(k, k - 1)
        while d_det[k + 1] * d_det[k - 1] < (3 * d_det[k] * d_det[k]) // 4 - lam[k][k - 1] * lam[k][k - 1]:
            swapi(k)
            k = max(1, k - 1)
            red(k, k - 1)
        for ll in range(k - 2, -1, -1):
            red(k, ll)
        k += 1
    best = min(B, key=lambda r: dot(r, r))
    return best[:m], best[m]


def build_kronecker_rur_payload(
    pk: dict[str, Any],
    vec_high: list[F],
    P_int: list[int],
    ref_pt: int,
    ref_edge: list[int],
    pbits: int,
) -> dict[str, Any]:
    n = int(pk["n"])
    deg = len(P_int) - 1
    dP_f = [F(k * P_int[k]) for k in range(1, len(P_int))]
    z = vec_high[-1]
    dP_val = sum((c * (z**k) for k, c in enumerate(dP_f)), F(0))
    forms = [[F(v) for v in row] for row in pk["forms"]]
    d = len(vec_high)

    Xs: list[F] = []
    Vs: list[F] = []
    for i in range(n):
        u = forms[2 * i][0] + sum(forms[2 * i][k] * vec_high[k - 1] for k in range(1, d))
        v = forms[2 * i + 1][0] + sum(forms[2 * i + 1][k] * vec_high[k - 1] for k in range(1, d))
        Xs.append(u + v * F(1, 2))
        Vs.append(v)

    V_ref = Vs[ref_pt]
    y_sign = 1 if V_ref > 0 else -1
    S = 1 << pbits
    z_pows = [int(((z**j).numerator * S) // (z**j).denominator) for j in range(deg)]

    nx_polys_str: list[list[str]] = []
    ny_polys_str: list[list[str]] = []
    for i in range(n):
        for val, dst in ((Xs[i], nx_polys_str), (Vs[i] / V_ref, ny_polys_str)):
            if val == 0:
                dst.append([])
                continue
            if val == 1:
                dst.append([frac_str(c) for c in dP_f])
                continue
            if val == -1:
                dst.append([frac_str(-c) for c in dP_f])
                continue
            tval = val * dP_val
            vs = int((tval.numerator * S) // tval.denominator)
            rel, rem = bareiss_integer_lll_relation(z_pows + [vs])
            den = -rel[-1]
            _require(den != 0 and abs(rem) < (1 << 200), f"Kronecker RUR LLL failed for n={n} pt {i}")
            if den < 0:
                den = -den
                coeffs = [-c for c in rel[:-1]]
            else:
                coeffs = rel[:-1]
            poly_f = [F(c, den) for c in coeffs]
            while poly_f and poly_f[-1] == 0:
                poly_f.pop()
            dst.append([frac_str(c) for c in poly_f])

    # Build tight rational bracket [z_t_lo, z_t_hi] of width 2^-200 (~6.2e-61) inside z_bracket
    z_t_lo = F((z.numerator * (1 << 205)) // z.denominator - 2, 1 << 205)
    z_t_hi = F((z.numerator * (1 << 205)) // z.denominator + 3, 1 << 205)

    return {
        "ref_vertex": ref_pt,
        "ref_edge": ref_edge,
        "y_sign": y_sign,
        "z_tight_bracket": [frac_str(z_t_lo), frac_str(z_t_hi)],
        "nx_polys": nx_polys_str,
        "ny_polys": ny_polys_str,
    }


def solve_lemma31_weights_via_cpp(
    n: int,
    unit_edges: list[list[int]],
    diam_edges: list[list[int]],
    Q_frames_mid: list[list[tuple[F, F]]],
    R_f: F,
    weight_scale: int = 10**12,
) -> list[dict[str, Any]]:
    lp_frames_in: list[dict[str, Any]] = []
    frame_meta: list[tuple[int, int, list[int]]] = []

    for fi, (a, b) in enumerate(diam_edges):
        mov = [i for i in range(n) if i not in (a, b)]
        mpos = {v: idx for idx, v in enumerate(mov)}
        q_mid = Q_frames_mid[fi]

        edges: list[tuple[int, int, int, int]] = []
        for ei, ej in unit_edges:
            qf = 2 if (ei in (a, b) or ej in (a, b)) else 8
            edges.append((ei, ej, -1, qf))
        for ei, ej in diam_edges:
            if [ei, ej] != [a, b]:
                edges.append((ei, ej, 1, 0))

        dim = 2 * len(mov)
        A_mat = [[F(0) for _ in range(len(edges))] for _ in range(dim)]
        for col, (ei, ej, sgn, _qf) in enumerate(edges):
            dx = q_mid[ei][0] - q_mid[ej][0]
            dy = q_mid[ei][1] - q_mid[ej][1]
            if ei in mpos:
                pi = 2 * mpos[ei]
                A_mat[pi][col] = 2 * sgn * dx
                A_mat[pi + 1][col] = 2 * sgn * dy
            if ej in mpos:
                pj = 2 * mpos[ej]
                A_mat[pj][col] = -2 * sgn * dx
                A_mat[pj + 1][col] = -2 * sgn * dy

        lp_frames_in.append(
            {
                "dim": dim,
                "num_edges": len(edges),
                "qf": [ed[3] for ed in edges],
                "A_matrix": [[frac_str(round_rat_dyadic(v, 90)) for v in row] for row in A_mat],
            }
        )
        frame_meta.append((a, b, mov))

    lp_in_path = SCRATCH_DIR / f"lemma31_lp_in_n{n}.json"
    lp_out_path = SCRATCH_DIR / f"lemma31_lp_out_n{n}.json"
    lp_in_path.write_text(
        json.dumps({"weight_scale": weight_scale, "frames": lp_frames_in}, separators=(",", ":")),
        encoding="utf-8",
    )
    subprocess.run([str(ENGINE_O3_BIN), "solve-lemma31-lp", str(lp_in_path), str(lp_out_path)], check=True)
    weights_all = json.loads(lp_out_path.read_text(encoding="utf-8"))["frames_weights"]

    local_frames: list[dict[str, Any]] = []
    for fi, ((a, b, mov), w_mat) in enumerate(zip(frame_meta, weights_all)):
        local_frames.append(
            {
                "frame_id": fi,
                "anchor": [a, b],
                "moving_vertices": mov,
                "R_f": frac_str(R_f),
                "weight_scale": weight_scale,
                "weights": w_mat,
            }
        )
    return local_frames


def build_header_for_size(huang_data: dict[str, Any], gate0_data: dict[str, Any], n: int) -> Path:
    pk = next(x for x in huang_data["packings"] if int(x["n"]) == n)
    params = LOCKED_PARAMS[n]
    L_n = int(params["L_n"])
    R_f: F = params["R_f"]
    rabin_p = int(params["rabin_p"])

    unit_edges = sorted([int(e[0]), int(e[1])] for e in pk["edges"] if int(e[2]) == 1)
    diam_edges = sorted([int(e[0]), int(e[1])] for e in pk["edges"] if int(e[2]) == 2)
    active_degrees = [0] * n
    for u, v in unit_edges + diam_edges:
        active_degrees[u] += 1
        active_degrees[v] += 1
    unit_set = {tuple(e) for e in unit_edges}
    k3_cnt = sum(
        1
        for a, b, c in itertools.combinations(range(n), 3)
        if (a, b) in unit_set and (a, c) in unit_set and (b, c) in unit_set
    )

    s3_lo, s3_hi = outward_sqrt3_bracket()
    s3_mid = (s3_lo + s3_hi) * F(1, 2)

    if n == 12:
        # Exact Q(sqrt(3)) algebra: t = -1 - (4/3)*sqrt(3)
        def q3_add(u: tuple[F, F], v: tuple[F, F]) -> tuple[F, F]:
            return (u[0] + v[0], u[1] + v[1])

        def q3_sub(u: tuple[F, F], v: tuple[F, F]) -> tuple[F, F]:
            return (u[0] - v[0], u[1] - v[1])

        def q3_mul(u: tuple[F, F], v: tuple[F, F]) -> tuple[F, F]:
            return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

        def q3_div(u: tuple[F, F], v: tuple[F, F]) -> tuple[F, F]:
            den = v[0] * v[0] - 3 * v[1] * v[1]
            return q3_mul(u, (v[0] / den, -v[1] / den))

        forms12 = [[F(c) for c in row] for row in pk["forms"]]
        t_q3 = (F(-1), F(-4, 3))
        z12_q3 = (F(5), F(2))
        u12_q3 = (F(5, 13), F(-2, 13))

        unnorm_q3: list[tuple[tuple[F, F], tuple[F, F]]] = []
        for i in range(12):
            uq = q3_add((forms12[2 * i][0], F(0)), q3_mul((forms12[2 * i][1], F(0)), t_q3))
            vq = q3_add((forms12[2 * i + 1][0], F(0)), q3_mul((forms12[2 * i + 1][1], F(0)), t_q3))
            xq = q3_add(uq, q3_mul(vq, (F(1, 2), F(0))))
            yq = q3_mul(vq, (F(0), F(1, 2)))
            unnorm_q3.append((xq, yq))

        a0, b0 = diam_edges[0]
        vx0 = q3_sub(unnorm_q3[b0][0], unnorm_q3[a0][0])
        vy0 = q3_sub(unnorm_q3[b0][1], unnorm_q3[a0][1])
        q0_q3: list[tuple[tuple[F, F], tuple[F, F]]] = []
        for k in range(12):
            dx_q = q3_sub(unnorm_q3[k][0], unnorm_q3[a0][0])
            dy_q = q3_sub(unnorm_q3[k][1], unnorm_q3[a0][1])
            q0_q3.append(
                (
                    q3_div(q3_add(q3_mul(dx_q, vx0), q3_mul(dy_q, vy0)), z12_q3),
                    q3_div(q3_sub(q3_mul(dy_q, vx0), q3_mul(dx_q, vy0)), z12_q3),
                )
            )

        Q_frames_mid: list[list[tuple[F, F]]] = []
        for af, bf in diam_edges:
            dvx = q3_sub(q0_q3[bf][0], q0_q3[af][0])
            dvy = q3_sub(q0_q3[bf][1], q0_q3[af][1])
            f_mid: list[tuple[F, F]] = []
            for k in range(12):
                dx_q = q3_sub(q0_q3[k][0], q0_q3[af][0])
                dy_q = q3_sub(q0_q3[k][1], q0_q3[af][1])
                qfx = q3_add(q3_mul(dx_q, dvx), q3_mul(dy_q, dvy))
                qfy = q3_sub(q3_mul(dy_q, dvx), q3_mul(dx_q, dvy))
                f_mid.append((qfx[0] + qfx[1] * s3_mid, qfy[0] + qfy[1] * s3_mid))
            Q_frames_mid.append(f_mid)

        z12_lo = F(5) + 2 * s3_lo
        z12_hi = F(5) + 2 * s3_hi
        core_algebra = {
            "mode": "q_sqrt3_exact",
            "L_n": L_n,
            "unit_edges": unit_edges,
            "diam_edges": diam_edges,
            "active_degrees": active_degrees,
            "min_active_degree": min(active_degrees),
            "k3_unit_triangles": k3_cnt,
            "minimal_polynomial": {
                "coefficients_lo_to_hi": [13, -10, 1],
                "rabin_prime": rabin_p,
                "z_bracket": [frac_str(z12_lo), frac_str(z12_hi)],
            },
            "sqrt3_bracket": [frac_str(s3_lo), frac_str(s3_hi)],
            "z_q_sqrt3": ["5", "2"],
            "u_q_sqrt3": [frac_str(u12_q3[0]), frac_str(u12_q3[1])],
            "unnorm_coords_q_sqrt3": [
                [[frac_str(pt[0][0]), frac_str(pt[0][1])], [frac_str(pt[1][0]), frac_str(pt[1][1])]]
                for pt in unnorm_q3
            ],
            "frame0_coords_q_sqrt3": [
                [[frac_str(pt[0][0]), frac_str(pt[0][1])], [frac_str(pt[1][0]), frac_str(pt[1][1])]]
                for pt in q0_q3
            ],
        }
        theorem = (
            "D(12) = sqrt(5 + 2*sqrt(3)) and h(12) = 1 "
            "(exact Q(sqrt(3)) + interval-tolerant Lemma 3.1 + V_4 Grid B verification)"
        )

    elif n == 10:
        P10 = gate0_data["check4_minimal_polynomial_probe"]["D10_sq"]["coefficients_lo_to_hi"]
        vec10 = solve_eisenstein_newton_exact(pk, scale_bits=1800)
        rur10 = build_kronecker_rur_payload(pk, vec10, P10, ref_pt=2, ref_edge=[0, 2, 2], pbits=1600)

        # Map high-precision solution onto Frame 0 (diam_edges[0] = [0, 2])
        forms10 = [[F(c) for c in row] for row in pk["forms"]]
        d10 = len(vec10)
        # Compute 300-bit sqrt(3) for center construction
        s3_300 = F(math.isqrt(3 * (1 << 600)), 1 << 300)
        pts10: list[tuple[F, F]] = []
        for i in range(10):
            u = forms10[2 * i][0] + sum(forms10[2 * i][k] * vec10[k - 1] for k in range(1, d10))
            v = forms10[2 * i + 1][0] + sum(forms10[2 * i + 1][k] * vec10[k - 1] for k in range(1, d10))
            pts10.append((u + v * F(1, 2), v * s3_300 * F(1, 2)))

        z10_approx = vec10[-1]
        a0, b0 = diam_edges[0]
        vx0 = pts10[b0][0] - pts10[a0][0]
        vy0 = pts10[b0][1] - pts10[a0][1]
        q0_approx = [
            (
                ((px - pts10[a0][0]) * vx0 + (py - pts10[a0][1]) * vy0) / z10_approx,
                ((py - pts10[a0][1]) * vx0 - (px - pts10[a0][0]) * vy0) / z10_approx,
            )
            for px, py in pts10
        ]
        mov10 = [i for i in range(10) if i not in (a0, b0)]
        mpos10 = {v: idx for idx, v in enumerate(mov10)}
        eqs17 = [[ei, ej, 1] for ei, ej in unit_edges] + [
            [ei, ej, 2] for ei, ej in diam_edges if [ei, ej] != [a0, b0]
        ]
        _require(len(eqs17) == 17, "Expected 17 Frame-0 equations for n=10")

        # Run 3 steps of pure Cartesian 17x17 rational Newton on Frame 0 to eliminate s3_300 truncation!
        x17 = []
        for v in mov10:
            x17.extend([round_rat_dyadic(q0_approx[v][0], 220), round_rat_dyadic(q0_approx[v][1], 220)])
        x17.append(round_rat_dyadic(F(1) / z10_approx, 220))

        for _ in range(4):
            c_pts = [(F(0), F(0))] * 10
            c_pts[a0] = (F(0), F(0))
            c_pts[b0] = (F(1), F(0))
            for idx_m, v in enumerate(mov10):
                c_pts[v] = (x17[2 * idx_m], x17[2 * idx_m + 1])
            f17: list[F] = []
            J17 = [[F(0)] * 17 for _ in range(17)]
            for r_i, (ei, ej, ek) in enumerate(eqs17):
                dx = c_pts[ei][0] - c_pts[ej][0]
                dy = c_pts[ei][1] - c_pts[ej][1]
                f17.append(round_rat_dyadic((dx * dx + dy * dy) - (x17[16] if ek == 1 else F(1)), 220))
                if ei in mpos10:
                    pi = 2 * mpos10[ei]
                    J17[r_i][pi] = 2 * dx
                    J17[r_i][pi + 1] = 2 * dy
                if ej in mpos10:
                    pj = 2 * mpos10[ej]
                    J17[r_i][pj] = -2 * dx
                    J17[r_i][pj + 1] = -2 * dy
                if ek == 1:
                    J17[r_i][16] = F(-1)
            aug = [J17[r_i][:] + [f17[r_i]] for r_i in range(17)]
            for i in range(17):
                piv = max(range(i, 17), key=lambda r: abs(aug[r][i]))
                aug[i], aug[piv] = aug[piv], aug[i]
                pv = aug[i][i]
                aug[i] = [round_rat_dyadic(v / pv, 220) for v in aug[i]]
                for r in range(17):
                    if r != i and aug[r][i] != 0:
                        fac = aug[r][i]
                        aug[r] = [round_rat_dyadic(a - fac * b, 220) for a, b in zip(aug[r], aug[i])]
            x17 = [round_rat_dyadic(x17[i] - aug[i][17], 180) for i in range(17)]

        c17 = [round_rat_dyadic(v, 170) for v in x17]
        c_pts = [(F(0), F(0))] * 10
        c_pts[a0] = (F(0), F(0))
        c_pts[b0] = (F(1), F(0))
        for idx_m, v in enumerate(mov10):
            c_pts[v] = (c17[2 * idx_m], c17[2 * idx_m + 1])
        J17_c = [[F(0)] * 17 for _ in range(17)]
        for r_i, (ei, ej, ek) in enumerate(eqs17):
            dx = c_pts[ei][0] - c_pts[ej][0]
            dy = c_pts[ei][1] - c_pts[ej][1]
            if ei in mpos10:
                pi = 2 * mpos10[ei]
                J17_c[r_i][pi] = 2 * dx
                J17_c[r_i][pi + 1] = 2 * dy
            if ej in mpos10:
                pj = 2 * mpos10[ej]
                J17_c[r_i][pj] = -2 * dx
                J17_c[r_i][pj + 1] = -2 * dy
            if ek == 1:
                J17_c[r_i][16] = F(-1)

        Y_scale10 = 10**15
        Y17_int = invert_approx_scaled(J17_c, Y_scale10)
        rad10 = F(1, 10**36)
        u10_lo = c17[16] - rad10
        u10_hi = c17[16] + rad10
        z10_lo = F(1) / u10_hi
        z10_hi = F(1) / u10_lo

        Q_frames_mid = []
        for fi, (af, bf) in enumerate(diam_edges):
            if fi == 0:
                Q_frames_mid.append(list(c_pts))
            else:
                dvx = c_pts[bf][0] - c_pts[af][0]
                dvy = c_pts[bf][1] - c_pts[af][1]
                f_mid = [(F(0), F(0))] * 10
                f_mid[af] = (F(0), F(0))
                f_mid[bf] = (F(1), F(0))
                for k in range(10):
                    if k not in (af, bf):
                        dx = c_pts[k][0] - c_pts[af][0]
                        dy = c_pts[k][1] - c_pts[af][1]
                        f_mid[k] = (dx * dvx + dy * dvy, dy * dvx - dx * dvy)
                Q_frames_mid.append(f_mid)

        core_algebra = {
            "mode": "krawczyk_frame0_17x17",
            "L_n": L_n,
            "unit_edges": unit_edges,
            "diam_edges": diam_edges,
            "active_degrees": active_degrees,
            "min_active_degree": min(active_degrees),
            "k3_unit_triangles": k3_cnt,
            "minimal_polynomial": {
                "coefficients_lo_to_hi": P10,
                "rabin_prime": rabin_p,
                "z_bracket": [frac_str(z10_lo), frac_str(z10_hi)],
            },
            "frame0_krawczyk": {
                "anchor": [a0, b0],
                "moving_vertices": mov10,
                "equations": eqs17,
                "center": [frac_str(v) for v in c17],
                "radius": frac_str(rad10),
                "Y_scale": Y_scale10,
                "Y_int": Y17_int,
            },
            "kronecker_rur_witness": rur10,
        }
        theorem = (
            "D(10) = sqrt(z_10*) and h(10) = 1 where z_10* is the unique root in [z_lo, z_hi] "
            "of monic irreducible degree-22 P_10(z) (17x17 rational Krawczyk + Kronecker RUR + V_4 Grid B)"
        )

    else:
        P13 = gate0_data["check4_minimal_polynomial_probe"]["D13_sq"]["coefficients_lo_to_hi"]
        vec13 = solve_eisenstein_newton_exact(pk, scale_bits=1700)
        rur13 = build_kronecker_rur_payload(pk, vec13, P13, ref_pt=0, ref_edge=[0, 1, 1], pbits=1400)

        forms13 = [[F(c) for c in row] for row in pk["forms"]]
        eqs7 = [[int(i), int(j), int(k)] for i, j, k in pk["equations"]]
        c7 = [round_rat_dyadic(v, 180) for v in vec13]
        rad7 = F(1, 10**38)
        z13_lo = c7[6] - rad7
        z13_hi = c7[6] + rad7

        eis_c7 = [
            (
                forms13[2 * i][0] + sum(forms13[2 * i][k] * c7[k - 1] for k in range(1, 7)),
                forms13[2 * i + 1][0] + sum(forms13[2 * i + 1][k] * c7[k - 1] for k in range(1, 7)),
            )
            for i in range(13)
        ]
        J7_c = [[F(0)] * 7 for _ in range(7)]
        for r_i, (ei, ej, ek) in enumerate(eqs7):
            du = eis_c7[ei][0] - eis_c7[ej][0]
            dv = eis_c7[ei][1] - eis_c7[ej][1]
            for k in range(1, 7):
                ddu = forms13[2 * ei][k] - forms13[2 * ej][k]
                ddv = forms13[2 * ei + 1][k] - forms13[2 * ej + 1][k]
                J7_c[r_i][k - 1] = (2 * du + dv) * ddu + (du + 2 * dv) * ddv
            J7_c[r_i][6] = F(0) if ek == 1 else F(-1)
        Y_scale7 = 10**15
        Y7_int = invert_approx_scaled(J7_c, Y_scale7)

        # Map c7 onto Frame 0 (diam_edges[0] = [0, 11]) for 23x23 Frame-0 Krawczyk
        cart13_mid = [(u + v * F(1, 2), v * s3_mid * F(1, 2)) for u, v in eis_c7]
        a0, b0 = diam_edges[0]
        vx0 = cart13_mid[b0][0] - cart13_mid[a0][0]
        vy0 = cart13_mid[b0][1] - cart13_mid[a0][1]
        q0_mid = [
            (
                ((px - cart13_mid[a0][0]) * vx0 + (py - cart13_mid[a0][1]) * vy0) / c7[6],
                ((py - cart13_mid[a0][1]) * vx0 - (px - cart13_mid[a0][0]) * vy0) / c7[6],
            )
            for px, py in cart13_mid
        ]
        mov13 = [i for i in range(13) if i not in (a0, b0)]
        mpos13 = {v: idx for idx, v in enumerate(mov13)}
        # Full-rank 23-equation subset of the 24 non-anchor active edges (drops redundant unit edge [9, 10])
        eqs23 = [[ei, ej, 1] for ei, ej in unit_edges if [ei, ej] != [9, 10]] + [
            [ei, ej, 2] for ei, ej in diam_edges if [ei, ej] != [a0, b0]
        ]
        _require(len(eqs23) == 23, "Expected 23 Frame-0 equations for n=13")

        c23: list[F] = []
        for v in mov13:
            c23.extend([round_rat_dyadic(q0_mid[v][0], 170), round_rat_dyadic(q0_mid[v][1], 170)])
        c23.append(round_rat_dyadic(F(1) / c7[6], 170))

        c23_pts = [(F(0), F(0))] * 13
        c23_pts[a0] = (F(0), F(0))
        c23_pts[b0] = (F(1), F(0))
        for idx_m, v in enumerate(mov13):
            c23_pts[v] = (c23[2 * idx_m], c23[2 * idx_m + 1])

        J23_c = [[F(0)] * 23 for _ in range(23)]
        for r_i, (ei, ej, ek) in enumerate(eqs23):
            dx = c23_pts[ei][0] - c23_pts[ej][0]
            dy = c23_pts[ei][1] - c23_pts[ej][1]
            if ei in mpos13:
                pi = 2 * mpos13[ei]
                J23_c[r_i][pi] = 2 * dx
                J23_c[r_i][pi + 1] = 2 * dy
            if ej in mpos13:
                pj = 2 * mpos13[ej]
                J23_c[r_i][pj] = -2 * dx
                J23_c[r_i][pj + 1] = -2 * dy
            if ek == 1:
                J23_c[r_i][22] = F(-1)

        Y_scale23 = 10**15
        Y23_int = invert_approx_scaled(J23_c, Y_scale23)
        rad23 = F(1, 10**30)

        Q_frames_mid = []
        for fi, (af, bf) in enumerate(diam_edges):
            if fi == 0:
                Q_frames_mid.append(list(c23_pts))
            else:
                dvx = c23_pts[bf][0] - c23_pts[af][0]
                dvy = c23_pts[bf][1] - c23_pts[af][1]
                f_mid = [(F(0), F(0))] * 13
                f_mid[af] = (F(0), F(0))
                f_mid[bf] = (F(1), F(0))
                for k in range(13):
                    if k not in (af, bf):
                        dx = c23_pts[k][0] - c23_pts[af][0]
                        dy = c23_pts[k][1] - c23_pts[af][1]
                        f_mid[k] = (dx * dvx + dy * dvy, dy * dvx - dx * dvy)
                Q_frames_mid.append(f_mid)

        core_algebra = {
            "mode": "krawczyk_eisenstein_7x7_and_frame0_23x23",
            "L_n": L_n,
            "unit_edges": unit_edges,
            "diam_edges": diam_edges,
            "active_degrees": active_degrees,
            "min_active_degree": min(active_degrees),
            "k3_unit_triangles": k3_cnt,
            "minimal_polynomial": {
                "coefficients_lo_to_hi": P13,
                "rabin_prime": rabin_p,
                "z_bracket": [frac_str(z13_lo), frac_str(z13_hi)],
            },
            "sqrt3_bracket": [frac_str(s3_lo), frac_str(s3_hi)],
            "eisenstein_7x7_krawczyk": {
                "forms": pk["forms"],
                "equations": eqs7,
                "center": [frac_str(v) for v in c7],
                "radius": frac_str(rad7),
                "Y_scale": Y_scale7,
                "Y_int": Y7_int,
            },
            "frame0_krawczyk": {
                "anchor": [a0, b0],
                "moving_vertices": mov13,
                "equations": eqs23,
                "center": [frac_str(v) for v in c23],
                "radius": frac_str(rad23),
                "Y_scale": Y_scale23,
                "Y_int": Y23_int,
            },
            "kronecker_rur_witness": rur13,
        }
        theorem = (
            "D(13) = sqrt(z_13*) and h(13) = 1 where z_13* is the unique root in [z_lo, z_hi] "
            "of monic irreducible degree-18 P_13(z) (7x7 Eisenstein + 23x23 Frame-0 Krawczyk + Kronecker RUR + V_4 4x9)"
        )

    local_frames = solve_lemma31_weights_via_cpp(n, unit_edges, diam_edges, Q_frames_mid, R_f)

    header_payload = {
        "schema": "erdos103_spec008_exact_certificate_v1",
        "theorem": theorem,
        "n": n,
        "k_free": n - 2,
        "core_algebra": core_algebra,
        "local_frames": local_frames,
    }
    hdr_path = SCRATCH_DIR / f"header_n{n}.json"
    hdr_path.write_text(json.dumps(header_payload, separators=(",", ":"), allow_nan=False), encoding="utf-8")
    return hdr_path


# ---------------------------------------------------------------------------
# 2. Standalone `wait4` Peak RSS (< 50 MiB) & UBSan Zero-Diagnostic Verifier Runner
# ---------------------------------------------------------------------------

def run_standalone_cpp_verify_wait4(
    bin_path: Path, build_label: str, cert_path: Path, threads: int, stats_out: Path
) -> dict[str, Any]:
    is_darwin = sys.platform == "darwin"
    r_fd, w_fd = os.pipe()
    e_r_fd, e_w_fd = os.pipe()
    argv = [str(bin_path), "verify", str(cert_path), str(threads), "--json-out", str(stats_out)]
    t0 = time.perf_counter()
    pid = os.fork()
    if pid == 0:
        os.close(r_fd)
        os.close(e_r_fd)
        os.dup2(w_fd, 1)
        os.dup2(e_w_fd, 2)
        os.close(w_fd)
        os.close(e_w_fd)
        os.execv(str(bin_path), argv)

    os.close(w_fd)
    os.close(e_w_fd)
    out_chunks: list[bytes] = []
    err_chunks: list[bytes] = []
    while True:
        d = os.read(r_fd, 4096)
        if not d:
            break
        out_chunks.append(d)
    while True:
        d = os.read(e_r_fd, 4096)
        if not d:
            break
        err_chunks.append(d)
    os.close(r_fd)
    os.close(e_r_fd)
    _, status, rusage = os.wait4(pid, 0)
    wall_sec = round(time.perf_counter() - t0, 4)

    stdout_txt = b"".join(out_chunks).decode("utf-8", errors="replace").strip()
    stderr_txt = b"".join(err_chunks).decode("utf-8", errors="replace").strip()
    _require(
        os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0 and stdout_txt == "PASS",
        f"Standalone {build_label} ({threads}t) failed: status={status}, stdout={stdout_txt!r}, stderr={stderr_txt!r}",
    )
    _require(
        stderr_txt == "" and "runtime error:" not in stderr_txt,
        f"Standalone {build_label} ({threads}t) emitted diagnostics on stderr: {stderr_txt!r}",
    )

    rss_bytes = int(rusage.ru_maxrss) if is_darwin else int(rusage.ru_maxrss) * 1024
    rss_mib = round(rss_bytes / (1024.0 * 1024.0), 4)
    _require(
        rss_mib < 50.0,
        f"Standalone {build_label} ({threads}t) exceeded 50.0 MiB RSS limit: {rss_mib:.4f} MiB",
    )
    stats = json.loads(stats_out.read_text(encoding="utf-8"))
    return {
        "build": build_label,
        "threads": threads,
        "status": "PASS",
        "ubsan_errors": 0,
        "elapsed_wall_sec": wall_sec,
        "wait4_peak_rss_bytes": rss_bytes,
        "wait4_peak_rss_mib": rss_mib,
        "within_50mib_ceiling": True,
        "stats": stats,
    }


# ---------------------------------------------------------------------------
# 3. Full 8/8 Adversarial Tamper Suite Across All 5 Verifier Modes
# ---------------------------------------------------------------------------

def run_8_tamper_suite_for_size(n: int, cert_gz_path: Path) -> dict[str, Any]:
    base_cert = json.loads(gzip.decompress(cert_gz_path.read_bytes()).decode("utf-8"))
    tamper_dir = SCRATCH_DIR / f"tamper_n{n}"
    tamper_dir.mkdir(parents=True, exist_ok=True)

    nt = base_cert["global_tree"]["nontrivial"]
    sorted_keys = sorted(nt.keys(), key=lambda k: int(k))
    _require(len(sorted_keys) >= 1, f"n={n}: empty nontrivial in certificate")

    first_split_loc: tuple[str, tuple[int, ...]] | None = None
    first_F_loc: tuple[str, tuple[int, ...]] | None = None
    first_L_loc: tuple[str, tuple[int, ...]] | None = None

    def _scan(rk: str, nd: Any, path: tuple[int, ...]) -> None:
        nonlocal first_split_loc, first_F_loc, first_L_loc
        if type(nd) is not list:
            return
        head = nd[0]
        if head == "F":
            if first_F_loc is None:
                first_F_loc = (rk, path)
        elif head == "L":
            if first_L_loc is None:
                first_L_loc = (rk, path)
        elif head != "C":
            if first_split_loc is None:
                first_split_loc = (rk, path)
            _scan(rk, nd[3], path + (3,))
            _scan(rk, nd[4], path + (4,))

    for rk in sorted_keys:
        _scan(rk, nt[rk], ())
        if first_split_loc and first_F_loc and first_L_loc:
            break

    _require(
        first_split_loc is not None and first_F_loc is not None and first_L_loc is not None,
        f"n={n}: failed locating split/F/L nodes for tamper suite",
    )
    assert first_split_loc is not None and first_F_loc is not None and first_L_loc is not None

    def _shallow_clone_with_nt_keys(keys_to_copy: list[str]) -> dict[str, Any]:
        mc = {
            "schema": base_cert["schema"],
            "theorem": base_cert["theorem"],
            "n": base_cert["n"],
            "k_free": base_cert["k_free"],
            "core_algebra": copy.deepcopy(base_cert["core_algebra"]),
            "local_frames": copy.deepcopy(base_cert["local_frames"]),
            "global_tree": dict(base_cert["global_tree"]),
        }
        mc["global_tree"]["counts"] = dict(base_cert["global_tree"]["counts"])
        nt_copy = dict(base_cert["global_tree"]["nontrivial"])
        for k_c in keys_to_copy:
            nt_copy[k_c] = copy.deepcopy(nt_copy[k_c])
        mc["global_tree"]["nontrivial"] = nt_copy
        return mc

    def _get_at(root_nd: Any, path: tuple[int, ...]) -> Any:
        cur = root_nd
        for idx in path:
            cur = cur[idx]
        return cur

    def _count_subtree(nd: Any) -> Counter:
        c: Counter = Counter()
        st = [nd]
        while st:
            x = st.pop()
            if x == 0:
                c["interval"] += 1
            elif type(x) is list:
                if x[0] == "C":
                    c["cone"] += 1
                elif x[0] == "F":
                    c["dual"] += 1
                elif x[0] == "L":
                    c["local"] += 1
                else:
                    c["split"] += 1
                    st.append(x[3])
                    st.append(x[4])
        return c

    mutations: list[tuple[str, str, dict[str, Any]]] = []

    # (1) T1: Deleted nontrivial root (even with header counts adjusted!)
    del_rk = sorted_keys[0]
    mc1 = _shallow_clone_with_nt_keys([])
    sub_c = _count_subtree(mc1["global_tree"]["nontrivial"][del_rk])
    del mc1["global_tree"]["nontrivial"][del_rk]
    mc1["global_tree"]["nontrivial_count"] -= 1
    for ck in ("interval", "cone", "dual", "local", "split"):
        mc1["global_tree"]["counts"][ck] -= sub_c[ck]
    mc1["global_tree"]["counts"]["interval"] += 1
    mc1["global_tree"]["total_leaves"] -= sub_c["split"]
    mutations.append(("T1_deleted_root", f"Delete nontrivial root {del_rk} (with adjusted header counts)", mc1))

    # (2) T2: Weakened L_n -> L_n - 1
    mc2 = _shallow_clone_with_nt_keys([])
    mc2["core_algebra"]["L_n"] -= 1
    mc2["global_tree"]["lower_squared_grid"] -= 1
    mutations.append(("T2_weakened_L_n", "Weaken exact cutoff L_n -> L_n - 1", mc2))

    # (3) T3: Invalid Farkas weight (negate w -> -w or perturb to 0)
    f_rk, f_pth = first_F_loc
    mc3 = _shallow_clone_with_nt_keys([f_rk])
    f_nd = _get_at(mc3["global_tree"]["nontrivial"][f_rk], f_pth)
    f_nd[1][0][1] = -abs(int(f_nd[1][0][1]))
    mutations.append(("T3_invalid_farkas_weight", f"Negate Farkas weight at root {f_rk}", mc3))

    # (4) T4: Corrupted split cover (move split cut outside contracted box to -grid_U - 1)
    sp_rk, sp_pth = first_split_loc
    mc4 = _shallow_clone_with_nt_keys([sp_rk])
    sp_nd = _get_at(mc4["global_tree"]["nontrivial"][sp_rk], sp_pth)
    sp_nd[2] = -int(mc4["global_tree"]["grid_U"]) - 1
    mutations.append(("T4_corrupted_split_cover", f"Corrupt split cut outside box at root {sp_rk}", mc4))

    # (5) T5: Out-of-ball local leaf (flip sx -> 1 - sx on valid local leaf while keeping valid bijection pi)
    l_rk, l_pth = first_L_loc
    mc5 = _shallow_clone_with_nt_keys([l_rk])
    l_nd5 = _get_at(mc5["global_tree"]["nontrivial"][l_rk], l_pth)
    l_nd5[1][1] = 1 - int(l_nd5[1][1])
    mutations.append(("T5_out_of_ball_local_leaf", f"Flip V_4 sx orientation on local leaf at root {l_rk}", mc5))

    # (6) T6: Invalid pi non-bijection (duplicate pi[0] into pi[1])
    mc6 = _shallow_clone_with_nt_keys([l_rk])
    l_nd6 = _get_at(mc6["global_tree"]["nontrivial"][l_rk], l_pth)
    l_nd6[2][1] = int(l_nd6[2][0])
    mutations.append(("T6_invalid_pi_non_bijection", f"Duplicate pi[0] into pi[1] at root {l_rk}", mc6))

    # (7) T7: 2^32-wrapped slot/perm label (pi[0] + 4294967296)
    mc7 = _shallow_clone_with_nt_keys([l_rk])
    l_nd7 = _get_at(mc7["global_tree"]["nontrivial"][l_rk], l_pth)
    orig_pi0 = int(l_nd7[2][0])
    wrapped_pi0 = orig_pi0 + (1 << 32)
    l_nd7[2][0] = wrapped_pi0
    mutations.append(
        ("T7_2pow32_wrapped_slot_label", f"Wrap local perm pi[0] {orig_pi0} -> {wrapped_pi0} (+2^32)", mc7)
    )

    # (8) T8: Tampered Lemma 3.1 weight row (zero out weights[0] on frame 0 so E_v = 1 >= 1)
    mc8 = _shallow_clone_with_nt_keys([])
    mc8["local_frames"][0]["weights"][0] = [0] * len(mc8["local_frames"][0]["weights"][0])
    mutations.append(("T8_tampered_lemma31_weight", "Zero out Lemma 3.1 weight row 0 on frame 0", mc8))

    verifiers = [
        ("python_stdlib", [sys.executable, "-B", "-I", "-S", str(VERIFY_PY)]),
        ("cpp_o3_1t", [str(ENGINE_O3_BIN), "verify"]),
        ("cpp_o3_18t", [str(ENGINE_O3_BIN), "verify"]),
        ("cpp_ubsan_1t", [str(ENGINE_UBSAN_BIN), "verify"]),
        ("cpp_ubsan_18t", [str(ENGINE_UBSAN_BIN), "verify"]),
    ]

    results: list[dict[str, Any]] = []
    t_suite0 = time.perf_counter()

    for tid, desc, mutated_obj in mutations:
        t_path = tamper_dir / f"{tid}.json.gz"
        with gzip.open(t_path, "wb", compresslevel=1) as gf:
            gf.write(json.dumps(mutated_obj, separators=(",", ":"), allow_nan=False).encode("utf-8"))

        per_verifier: dict[str, Any] = {}
        try:
            for v_name, base_cmd in verifiers:
                cmd = list(base_cmd) + [str(t_path)]
                if v_name.endswith("_1t"):
                    cmd.append("1")
                elif v_name.endswith("_18t"):
                    cmd.append("18")
                proc = subprocess.run(cmd, capture_output=True, text=True)
                err_line = proc.stderr.strip().splitlines()[0] if proc.stderr.strip() else ""
                _require(
                    proc.returncode != 0 and "REJECT:" in proc.stderr and "runtime error:" not in proc.stderr,
                    f"n={n} tamper {tid} NOT cleanly rejected by {v_name}! "
                    f"(rc={proc.returncode}, stdout={proc.stdout!r}, stderr={proc.stderr!r})",
                )
                per_verifier[v_name] = {
                    "rejected": True,
                    "returncode": proc.returncode,
                    "ubsan_clean": "runtime error:" not in proc.stderr,
                    "reason": err_line,
                }
        finally:
            t_path.unlink(missing_ok=True)

        results.append(
            {
                "tamper_id": tid,
                "description": desc,
                "all_5_modes_rejected": True,
                "verifiers": per_verifier,
            }
        )

    return {
        "mutations_tested": len(results),
        "mutations_rejected_all_modes": len(results),
        "total_verifier_runs": len(results) * len(verifiers),
        "elapsed_sec": round(time.perf_counter() - t_suite0, 4),
        "cases": results,
    }


# ---------------------------------------------------------------------------
# 4. End-to-End Per-Size Execution & Parity Verification
# ---------------------------------------------------------------------------

def certify_one_size(huang_data: dict[str, Any], gate0_data: dict[str, Any], n: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    print(f"\n[Spec 008 n={n}] Step 1/4: Building exact Lock 3 & Lock 4 header...", flush=True)
    hdr_path = build_header_for_size(huang_data, gate0_data, n)
    hdr_sec = round(time.perf_counter() - t0, 4)

    out_dir = REPO_ROOT / "proofs" / f"n{n}_exact"
    out_dir.mkdir(parents=True, exist_ok=True)
    cert_gz_path = out_dir / f"n{n}_certificate.json.gz"
    receipt_path = out_dir / f"n{n}_verification_receipt.json"
    gen_sum_path = SCRATCH_DIR / f"gen_summary_n{n}.json"

    print(f"[Spec 008 n={n}] Step 2/4: Generating exact B&B certificate on 18 cores...", flush=True)
    gen_proc = subprocess.run(
        [
            str(ENGINE_O3_BIN),
            "generate",
            "--header",
            str(hdr_path),
            "--out",
            str(cert_gz_path),
            "--summary-out",
            str(gen_sum_path),
            "--threads",
            "18",
            "--b-cap",
            "5000000",
            "--max-total-leaves",
            "5000000",
            "--max-wall-sec",
            "900",
        ]
    )
    gen_summary = json.loads(gen_sum_path.read_text(encoding="utf-8"))
    if n == 13 and gen_proc.returncode == 3 and gen_summary.get("status") == "DEFERRED":
        cert_gz_path.unlink(missing_ok=True)
        print(f"[Spec 008 n=13] Cleanly marked DEFERRED [U]: {gen_summary}", flush=True)
        return {
            "n": 13,
            "status": "DEFERRED [U]",
            "generation": gen_summary,
        }
    _require(gen_proc.returncode == 0 and gen_summary["status"] == "CLOSED", f"n={n}: generation failed: {gen_summary}")
    _require(
        gen_summary["n_capped_roots"] == 0
        and gen_summary["n_unresolved_unit_boxes"] == 0
        and gen_summary["huang_non_exclusion"]["false_exclusions"] == 0,
        f"n={n}: generator closure/non-exclusion gate failed: {gen_summary}",
    )

    cert_gz_bytes = cert_gz_path.stat().st_size
    cert_gz_mib = round(cert_gz_bytes / (1024.0 * 1024.0), 4)
    cert_gz_sha = sha256_file(cert_gz_path)
    _require(cert_gz_mib < 50.0, f"n={n}: compressed certificate size {cert_gz_mib} MiB >= 50 MiB")

    print(
        f"  -> Generated {cert_gz_path.name} ({cert_gz_mib:.3f} MiB, leaves={gen_summary['total_leaves']:,}, "
        f"splits={gen_summary['total_splits']:,}, depth={gen_summary['max_depth']}) in "
        f"{gen_summary['timings_sec']['total_generate_wall_sec']:.3f}s",
        flush=True,
    )

    print(f"[Spec 008 n={n}] Step 3/4: Running 4x standalone C++ wait4 RSS/UBSan replays + Python stdlib replay...", flush=True)
    cpp_runs: dict[str, Any] = {}
    for b_label, b_bin in (("o3", ENGINE_O3_BIN), ("ubsan", ENGINE_UBSAN_BIN)):
        for th in (1, 18):
            key = f"{b_label}_{th}t"
            st_p = SCRATCH_DIR / f"verify_{key}_n{n}.json"
            res = run_standalone_cpp_verify_wait4(b_bin, b_label, cert_gz_path, th, st_p)
            cpp_runs[key] = res
            print(
                f"  -> C++ {key:9s}: PASS in {res['elapsed_wall_sec']:.3f}s, "
                f"wait4 peak RSS = {res['wait4_peak_rss_mib']:.3f} MiB (< 50.0 MiB), UBSan errors = 0",
                flush=True,
            )

    t_py0 = time.perf_counter()
    py_proc = subprocess.run(
        [sys.executable, "-B", "-I", "-S", str(VERIFY_PY), str(cert_gz_path), "--receipt", str(receipt_path)],
        capture_output=True,
        text=True,
    )
    py_sec = round(time.perf_counter() - t_py0, 4)
    _require(
        py_proc.returncode == 0 and py_proc.stdout.strip() == "PASS" and py_proc.stderr.strip() == "",
        f"n={n}: pure-Python verify_exact_cert.py failed: rc={py_proc.returncode}, out={py_proc.stdout!r}, err={py_proc.stderr!r}",
    )
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    receipt_sha = sha256_file(receipt_path)
    print(f"  -> Python -B -I -S: PASS in {py_sec:.3f}s -> wrote {receipt_path.name}", flush=True)

    # Verify exact tol = 0 count parity across generator, Python stdlib verifier, and all 4 C++ modes!
    gp_py = receipt["global_proof"]
    py_local_list = [int(gp_py["local_leaves_by_frame"][str(fi)]) for fi in range(len(receipt["frame_radii_R_f"]))]

    for mode_k, c_run in cpp_runs.items():
        cs = c_run["stats"]
        _require(
            cs["total_cliques"] == gp_py["total_cliques"] == gen_summary["total_cliques"]
            and cs["v4_canonical_cliques"] == gp_py["v4_canonical_cliques"] == gen_summary["v4_canonical_cliques"]
            and cs["roots"] == gp_py["roots"] == gen_summary["roots"]
            and cs["nontrivial_count"] == gp_py["nontrivial_count"] == gen_summary["nontrivial_count"]
            and cs["total_leaves"] == gp_py["total_leaves"] == gen_summary["total_leaves"]
            and cs["depth"] == gp_py["depth"] == gen_summary["max_depth"]
            and cs["counts"] == gp_py["counts"] == gen_summary["counts"]
            and cs["local_leaves_by_frame"] == py_local_list == gen_summary["local_leaves_by_frame"],
            f"n={n}: parity mismatch between {mode_k}, Python, and generator!",
        )

    print(f"[Spec 008 n={n}] Step 4/4: Running 8/8 adversarial tamper suite across all 5 verifier modes (40 runs)...", flush=True)
    tamper_res = run_8_tamper_suite_for_size(n, cert_gz_path)
    print(
        f"  -> 8/8 tampers rejected across ALL 5 modes ({tamper_res['total_verifier_runs']}/40 rejections) "
        f"in {tamper_res['elapsed_sec']:.2f}s",
        flush=True,
    )

    verify_no_binaries_in_tracked_dirs()
    return {
        "n": n,
        "status": "PASS",
        "certificate_relpath": f"proofs/n{n}_exact/n{n}_certificate.json.gz",
        "receipt_relpath": f"proofs/n{n}_exact/n{n}_verification_receipt.json",
        "certificate_gz_bytes": cert_gz_bytes,
        "certificate_gz_mib": cert_gz_mib,
        "certificate_gz_sha256": cert_gz_sha,
        "certificate_raw_sha256": receipt["certificate_raw_sha256"],
        "receipt_sha256": receipt_sha,
        "header_build_sec": hdr_sec,
        "L_n": receipt["L_n"],
        "grid_U": receipt["grid_U"],
        "min_active_degree": receipt["min_active_degree"],
        "k3_unit_triangles": receipt["k3_unit_triangles"],
        "frame_radii_R_f": receipt["frame_radii_R_f"],
        "generation": gen_summary,
        "python_stdlib_verifier": {
            "command": f"python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py proofs/n{n}_exact/n{n}_certificate.json.gz",
            "status": "PASS",
            "elapsed_sec": py_sec,
        },
        "cpp_streaming_verifiers": {
            k: {
                "build": v["build"],
                "threads": v["threads"],
                "status": v["status"],
                "ubsan_errors": v["ubsan_errors"],
                "elapsed_wall_sec": v["elapsed_wall_sec"],
                "wait4_peak_rss_bytes": v["wait4_peak_rss_bytes"],
                "wait4_peak_rss_mib": v["wait4_peak_rss_mib"],
                "within_50mib_ceiling": v["within_50mib_ceiling"],
            }
            for k, v in cpp_runs.items()
        },
        "exact_dual_parity_tol_0": True,
        "tamper_suite_8_of_8": tamper_res,
        "total_size_wall_sec": round(time.perf_counter() - t0, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Spec 008 Exact Certification Build & Audit Driver")
    parser.add_argument(
        "--sizes",
        default="12,10,13",
        help="Comma-separated target sizes (default: strict Spec 008 order 12,10,13)",
    )
    args = parser.parse_args()
    sizes = [int(x.strip()) for x in args.sizes.split(",") if x.strip()]
    for sz in sizes:
        _require(sz in (12, 10, 13), f"Unsupported size {sz}")

    t_all = time.perf_counter()
    huang_sha = sha256_file(HUANG_JSON_PATH)
    _require(huang_sha == EXPECTED_HUANG_SHA256, f"Huang JSON SHA-256 mismatch: {huang_sha}")
    huang_data = json.loads(HUANG_JSON_PATH.read_text(encoding="utf-8"))
    gate0_data = json.loads(GATE0_JSON_PATH.read_text(encoding="utf-8"))

    print("[Spec 008] Compiling cert_engine (-O3 and UBSan) into scratch/cert_n12_n10_n13/...", flush=True)
    compile_info = compile_cert_engine_binaries()
    print(
        f"  -> Compiled -O3 in {compile_info['compile_o3_sec']:.2f}s, "
        f"UBSan in {compile_info['compile_ubsan_sec']:.2f}s",
        flush=True,
    )

    per_size_results: dict[str, Any] = {}
    for n in sizes:
        per_size_results[f"n{n}"] = certify_one_size(huang_data, gate0_data, n)

    summary = {
        "schema": "project103.gpu_certified.phase1.spec008_n12_n10_n13_certification_summary.v1",
        "spec": "research/specs/008-cpu-direct-n12-n10-n13-exact-certification.spec.md",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "compute_envelope": "Local 18-core Apple M5 Pro CPU (0.0 Colab GPU CUs)",
        "colab_cu_spent": 0.0,
        "execution_order": sizes,
        "readonly_input_sha256": {
            "huang_zenodo_v1_ppl083_results": huang_sha,
            "gate0_n12_n10_n13_feasibility": sha256_file(GATE0_JSON_PATH),
        },
        "cpp_compilation": compile_info,
        "per_size": per_size_results,
        "total_driver_wall_sec": round(time.perf_counter() - t_all, 4),
    }

    SUMMARY_OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    SUMMARY_OUT_PATH.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    verify_no_binaries_in_tracked_dirs()
    print(f"\n[Spec 008] ALL REQUESTED SIZES COMPLETED in {summary['total_driver_wall_sec']:.2f}s!", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
