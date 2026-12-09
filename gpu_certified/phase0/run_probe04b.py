#!/usr/bin/env python3
"""
Orchestrator for Phase 0 / Probe 0.4b (`Benchmark 2b-ii`: Equal-Work `Kernel G1`
`n = 13` Shootout on `4x9`, `5x8`, and `4x10` grids, `Gate P0-3A`).

Supports:
  - `--backend cpu`  : Compiles `probe04b_kernel_g1.cpp` into gitignored
                       `scratch/phase0_gpu/`, runs 100k+ 128-bit unit tests,
                       verifies exact `L_13` & 72-placement Huang `n = 13`
                       non-exclusion soundness, and runs `R_rep = 5` (+1 warmup)
                       18-core OpenMP C++20 equal-work & bitboard clique-DFS
                       benchmarks.
  - `--backend cuda` : Compiles `probe04b_kernel_g1.cu` with `nvcc -O3 -std=c++17`
                       into `scratch/phase0_gpu/`, runs `R_rep = 5` (+1 warmup)
                       end-to-end GPU + Layer-1 CPU witness replay (`T_GPU_e2e`),
                       verifies exact count parity (`tol = 0`) against the 18-core
                       Apple M5 Pro CPU baseline, and evaluates `Gate P0-3A`.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time
from typing import Any

SCHEMA_VERSION = "project103.gpu_certified.probe04b.v1"
EXPECTED_HUANG_RESULTS_SHA256 = (
    "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"
)

# Exact rational Krawczyk bracket for n = 13 from Huang (2026) Zenodo v1 (`ppl083_results.json`):
# center[-1] = 99300357887730309050644953808958608283421 / 10^40, radius = 1 / 10^28
HUANG_Z13_LO = Fraction(
    99300357887730309050644953807958608283421,
    10_000_000_000_000_000_000_000_000_000_000_000_000_000,
)
HUANG_Z13_HI = Fraction(
    99300357887730309050644953809958608283421,
    10_000_000_000_000_000_000_000_000_000_000_000_000_000,
)

LOCKED_GRIDS = {
    "4x9": {
        "grid_index": 0,
        "grid_id": "n13_4x9_ymax_7_8",
        "nx": 4,
        "ny": 9,
        "U": 9 * (1 << 25),
        "L_13": 9184044689683951,
        "valid_cells": 30,
        "incompat_pairs": 30,
        "comb_m_11": 54627300,
        "stride": 27,
    },
    "5x8": {
        "grid_index": 1,
        "grid_id": "n13_5x8_ymax_7_8",
        "nx": 5,
        "ny": 8,
        "U": 5 * (1 << 25),
        "L_13": 2834581694346898,
        "valid_cells": 32,
        "incompat_pairs": 41,
        "comb_m_11": 129024480,
        "stride": 64,
    },
    "4x10": {
        "grid_index": 2,
        "grid_id": "n13_4x10_ymax_7_8",
        "nx": 4,
        "ny": 10,
        "U": 5 * (1 << 25),
        "L_13": 2834581694346898,
        "valid_cells": 32,
        "incompat_pairs": 56,
        "comb_m_11": 129024480,
        "stride": 64,
    },
}


class VerificationError(RuntimeError):
    """Raised when any exact arithmetic, witness, or parity invariant fails."""


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd_capture(cmd: list[str]) -> str | None:
    if not cmd or shutil.which(cmd[0]) is None:
        return None
    try:
        return subprocess.check_output(cmd, stderr=subprocess.DEVNULL, text=True, timeout=10.0).strip()
    except Exception:
        return None


# ---------------------------------------------------------------------------
# 1. Exact Rational L_13 & Huang n = 13 72-Placement Non-Exclusion Check
# ---------------------------------------------------------------------------

def _iv_sqrt_outward(lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    _require(lo >= 0 and lo <= hi, "invalid interval for sqrt")
    scale = 1 << 160
    s2 = scale * scale
    a = math.isqrt((lo.numerator * s2) // lo.denominator)
    b_num = hi.numerator * s2
    b = math.isqrt(b_num // hi.denominator)
    if b * b * hi.denominator < b_num:
        b += 1
    return Fraction(a, scale), Fraction(b, scale)


def _iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def _iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def _iv_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def _iv_div(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    _require(b[0] > 0 or b[1] < 0, "interval division across zero")
    return _iv_mul(a, (Fraction(1, 1) / b[1], Fraction(1, 1) / b[0]))


def _gap_int(a: tuple[int, int], b: tuple[int, int]) -> int:
    return max(0, a[0] - b[1], b[0] - a[1])


def _reach_int(a: tuple[int, int], b: tuple[int, int]) -> int:
    return max(a[1] - b[0], b[1] - a[0])


def _ceil_isqrt(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1


def _propagate_2sweeps_py(
    pts_in: list[tuple[tuple[int, int], tuple[int, int]]], lo: int, hi: int
) -> bool:
    """Returns True if pruned in 2 sweeps, False if survived."""
    pts = [[list(p[0]), list(p[1])] for p in pts_in]
    for _ in range(2):
        changed = False
        for i in range(1, 13):
            for j in range(i):
                nx = _gap_int((pts[i][0][0], pts[i][0][1]), (pts[j][0][0], pts[j][0][1]))
                ny = _gap_int((pts[i][1][0], pts[i][1][1]), (pts[j][1][0], pts[j][1][1]))
                if nx * nx + ny * ny > hi:
                    return True
                fx = _reach_int((pts[i][0][0], pts[i][0][1]), (pts[j][0][0], pts[j][0][1]))
                fy = _reach_int((pts[i][1][0], pts[i][1][1]), (pts[j][1][0], pts[j][1][1]))
                if fx * fx + fy * fy < lo:
                    return True
                for tgt, oth, ax in ((i, j, 0), (i, j, 1), (j, i, 0), (j, i, 1)):
                    oax = 1 - ax
                    min_o = _gap_int(
                        (pts[tgt][oax][0], pts[tgt][oax][1]),
                        (pts[oth][oax][0], pts[oth][oax][1]),
                    )
                    rem_hi = hi - min_o * min_o
                    if rem_hi < 0:
                        return True
                    up = _ceil_isqrt(rem_hi)
                    a0, b0 = pts[tgt][ax]
                    c0, d0 = pts[oth][ax]
                    u1 = max(a0, c0 - up)
                    v1 = min(b0, d0 + up)
                    if u1 != a0 or v1 != b0:
                        pts[tgt][ax] = [u1, v1]
                        changed = True
                        if u1 > v1:
                            return True
                    max_o = _reach_int(
                        (pts[tgt][oax][0], pts[tgt][oax][1]),
                        (pts[oth][oax][0], pts[oth][oax][1]),
                    )
                    z = lo - max_o * max_o
                    if z > 0:
                        lo_k = math.isqrt(z)
                        a2, b2 = pts[tgt][ax]
                        u2, v2 = a2, b2
                        if b2 - c0 < lo_k and d0 - lo_k < v2:
                            v2 = d0 - lo_k
                        if d0 - a2 < lo_k and c0 + lo_k > u2:
                            u2 = c0 + lo_k
                        if u2 != a2 or v2 != b2:
                            pts[tgt][ax] = [u2, v2]
                            changed = True
                            if u2 > v2:
                                return True
        if not changed:
            break
    return False


def verify_exact_l13_and_non_exclusion(repo_root: Path) -> dict[str, Any]:
    """
    Verifies exact `L_13 = floor(U^2 / U_{13}^2)` for all 3 grids against the exact
    rational Krawczyk bracket, and (when `papers_local/huang_2026/zenodo_v1/ppl083_results.json`
    is present) independently verifies Krawczyk contraction + 0 false exclusions across all
    24 V_4-reflected diameter-anchor placements of Huang's n = 13 witness on all 3 grids (72/72).
    """
    for gname, gmeta in LOCKED_GRIDS.items():
        u2 = gmeta["U"] * gmeta["U"]
        l13 = gmeta["L_13"]
        _require(
            l13 * HUANG_Z13_HI <= u2 < (l13 + 1) * HUANG_Z13_LO,
            f"Exact L_13 bracket failed for {gname}",
        )

    huang_path = repo_root / "papers_local" / "huang_2026" / "zenodo_v1" / "ppl083_results.json"
    if not huang_path.exists():
        return {
            "ppl083_results_present": False,
            "ppl083_sha256_verified": None,
            "l13_exact_bracket_verified": True,
            "huang_n13_non_exclusion_tested_placements": None,
            "huang_n13_false_exclusions": None,
        }

    actual_sha = sha256_file(huang_path)
    _require(
        actual_sha == EXPECTED_HUANG_RESULTS_SHA256,
        f"ppl083_results.json SHA-256 mismatch: {actual_sha}",
    )
    raw_data = json.loads(huang_path.read_text(encoding="utf-8"))
    c13 = next(item for item in raw_data["packings"] if item["n"] == 13)
    center = [Fraction(s) for s in c13["center"]]
    rad = Fraction(c13["radius"])
    z_lo = center[-1] - rad
    z_hi = center[-1] + rad
    _require(z_lo == HUANG_Z13_LO and z_hi == HUANG_Z13_HI, "Embedded Z13 bracket mismatch")

    # Reconstruct exact outward Cartesian interval boxes for all 13 points in triangle basis:
    # cart = (u + v/2, v * sqrt(3)/2)
    forms = [[Fraction(v) for v in row] for row in c13["forms"]]
    xs = [(v - rad, v + rad) for v in center]
    z_iv = xs[-1]
    uv_ivs: list[tuple[Fraction, Fraction]] = []
    for f in forms:
        acc = (f[0], f[0])
        for coeff, x_iv in zip(f[1:], xs[:-1]):
            acc = _iv_add(acc, _iv_mul((coeff, coeff), x_iv))
        uv_ivs.append(acc)

    rt3_iv = _iv_sqrt_outward(Fraction(3), Fraction(3))
    half = (Fraction(1, 2), Fraction(1, 2))
    cart_pts: list[tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]] = []
    for idx in range(13):
        u_iv = uv_ivs[2 * idx]
        v_iv = uv_ivs[2 * idx + 1]
        cx = _iv_add(u_iv, _iv_mul(v_iv, half))
        cy = _iv_mul(_iv_mul(v_iv, rt3_iv), half)
        cart_pts.append((cx, cy))

    diam_edges = [(e[0], e[1]) for e in c13["edges"] if e[2] == 2]
    _require(len(diam_edges) == 6, "Expected 6 active diameter edges for Huang n=13")

    tested_placements = 0
    false_excl = 0

    for gname, gmeta in LOCKED_GRIDS.items():
        nx, ny, U_val, L13 = gmeta["nx"], gmeta["ny"], gmeta["U"], gmeta["L_13"]
        U2 = U_val * U_val
        dx = U_val // nx
        dy = (7 * U_val) // (4 * ny)
        ymax = (7 * U_val) // 8
        ends = [((0, 0), (0, 0)), ((U_val, U_val), (0, 0))]
        cells = [
            ((ix * dx, (ix + 1) * dx), (-ymax + iy * dy, -ymax + (iy + 1) * dy))
            for ix in range(nx)
            for iy in range(ny)
        ]
        pool = [
            cid
            for cid, cb in enumerate(cells)
            if all(
                _gap_int(cb[0], e[0]) ** 2 + _gap_int(cb[1], e[1]) ** 2 <= U2
                and _reach_int(cb[0], e[0]) ** 2 + _reach_int(cb[1], e[1]) ** 2 >= L13
                for e in ends
            )
        ]
        m = len(pool)
        compat = [0] * m
        for a in range(m):
            for b in range(a + 1, m):
                ca, cb = cells[pool[a]], cells[pool[b]]
                if (
                    _gap_int(ca[0], cb[0]) ** 2 + _gap_int(ca[1], cb[1]) ** 2 <= U2
                    and _reach_int(ca[0], cb[0]) ** 2 + _reach_int(ca[1], cb[1]) ** 2 >= L13
                ):
                    compat[a] |= 1 << b
                    compat[b] |= 1 << a

        for ea, eb in diam_edges:
            for anchor_a, anchor_b in ((ea, eb), (eb, ea)):
                vx = _iv_sub(cart_pts[anchor_b][0], cart_pts[anchor_a][0])
                vy = _iv_sub(cart_pts[anchor_b][1], cart_pts[anchor_a][1])
                for y_sign in (1, -1):
                    tested_placements += 1
                    free_pool_hits: list[int] = []
                    for p_idx in range(13):
                        if p_idx in (anchor_a, anchor_b):
                            continue
                        dx_iv = _iv_sub(cart_pts[p_idx][0], cart_pts[anchor_a][0])
                        dy_iv = _iv_sub(cart_pts[p_idx][1], cart_pts[anchor_a][1])
                        norm_x = _iv_div(
                            _iv_add(_iv_mul(dx_iv, vx), _iv_mul(dy_iv, vy)), z_iv
                        )
                        norm_y = _iv_div(
                            _iv_sub(_iv_mul(dy_iv, vx), _iv_mul(dx_iv, vy)), z_iv
                        )
                        if y_sign == -1:
                            norm_y = (-norm_y[1], -norm_y[0])
                        sx_lo = math.floor(norm_x[0] * U_val)
                        sx_hi = math.ceil(norm_x[1] * U_val)
                        sy_lo = math.floor(norm_y[0] * U_val)
                        sy_hi = math.ceil(norm_y[1] * U_val)

                        # Find containing valid pool cell(s)
                        hit = [
                            p_pos
                            for p_pos in range(m)
                            if cells[pool[p_pos]][0][0] <= sx_hi
                            and sx_lo <= cells[pool[p_pos]][0][1]
                            and cells[pool[p_pos]][1][0] <= sy_hi
                            and sy_lo <= cells[pool[p_pos]][1][1]
                        ]
                        _require(len(hit) >= 1, f"True point {p_idx} missed valid pool on {gname}")
                        free_pool_hits.append(hit[0])

                    _require(
                        len(set(free_pool_hits)) == 11,
                        f"True points collided in same cell on {gname}",
                    )
                    tup = sorted(free_pool_hits)
                    # Check Pass 0 does not exclude
                    p0_excl = any(
                        not ((compat[tup[a]] >> tup[b]) & 1)
                        for a in range(11)
                        for b in range(a + 1, 11)
                    )
                    # Check Passes 1-2 do not exclude
                    box13 = list(ends) + [cells[pool[v]] for v in tup]
                    p12_excl = _propagate_2sweeps_py(box13, L13, U2)
                    if p0_excl or p12_excl:
                        false_excl += 1

    _require(false_excl == 0, f"Detected {false_excl} false exclusions on Huang n=13 frames!")
    return {
        "ppl083_results_present": True,
        "ppl083_sha256_verified": actual_sha,
        "l13_exact_bracket_verified": True,
        "huang_n13_non_exclusion_tested_placements": tested_placements,
        "huang_n13_false_exclusions": false_excl,
    }


# ---------------------------------------------------------------------------
# 2. Build & Run CPU / CUDA Backends in `scratch/phase0_gpu/`
# ---------------------------------------------------------------------------

def compile_cpu_binary(repo_root: Path, scratch_dir: Path) -> tuple[Path, list[str]]:
    scratch_dir.mkdir(parents=True, exist_ok=True)
    src = repo_root / "gpu_certified" / "phase0" / "probe04b_kernel_g1.cpp"
    out_bin = scratch_dir / "probe04b_kernel_g1_cpu"

    if platform.system() == "Darwin":
        cxx = shutil.which("clang++") or shutil.which("g++")
    else:
        cxx = shutil.which("g++") or shutil.which("clang++")
    _require(cxx is not None, "No C++20 compiler (clang++ or g++) found on PATH")
    assert cxx is not None

    cmd = [cxx, "-O3", "-std=c++20", "-Wall", "-Wextra"]
    if platform.system() == "Darwin":
        cmd.append("-mcpu=native")
        omp_inc = Path("/opt/homebrew/opt/libomp/include")
        omp_lib = Path("/opt/homebrew/opt/libomp/lib")
        if omp_inc.exists() and omp_lib.exists():
            cmd.extend([
                "-Xpreprocessor",
                "-fopenmp",
                f"-I{omp_inc}",
                f"-L{omp_lib}",
                f"-Wl,-rpath,{omp_lib}",
                "-lomp",
            ])
    else:
        cmd.extend(["-march=native", "-fopenmp"])

    cmd.extend([str(src), "-o", str(out_bin)])
    subprocess.run(cmd, check=True)
    return out_bin, cmd


def detect_nvcc_arch_flag() -> str:
    cap = run_cmd_capture(["nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader"])
    if cap:
        first = cap.splitlines()[0].strip()
        parts = first.split(".")
        if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit():
            return f"-arch=sm_{parts[0]}{parts[1]}"
    return "-arch=native"


def compile_cuda_binary(repo_root: Path, scratch_dir: Path) -> tuple[Path, list[str]]:
    scratch_dir.mkdir(parents=True, exist_ok=True)
    nvcc = shutil.which("nvcc")
    _require(nvcc is not None, "nvcc compiler not found on PATH for --backend cuda")
    assert nvcc is not None

    src = repo_root / "gpu_certified" / "phase0" / "probe04b_kernel_g1.cu"
    out_bin = scratch_dir / "probe04b_kernel_g1_cuda"
    arch_flag = detect_nvcc_arch_flag()
    cmd = [
        nvcc,
        "-O3",
        "-std=c++17",
        arch_flag,
        "-Xcompiler",
        "-fopenmp",
        str(src),
        "-o",
        str(out_bin),
    ]
    subprocess.run(cmd, check=True)
    return out_bin, cmd


def evaluate_gate_p0_3a(
    grids_report: dict[str, Any],
    estimated_cu: float | None,
    gpu_benchmark_wall_sec: float | None = None,
    max_cu: float = 2.0,
    max_wall_sec: float = 1800.0,
    budget_cap_triggered: bool = False,
) -> dict[str, Any]:
    """
    Evaluates Gate P0-3A strictly top-to-bottom per Spec 007 v11 §4 (Global Rule 0 + P0-3A):
      Priority 1 (Rule 0): budget_cap_triggered, estimated_cu is None / non-finite / > max_cu (2.0),
                           gpu_benchmark_wall_sec is None / non-finite / > max_wall_sec (1800.0),
                           missing GPU metrics, or n_gpu_claimed_pruned == 0 -> BLOCKED / [U]
      Priority 2: false_exclusions > 0 OR r_rej > 0.05 OR max_grid(R_gpu) < 3.0 -> HARD KILL
      Priority 3: max_grid(R_gpu) >= 5.0 -> PASS (winning grid recorded)
      Priority 4: 3.0 <= max_grid(R_gpu) < 5.0 -> MARGINAL / [U]
    """
    if budget_cap_triggered:
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": "Rule 0 triggered: hard wall-clock or CU budget cap exceeded before completion",
            "winning_grid": None,
            "max_R_gpu_med": None,
            "estimated_cu": estimated_cu,
            "gpu_benchmark_wall_sec": gpu_benchmark_wall_sec,
        }
    if (
        estimated_cu is None
        or isinstance(estimated_cu, bool)
        or not isinstance(estimated_cu, (int, float))
        or not math.isfinite(float(estimated_cu))
        or float(estimated_cu) < 0.0
        or float(estimated_cu) > max_cu
    ):
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": (
                f"Rule 0 triggered: estimated_cu={estimated_cu!r} "
                f"(requires finite 0 <= estimated_cu <= {max_cu})"
            ),
            "winning_grid": None,
            "max_R_gpu_med": None,
            "estimated_cu": estimated_cu,
            "gpu_benchmark_wall_sec": gpu_benchmark_wall_sec,
        }
    if (
        gpu_benchmark_wall_sec is None
        or isinstance(gpu_benchmark_wall_sec, bool)
        or not isinstance(gpu_benchmark_wall_sec, (int, float))
        or not math.isfinite(float(gpu_benchmark_wall_sec))
        or float(gpu_benchmark_wall_sec) <= 0.0
        or float(gpu_benchmark_wall_sec) > max_wall_sec
    ):
        return {
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "reason": (
                f"Rule 0 triggered: gpu_benchmark_wall_sec={gpu_benchmark_wall_sec!r} "
                f"(requires finite 0 < wall <= {max_wall_sec}s)"
            ),
            "winning_grid": None,
            "max_R_gpu_med": None,
            "estimated_cu": estimated_cu,
            "gpu_benchmark_wall_sec": gpu_benchmark_wall_sec,
        }

    r_gpus: dict[str, float] = {}
    max_r_rej = 0.0
    total_false_excl = 0
    for gname in ("4x9", "5x8", "4x10"):
        g = grids_report.get(gname)
        if not isinstance(g, dict):
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0 triggered: missing grid {gname}",
                "winning_grid": None,
                "max_R_gpu_med": None,
                "estimated_cu": estimated_cu,
                "gpu_benchmark_wall_sec": gpu_benchmark_wall_sec,
            }
        claimed = g.get("n_gpu_claimed_pruned")
        rg = g.get("R_gpu_med")
        r_rej_val = g.get("r_rej")
        fe_val = g.get("false_exclusions")
        if (
            not isinstance(claimed, int)
            or isinstance(claimed, bool)
            or claimed <= 0
            or rg is None
            or isinstance(rg, bool)
            or not math.isfinite(float(rg))
            or float(rg) <= 0.0
            or r_rej_val is None
            or isinstance(r_rej_val, bool)
            or not math.isfinite(float(r_rej_val))
            or float(r_rej_val) < 0.0
            or fe_val is None
            or isinstance(fe_val, bool)
            or int(fe_val) < 0
        ):
            return {
                "priority_matched": 1,
                "verdict": "BLOCKED / [U]",
                "reason": f"Rule 0 triggered on grid {gname} (missing/non-finite GPU metrics or zero claimed pruned)",
                "winning_grid": None,
                "max_R_gpu_med": None,
                "estimated_cu": estimated_cu,
                "gpu_benchmark_wall_sec": gpu_benchmark_wall_sec,
            }
        r_gpus[gname] = float(rg)
        max_r_rej = max(max_r_rej, float(r_rej_val))
        total_false_excl += int(fe_val)

    winning_grid = max(r_gpus, key=lambda k: r_gpus[k])
    max_rg = r_gpus[winning_grid]

    if total_false_excl > 0 or max_r_rej > 0.05 or max_rg < 3.0:
        return {
            "priority_matched": 2,
            "verdict": "HARD KILL",
            "reason": (
                f"false_exclusions={total_false_excl}, max_r_rej={max_r_rej:.6f}, "
                f"max_grid(R_gpu)={max_rg:.4f}"
            ),
            "winning_grid": winning_grid,
            "max_R_gpu_med": round(max_rg, 4),
            "estimated_cu": float(estimated_cu),
            "gpu_benchmark_wall_sec": float(gpu_benchmark_wall_sec),
        }
    if max_rg >= 5.0:
        return {
            "priority_matched": 3,
            "verdict": "PASS",
            "reason": (
                f"max_grid(R_gpu)={max_rg:.4f} >= 5.0 on {winning_grid} with 0 false exclusions, "
                f"r_rej={max_r_rej:.6f}, estimated_cu={float(estimated_cu):.6f} <= {max_cu}"
            ),
            "winning_grid": winning_grid,
            "max_R_gpu_med": round(max_rg, 4),
            "estimated_cu": float(estimated_cu),
            "gpu_benchmark_wall_sec": float(gpu_benchmark_wall_sec),
        }
    return {
        "priority_matched": 4,
        "verdict": "MARGINAL / [U]",
        "reason": f"3.0 <= max_grid(R_gpu)={max_rg:.4f} < 5.0 on {winning_grid}",
        "winning_grid": winning_grid,
        "max_R_gpu_med": round(max_rg, 4),
        "estimated_cu": float(estimated_cu),
        "gpu_benchmark_wall_sec": float(gpu_benchmark_wall_sec),
    }


def run_gate_p0_3a_self_test() -> dict[str, Any]:
    """Isolated guard self-test for Spec 007 v11 §4 Gate P0-3A priority order & Rule 0 caps."""
    def _mk_grids(rg_4x9: float = 8.5, r_rej: float = 0.0, false_excl: int = 0) -> dict[str, Any]:
        return {
            "4x9": {
                "n_gpu_claimed_pruned": 1978835,
                "R_gpu_med": rg_4x9,
                "r_rej": r_rej,
                "false_exclusions": false_excl,
            },
            "5x8": {
                "n_gpu_claimed_pruned": 1987603,
                "R_gpu_med": 6.2,
                "r_rej": 0.0,
                "false_exclusions": 0,
            },
            "4x10": {
                "n_gpu_claimed_pruned": 1988130,
                "R_gpu_med": 5.4,
                "r_rej": 0.0,
                "false_exclusions": 0,
            },
        }

    c_null_cu = evaluate_gate_p0_3a(_mk_grids(), estimated_cu=None, gpu_benchmark_wall_sec=10.0)
    _require(c_null_cu["verdict"] == "BLOCKED / [U]" and c_null_cu["priority_matched"] == 1, "null CU must BLOCK")

    c_over_cu = evaluate_gate_p0_3a(_mk_grids(), estimated_cu=3.0, gpu_benchmark_wall_sec=10.0)
    _require(c_over_cu["verdict"] == "BLOCKED / [U]" and c_over_cu["priority_matched"] == 1, "3.0 CU (>2.0) must BLOCK")

    c_over_wall = evaluate_gate_p0_3a(_mk_grids(), estimated_cu=0.5, gpu_benchmark_wall_sec=1800.1)
    _require(c_over_wall["verdict"] == "BLOCKED / [U]" and c_over_wall["priority_matched"] == 1, ">1800s wall must BLOCK")

    c_cap_trig = evaluate_gate_p0_3a(
        _mk_grids(), estimated_cu=0.5, gpu_benchmark_wall_sec=10.0, budget_cap_triggered=True
    )
    _require(c_cap_trig["verdict"] == "BLOCKED / [U]" and c_cap_trig["priority_matched"] == 1, "cap_triggered must BLOCK")

    c_false_excl = evaluate_gate_p0_3a(_mk_grids(false_excl=1), estimated_cu=0.5, gpu_benchmark_wall_sec=10.0)
    _require(c_false_excl["verdict"] == "HARD KILL" and c_false_excl["priority_matched"] == 2, "false_excl>0 must HARD KILL")

    c_r_rej = evaluate_gate_p0_3a(_mk_grids(r_rej=0.0501), estimated_cu=0.5, gpu_benchmark_wall_sec=10.0)
    _require(c_r_rej["verdict"] == "HARD KILL" and c_r_rej["priority_matched"] == 2, "r_rej>0.05 must HARD KILL")

    c_slow = evaluate_gate_p0_3a(
        {"4x9": {**_mk_grids()["4x9"], "R_gpu_med": 2.9}, "5x8": {**_mk_grids()["5x8"], "R_gpu_med": 2.5}, "4x10": {**_mk_grids()["4x10"], "R_gpu_med": 2.1}},
        estimated_cu=0.5,
        gpu_benchmark_wall_sec=10.0,
    )
    _require(c_slow["verdict"] == "HARD KILL" and c_slow["priority_matched"] == 2, "R_gpu<3.0 must HARD KILL")

    c_marg = evaluate_gate_p0_3a(
        {"4x9": {**_mk_grids()["4x9"], "R_gpu_med": 4.2}, "5x8": {**_mk_grids()["5x8"], "R_gpu_med": 3.8}, "4x10": {**_mk_grids()["4x10"], "R_gpu_med": 3.1}},
        estimated_cu=0.5,
        gpu_benchmark_wall_sec=10.0,
    )
    _require(c_marg["verdict"] == "MARGINAL / [U]" and c_marg["priority_matched"] == 4, "3<=R_gpu<5 must be MARGINAL")

    c_pass = evaluate_gate_p0_3a(_mk_grids(rg_4x9=8.5), estimated_cu=2.0, gpu_benchmark_wall_sec=1800.0)
    _require(c_pass["verdict"] == "PASS" and c_pass["priority_matched"] == 3, "valid >=5.0x within 2.0 CU must PASS")

    return {
        "status": "PASS",
        "gate": "Gate P0-3A",
        "checks_passed": 9,
        "cases": {
            "estimated_cu_null": c_null_cu["verdict"],
            "estimated_cu_3_0_gt_2_0": c_over_cu["verdict"],
            "wall_gt_1800s": c_over_wall["verdict"],
            "budget_cap_triggered": c_cap_trig["verdict"],
            "false_exclusions_gt_0": c_false_excl["verdict"],
            "r_rej_gt_0_05": c_r_rej["verdict"],
            "max_r_gpu_lt_3_0": c_slow["verdict"],
            "max_r_gpu_marginal_4_2": c_marg["verdict"],
            "valid_pass_within_2_0_cu": c_pass["verdict"],
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Project 103 Phase 0 / Probe 0.4b Equal-Work Kernel G1 Orchestrator"
    )
    parser.add_argument("--backend", choices=["cpu", "cuda"], default=None)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--threads", type=int, default=None)
    parser.add_argument("--output", type=Path, default=None)
    parser.add_argument("--cpu-baseline-json", type=Path, default=None)
    parser.add_argument("--scratch-dir", type=Path, default=None)
    parser.add_argument("--cu-per-hour", type=float, default=None)
    parser.add_argument("--max-cu", type=float, default=2.0)
    parser.add_argument("--max-wall-sec", type=float, default=1800.0)
    parser.add_argument("--verify-dumped-witnesses", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        st_res = run_gate_p0_3a_self_test()
        print(json.dumps(st_res, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.backend is None:
        parser.error("--backend {cpu,cuda} is required unless --self-test is passed")
    _require(args.reps >= 1, "--reps must be >= 1")
    _require(args.max_cu > 0.0 and math.isfinite(args.max_cu), "--max-cu must be finite > 0")
    _require(args.max_wall_sec > 0.0 and math.isfinite(args.max_wall_sec), "--max-wall-sec must be finite > 0")
    if args.cu_per_hour is not None:
        _require(
            args.cu_per_hour > 0.0 and math.isfinite(args.cu_per_hour),
            "--cu-per-hour must be finite > 0 when provided",
        )
    repo_root = Path(__file__).resolve().parents[2]
    scratch_dir = (
        args.scratch_dir.resolve()
        if args.scratch_dir is not None
        else (repo_root / "scratch" / "phase0_l3_fixes" / "probe04b")
    )
    default_cpu_json = repo_root / "gpu_certified" / "results" / "probe04b_cpu_baseline.json"
    out_path = (
        args.output
        if args.output is not None
        else (
            default_cpu_json
            if args.backend == "cpu"
            else (scratch_dir / "probe04b_cuda_results.json")
        )
    )

    t0 = time.perf_counter()
    started_utc = utc_now_iso()
    git_sha = run_cmd_capture(["git", "-C", str(repo_root), "rev-parse", "HEAD"])
    git_branch = run_cmd_capture(["git", "-C", str(repo_root), "branch", "--show-current"])

    soundness = verify_exact_l13_and_non_exclusion(repo_root)

    if args.backend == "cpu":
        threads = args.threads if args.threads is not None else (os.cpu_count() or 18)
        cpu_bin, compile_cmd = compile_cpu_binary(repo_root, scratch_dir)
        raw_out = subprocess.check_output(
            [str(cpu_bin), "--reps", str(args.reps), "--threads", str(threads)],
            text=True,
        )
        cpp_report = json.loads(raw_out)
        elapsed_wall = time.perf_counter() - t0

        unknown_fields = [
            "gpu_sku",
            "compute_capability",
            "sm_count",
            "vram_gib",
            "gpu_peak_memory_mib",
            "estimated_cu",
        ]
        if not soundness["ppl083_results_present"]:
            unknown_fields.extend([
                "ppl083_sha256_verified",
                "huang_n13_non_exclusion_tested_placements",
                "huang_n13_false_exclusions",
            ])

        final_doc: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "status": "PASS",
            "backend": "cpu",
            "started_at_utc": started_utc,
            "finished_at_utc": utc_now_iso(),
            "elapsed_total_sec": round(elapsed_wall, 4),
            "git_sha": git_sha,
            "git_branch": git_branch,
            "host_telemetry": {
                "os_platform": platform.system(),
                "machine_arch": platform.machine(),
                "cpu_logical_cores": os.cpu_count(),
                "omp_threads": cpp_report["omp_threads"],
                "compiler_flag_summary": [Path(compile_cmd[0]).name, *compile_cmd[1:-3]],
            },
            "gpu_telemetry": {
                "gpu_sku": None,
                "compute_capability": None,
                "sm_count": None,
                "vram_gib": None,
                "gpu_peak_memory_mib": None,
                "tf32_disabled": True,
                "matmul_precision": "exact_int128_zero_float",
            },
            "estimated_cu": None,
            "soundness_and_l13_verification": soundness,
            "int128_unit_test": cpp_report["int128_unit_test"],
            "reps": cpp_report["reps"],
            "tuples_per_grid": cpp_report["tuples_per_grid"],
            "rank_seed": cpp_report["rank_seed"],
            "grids": cpp_report["grids"],
            "n_unknown": len(unknown_fields),
            "unknown_fields": unknown_fields,
        }
    else:
        cpu_ref_path = args.cpu_baseline_json if args.cpu_baseline_json is not None else default_cpu_json
        _require(
            cpu_ref_path.exists(),
            f"Missing 18-core CPU baseline JSON for R_gpu comparison: {cpu_ref_path}",
        )
        cpu_ref = json.loads(cpu_ref_path.read_text(encoding="utf-8"))

        # Also compile C++ host verifier for dual-binary witness cross-check & 100k unit test
        cpu_bin, _ = compile_cpu_binary(repo_root, scratch_dir)
        cuda_bin, cuda_cmd = compile_cuda_binary(repo_root, scratch_dir)

        threads = args.threads if args.threads is not None else (os.cpu_count() or 1)
        run_args = [str(cuda_bin), "--reps", str(args.reps), "--threads", str(threads)]
        witness_dump_dir = scratch_dir / "cuda_witness_dumps"
        if args.verify_dumped_witnesses:
            witness_dump_dir.mkdir(parents=True, exist_ok=True)
            run_args.extend(["--dump-witness-dir", str(witness_dump_dir)])

        binding_wall_limit_sec = float(args.max_wall_sec)
        if args.cu_per_hour is not None:
            binding_wall_limit_sec = min(
                binding_wall_limit_sec,
                (float(args.max_cu) / float(args.cu_per_hour)) * 3600.0,
            )

        t_gpu_wall_0 = time.perf_counter()
        budget_cap_triggered = False
        try:
            proc_cuda = subprocess.run(
                run_args,
                capture_output=True,
                text=True,
                check=True,
                timeout=binding_wall_limit_sec,
            )
            raw_cuda = proc_cuda.stdout
        except subprocess.TimeoutExpired:
            budget_cap_triggered = True
            t_gpu_wall = time.perf_counter() - t_gpu_wall_0
            elapsed_wall = time.perf_counter() - t0
            estimated_cu = (
                round((t_gpu_wall / 3600.0) * args.cu_per_hour, 6)
                if args.cu_per_hour is not None
                else None
            )
            gate_p0_3a = evaluate_gate_p0_3a(
                {},
                estimated_cu=estimated_cu,
                gpu_benchmark_wall_sec=t_gpu_wall,
                max_cu=args.max_cu,
                max_wall_sec=args.max_wall_sec,
                budget_cap_triggered=True,
            )
            blocked_doc = {
                "schema_version": SCHEMA_VERSION,
                "status": "BLOCKED",
                "backend": "cuda",
                "started_at_utc": started_utc,
                "finished_at_utc": utc_now_iso(),
                "elapsed_total_sec": round(elapsed_wall, 4),
                "gpu_benchmark_wall_sec": round(t_gpu_wall, 4),
                "binding_wall_limit_sec": round(binding_wall_limit_sec, 4),
                "max_cu": args.max_cu,
                "max_wall_sec": args.max_wall_sec,
                "budget_cap_triggered": True,
                "estimated_cu": estimated_cu,
                "grids": {},
                "gate_p0_3a_evaluation": gate_p0_3a,
                "n_unknown": 4,
                "unknown_fields": ["grids_4x9", "grids_5x8", "grids_4x10", "gpu_telemetry"],
            }
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(
                json.dumps(blocked_doc, indent=2, sort_keys=True, allow_nan=False) + "\n",
                encoding="utf-8",
            )
            print(f"Probe 0.4b CUDA halted by binding wall/CU budget cap -> {out_path}", file=sys.stderr)
            return 2

        t_gpu_wall = time.perf_counter() - t_gpu_wall_0
        if t_gpu_wall > binding_wall_limit_sec:
            budget_cap_triggered = True
        cuda_report = json.loads(raw_cuda)

        # Cross-verify exact counts against 18-core Apple M5 Pro CPU baseline (`tol = 0`)
        grids_merged: dict[str, Any] = {}
        for idx, gname in enumerate(("4x9", "5x8", "4x10")):
            cg = cuda_report["grids"][gname]
            rg = cpu_ref["grids"][gname]
            for exact_k in (
                "valid_cells",
                "incompat_pairs",
                "comb_m_11",
                "stride",
                "pass0_clique_pruned",
                "passes12_fbbt_pruned",
                "n_survived",
                "total_contraction_steps",
            ):
                _require(
                    cg[exact_k] == rg[exact_k],
                    f"Exact CPU vs CUDA parity mismatch on {gname}.{exact_k}: {cg[exact_k]} != {rg[exact_k]}",
                )

            t_cpu_med = float(rg["T_CPU_prescreen_med_sec"])
            t_cpu_tot_med = float(rg["T_CPU_total_with_replay_med_sec"])
            t_gpu_med = float(cg["T_GPU_e2e_med_sec"])
            t_gpu_min = float(cg["T_GPU_e2e_min_sec"])
            t_gpu_max = float(cg["T_GPU_e2e_max_sec"])
            t_dfs_med = float(rg["direct_bitboard_clique_dfs_control"]["dfs_only_med_sec"])

            cg["ref_apple_m5_pro_18core_T_CPU_med_sec"] = t_cpu_med
            cg["ref_apple_m5_pro_18core_T_CPU_with_replay_med_sec"] = t_cpu_tot_med
            cg["R_gpu_med"] = round(t_cpu_med / t_gpu_med, 4)
            cg["R_gpu_min"] = round(t_cpu_med / t_gpu_max, 4)
            cg["R_gpu_max"] = round(t_cpu_med / t_gpu_min, 4)
            cg["R_gpu_vs_cpu_with_replay_med"] = round(t_cpu_tot_med / t_gpu_med, 4)
            cg["direct_clique_dfs_full_grid_sec_vs_gpu_2m_ratio"] = round(t_dfs_med / t_gpu_med, 4)
            cg["exact_cpu_parity_verified"] = True

            if args.verify_dumped_witnesses:
                rem_verify = max(1.0, binding_wall_limit_sec - (time.perf_counter() - t_gpu_wall_0))
                bin_file = witness_dump_dir / f"g1_witness_{gname}.bin"
                v_out = subprocess.check_output(
                    [str(cpu_bin), "--verify-binary-witness", str(idx), str(bin_file)],
                    text=True,
                    timeout=rem_verify,
                )
                cg["standalone_cpp20_binary_replay"] = json.loads(v_out)

            grids_merged[gname] = cg

        t_gpu_wall = time.perf_counter() - t_gpu_wall_0
        if t_gpu_wall > binding_wall_limit_sec:
            budget_cap_triggered = True
        elapsed_wall = time.perf_counter() - t0
        estimated_cu = (
            round((t_gpu_wall / 3600.0) * args.cu_per_hour, 6)
            if args.cu_per_hour is not None
            else None
        )
        gate_p0_3a = evaluate_gate_p0_3a(
            grids_merged,
            estimated_cu=estimated_cu,
            gpu_benchmark_wall_sec=t_gpu_wall,
            max_cu=args.max_cu,
            max_wall_sec=args.max_wall_sec,
            budget_cap_triggered=budget_cap_triggered,
        )

        unknown_fields = []
        if estimated_cu is None:
            unknown_fields.append("estimated_cu")
        if not soundness["ppl083_results_present"]:
            unknown_fields.extend([
                "ppl083_sha256_verified",
                "huang_n13_non_exclusion_tested_placements",
                "huang_n13_false_exclusions",
            ])

        final_doc = {
            "schema_version": SCHEMA_VERSION,
            "status": "PASS",
            "backend": "cuda",
            "started_at_utc": started_utc,
            "finished_at_utc": utc_now_iso(),
            "elapsed_total_sec": round(elapsed_wall, 4),
            "gpu_benchmark_wall_sec": round(t_gpu_wall, 4),
            "git_sha": git_sha,
            "git_branch": git_branch,
            "gpu_telemetry": {
                "gpu_sku": cuda_report["gpu_sku"],
                "compute_capability": cuda_report["compute_capability"],
                "sm_count": cuda_report["sm_count"],
                "vram_gib": round(float(cuda_report["vram_gib"]), 3),
                "cuda_runtime_version": cuda_report["cuda_runtime_version"],
                "cuda_driver_version": cuda_report["cuda_driver_version"],
                "gpu_peak_memory_mib": round(float(cuda_report["gpu_peak_memory_mib"]), 3),
                "tf32_disabled": True,
                "matmul_precision": "exact_int128_zero_float",
                "nvcc_flags": [Path(cuda_cmd[0]).name, *cuda_cmd[1:-3]],
            },
            "host_omp_threads": cuda_report["host_omp_threads"],
            "estimated_cu": estimated_cu,
            "cpu_baseline_reference_sha256": sha256_file(cpu_ref_path),
            "soundness_and_l13_verification": soundness,
            "reps": cuda_report["reps"],
            "tuples_per_grid": cuda_report["tuples_per_grid"],
            "rank_seed": cuda_report["rank_seed"],
            "grids": grids_merged,
            "gate_p0_3a_evaluation": gate_p0_3a,
            "n_unknown": len(unknown_fields),
            "unknown_fields": unknown_fields,
        }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(final_doc, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    print(f"Wrote {args.backend.upper()} Probe 0.4b report -> {out_path}")
    for gname in ("4x9", "5x8", "4x10"):
        g = final_doc["grids"][gname]
        if args.backend == "cpu":
            print(
                f"  [{gname}] T_CPU_med={g['T_CPU_prescreen_med_sec']:.6f}s "
                f"(replay={g['T_CPU_layer1_replay_med_sec']:.6f}s), "
                f"pruned={g['n_claimed_pruned']:,}/{final_doc['tuples_per_grid']:,}, "
                f"survived={g['n_survived']:,}, r_rej={g['r_rej']:.6f}, "
                f"false_excl={g['false_exclusions']}, "
                f"full_grid_clique_dfs={g['direct_bitboard_clique_dfs_control']['dfs_only_med_sec']:.6f}s"
            )
        else:
            print(
                f"  [{gname}] T_GPU_e2e_med={g['T_GPU_e2e_med_sec']:.6f}s vs "
                f"T_CPU_med={g['ref_apple_m5_pro_18core_T_CPU_med_sec']:.6f}s -> "
                f"R_gpu={g['R_gpu_med']:.2f}x | r_rej={g['r_rej']:.6f} | "
                f"false_excl={g['false_exclusions']}"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
