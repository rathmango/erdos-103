#!/usr/bin/env python3
"""
Phase 0 Local 18-Core Execution Driver for:
  - Task 2: `Probe 0.2` (`Benchmark 1` — Two-Clock C++20 + Native HiGHS Calibration -> `Gate P0-0`)
  - Task 3: `Probe 0.3` (`Benchmark 2a` — Sealed Stratified `n = 12` & `n = 10` Grid B V_4 Census -> `Gate P0-1`)

Spec: `research/specs/007-gpu-certified-geometry-phase0.spec.md` (`v11`)

Hard boundaries enforced:
  - Read-only access to frozen `n = 11` artifacts & Huang (2026) Zenodo v1 supplement.
  - Zero access to quarantined `N_CONFIRM` holdout.
  - Compiled C++20 binary and temporary intermediates live strictly under gitignored `scratch/phase0_cpp/`.
"""

from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import time
from typing import Any

try:
    import mpmath as mp
    import numpy as np
    import scipy.optimize as opt
except ImportError:
    mp = np = opt = None  # type: ignore[assignment]

REPO_ROOT = Path(__file__).resolve().parents[2]
CPP_DIR = REPO_ROOT / "gpu_certified" / "cpp"
SCRATCH_DIR = REPO_ROOT / "scratch" / "phase0_l3_final4" / "cpp"
CLI_BIN = SCRATCH_DIR / "phase0_cli"

HUANG_JSON_PATH = REPO_ROOT / "papers_local" / "huang_2026" / "zenodo_v1" / "ppl083_results.json"
EXPECTED_HUANG_SHA256 = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"

N11_CERT_GZ_PATH = REPO_ROOT / "proofs" / "n11_exact" / "n11_certificate.json.gz"
EXPECTED_N11_CERT_GZ_SHA256 = "7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b"
N11_RECEIPT_PATH = REPO_ROOT / "proofs" / "n11_exact" / "n11_verification_receipt.json"

OUT_PROBE02_JSON = REPO_ROOT / "gpu_certified" / "results" / "probe02_benchmark1.json"
OUT_PROBE03_JSON = REPO_ROOT / "gpu_certified" / "results" / "probe03_benchmark2a_census.json"

U = 1 << 25  # 33,554,432
U2 = U * U
EXPECTED_L12 = 133020603725856
EXPECTED_L10 = 145965703161741


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Phase 0 verification/execution failed: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_shard_range(total_items: int, shard_id: int, num_shards: int) -> tuple[int, int]:
    _require(type(total_items) is int and total_items >= 0, "invalid total_items")
    _require(type(num_shards) is int and num_shards >= 1, "invalid num_shards")
    _require(type(shard_id) is int and 0 <= shard_id < num_shards, "invalid shard_id")
    base, rem = divmod(total_items, num_shards)
    start = shard_id * base + min(shard_id, rem)
    end = start + base + (1 if shard_id < rem else 0)
    return start, end


# ---------------------------------------------------------------------------
# Exact Integer Propagation Helper (for T4 first-split `lo` calculation)
# ---------------------------------------------------------------------------

def ceil_isqrt(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1


def narrow_axis(interval: tuple[int, int], other: tuple[int, int], min_o: int, max_o: int, lo: int, hi: int) -> tuple[int, int]:
    a, b = interval
    c, d = other
    rem_hi = hi - min_o * min_o
    if rem_hi < 0:
        return 1, 0
    upper = ceil_isqrt(rem_hi)
    u = a if a >= c - upper else c - upper
    v = b if b <= d + upper else d + upper
    z = lo - max_o * max_o
    if z > 0:
        lower = math.isqrt(z)
        if b - c < lower and d - lower < v:
            v = d - lower
        if d - a < lower and c + lower > u:
            u = c + lower
    return u, v


def propagate_exact_py(boxes: list[tuple[tuple[int, int], tuple[int, int]]], lo: int, hi: int = U2):
    pts = list(boxes)
    n = len(pts)
    for _ in range(5):
        changed = False
        for i in range(1, n):
            for j in range(i):
                px, py = pts[i]
                qx, qy = pts[j]
                nx = max(0, px[0] - qx[1], qx[0] - px[1])
                ny = max(0, py[0] - qy[1], qy[0] - py[1])
                if nx * nx + ny * ny > hi:
                    return None
                fx = max(px[1] - qx[0], qx[1] - px[0])
                fy = max(py[1] - qy[0], qy[1] - py[0])
                if fx * fx + fy * fy < lo:
                    return None
                npx = narrow_axis(px, qx, ny, fy, lo, hi)
                if npx[0] > npx[1]:
                    return None
                npy = narrow_axis(py, qy, nx, fx, lo, hi)
                if npy[0] > npy[1]:
                    return None
                nqx = narrow_axis(qx, px, ny, fy, lo, hi)
                if nqx[0] > nqx[1]:
                    return None
                nqy = narrow_axis(qy, py, nx, fx, lo, hi)
                if nqy[0] > nqy[1]:
                    return None
                newp, newq = (npx, npy), (nqx, nqy)
                if newp != pts[i]:
                    pts[i] = newp
                    changed = True
                if newq != pts[j]:
                    pts[j] = newq
                    changed = True
        if not changed:
            break
    return pts


def enumerate_n11_grid_b_roots_py(lo: int):
    dx = U // 4
    dy = (7 * U) // 32
    ymax_U = (7 * U) // 8
    ends = (((0, 0), (0, 0)), ((U, U), (0, 0)))
    cells = [
        ((ix * dx, (ix + 1) * dx), (-ymax_U + iy * dy, -ymax_U + (iy + 1) * dy))
        for ix in range(4)
        for iy in range(8)
    ]
    def poss(p, q):
        nx = max(0, p[0][0] - q[0][1], q[0][0] - p[0][1])
        ny = max(0, p[1][0] - q[1][1], q[1][0] - p[1][1])
        fx = max(p[0][1] - q[0][0], q[0][1] - p[0][0])
        fy = max(p[1][1] - q[1][0], q[1][1] - p[1][0])
        return nx * nx + ny * ny <= U2 and fx * fx + fy * fy >= lo

    pool = [i for i, c in enumerate(cells) if all(poss(c, e) for e in ends)]
    m = len(pool)
    compat = [0] * m
    for a in range(m):
        for b in range(a + 1, m):
            if poss(cells[pool[a]], cells[pool[b]]):
                compat[a] |= 1 << b
                compat[b] |= 1 << a
    is_upper = [1 if (pool[a] % 8) >= 4 else 0 for a in range(m)]
    idx_to_pos = {pool[a]: a for a in range(m)}
    mirror_pos = [idx_to_pos[8 * (3 - pool[a] // 8) + (pool[a] % 8)] for a in range(m)]

    roots = []
    chosen = [0] * 9
    def dfs(depth: int, avail: int, ucnt: int):
        need = 9 - depth
        if depth == 9:
            if ucnt >= 5:
                mir = sorted(mirror_pos[x] for x in chosen)
                if mir >= chosen:
                    roots.append(list(ends) + [cells[pool[v]] for v in chosen])
            return
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if bin(nxt).count("1") >= need - 1:
                chosen[depth] = v
                dfs(depth + 1, nxt, ucnt + is_upper[v])
    dfs(0, (1 << m) - 1, 0)
    _require(len(roots) == 75790, f"Expected 75,790 roots, got {len(roots)}")
    return roots


# ---------------------------------------------------------------------------
# Build 10 Concrete Tamper Fixtures (T1..T10 on n11_certificate.json.gz)
# ---------------------------------------------------------------------------

def build_n11_tamper_fixtures(base_cert: dict[str, Any], tamper_dir: Path) -> list[tuple[str, Path, str]]:
    """
    Constructs all 10 concrete mutations T1..T10 specified in Spec 007 v11 §3 inside
    gitignored `scratch/phase0_cpp/tamper/` (zero edits to frozen `proofs/n11_exact/*`).
    """
    tamper_dir.mkdir(parents=True, exist_ok=True)
    nt = base_cert["global_tree"]["nontrivial"]
    sorted_keys = sorted(nt.keys(), key=lambda k: int(k))
    L11 = int(base_cert["core_algebra"]["L_11"])

    # Locate exact first split, first "F", first "C", first "L" in canonical root+preorder scan
    first_split_loc = None  # (rkey, path_indices)
    first_F_loc = None
    first_C_loc = None
    first_L_loc = None

    def scan(rkey: str, nd: Any, path: tuple[int, ...]) -> None:
        nonlocal first_split_loc, first_F_loc, first_C_loc, first_L_loc
        if nd == 0 or not isinstance(nd, list):
            return
        tag = nd[0]
        if tag == "F":
            if first_F_loc is None:
                first_F_loc = (rkey, path)
        elif tag == "C":
            if first_C_loc is None:
                first_C_loc = (rkey, path)
        elif tag == "L":
            if first_L_loc is None:
                first_L_loc = (rkey, path)
        else:
            if first_split_loc is None:
                first_split_loc = (rkey, path)
            scan(rkey, nd[3], path + (3,))
            scan(rkey, nd[4], path + (4,))

    for rk in sorted_keys:
        scan(rk, nt[rk], ())
        if first_split_loc and first_F_loc and first_C_loc and first_L_loc:
            break

    _require(
        first_split_loc is not None and first_F_loc is not None
        and first_C_loc is not None and first_L_loc is not None,
        "Failed to locate all 4 node types in n11_certificate.json.gz",
    )
    _require("1805" in nt, "Expected key '1805' in global_tree['nontrivial']")

    # Compute exact `lo` of the box at first_split_loc for T4 (`cut -> lo`)
    roots_11 = enumerate_n11_grid_b_roots_py(L11)
    sp_rkey, sp_path = first_split_loc
    cur_box = roots_11[int(sp_rkey)]
    cur_nd = nt[sp_rkey]
    for step_idx in sp_path:
        cur_box = propagate_exact_py(cur_box, L11, U2)
        _require(cur_box is not None, "unexpected empty box along first_split path")
        idx_s, ax_s, cut_s = int(cur_nd[0]), int(cur_nd[1]), int(cur_nd[2])
        lo_c, hi_c = cur_box[idx_s][ax_s]
        cur_box = list(cur_box)
        if step_idx == 3:
            cur_box[idx_s] = ((lo_c, cut_s), cur_box[idx_s][1]) if ax_s == 0 else (cur_box[idx_s][0], (lo_c, cut_s))
        else:
            cur_box[idx_s] = ((cut_s, hi_c), cur_box[idx_s][1]) if ax_s == 0 else (cur_box[idx_s][0], (cut_s, hi_c))
        cur_nd = cur_nd[step_idx]
    cur_box = propagate_exact_py(cur_box, L11, U2)
    _require(cur_box is not None, "unexpected empty box at first_split node")
    first_split_lo_val = cur_box[int(cur_nd[0])][int(cur_nd[1])][0]

    def clone_with_isolated_nontrivial(target_keys: list[str]) -> dict[str, Any]:
        """Shallow-copy unaffected roots so creating 10 tamper certs takes < 0.5s instead of 10 deepcopies."""
        c = {
            "schema": base_cert["schema"],
            "theorem": base_cert["theorem"],
            "core_algebra": copy.deepcopy(base_cert["core_algebra"]),
            "local_frames": base_cert["local_frames"],
            "global_tree": dict(base_cert["global_tree"]),
        }
        c["global_tree"]["counts"] = dict(base_cert["global_tree"]["counts"])
        nt_new = dict(base_cert["global_tree"]["nontrivial"])
        for tk in target_keys:
            if tk in nt_new:
                nt_new[tk] = copy.deepcopy(nt_new[tk])
        c["global_tree"]["nontrivial"] = nt_new
        return c

    def get_at_path(root_nd: Any, path: tuple[int, ...]) -> Any:
        cur = root_nd
        for idx in path:
            cur = cur[idx]
        return cur

    fixtures_spec = [
        ("T1", "L_11 -> L_11 + 1"),
        ("T2", "L_11 -> L_11 - 1"),
        ("T3", "P_11[0]: 19 -> 20"),
        ("T4", f"first split (root {sp_rkey}) cut -> lo ({first_split_lo_val})"),
        ("T5", f"swap children of first split (root {sp_rkey})"),
        ("T6", f"negate first weight w -> -w in first 'F' leaf (root {first_F_loc[0]})"),
        ("T7", f"empty weight list [] in first 'F' leaf (root {first_F_loc[0]})"),
        ("T8", f"flip hx -> -hx in first 'C' leaf (root {first_C_loc[0]})"),
        ("T9", f"swap labels_10[0] <-> labels_10[1] in first 'L' leaf (root {first_L_loc[0]})"),
        ("T10", "delete key '1805' from global_tree['nontrivial']"),
    ]

    out_list: list[tuple[str, Path, str]] = []
    for tid, desc in fixtures_spec:
        if tid == "T1":
            mc = clone_with_isolated_nontrivial([])
            mc["core_algebra"]["L_11"] = L11 + 1
            mc["global_tree"]["lower_squared_grid"] = L11 + 1
        elif tid == "T2":
            mc = clone_with_isolated_nontrivial([])
            mc["core_algebra"]["L_11"] = L11 - 1
            mc["global_tree"]["lower_squared_grid"] = L11 - 1
        elif tid == "T3":
            mc = clone_with_isolated_nontrivial([])
            _require(mc["core_algebra"]["polynomial_lo_to_hi"][0] == 19, "expected P_11[0] == 19")
            mc["core_algebra"]["polynomial_lo_to_hi"][0] = 20
        elif tid == "T4":
            mc = clone_with_isolated_nontrivial([sp_rkey])
            nd = get_at_path(mc["global_tree"]["nontrivial"][sp_rkey], sp_path)
            nd[2] = int(first_split_lo_val)
        elif tid == "T5":
            mc = clone_with_isolated_nontrivial([sp_rkey])
            nd = get_at_path(mc["global_tree"]["nontrivial"][sp_rkey], sp_path)
            nd[3], nd[4] = nd[4], nd[3]
        elif tid == "T6":
            rk, pth = first_F_loc
            mc = clone_with_isolated_nontrivial([rk])
            nd = get_at_path(mc["global_tree"]["nontrivial"][rk], pth)
            nd[1][0][1] = -abs(int(nd[1][0][1]))
        elif tid == "T7":
            rk, pth = first_F_loc
            mc = clone_with_isolated_nontrivial([rk])
            nd = get_at_path(mc["global_tree"]["nontrivial"][rk], pth)
            nd[1] = []
        elif tid == "T8":
            rk, pth = first_C_loc
            mc = clone_with_isolated_nontrivial([rk])
            nd = get_at_path(mc["global_tree"]["nontrivial"][rk], pth)
            _require(int(nd[2]) != 0, "expected nonzero hx in first 'C' leaf")
            nd[2] = -int(nd[2])
        elif tid == "T9":
            rk, pth = first_L_loc
            mc = clone_with_isolated_nontrivial([rk])
            nd = get_at_path(mc["global_tree"]["nontrivial"][rk], pth)
            nd[2][0], nd[2][1] = nd[2][1], nd[2][0]
        elif tid == "T10":
            mc = clone_with_isolated_nontrivial([])
            del mc["global_tree"]["nontrivial"]["1805"]
        else:
            raise AssertionError(tid)

        out_p = tamper_dir / f"{tid}.json"
        out_p.write_text(json.dumps(mc, separators=(",", ":"), allow_nan=False), encoding="utf-8")
        out_list.append((tid, out_p, desc))

    return out_list


def evaluate_gate_p0_0(raw_p02: dict[str, Any]) -> dict[str, Any]:
    """
    Spec 007 v11 §4 Gate P0-0 (strictly top-to-bottom):
      1. Rule 0 triggered (missing cert, n_lp_infeasible_attempts == 0, timeout) -> BLOCKED / [U]
      2. parity_diff > 0 OR false_exclusions > 0 OR tamper_rejections < 10 -> FAIL / HARD BLOCK
      3. farkas_recovery_rate < 0.98 -> CALIBRATION_WARNING / [U]
      4. farkas_recovery_rate >= 0.98 (with 0 diffs/exclusions, 10/10 tampers) -> PASS
    """
    infeas = int(raw_p02["top500_farkas"]["n_lp_infeasible_attempts"])
    parity_diff = int(raw_p02["clock_1a"]["parity_diff"])
    false_excl = int(raw_p02["stress_and_tamper"]["false_exclusions"])
    tamper_rej = int(raw_p02["stress_and_tamper"]["tamper_rejections"])
    rec_rate = float(raw_p02["top500_farkas"]["farkas_recovery_rate"])

    if infeas <= 0 or not math.isfinite(rec_rate):
        return {
            "gate": "Gate P0-0",
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "action": "Rule 0 triggered; do not unlock Probe 0.3 or Probe 0.4b",
        }
    if parity_diff > 0 or false_excl > 0 or tamper_rej < 10:
        return {
            "gate": "Gate P0-0",
            "priority_matched": 2,
            "verdict": "FAIL / HARD BLOCK",
            "action": "Halt Probe 0.3 and Probe 0.4b immediately; fix bug and re-audit",
        }
    if rec_rate < 0.98:
        return {
            "gate": "Gate P0-0",
            "priority_matched": 3,
            "verdict": "CALIBRATION_WARNING / [U]",
            "action": f"Farkas recovery {rec_rate:.4%} < 98%; remediate before unlocking 0.3/0.4b",
        }
    return {
        "gate": "Gate P0-0",
        "priority_matched": 4,
        "verdict": "PASS",
        "action": "Unlock Probe 0.3 and Probe 0.4b",
    }


# ---------------------------------------------------------------------------
# Probe 0.3: Exact Algebraic Core & Pure-Integer Lemma 3.1 Frame Extraction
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


def refine_packing_newton_mp(p_obj: dict[str, Any], dps: int = 120) -> list[tuple[mp.mpf, mp.mpf]]:
    mp.mp.dps = dps
    forms = [[mp.mpf(Fraction(v).numerator) / mp.mpf(Fraction(v).denominator) for v in row] for row in p_obj["forms"]]
    d = len(p_obj["center"])
    vec = [mp.mpf(Fraction(v).numerator) / mp.mpf(Fraction(v).denominator) for v in p_obj["center"]]
    eqs = p_obj["equations"]

    for _ in range(12):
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
        if max(abs(f[r, 0]) for r in range(d)) < mp.mpf(10) ** (-(dps - 25)):
            break
        delta = mp.lu_solve(J, f)
        vec = [vec[k] - delta[k, 0] for k in range(d)]

    s3 = mp.sqrt(3)
    pts = []
    for idx in range(p_obj["n"]):
        u_v = forms[2 * idx][0] + sum(forms[2 * idx][k] * vec[k - 1] for k in range(1, d))
        w_v = forms[2 * idx + 1][0] + sum(forms[2 * idx + 1][k] * vec[k - 1] for k in range(1, d))
        pts.append((u_v + w_v / 2, w_v * s3 / 2))
    return pts


def build_certified_probe03_spec(huang_data: dict[str, Any], n: int, out_spec_path: Path) -> dict[str, Any]:
    """
    Extracts and rigorously certifies in pure exact rational + pure-integer arithmetic:
      - Exact Krawczyk / algebraic enclosure `z_bracket` and `L_n = floor(U^2 / z_n*)`
      - Exact outward rational `cart_boxes` for all `n` vertices of `A_n*`
      - All pure-integer Lemma 3.1 frames (`6` for `n = 12`, `5` for `n = 10`) satisfying
        `residual + (16 + 8 * radius) * sum(w) < U * weight_scale` AND `+-1` center enclosure!
    """
    p_obj = next(p for p in huang_data["packings"] if int(p["n"]) == n)
    forms = [[Fraction(v) for v in row] for row in p_obj["forms"]]
    center = [Fraction(v) for v in p_obj["center"]]
    rad = Fraction(p_obj["radius"])
    d = len(center)

    # Reuse Probe 0.1 exact Krawczyk verification on (forms, center, rad, equations)
    sys.path.insert(0, str(REPO_ROOT / "gpu_certified" / "phase0"))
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
        # Also verify exact closed-form D^2 = 5 + 2*sqrt(3) in Q(sqrt(3))!
        U4 = U2 * U2
        s_lo = math.isqrt(12 * U4)
        _require(s_lo * s_lo < 12 * U4 < (s_lo + 1) ** 2, "isqrt(12 U^4) failed")
        L12_a = (5 * U2 - (s_lo + 1)) // 13
        L12_b = (5 * U2 - s_lo) // 13
        _require(L12_a == L12_b == EXPECTED_L12, "exact L_12 radical formula mismatch")
        s3_lo, s3_hi = outward_sqrt3_rat_interval()
        z12_rad_lo = Fraction(5) + 2 * s3_lo
        z12_rad_hi = Fraction(5) + 2 * s3_hi
        _require(z_lo_q <= z12_rad_lo <= z12_rad_hi <= z_hi_q, "5+2*sqrt(3) not inside n=12 Newton box")
        z_lo_q, z_hi_q = z12_rad_lo, z12_rad_hi

    L_lo = (U2 * z_hi_q.denominator) // z_hi_q.numerator
    L_hi = (U2 * z_lo_q.denominator) // z_lo_q.numerator
    _require(L_lo == L_hi, f"n={n}: Newton box too wide to uniquely determine floor(U^2 / z*)")
    L_n = int(L_lo)
    _require(L_n * z_hi_q <= U2 < (L_n + 1) * z_lo_q, f"n={n}: L_n bracket inequality failed")
    if n == 12:
        _require(L_n == EXPECTED_L12, f"L_12 != {EXPECTED_L12}")
    elif n == 10:
        _require(L_n == EXPECTED_L10, f"L_10 != {EXPECTED_L10}")

    # Build exact outward rational Cartesian intervals cart_boxes[0..n-1]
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

    pts_mp = refine_packing_newton_mp(p_obj, dps=120)
    weight_scale = 10**12
    z_iv_q = (z_lo_q, z_hi_q)
    u_iv_q = (Fraction(U), Fraction(U))

    frames: list[dict[str, Any]] = []
    continuum_r_sup_grid: list[int] = []

    for f_idx, (a, b) in enumerate(diam_edges):
        # High-precision center rounding + exact rational +-1 enclosure proof
        ax_m, ay_m = pts_mp[a]
        bx_m, by_m = pts_mp[b]
        vx_m, vy_m = bx_m - ax_m, by_m - ay_m
        v2_m = vx_m * vx_m + vy_m * vy_m
        norm_mp = []
        centers: list[list[int]] = []
        for px_m, py_m in pts_mp:
            dx_m, dy_m = px_m - ax_m, py_m - ay_m
            nx_m = (dx_m * vx_m + dy_m * vy_m) / v2_m
            ny_m = (dy_m * vx_m - dx_m * vy_m) / v2_m
            norm_mp.append((nx_m, ny_m))
            centers.append([int(round(float(nx_m * U))), int(round(float(ny_m * U)))])
        centers[a] = [0, 0]
        centers[b] = [U, 0]

        # Exact rational proof that U * norm_i is strictly inside [c_i - 1, c_i + 1]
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
        edges = [(i, j, -1) for i, j in unit_edges] + [
            (i, j, 1) for i, j in diam_edges if [i, j] != [a, b]
        ]
        dim = 2 * len(moving)

        # Continuum Jacobian (for reporting C032 R_sup_grid reference) & integer-center Jacobian
        A_cont = np.zeros((dim, len(edges)), dtype=np.float64)
        A_int = np.zeros((dim, len(edges)), dtype=np.float64)
        for col, (i, j, sgn) in enumerate(edges):
            dxc = float(norm_mp[i][0] - norm_mp[j][0])
            dyc = float(norm_mp[i][1] - norm_mp[j][1])
            dxi = (centers[i][0] - centers[j][0]) / float(U)
            dyi = (centers[i][1] - centers[j][1]) / float(U)
            if i in mov_pos:
                pi = 2 * mov_pos[i]
                A_cont[pi, col], A_cont[pi + 1, col] = 2.0 * sgn * dxc, 2.0 * sgn * dyc
                A_int[pi, col], A_int[pi + 1, col] = 2.0 * sgn * dxi, 2.0 * sgn * dyi
            if j in mov_pos:
                pj = 2 * mov_pos[j]
                A_cont[pj, col], A_cont[pj + 1, col] = -2.0 * sgn * dxc, -2.0 * sgn * dyc
                A_int[pj, col], A_int[pj + 1, col] = -2.0 * sgn * dxi, -2.0 * sgn * dyi

        max_sw_cont = 0.0
        weights_int: list[list[int]] = []
        r_bound = U

        for k in range(2 * dim):
            rhs = np.zeros(dim, dtype=np.float64)
            rhs[k // 2] = 1.0 if k % 2 == 0 else -1.0

            rc = opt.linprog(np.ones(len(edges)), A_eq=A_cont, b_eq=rhs, bounds=(0, None), method="highs")
            _require(rc.success, f"n={n} frame {f_idx} continuum LP {k} failed")
            max_sw_cont = max(max_sw_cont, float(np.sum(np.maximum(rc.x, 0.0))))

            ri = opt.linprog(np.ones(len(edges)), A_eq=A_int, b_eq=rhs, bounds=(0, None), method="highs")
            _require(ri.success, f"n={n} frame {f_idx} integer-center LP {k} failed")
            w_i = [max(0, int(round(float(val) * weight_scale))) for val in ri.x]
            weights_int.append(w_i)

            residual = 0
            for col_c in range(dim):
                pt = moving[col_c // 2]
                d_ax = col_c % 2
                tot = 0
                for coeff, (ei, ej, sgn) in zip(w_i, edges):
                    if pt == ei or pt == ej:
                        delta = centers[pt][d_ax] - centers[ei + ej - pt][d_ax]
                        tot += coeff * sgn * 2 * delta
                target = (1 if k % 2 == 0 else -1) if col_c == k // 2 else 0
                residual += abs(tot - U * weight_scale * target)
            sw = sum(w_i)
            rem = U * weight_scale - residual - 16 * sw
            _require(rem > 0 and sw > 0, f"n={n} frame {f_idx} non-positive Lemma 3.1 margin")
            r_k = (rem - 1) // (8 * sw)
            r_bound = min(r_bound, r_k)

        radius = int(r_bound)
        # Double-check exact pure-integer Huang Lemma 3.1 inequality on all 2*dim directions
        for k, w_i in enumerate(weights_int):
            residual = 0
            for col_c in range(dim):
                pt = moving[col_c // 2]
                d_ax = col_c % 2
                tot = 0
                for coeff, (ei, ej, sgn) in zip(w_i, edges):
                    if pt == ei or pt == ej:
                        delta = centers[pt][d_ax] - centers[ei + ej - pt][d_ax]
                        tot += coeff * sgn * 2 * delta
                target = (1 if k % 2 == 0 else -1) if col_c == k // 2 else 0
                residual += abs(tot - U * weight_scale * target)
            _require(
                residual + (16 + 8 * radius) * sum(w_i) < U * weight_scale,
                f"n={n} frame {f_idx} dir {k} failed final pure-integer Lemma 3.1 check",
            )

        continuum_r_sup_grid.append(int(math.floor((1.0 / (8.0 * max_sw_cont)) * U)))
        frames.append(
            {
                "anchor": [a, b],
                "centers": centers,
                "radius": radius,
                "weight_scale": weight_scale,
                "weights": weights_int,
            }
        )

    if n == 12:
        _require(min(continuum_r_sup_grid) >= 322256, f"Expected n=12 continuum R_sup >= 322256, got {continuum_r_sup_grid}")
    elif n == 10:
        _require(min(continuum_r_sup_grid) >= 64001, f"Expected n=10 continuum R_sup >= 64001, got {continuum_r_sup_grid}")

    def frac_str(q: Fraction) -> str:
        return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)

    spec_payload = {
        "n": n,
        "n_core": n,
        "grid_U": U,
        "lower_squared_grid": L_n,
        "z_bracket": [frac_str(z_lo_q), frac_str(z_hi_q)],
        "unit_edges": unit_edges,
        "diam_edges": diam_edges,
        "continuum_R_sup_grid_U25": continuum_r_sup_grid,
        "pure_integer_frame_radii_grid_U25": [f["radius"] for f in frames],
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
# Probe 0.3 Estimators: Exact Fractional Top-1% S_{1%}, S_stall, Bootstrap & Gate P0-1
# ---------------------------------------------------------------------------

def compute_top1pct_and_stall(
    n_roots: int,
    d0_root_indices: list[int],
    sampled_entries: list[tuple[Fraction, int, Fraction]],
    l_est_frac: Fraction,
) -> tuple[float, list[int], int]:
    """
    Spec 007 v11 §3 Probe 0.3 Step (4):
      Sort census roots descending by `(L_hat(i) desc, root_idx asc)`, accumulate
      `W_cum = sum w_i` to `K = ceil(0.01 * N_roots)`, taking exact fractional weight
      `f = K - W_prev` on any straddling boundary root `i*` for
      `S_{1%} = (sum_{i < i*} w_i L_hat(i) + f * L_hat(i*)) / L_est`,
      and lock `S_stall` to the exact integer root set `{i <= i*}` (inclusive of `i*`).
    Note: `d0` roots all have `L_hat = 1, w = 1`, while any `S_split` root has `L_hat >= 2`
    (since every split root has >= 2 leaves and every walk has d >= 1 -> 2^d >= 2).
    We include d0 roots explicitly if `sum_{sampled S_split} w_i < K`.
    """
    K = Fraction((n_roots + 99) // 100, 1)
    # Sort sampled S_split entries by (-L_hat, root_idx)
    entries = sorted(sampled_entries, key=lambda t: (-t[0], t[1]))
    w_split_sum = sum((t[2] for t in entries), Fraction(0))
    if w_split_sum < K:
        # Append sorted d0 roots (each has L_hat = 1, w = 1) up to K
        need_d0 = int(K - w_split_sum) + 2
        for r_idx in d0_root_indices[:need_d0]:
            entries.append((Fraction(1), r_idx, Fraction(1)))

    w_prev = Fraction(0)
    num_acc = Fraction(0)
    s_stall: list[int] = []
    boundary_root = -1

    for l_hat, r_idx, w_i in entries:
        s_stall.append(r_idx)
        w_new = w_prev + w_i
        if w_new >= K:
            f = K - w_prev
            num_acc += f * l_hat
            boundary_root = r_idx
            break
        num_acc += w_i * l_hat
        w_prev = w_new

    _require(boundary_root >= 0 and l_est_frac > 0, "Failed to reach top-1% cumulative weight K")
    s_1pct = float(num_acc / l_est_frac)
    return s_1pct, s_stall, boundary_root


def evaluate_gate_p0_1(
    n: int,
    l_est: float,
    s_1pct: float,
    t_cpu_hours: float,
    n_unresolved_unit_box: int,
    frac_depth_capped: float,
) -> dict[str, Any]:
    """
    Spec 007 v11 §4 Gate P0-1 (strictly top-to-bottom):
      1. Rule 0 triggered (non-finite L_est / S_{1%} / T_CPU) -> BLOCKED / [U]
      2. n_unresolved_unit_box > 0 OR frac_depth_capped >= 0.01 -> BRANCH P0-1M
      3. L_est <= 1.5e7 AND T_CPU <= 12h -> PASS-CPU-DIRECT
      4. (L_est <= 1.5e7 AND 12h < T_CPU <= 72h) OR (T_CPU <= 12h AND L_est <= 2.0e8) -> PASS-CPU-EXTENDED
      5. S_{1%} >= 0.70 -> BRANCH P0-1M
      6. L_est > 2.0e8 -> HARD KILL
      7. Otherwise -> BRANCH P0-1G
    """
    if not (math.isfinite(l_est) and math.isfinite(s_1pct) and math.isfinite(t_cpu_hours) and t_cpu_hours >= 0.0):
        return {
            "gate": "Gate P0-1",
            "n": n,
            "priority_matched": 1,
            "verdict": "BLOCKED / [U]",
            "action": "Hold compute; inspect missing/non-finite census metrics",
        }
    if n_unresolved_unit_box > 0 or frac_depth_capped >= 0.01:
        return {
            "gate": "Gate P0-1",
            "n": n,
            "priority_matched": 2,
            "verdict": "BRANCH P0-1M",
            "action": "Integrity guard triggered (C034): tag L_est low-biased [E]; route to P0-1M on CPU (0 GPU CUs)",
        }
    if l_est <= 1.5e7 and t_cpu_hours <= 12.0:
        return {
            "gate": "Gate P0-1",
            "n": n,
            "priority_matched": 3,
            "verdict": "PASS-CPU-DIRECT",
            "action": "Execute locally on 18-core CPU (<= 12h wall / <= 216 CPU-h, 0 GPU CUs); smaller L_est first (n=12 on tie)",
        }
    if (l_est <= 1.5e7 and 12.0 < t_cpu_hours <= 72.0) or (t_cpu_hours <= 12.0 and l_est <= 2.0e8):
        return {
            "gate": "Gate P0-1",
            "n": n,
            "priority_matched": 4,
            "verdict": "PASS-CPU-EXTENDED",
            "action": "Execute locally on 18-core CPU (<= 72h wall / <= 1,296 CPU-h, 0 GPU CUs)",
        }
    if s_1pct >= 0.70:
        return {
            "gate": "Gate P0-1",
            "n": n,
            "priority_matched": 5,
            "verdict": "BRANCH P0-1M",
            "action": "Localized stall (Signal M, S_{1%} >= 0.70): stay on CPU (0 GPU CUs); test 4/5-point planar Gram/CM cuts on locked S_stall",
        }
    if l_est > 2.0e8:
        return {
            "gate": "Gate P0-1",
            "n": n,
            "priority_matched": 6,
            "verdict": "HARD KILL",
            "action": "Exceeds Tier-1 verification ceiling 2.0e8 under broad volume (S_{1%} < 0.70)",
        }
    return {
        "gate": "Gate P0-1",
        "n": n,
        "priority_matched": 7,
        "verdict": "BRANCH P0-1G",
        "action": "Broad volume (Signal G): evaluate GPU hybrid path via Gate P0-1G (uses decoupled Gate P0-3A)",
    }


def run_probe03_for_size(
    huang_data: dict[str, Any],
    n: int,
    decile_seed: int,
    walk_seed: int,
    v_18c_total_lps: float,
    v_18c_nontriv_lps: float,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    spec_path = SCRATCH_DIR / f"probe03_n{n}_spec.json"
    d0_path = SCRATCH_DIR / f"probe03_n{n}_d0.json"
    sel_path = SCRATCH_DIR / f"probe03_n{n}_selected.json"
    run_path = SCRATCH_DIR / f"probe03_n{n}_run.json"

    spec_obj = build_certified_probe03_spec(huang_data, n, spec_path)

    # Step 1: 100% exact depth-0 partition on V_4-canonical Grid B
    subprocess.run(
        [str(CLI_BIN), "probe03-d0", "--spec", str(spec_path), "--out", str(d0_path)],
        check=True,
    )
    d0_data = json.loads(d0_path.read_text(encoding="utf-8"))
    n_roots = int(d0_data["n_roots"])
    n_d0 = int(d0_data["d0"]["total"])
    s_split_raw = d0_data["s_split"]
    n_split = len(s_split_raw)
    _require(n_d0 + n_split == n_roots, "d0 + s_split != n_roots")

    split_idx_set = {int(item["root_idx"]) for item in s_split_raw}
    d0_root_indices = [i for i in range(n_roots) if i not in split_idx_set]

    # Step 2: Full census if |S_split| <= 5,000, else 10-decile stratified sample
    full_census = (n_split <= 5000)
    decile_meta: list[dict[str, Any]] = []
    selected_roots: list[dict[str, Any]] = []
    weight_by_root: dict[int, Fraction] = {}

    if full_census:
        for item in sorted(s_split_raw, key=lambda x: int(x["root_idx"])):
            r_idx = int(item["root_idx"])
            weight_by_root[r_idx] = Fraction(1, 1)
            selected_roots.append(
                {"root_idx": r_idx, "decile": -1, "boxes": item["boxes"]}
            )
    else:
        # Sort S_split by (perim_sum asc, root_idx asc) — zero ties!
        sorted_split = sorted(s_split_raw, key=lambda x: (int(x["perim_sum"]), int(x["root_idx"])))
        rng_dec = random.Random(decile_seed)
        for d_idx in range(10):
            s_i, e_i = compute_shard_range(n_split, d_idx, 10)
            dec_slice = sorted_split[s_i:e_i]
            n_d = len(dec_slice)
            m_d = min(100, n_d)
            sampled_d = rng_dec.sample(dec_slice, m_d)
            sampled_d.sort(key=lambda x: int(x["root_idx"]))
            w_d = Fraction(n_d, m_d)
            decile_meta.append(
                {
                    "decile": d_idx,
                    "start": s_i,
                    "end": e_i,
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
                selected_roots.append(
                    {"root_idx": r_idx, "decile": d_idx, "boxes": item["boxes"]}
                )

    sel_path.write_text(
        json.dumps({"selected_roots": selected_roots}, separators=(",", ":"), allow_nan=False),
        encoding="utf-8",
    )

    # Execute 18-core B_cap = 500 census + 5,000 round-robin Knuth walks (d_max = 60)
    subprocess.run(
        [
            str(CLI_BIN),
            "probe03-run",
            "--spec",
            str(spec_path),
            "--census-in",
            str(sel_path),
            "--b-cap",
            "500",
            "--n-walks",
            "5000",
            "--d-max",
            "60",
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

    max_depth_census = max((int(r["max_depth"]) for r in census_roots), default=0)
    max_depth_walks = max((int(wk["depth"]) for wk in walks), default=0)
    max_depth_observed = max(max_depth_census, max_depth_walks)

    # Deterministic EXACT_LB
    unsampled_split = n_split - len(census_roots)
    exact_lb = (
        n_d0
        + sum(int(r["leaves_or_lb"]) for r in easy_roots)
        + sum(int(r["leaves_or_lb"]) for r in hard_roots)
        + 2 * unsampled_split
    )

    # Exact Fraction L_est & Top-1% S_{1%} & Locked S_stall
    sampled_entries_frac: list[tuple[Fraction, int, Fraction]] = []
    l_est_frac = Fraction(n_d0, 1)

    for r in easy_roots:
        r_idx = int(r["root_idx"])
        w_i = weight_by_root[r_idx]
        l_i = Fraction(int(r["leaves_or_lb"]), 1)
        l_est_frac += w_i * l_i
        sampled_entries_frac.append((l_i, r_idx, w_i))

    hard_root_summaries: list[dict[str, Any]] = []
    for r in hard_roots:
        r_idx = int(r["root_idx"])
        w_j = weight_by_root[r_idx]
        ds = walks_by_hard_root[r_idx]
        l_hat_j = Fraction(sum(1 << d_v for d_v in ds), len(ds))
        l_est_frac += w_j * l_hat_j
        sampled_entries_frac.append((l_hat_j, r_idx, w_j))
        ds_sorted = sorted(ds)
        hard_root_summaries.append(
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
    s_1pct, s_stall, boundary_root = compute_top1pct_and_stall(
        n_roots, d0_root_indices, sampled_entries_frac, l_est_frac
    )

    # Step 5: Exact Stratified Bootstrap (B = 2,000, seed = walk_seed + 77777, [sorted[50], sorted[1950]])
    # Use float64 / Python int inside bootstrap for fast exact 2,000-replicate evaluation!
    rng_boot = random.Random(walk_seed + 77777)
    K_top = float((n_roots + 99) // 100)
    boot_l_est: list[float] = []
    boot_s_1pct: list[float] = []

    walk_2d_by_hard: dict[int, list[int]] = {
        r_idx: [1 << d_v for d_v in ds] for r_idx, ds in walks_by_hard_root.items()
    }

    def fast_top1pct_float(entries_fl: list[tuple[float, int, float]], total_l: float) -> float:
        entries_fl.sort(key=lambda t: (-t[0], t[1]))
        w_acc = 0.0
        num = 0.0
        for lh, _ri, wi in entries_fl:
            if w_acc + wi >= K_top - 1e-12:
                f = max(0.0, K_top - w_acc)
                num += f * lh
                return num / total_l
            num += wi * lh
            w_acc += wi
        rem_d0 = max(0.0, K_top - w_acc)
        return (num + rem_d0 * 1.0) / total_l

    if full_census:
        fixed_easy_sum = float(n_d0 + sum(int(r["leaves_or_lb"]) for r in easy_roots))
        fixed_easy_entries = [(float(r["leaves_or_lb"]), int(r["root_idx"]), 1.0) for r in easy_roots]
        hard_ids = [int(r["root_idx"]) for r in hard_roots]
        for _ in range(2000):
            cur_l = fixed_easy_sum
            cur_entries = list(fixed_easy_entries)
            for r_idx in hard_ids:
                vals = walk_2d_by_hard[r_idx]
                m_w = len(vals)
                s_w = 0
                for _k in range(m_w):
                    s_w += vals[rng_boot.randrange(m_w)]
                lh = s_w / float(m_w)
                cur_l += lh
                cur_entries.append((lh, r_idx, 1.0))
            boot_l_est.append(cur_l)
            boot_s_1pct.append(fast_top1pct_float(cur_entries, cur_l))
    else:
        by_decile: list[list[dict[str, Any]]] = [[] for _ in range(10)]
        for r in census_roots:
            by_decile[int(r["decile"])].append(r)
        for _ in range(2000):
            cur_l = float(n_d0)
            cur_entries: list[tuple[float, int, float]] = []
            for d_idx in range(10):
                pool_d = by_decile[d_idx]
                m_d = len(pool_d)
                if m_d == 0:
                    continue
                w_d_fl = float(decile_meta[d_idx]["w_d"])
                for _k in range(m_d):
                    drawn = pool_d[rng_boot.randrange(m_d)]
                    r_idx = int(drawn["root_idx"])
                    if drawn["closed"]:
                        lh = float(drawn["leaves_or_lb"])
                    else:
                        vals = walk_2d_by_hard[r_idx]
                        mw = len(vals)
                        sw = 0
                        for _q in range(mw):
                            sw += vals[rng_boot.randrange(mw)]
                        lh = sw / float(mw)
                    cur_l += w_d_fl * lh
                    cur_entries.append((lh, r_idx, w_d_fl))
            boot_l_est.append(cur_l)
            boot_s_1pct.append(fast_top1pct_float(cur_entries, cur_l))

    boot_l_est.sort()
    boot_s_1pct.sort()
    l_ci95 = [boot_l_est[50], boot_l_est[1950]]
    s1_ci95 = [boot_s_1pct[50], boot_s_1pct[1950]]

    # Calibrated T_CPU from Probe 0.2 (18-core Apple M5 Pro C++20 + native HiGHS):
    # Use conservative non-d0 interior rate (plus measured d0_sec) as binding T_CPU,
    # and also record raw total-leaf-rate T_CPU.
    d0_sec = float(d0_data["d0_sec"])
    t_cpu_nontriv_sec = d0_sec + max(0.0, l_est - n_d0) / v_18c_nontriv_lps
    t_cpu_total_rate_sec = l_est / v_18c_total_lps
    t_cpu_binding_sec = max(t_cpu_nontriv_sec, t_cpu_total_rate_sec)
    t_cpu_binding_hours = t_cpu_binding_sec / 3600.0

    gate_p0_1 = evaluate_gate_p0_1(
        n=n,
        l_est=l_est,
        s_1pct=s_1pct,
        t_cpu_hours=t_cpu_binding_hours,
        n_unresolved_unit_box=n_unresolved_total,
        frac_depth_capped=frac_depth_capped,
    )

    hard_Root_sorted_desc = sorted(hard_root_summaries, key=lambda x: (-x["l_hat"], x["root_idx"]))

    return {
        "n": n,
        "lo_lower_squared_grid": spec_obj["lower_squared_grid"],
        "z_bracket": spec_obj["z_bracket"],
        "continuum_R_sup_grid_U25": spec_obj["continuum_R_sup_grid_U25"],
        "pure_integer_frame_radii_grid_U25": spec_obj["pure_integer_frame_radii_grid_U25"],
        "min_pure_integer_frame_radius_grid": min(spec_obj["pure_integer_frame_radii_grid_U25"]),
        "v4_canonical_roots": n_roots,
        "a_star_canonical_walks_verified": d0_data["a_star_canonical_walks"],
        "a_star_false_exclusions": d0_data["a_star_false_exclusions"],
        "sampling_mode": "full_census" if full_census else "decile_stratified_10x100",
        "decile_subsampling_used": not full_census,
        "decile_seed": decile_seed,
        "walk_seed": walk_seed,
        "bootstrap_seed": walk_seed + 77777,
        "b_cap": 500,
        "d_max": 60,
        "N_d0": n_d0,
        "d0_breakdown": d0_data["d0"],
        "S_split_count": n_split,
        "n_census_evaluated": len(census_roots),
        "S_easy_sampled_count": len(easy_roots),
        "S_hard_sampled_count": len(hard_roots),
        "S_easy_weighted_est_roots": float(sum(weight_by_root[int(r["root_idx"])] for r in easy_roots)),
        "S_hard_weighted_est_roots": float(sum(weight_by_root[int(r["root_idx"])] for r in hard_roots)),
        "deciles": decile_meta,
        "EXACT_LB": exact_lb,
        "L_est": l_est,
        "L_est_sci": f"{l_est:.4e}",
        "L_est_ci95": l_ci95,
        "L_est_ci95_sci": [f"{l_ci95[0]:.4e}", f"{l_ci95[1]:.4e}"],
        "top_1pct_K_roots": (n_roots + 99) // 100,
        "S_1pct": s_1pct,
        "S_1pct_ci95": s1_ci95,
        "S_stall_boundary_root_idx": boundary_root,
        "S_stall_count": len(s_stall),
        "S_stall_root_indices": s_stall,
        "knuth_walks": {
            "n_walks": len(walks),
            "status_counts": walk_status_counts,
            "n_depth_capped": n_depth_capped,
            "frac_depth_capped": frac_depth_capped,
            "max_walk_depth": max_depth_walks,
        },
        "max_depth": max_depth_observed,
        "n_depth_capped": n_depth_capped,
        "frac_depth_capped": frac_depth_capped,
        "n_unresolved_unit_box": n_unresolved_total,
        "calibrated_T_CPU": {
            "binding_sec": round(t_cpu_binding_sec, 3),
            "binding_hours": round(t_cpu_binding_hours, 6),
            "binding_cpu_hours_18c": round(18.0 * t_cpu_binding_hours, 6),
            "nontrivial_rate_model_sec": round(t_cpu_nontriv_sec, 3),
            "total_rate_model_sec": round(t_cpu_total_rate_sec, 3),
            "probe02_n11_18c_total_leaves_per_sec": round(v_18c_total_lps, 2),
            "probe02_n11_18c_nontrivial_leaves_per_sec": round(v_18c_nontriv_lps, 2),
        },
        "gate_p0_1": gate_p0_1,
        "timings_sec": {
            "enum_sec": d0_data["enum_sec"],
            "d0_sec": d0_data["d0_sec"],
            "census_sec": run_data["census_sec"],
            "knuth_sec": run_data["knuth_sec"],
            "total_wall_sec": round(time.perf_counter() - t0, 4),
        },
        "peak_rss_mib": run_data["peak_rss_mib"],
        "top_hard_roots_summary": hard_Root_sorted_desc[:50],
        "census_roots": census_roots,
    }


def verify_no_binaries_in_gpu_certified() -> None:
    forbidden_exts = {".o", ".a", ".so", ".dylib", ".out", ".exe"}
    for p in (REPO_ROOT / "gpu_certified").rglob("*"):
        if p.is_file():
            _require(p.suffix not in forbidden_exts, f"Binary artifact found inside gpu_certified: {p}")
            # Also ensure no Mach-O executable magic inside gpu_certified/cpp
            if p.parent == CPP_DIR:
                head = p.read_bytes()[:4]
                _require(
                    head not in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf"),
                    f"Mach-O binary found inside gpu_certified/cpp: {p}",
                )


def verify_narrowing_overflow_tamper_regression(
    cli_bin: Path, base_cert: dict[str, Any], tamper_dir: Path
) -> dict[str, Any]:
    """
    Regression check for Audit 020 Item 1: mutates a local slot label `s -> s + 2^32`
    (specifically slot `4 -> 4294967300`) in the first `'L'` leaf of `n11_certificate.json.gz`
    and verifies strict rejection (`returncode != 0`, `REJECT:`) in BOTH `1t` and `18t` modes.
    """
    tamper_dir.mkdir(parents=True, exist_ok=True)
    nt = base_cert["global_tree"]["nontrivial"]
    sorted_keys = sorted(nt.keys(), key=lambda k: int(k))

    first_L_loc: tuple[str, tuple[int, ...]] | None = None

    def scan_L(rkey: str, nd: Any, path: tuple[int, ...]) -> None:
        nonlocal first_L_loc
        if first_L_loc is not None or nd == 0 or not isinstance(nd, list):
            return
        if nd[0] == "L":
            first_L_loc = (rkey, path)
        elif nd[0] not in ("C", "F"):
            scan_L(rkey, nd[3], path + (3,))
            scan_L(rkey, nd[4], path + (4,))

    for rk in sorted_keys:
        scan_L(rk, nt[rk], ())
        if first_L_loc is not None:
            break

    _require(first_L_loc is not None, "Failed to locate an 'L' leaf for 2^32 narrowing tamper test")
    assert first_L_loc is not None
    l_rkey, l_path = first_L_loc

    mc = {
        "schema": base_cert["schema"],
        "theorem": base_cert["theorem"],
        "core_algebra": base_cert["core_algebra"],
        "local_frames": base_cert["local_frames"],
        "global_tree": dict(base_cert["global_tree"]),
    }
    nt_new = dict(base_cert["global_tree"]["nontrivial"])
    nt_new[l_rkey] = copy.deepcopy(nt_new[l_rkey])
    mc["global_tree"]["nontrivial"] = nt_new

    cur_nd = nt_new[l_rkey]
    for idx in l_path:
        cur_nd = cur_nd[idx]
    labels = cur_nd[2]
    pos_slot4 = next((i for i, v in enumerate(labels) if int(v) == 4), 2)
    orig_slot = int(labels[pos_slot4])
    wrapped_slot = orig_slot + (1 << 32)  # 4294967300 when orig_slot == 4
    labels[pos_slot4] = wrapped_slot

    tamper_p = tamper_dir / f"T_narrow_slot_{wrapped_slot}.json"
    tamper_p.write_text(json.dumps(mc, separators=(",", ":"), allow_nan=False), encoding="utf-8")
    try:
        modes_out: dict[str, Any] = {}
        for threads in (1, 18):
            proc = subprocess.run(
                [str(cli_bin), "verify-n11", str(tamper_p), str(threads)],
                capture_output=True,
                text=True,
            )
            _require(
                proc.returncode != 0 and "REJECT:" in proc.stderr,
                f"2^32-wrapped local slot {wrapped_slot} was NOT rejected in {threads}t mode! "
                f"(rc={proc.returncode}, stdout={proc.stdout!r}, stderr={proc.stderr!r})",
            )
            modes_out[f"{threads}t"] = {
                "threads": threads,
                "rejected": True,
                "returncode": proc.returncode,
                "stderr": proc.stderr.strip(),
            }
        return {
            "root_key": l_rkey,
            "original_slot": orig_slot,
            "tampered_slot": wrapped_slot,
            "modes": modes_out,
        }
    finally:
        tamper_p.unlink(missing_ok=True)


def measure_standalone_verify_n11_rss(cli_bin: Path, cert_path: Path, threads: int) -> dict[str, Any]:
    """
    Measures standalone `verify-n11` peak RSS using `/usr/bin/time -l` (macOS bytes)
    or `/usr/bin/time -v` (Linux KiB) in an isolated process — with automatic fallback
    to POSIX `os.wait4` `ru_maxrss` if `/usr/bin/time -l` hits sandbox `sysctl` limits —
    and enforces `< 50.0 MiB`.
    """
    is_darwin = sys.platform == "darwin"
    time_bin = Path("/usr/bin/time")
    rss_bytes: int | None = None
    wall_sec = 0.0

    if time_bin.exists():
        flag = "-l" if is_darwin else "-v"
        t0 = time.perf_counter()
        proc = subprocess.run(
            [str(time_bin), flag, str(cli_bin), "verify-n11", str(cert_path), str(threads)],
            capture_output=True,
            text=True,
        )
        wall_sec = round(time.perf_counter() - t0, 6)
        if proc.returncode == 0 and proc.stdout.strip() == "PASS":
            if is_darwin:
                m = re.search(r"(\d+)\s+maximum resident set size", proc.stderr)
                if m is not None:
                    rss_bytes = int(m.group(1))
            else:
                m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", proc.stderr)
                if m is not None:
                    rss_bytes = int(m.group(1)) * 1024

    if rss_bytes is None:
        r_fd, w_fd = os.pipe()
        t0 = time.perf_counter()
        pid = os.fork()
        if pid == 0:
            os.close(r_fd)
            os.dup2(w_fd, 1)
            os.dup2(w_fd, 2)
            os.close(w_fd)
            os.execv(str(cli_bin), [str(cli_bin), "verify-n11", str(cert_path), str(threads)])
        os.close(w_fd)
        chunks: list[bytes] = []
        while True:
            data = os.read(r_fd, 4096)
            if not data:
                break
            chunks.append(data)
        os.close(r_fd)
        _, status, rusage = os.wait4(pid, 0)
        wall_sec = round(time.perf_counter() - t0, 6)
        out_txt = b"".join(chunks).decode("utf-8", errors="replace").strip()
        _require(
            os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0 and out_txt == "PASS",
            f"Standalone verify-n11 ({threads}t) failed: status={status}, output={out_txt!r}",
        )
        rss_bytes = int(rusage.ru_maxrss) if is_darwin else int(rusage.ru_maxrss) * 1024

    rss_mib = round(rss_bytes / (1024.0 * 1024.0), 6)
    _require(
        rss_mib < 50.0,
        f"Standalone verify-n11 ({threads}t) exceeded sealed 50 MiB Layer-1 RSS ceiling: {rss_mib:.3f} MiB",
    )
    return {
        "threads": threads,
        "status": "PASS",
        "elapsed_wall_sec": wall_sec,
        "peak_rss_bytes": rss_bytes,
        "peak_rss_mib": rss_mib,
        "sealed_ceiling_mib": 50.0,
        "within_sealed_50mib_contract": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Project 103 Phase 0 Local Driver (Probe 0.2 & Probe 0.3)")
    parser.add_argument(
        "--probe02-only",
        action="store_true",
        help="Run Probe 0.2 (Benchmark 1 + standalone verify-n11 RSS check) only, keeping Probe 0.3 output intact.",
    )
    args = parser.parse_args()

    t_all = time.perf_counter()
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Verify SHA-256 of read-only inputs
    huang_sha = sha256_file(HUANG_JSON_PATH)
    _require(huang_sha == EXPECTED_HUANG_SHA256, f"Huang JSON SHA mismatch: {huang_sha}")
    n11_sha = sha256_file(N11_CERT_GZ_PATH)
    _require(n11_sha == EXPECTED_N11_CERT_GZ_SHA256, f"Frozen n=11 cert SHA mismatch: {n11_sha}")
    n11_receipt = json.loads(N11_RECEIPT_PATH.read_text(encoding="utf-8"))
    huang_data = json.loads(HUANG_JSON_PATH.read_text(encoding="utf-8"))

    # 2. Compile C++20 + OpenMP + Native HiGHS engine into scratch/phase0_l3_final4/cpp/phase0_cli
    print("[Build] Compiling 18-core C++20 + OpenMP + HiGHS engine into scratch/phase0_l3_final4/cpp/...", flush=True)
    subprocess.run(["make", "-C", str(CPP_DIR), f"BUILD_DIR={SCRATCH_DIR}"], check=True)
    _require(CLI_BIN.exists(), f"Expected compiled binary at {CLI_BIN}")
    verify_no_binaries_in_gpu_certified()

    # 2b. Measure standalone streaming `verify-n11` peak RSS (< 50 MiB contract, Spec 007 §2.3)
    print("[Probe 0.2] Measuring standalone streaming verify-n11 peak RSS (< 50 MiB contract)...", flush=True)
    standalone_1t = measure_standalone_verify_n11_rss(CLI_BIN, N11_CERT_GZ_PATH, 1)
    standalone_18t = measure_standalone_verify_n11_rss(CLI_BIN, N11_CERT_GZ_PATH, 18)
    print(
        f"  -> verify-n11 (1t): PASS in {standalone_1t['elapsed_wall_sec']:.3f}s, "
        f"peak RSS = {standalone_1t['peak_rss_mib']:.3f} MiB (< 50.0 MiB)\n"
        f"  -> verify-n11 (18t): PASS in {standalone_18t['elapsed_wall_sec']:.3f}s, "
        f"peak RSS = {standalone_18t['peak_rss_mib']:.3f} MiB (< 50.0 MiB)",
        flush=True,
    )

    # 3. Build T1..T10 tamper fixtures + 2^32 narrowing regression check in scratch/phase0_l3_final4/cpp/tamper/
    print("[Probe 0.2] Generating T1..T10 tamper fixtures + 2^32 slot-narrowing regression check...", flush=True)
    base_n11_cert = json.loads(gzip.decompress(N11_CERT_GZ_PATH.read_bytes()).decode("utf-8"))
    tamper_dir = SCRATCH_DIR / "tamper"
    narrowing_reg = verify_narrowing_overflow_tamper_regression(CLI_BIN, base_n11_cert, tamper_dir)
    print(
        f"  -> Narrowing tamper slot {narrowing_reg['original_slot']} -> {narrowing_reg['tampered_slot']}: "
        f"1t rejected ({narrowing_reg['modes']['1t']['stderr']}) | "
        f"18t rejected ({narrowing_reg['modes']['18t']['stderr']})",
        flush=True,
    )
    tamper_list = build_n11_tamper_fixtures(base_n11_cert, tamper_dir)
    del base_n11_cert  # free Python copy before launching 18-core C++ benchmark

    # 4. Execute Probe 0.2 (Benchmark 1) in C++20
    raw_p02_path = SCRATCH_DIR / "probe02_raw.json"
    cmd_p02 = [
        str(CLI_BIN),
        "probe02",
        "--huang-json",
        str(HUANG_JSON_PATH),
        "--n11-cert",
        str(N11_CERT_GZ_PATH),
        "--out",
        str(raw_p02_path),
    ]
    for tid, tpath, _desc in tamper_list:
        cmd_p02.extend(["--tamper", tid, str(tpath)])

    t_p02_0 = time.perf_counter()
    subprocess.run(cmd_p02, check=True)
    p02_wall_sec = round(time.perf_counter() - t_p02_0, 4)

    raw_p02 = json.loads(raw_p02_path.read_text(encoding="utf-8"))
    # Annotate tamper descriptions
    desc_map = {tid: desc for tid, _, desc in tamper_list}
    for tf in raw_p02["stress_and_tamper"]["tamper_fixtures"]:
        tf["mutation"] = desc_map.get(tf["id"], "")

    gate_p0_0 = evaluate_gate_p0_0(raw_p02)

    # Clean up bulky scratch tamper JSON files right after Probe 0.2
    for _, tpath, _ in tamper_list:
        tpath.unlink(missing_ok=True)

    probe02_report = {
        "schema": "project103.gpu_certified.phase0.probe02_benchmark1.v1",
        "spec": "research/specs/007-gpu-certified-geometry-phase0.spec.md (v11)",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "colab_cu_spent": 0.0,
        "evaluated_confirm_sizes": [],
        "frozen_inputs": {
            "huang_zenodo_v1_sha256": huang_sha,
            "n11_certificate_gz_sha256": n11_sha,
            "n11_receipt_elapsed_sec": n11_receipt["elapsed_sec"],
        },
        "elapsed_wall_sec": p02_wall_sec,
        "gate_p0_0": gate_p0_0,
        "standalone_verify_n11_streaming_rss": {
            "contract_ceiling_mib": 50.0,
            "single_thread_1t": standalone_1t,
            "multi_thread_18t": standalone_18t,
        },
        "narrowing_overflow_regression": narrowing_reg,
        "n_unknown": 0,
        "unknown_fields": [],
        **raw_p02,
    }
    OUT_PROBE02_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_PROBE02_JSON.write_text(
        json.dumps(probe02_report, indent=2, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    print(
        f"[Probe 0.2] DONE in {p02_wall_sec:.2f}s | Gate P0-0 = {gate_p0_0['verdict']} | "
        f"Top-500 Farkas recovery = {raw_p02['top500_farkas']['farkas_recovery_rate']:.6f} | "
        f"Tamper = {raw_p02['stress_and_tamper']['tamper_rejections']}/10 | "
        f"Clock 1B n=11 (prod+rep) = {raw_p02['clock_1b']['n11']['production_plus_replay_sec_18t']:.3f}s",
        flush=True,
    )

    # 5. Strictly gate Probe 0.3 on Gate P0-0 == PASS!
    if gate_p0_0["verdict"] != "PASS":
        raise RuntimeError(f"Gate P0-0 did not PASS ({gate_p0_0['verdict']}); halting before Probe 0.3!")

    if args.probe02_only:
        verify_no_binaries_in_gpu_certified()
        return 0

    v_18c_total = float(raw_p02["clock_1b"]["n11"]["production_plus_replay_leaves_per_sec_18t"])
    v_18c_nontriv = float(raw_p02["clock_1b"]["n11"]["nontrivial_leaves_per_sec_18t"])

    print("[Probe 0.3] Gate P0-0 == PASS -> Running sealed stratified census for n = 12 and n = 10...", flush=True)
    t_p03_0 = time.perf_counter()
    res_n12 = run_probe03_for_size(
        huang_data=huang_data,
        n=12,
        decile_seed=103022,
        walk_seed=103122,
        v_18c_total_lps=v_18c_total,
        v_18c_nontriv_lps=v_18c_nontriv,
    )
    res_n10 = run_probe03_for_size(
        huang_data=huang_data,
        n=10,
        decile_seed=103020,
        walk_seed=103120,
        v_18c_total_lps=v_18c_total,
        v_18c_nontriv_lps=v_18c_nontriv,
    )
    p03_wall_sec = round(time.perf_counter() - t_p03_0, 4)

    unknown_fields_03: list[str] = []
    for sz_key, sz_obj in (("12", res_n12), ("10", res_n10)):
        if sz_obj["decile_seed"] is None:
            # Full census evaluated 100% of S_split (zero decile subsampling needed)
            pass

    # Determine recommended Track 1 execution order if either/both pass CPU direct/extended
    route_summary = {
        "n12_verdict": res_n12["gate_p0_1"]["verdict"],
        "n10_verdict": res_n10["gate_p0_1"]["verdict"],
        "smaller_L_est_first": 12 if res_n12["L_est"] <= res_n10["L_est"] else 10,
    }

    probe03_report = {
        "schema": "project103.gpu_certified.phase0.probe03_benchmark2a_census.v1",
        "spec": "research/specs/007-gpu-certified-geometry-phase0.spec.md (v11)",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "prerequisite_gate_p0_0": gate_p0_0["verdict"],
        "colab_cu_spent": 0.0,
        "evaluated_confirm_sizes": [],
        "elapsed_wall_sec": p03_wall_sec,
        "total_probe02_03_wall_sec": round(time.perf_counter() - t_all, 4),
        "route_summary": route_summary,
        "n_unknown": len(unknown_fields_03),
        "unknown_fields": unknown_fields_03,
        "sizes": {
            "12": res_n12,
            "10": res_n10,
        },
    }
    OUT_PROBE03_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_PROBE03_JSON.write_text(
        json.dumps(probe03_report, indent=2, allow_nan=False) + "\n",
        encoding="utf-8",
    )

    verify_no_binaries_in_gpu_certified()
    print(
        f"[Probe 0.3] DONE in {p03_wall_sec:.2f}s!\n"
        f"  n=12: N_d0={res_n12['N_d0']:,}, |S_split|={res_n12['S_split_count']:,}, "
        f"EXACT_LB={res_n12['EXACT_LB']:,}, L_est={res_n12['L_est_sci']} "
        f"(CI95={res_n12['L_est_ci95_sci']}), S_1%={res_n12['S_1pct']:.4f}, "
        f"T_CPU={res_n12['calibrated_T_CPU']['binding_hours']:.4f}h -> {res_n12['gate_p0_1']['verdict']}\n"
        f"  n=10: N_d0={res_n10['N_d0']:,}, |S_split|={res_n10['S_split_count']:,}, "
        f"EXACT_LB={res_n10['EXACT_LB']:,}, L_est={res_n10['L_est_sci']} "
        f"(CI95={res_n10['L_est_ci95_sci']}), S_1%={res_n10['S_1pct']:.4f}, "
        f"T_CPU={res_n10['calibrated_T_CPU']['binding_hours']:.4f}h -> {res_n10['gate_p0_1']['verdict']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
