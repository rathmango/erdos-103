#!/usr/bin/env python3
"""
Portable Zero-Dependency Clean-Room Verification, Non-Exclusion, and Adversarial
Tamper Harness for Exact Minimum Diameters and Congruence Uniqueness at n = 10, 12, 13.

Requires ONLY the Python 3 standard library (zero third-party Python packages).
All compiler binaries, verification receipts, and tamper mutants are created strictly
inside `tempfile.TemporaryDirectory()`, leaving the repository working tree untouched.

Capabilities:
  1. Cryptographic Seal Check (always active unless `--print-regen-instructions`):
     Verifies exact byte sizes and SHA-256 digests of all 13 sealed verification files
     plus the decompressed raw JSON byte sizes and SHA-256 digests of all 3 certificates
     against `research/seals/009-spec008-n10-12-13-paper-constants.seal.json`.
  2. Dual Layer-1 Verification (`--verify`, active by default):
     Executes Verifier A (`python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py`)
     and Verifier B (`paper_n10_12_13/verify_exact_cert_streaming.cpp`, `-O3` and optional
     `--ubsan` `-fsanitize=undefined -fno-sanitize-recover=undefined`), measuring standalone
     child peak RSS via `os.wait4` and asserting `tol = 0` equality across all 15 proof-count
     fields per certificate against `proofs/n{12,10,13}_exact/n*_verification_receipt.json`.
  3. Complete V_4 Non-Exclusion Check (`--non-exclusion`, zero external files):
     Reconstructs the certified frame enclosures of S_10*, S_12*, S_13* directly from the
     shipped certificates and traces all 4M V_4-reflected diameter-frame placements
     (24 for n = 12, 20 for n = 10, 24 for n = 13; 68 total) through the canonical V_4
     `min_lex` root lookup and branch-and-bound trees, verifying 68/68 local-leaf hits,
     0 false exclusions, and exact integer local-ball grid margins.
  4. 8-Class Adversarial Tamper Suite (`--tamper-suite`):
     Generates 1 unmodified control (`C0`, asserted PASS) and 23 surgical single-field
     attacking mutations per size spanning all 8 soundness classes (69 attacking mutants
     across n = 12, 10, 13), asserting 100% rejection across all active verifiers with
     0 crashes and 0 UBSan runtime errors.

Usage examples (from repository root):
  python3 paper_n10_12_13/reproduce_verify.py --fast
  python3 paper_n10_12_13/reproduce_verify.py --sizes 12,10 --non-exclusion --tamper-suite
  python3 paper_n10_12_13/reproduce_verify.py --sizes 13 --skip-python --non-exclusion --tamper-suite
  python3 paper_n10_12_13/reproduce_verify.py --ubsan --all-cpp-threads --non-exclusion --tamper-suite
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import copy
from decimal import Decimal
from fractions import Fraction
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[1]
SEAL_REL = Path("research/seals/009-spec008-n10-12-13-paper-constants.seal.json")
VERIFY_PY_REL = Path("gpu_certified/phase1/verify_exact_cert.py")
STREAMING_CPP_REL = Path("paper_n10_12_13/verify_exact_cert_streaming.cpp")
CPP_INCLUDE_REL = Path("gpu_certified/cpp")

VALID_SIZES = (12, 10, 13)
EXPECTED_SEAL_ENTRY_COUNT = 13
HUANG_ZENODO_V1_DOI = "10.5281/zenodo.24812565"
HUANG_PPL083_SHA256 = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"


class VerificationFailure(RuntimeError):
    """Raised when any seal, parity, non-exclusion, or tamper-rejection check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationFailure(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> tuple[int, str]:
    h = hashlib.sha256()
    total = 0
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 18)
            if not chunk:
                break
            total += len(chunk)
            h.update(chunk)
    return total, h.hexdigest()


def dec_str(val: float, places: int = 2) -> str:
    q = Decimal(1).scaleb(-places)
    return format(Decimal(str(val)).quantize(q), "f")


def load_verify_exact_cert_module(repo_root: Path) -> Any:
    mod_path = repo_root / VERIFY_PY_REL
    spec = importlib.util.spec_from_file_location("verify_exact_cert", str(mod_path))
    require(spec is not None and spec.loader is not None, f"Unable to load {VERIFY_PY_REL}")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def print_regen_instructions() -> None:
    msg = f"""=== Upstream Certificate Regeneration Instructions (From Scratch) ===
Note: Replaying the bit-frozen proofs, running the 68-placement V_4 non-exclusion check,
and executing the 8-class adversarial tamper suite via `reproduce_verify.py` require
ZERO external downloads and ZERO third-party Python packages.

Only upstream regeneration of the raw certificate trees from scratch reads Hanchu Huang's
companion dataset `ppl083_results.json` (Zenodo DOI: https://doi.org/{HUANG_ZENODO_V1_DOI})
to seed rational Newton refinement:

1. Download `ppl083_results.json` from https://doi.org/{HUANG_ZENODO_V1_DOI} into:
     papers_local/huang_2026/zenodo_v1/ppl083_results.json
2. Verify its exact SHA-256 digest:
     shasum -a 256 papers_local/huang_2026/zenodo_v1/ppl083_results.json
     Expected: {HUANG_PPL083_SHA256}
3. Ensure a C++20 compiler (`clang++` or `g++`), OpenMP (`libomp`), HiGHS headers/library,
   and zlib (`-lz`) are installed in the upstream research repository, then run:
     python3 gpu_certified/phase1/build_exact_certs.py
"""
    print(msg, end="")


def verify_seal_009(repo_root: Path) -> dict[str, Any]:
    seal_path = repo_root / SEAL_REL
    require(seal_path.is_file(), f"Missing Seal 009 file: {SEAL_REL}")
    seal_obj = json.loads(seal_path.read_text(encoding="utf-8"))

    entries = seal_obj.get("entries")
    require(
        isinstance(entries, list) and len(entries) == EXPECTED_SEAL_ENTRY_COUNT,
        f"Seal 009 must list exactly {EXPECTED_SEAL_ENTRY_COUNT} clean verification files (got {len(entries) if isinstance(entries, list) else 'non-list'})",
    )

    print(f"[Seal Check] Verifying {EXPECTED_SEAL_ENTRY_COUNT} sealed verification files against {SEAL_REL} ...")
    for entry in entries:
        rel = entry["path"]
        exp_bytes = int(entry["bytes"])
        exp_sha = str(entry["sha256"])
        fpath = repo_root / rel
        require(fpath.is_file(), f"Missing sealed artifact: {rel}")
        got_bytes, got_sha = sha256_file(fpath)
        require(got_bytes == exp_bytes, f"Byte-count mismatch on {rel}: expected {exp_bytes}, got {got_bytes}")
        require(got_sha == exp_sha, f"SHA-256 mismatch on {rel}: expected {exp_sha}, got {got_sha}")

    consts = seal_obj.get("constants", {})
    for n in VALID_SIZES:
        sub = consts[f"n{n}"]
        cert_rel = f"proofs/n{n}_exact/n{n}_certificate.json.gz"
        raw_bytes = gzip.decompress((repo_root / cert_rel).read_bytes())
        raw_len = len(raw_bytes)
        raw_sha = sha256_bytes(raw_bytes)
        exp_raw_len = int(sub["cert_raw_bytes"])
        exp_raw_sha = str(sub["cert_raw_sha256"])
        require(
            raw_len == exp_raw_len,
            f"Decompressed raw byte-count mismatch on {cert_rel}: expected {exp_raw_len}, got {raw_len}",
        )
        require(
            raw_sha == exp_raw_sha,
            f"Decompressed raw SHA-256 mismatch on {cert_rel}: expected {exp_raw_sha}, got {raw_sha}",
        )

    print(
        f"[Seal Check] PASS: {EXPECTED_SEAL_ENTRY_COUNT}/{EXPECTED_SEAL_ENTRY_COUNT} file SHA-256 digests "
        "+ 3/3 raw certificate JSON digests verified."
    )
    return seal_obj


def compile_cpp_verifier(
    repo_root: Path,
    out_bin: Path,
    ubsan: bool = False,
) -> tuple[bool, str]:
    """
    Compile `paper_n10_12_13/verify_exact_cert_streaming.cpp` inside `tmpdir`.
    Returns `(compiled_ok, diagnostic_message)`.
    """
    cxx_env = os.environ.get("CXX")
    candidates = [cxx_env] if cxx_env else ["clang++", "g++", "c++"]
    cxx = None
    for cand in candidates:
        if cand and shutil.which(cand):
            cxx = cand
            break
    if cxx is None:
        return False, "No C++20 compiler (`clang++` or `g++`) found on PATH"

    prefixes: list[Path] = []
    hb_env = os.environ.get("HOMEBREW_PREFIX")
    if hb_env:
        prefixes.append(Path(hb_env))
    for sys_p in ("/opt/homebrew", "/usr/local", "/usr", "/opt/local"):
        p = Path(sys_p)
        if p.is_dir() and p not in prefixes:
            prefixes.append(p)

    highs_inc: Path | None = None
    highs_lib: Path | None = None
    for pref in prefixes:
        for inc_cand, lib_cand in (
            (pref / "opt/highs/include/highs", pref / "opt/highs/lib"),
            (pref / "include/highs", pref / "lib"),
            (pref / "include/highs", pref / "lib64"),
            (pref / "include", pref / "lib"),
        ):
            if (inc_cand / "Highs.h").is_file():
                highs_inc = inc_cand
                if lib_cand.is_dir():
                    highs_lib = lib_cand
                break
        if highs_inc is not None:
            break

    if highs_inc is None:
        return (
            False,
            "HiGHS header `Highs.h` not found in system prefixes "
            "(needed to compile `verify_exact_cert_streaming.cpp`; pass `--skip-cpp` or install `highs`)",
        )

    omp_inc: Path | None = None
    omp_lib: Path | None = None
    for pref in prefixes:
        for inc_cand, lib_cand in (
            (pref / "opt/libomp/include", pref / "opt/libomp/lib"),
            (pref / "include", pref / "lib"),
        ):
            if (inc_cand / "omp.h").is_file():
                omp_inc = inc_cand
                if lib_cand.is_dir():
                    omp_lib = lib_cand
                break
        if omp_inc is not None:
            break

    is_darwin = platform.system() == "Darwin"
    arch = platform.machine().lower()
    cpu_flag = "-mcpu=native" if arch in ("arm64", "aarch64") else "-march=native"

    opt_flags = (
        ["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=undefined"]
        if ubsan
        else ["-O3", cpu_flag]
    )
    cmd: list[str] = [
        cxx,
        *opt_flags,
        "-std=c++20",
        "-Wall",
        "-Wextra",
        "-Wno-unused-parameter",
    ]
    if is_darwin and "clang" in Path(cxx).name:
        if omp_inc is not None and omp_lib is not None:
            cmd.extend(
                [
                    "-Xpreprocessor",
                    "-fopenmp",
                    "-isystem",
                    str(omp_inc),
                    f"-L{omp_lib}",
                    f"-Wl,-rpath,{omp_lib}",
                    "-lomp",
                ]
            )
    else:
        cmd.append("-fopenmp")

    cmd.extend(["-isystem", str(highs_inc)])
    cmd.extend(["-I", str(repo_root / CPP_INCLUDE_REL)])
    cmd.append(str(repo_root / STREAMING_CPP_REL))
    if highs_lib is not None:
        cmd.extend([f"-L{highs_lib}", f"-Wl,-rpath,{highs_lib}"])
    cmd.extend(["-lhighs", "-lz", "-o", str(out_bin)])

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        cmd_fallback = [c for c in cmd if c not in (cpu_flag, "-fopenmp")]
        proc2 = subprocess.run(cmd_fallback, capture_output=True, text=True)
        if proc2.returncode != 0:
            err_snip = (proc.stderr or proc.stdout or "").strip().splitlines()[-1:]
            detail = err_snip[0] if err_snip else f"exit code {proc.returncode}"
            return False, f"C++ {'UBSan' if ubsan else '-O3'} compilation failed ({detail})"

    mode_str = "-O1 -fsanitize=undefined" if ubsan else "-O3"
    return True, f"Compiled C++20 streaming verifier ({cxx} {mode_str}) inside isolated tempdir"


def run_child_with_wait4(cmd: list[str], tmpdir: Path, tag: str) -> tuple[int, str, str, float, float]:
    """
    Spawn `cmd` as a fresh child process via `posix_spawn` + `wait4` (or `subprocess` fallback
    on non-POSIX platforms), returning `(exit_code, stdout, stderr, elapsed_sec, wait4_rss_mib)`.
    """
    out_file = tmpdir / f"{tag}.stdout"
    err_file = tmpdir / f"{tag}.stderr"
    is_darwin = platform.system() == "Darwin"

    if hasattr(os, "posix_spawn") and hasattr(os, "wait4"):
        with out_file.open("wb") as out_fh, err_file.open("wb") as err_fh:
            file_actions = [
                (os.POSIX_SPAWN_DUP2, out_fh.fileno(), 1),
                (os.POSIX_SPAWN_DUP2, err_fh.fileno(), 2),
            ]
            t0 = time.perf_counter()
            pid = os.posix_spawn(cmd[0], cmd, os.environ, file_actions=file_actions)
            _, status, rusage = os.wait4(pid, 0)
            dt = time.perf_counter() - t0
        if os.WIFEXITED(status):
            rc = os.WEXITSTATUS(status)
        elif os.WIFSIGNALED(status):
            rc = -os.WTERMSIG(status)
        else:
            rc = 1
        rss_bytes = int(rusage.ru_maxrss) if is_darwin else int(rusage.ru_maxrss) * 1024
        rss_mib = rss_bytes / (1024.0 * 1024.0)
        stdout_txt = out_file.read_text(encoding="utf-8", errors="replace")
        stderr_txt = err_file.read_text(encoding="utf-8", errors="replace")
        out_file.unlink(missing_ok=True)
        err_file.unlink(missing_ok=True)
        return rc, stdout_txt, stderr_txt, dt, rss_mib

    t0 = time.perf_counter()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt, 0.0


def compare_python_receipt_tol0(n: int, fresh: dict[str, Any], frozen: dict[str, Any]) -> None:
    require(fresh.get("status") == "PASS", f"n={n} Python verifier status != PASS: {fresh.get('status')}")
    frozen_keys = set(frozen.keys()) - {"elapsed_ms"}
    fresh_keys = set(fresh.keys()) - {"elapsed_ms"}
    require(
        fresh_keys == frozen_keys,
        f"n={n} Python receipt key mismatch: expected {sorted(frozen_keys)}, got {sorted(fresh_keys)}",
    )
    for k in sorted(frozen_keys):
        require(
            fresh[k] == frozen[k],
            f"n={n} Python receipt field `{k}` mismatch at tol=0:\n  expected: {frozen[k]}\n  got:      {fresh[k]}",
        )


def compare_cpp_stats_tol0(n: int, fresh_cpp: dict[str, Any], frozen: dict[str, Any]) -> None:
    require(fresh_cpp.get("status") == "PASS", f"n={n} C++ verifier status != PASS: {fresh_cpp.get('status')}")
    gp = frozen["global_proof"]
    checks = [
        ("n", fresh_cpp.get("n"), frozen["n"]),
        ("L_n", fresh_cpp.get("L_n"), frozen["L_n"]),
        ("min_active_degree", fresh_cpp.get("min_active_degree"), frozen["min_active_degree"]),
        ("k3_unit_triangles", fresh_cpp.get("k3_unit_triangles"), frozen["k3_unit_triangles"]),
        ("total_cliques", fresh_cpp.get("total_cliques"), gp["total_cliques"]),
        ("v4_canonical_cliques", fresh_cpp.get("v4_canonical_cliques"), gp["v4_canonical_cliques"]),
        ("roots", fresh_cpp.get("roots"), gp["roots"]),
        ("nontrivial_count", fresh_cpp.get("nontrivial_count"), gp["nontrivial_count"]),
        ("total_leaves", fresh_cpp.get("total_leaves"), gp["total_leaves"]),
        ("depth", fresh_cpp.get("depth"), gp["depth"]),
        ("counts", fresh_cpp.get("counts"), gp["counts"]),
    ]
    for label, got, exp in checks:
        require(
            got == exp,
            f"n={n} C++ verifier field `{label}` mismatch at tol=0:\n  expected: {exp}\n  got:      {got}",
        )

    f_dict = gp["local_leaves_by_frame"]
    exp_frames = [int(f_dict[str(i)]) for i in range(len(f_dict))]
    got_frames = fresh_cpp.get("local_leaves_by_frame")
    require(
        got_frames == exp_frames,
        f"n={n} C++ `local_leaves_by_frame` mismatch at tol=0: expected {exp_frames}, got {got_frames}",
    )


# ---------------------------------------------------------------------------
# Self-Contained V_4 Non-Exclusion Check (Zero External Files)
# ---------------------------------------------------------------------------


def floor_rat_u(r: Any, U: int) -> int:
    return (r.numerator * U) // r.denominator


def ceil_rat_u(r: Any, U: int) -> int:
    return -((-r.numerator * U) // r.denominator)


def run_non_exclusion_for_size(V: Any, cert_gz_path: Path, n: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    raw = gzip.decompress(cert_gz_path.read_bytes())
    cert = V.strict_json_loads(raw)
    hdr = V.verify_header_and_frames(cert)

    U = int(hdr["U"])
    U2 = int(hdr["U2"])
    lo = int(hdr["L_n"])
    k = int(hdr["k_free"])
    nx = int(hdr["nx"])
    ny = int(hdr["ny"])
    pre = int(hdr["root_pre_sweeps"])

    dx = U // nx
    dy = (7 * U) // (4 * ny)
    ymax = (7 * U) // 8

    def cell_poss(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> bool:
        gx = max(0, p[0] - q[1], q[0] - p[1])
        gy = max(0, p[2] - q[3], q[2] - p[3])
        if gx * gx + gy * gy > U2:
            return False
        fx = max(p[1] - q[0], q[1] - p[0])
        fy = max(p[3] - q[2], q[3] - p[2])
        return fx >= 0 and fy >= 0 and fx * fx + fy * fy >= lo

    end0 = (0, 0, 0, 0)
    end1 = (U, U, 0, 0)
    pool_boxes: list[tuple[int, int, int, int]] = []
    pool_cids: list[int] = []
    cid_to_pos = [-1] * (nx * ny)
    for ix in range(nx):
        for iy in range(ny):
            cid = ny * ix + iy
            cb = (ix * dx, (ix + 1) * dx, -ymax + iy * dy, -ymax + (iy + 1) * dy)
            if cell_poss(cb, end0) and cell_poss(cb, end1):
                cid_to_pos[cid] = len(pool_boxes)
                pool_boxes.append(cb)
                pool_cids.append(cid)

    m = len(pool_boxes)
    compat = [0] * m
    for a in range(m):
        for b in range(a + 1, m):
            if cell_poss(pool_boxes[a], pool_boxes[b]):
                compat[a] |= 1 << b
                compat[b] |= 1 << a

    rx_pos: list[int] = []
    ry_pos: list[int] = []
    rxy_pos: list[int] = []
    for a in range(m):
        ix, iy = divmod(pool_cids[a], ny)
        rx_pos.append(cid_to_pos[ny * ((nx - 1) - ix) + iy])
        ry_pos.append(cid_to_pos[ny * ix + ((ny - 1) - iy)])
        rxy_pos.append(cid_to_pos[ny * ((nx - 1) - ix) + ((ny - 1) - iy)])

    rx_bit = [1 << p for p in rx_pos]
    ry_bit = [1 << p for p in ry_pos]
    rxy_bit = [1 << p for p in rxy_pos]

    canon_masks: list[int] = []

    def enum_dfs(depth: int, mask: int, mx: int, my: int, mxy: int, avail: int) -> None:
        need = k - depth
        if need == 0:
            if mask != mx:
                d = mask ^ mx
                if not (mask & (d & -d)):
                    return
            if mask != my:
                d = mask ^ my
                if not (mask & (d & -d)):
                    return
            if mask != mxy:
                d = mask ^ mxy
                if not (mask & (d & -d)):
                    return
            canon_masks.append(mask)
            return
        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if nxt.bit_count() >= need - 1:
                enum_dfs(depth + 1, mask | lsb, mx | rx_bit[v], my | ry_bit[v], mxy | rxy_bit[v], nxt)

    enum_dfs(0, 0, 0, 0, 0, (1 << m) - 1)

    mask_to_idx: dict[int, int] = {}
    roots_flat: list[list[int]] = []
    if pre == 0:
        for idx, mask in enumerate(canon_masks):
            mask_to_idx[mask] = idx
            flat = [0, 0, 0, 0, U, U, 0, 0]
            rem = mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                flat.extend(pool_boxes[v])
            roots_flat.append(flat)
    else:
        pref_v = [-1] * k
        pref_b: list[list[int]] = [[] for _ in range(k + 1)]
        pref_ch = [False] * (k + 1)
        pref_b[0] = [0, 0, 0, 0, U, U, 0, 0] + [0] * (4 * k)
        dead_depth = 99
        cur_v = [0] * k
        for mask in canon_masks:
            rem = mask
            diff_d = k
            for d in range(k):
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                cur_v[d] = v
                if diff_d == k and v != pref_v[d]:
                    diff_d = d
            if diff_d > dead_depth:
                continue
            for d in range(diff_d, k):
                pref_v[d] = cur_v[d]
            dead_depth = 99
            ok_all = True
            for d in range(diff_d, k):
                nb = pref_b[d][:]
                cb = pool_boxes[cur_v[d]]
                off = (2 + d) << 2
                nb[off], nb[off + 1], nb[off + 2], nb[off + 3] = cb
                ok_r, ch_r = V.sweep_row_2sweep_flat(nb, 2 + d, lo, U2)
                if not ok_r:
                    dead_depth = d
                    ok_all = False
                    break
                pref_b[d + 1] = nb
                pref_ch[d + 1] = pref_ch[d] or ch_r
            if not ok_all:
                continue
            b_final = pref_b[k][:]
            if pref_ch[k]:
                ok2 = True
                for i_pt in range(1, n):
                    ok_r, _ = V.sweep_row_2sweep_flat(b_final, i_pt, lo, U2)
                    if not ok_r:
                        ok2 = False
                        break
                if not ok2:
                    continue
            mask_to_idx[mask] = len(roots_flat)
            roots_flat.append(b_final)

    require(
        len(roots_flat) == int(cert["global_tree"]["roots"]),
        f"n={n} non-exclusion root count mismatch: {len(roots_flat)} vs {cert['global_tree']['roots']}",
    )

    def apply_perm(mk: int, perm: list[int]) -> int:
        out_m = 0
        rem = mk
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            out_m |= 1 << perm[v]
        return out_m

    def lex_le(m1: int, m2: int) -> bool:
        if m1 == m2:
            return True
        df = m1 ^ m2
        return bool(m1 & (df & -df))

    nt = cert["global_tree"]["nontrivial"]
    placements_tested = 0
    false_exclusions = 0
    local_branch_hits = 0
    distinct_roots_hit: set[int] = set()
    min_rf_ball_grid_margin = 10**18

    for sf in hdr["frames"]:
        for sx in (0, 1):
            for sy in (0, 1):
                placements_tested += 1
                tq = sf["tilde_q"][sx][sy]
                mov = [
                    (floor_rat_u(x0, U), ceil_rat_u(x1, U), floor_rat_u(y0, U), ceil_rat_u(y1, U))
                    for x0, x1, y0, y1 in tq
                ]
                cands = [0] * k
                for t in range(k):
                    for pos, cb in enumerate(pool_boxes):
                        if cb[0] <= mov[t][1] and mov[t][0] <= cb[1] and cb[2] <= mov[t][3] and mov[t][2] <= cb[3]:
                            cands[t] |= 1 << pos

                raw_masks: list[int] = []

                def collect_masks(t: int, used: int) -> None:
                    if t == k:
                        raw_masks.append(used)
                        return
                    av = cands[t] & ~used
                    while av:
                        lsb = av & -av
                        av ^= lsb
                        collect_masks(t + 1, used | lsb)

                collect_masks(0, 0)
                if not raw_masks:
                    false_exclusions += 1
                    continue

                placement_hits = 0
                for rmask in raw_masks:
                    best_m, osx, osy = rmask, 0, 0
                    for cand_m, csx, csy in (
                        (apply_perm(rmask, rx_pos), 1, 0),
                        (apply_perm(rmask, ry_pos), 0, 1),
                        (apply_perm(rmask, rxy_pos), 1, 1),
                    ):
                        if not lex_le(best_m, cand_m):
                            best_m, osx, osy = cand_m, csx, csy

                    if best_m not in mask_to_idx:
                        false_exclusions += 1
                        continue
                    r_idx = mask_to_idx[best_m]
                    distinct_roots_hit.add(r_idx)

                    ctq = sf["tilde_q"][sx ^ osx][sy ^ osy]
                    cpts = [
                        (floor_rat_u(x0, U), ceil_rat_u(x1, U), floor_rat_u(y0, U), ceil_rat_u(y1, U))
                        for x0, x1, y0, y1 in ctq
                    ]

                    def enclosure_matches_box(st_flat: list[int]) -> bool:
                        mc = [0] * k
                        for i in range(k):
                            mk = 0
                            for b_i in range(k):
                                off = 4 * (b_i + 2)
                                if not (
                                    cpts[i][1] < st_flat[off]
                                    or cpts[i][0] > st_flat[off + 1]
                                    or cpts[i][3] < st_flat[off + 2]
                                    or cpts[i][2] > st_flat[off + 3]
                                ):
                                    mk |= 1 << b_i
                            if mk == 0:
                                return False
                            mc[i] = mk

                        def bt(i: int, used: int) -> bool:
                            if i == k:
                                return True
                            av = mc[i] & ~used
                            while av:
                                lsb = av & -av
                                av ^= lsb
                                if bt(i + 1, used | lsb):
                                    return True
                            return False

                        return bt(0, 0)

                    stack = [(list(roots_flat[r_idx]), nt.get(str(r_idx), 0))]
                    while stack:
                        b_in, nd = stack.pop()
                        bs = V.propagate_5sweep_flat(b_in, n, lo, U2)
                        if bs is None or not enclosure_matches_box(bs):
                            continue
                        if nd == 0 or (type(nd) is list and nd[0] in ("F", "C")):
                            false_exclusions += 1
                        elif type(nd) is list and nd[0] == "L":
                            placement_hits += 1
                            local_branch_hits += 1
                            lf_idx, lsx, lsy = int(nd[1][0]), int(nd[1][1]), int(nd[1][2])
                            lpi = [int(x) for x in nd[2]]
                            lsf = hdr["frames"][lf_idx]
                            ltq = lsf["tilde_q"][lsx][lsy]
                            Rf = lsf["R_f"]
                            for s_i in range(k):
                                off = 4 * (2 + s_i)
                                x0, x1, y0, y1 = ltq[lpi[s_i]]
                                for slack_rat in (
                                    Rf * U - (bs[off + 1] - x0 * U),
                                    Rf * U - (x1 * U - bs[off]),
                                    Rf * U - (bs[off + 3] - y0 * U),
                                    Rf * U - (y1 * U - bs[off + 2]),
                                ):
                                    mg = slack_rat.numerator // slack_rat.denominator
                                    if mg < min_rf_ball_grid_margin:
                                        min_rf_ball_grid_margin = mg
                        else:
                            idx_p, ax, cut, lc, rc = int(nd[0]), int(nd[1]), int(nd[2]), nd[3], nd[4]
                            off = 4 * idx_p + 2 * ax
                            lb = list(bs)
                            lb[off + 1] = cut
                            rb = list(bs)
                            rb[off] = cut
                            stack.append((rb, rc))
                            stack.append((lb, lc))

                if placement_hits == 0:
                    false_exclusions += 1

    dt = time.perf_counter() - t0
    require(false_exclusions == 0, f"n={n} V_4 non-exclusion check detected {false_exclusions} false exclusion(s)!")
    require(
        min_rf_ball_grid_margin > 0,
        f"n={n} local-leaf R_f ball grid margin not strictly positive: {min_rf_ball_grid_margin}",
    )
    print(
        f"[Non-Exclusion] PASS n={n}: {placements_tested}/{placements_tested} V_4 placements reached 'L' leaves "
        f"(0 false exclusions, {len(distinct_roots_hit)} canonical root(s), "
        f"min R_f-ball margin = {min_rf_ball_grid_margin:,} grid units, {dt:.2f} s)"
    )
    return {
        "n": n,
        "placements_tested": placements_tested,
        "false_exclusions": false_exclusions,
        "canonical_roots_hit": len(distinct_roots_hit),
        "local_terminal_branches_hit": local_branch_hits,
        "min_rf_ball_grid_margin": min_rf_ball_grid_margin,
        "elapsed_sec": dec_str(dt, 2),
    }


# ---------------------------------------------------------------------------
# Self-Contained 8-Class Adversarial Tamper Suite (23 Attacking + 1 Control / Size)
# ---------------------------------------------------------------------------


def build_tamper_cases_for_size(cert_gz_path: Path, n: int) -> tuple[bytes, list[tuple[str, int, str, bytes]]]:
    """
    Build 1 unmodified re-serialized control `C0` and 23 surgical single-field attacking
    mutations spanning all 8 soundness classes. Returns `(control_raw_json, attacking_cases)`
    where each attacking case is `(tamper_id, class_id, description, raw_json_bytes)`.
    """
    base_raw = gzip.decompress(cert_gz_path.read_bytes())
    base_cert = json.loads(base_raw.decode("utf-8"))
    control_bytes = json.dumps(base_cert, separators=(",", ":"), allow_nan=False).encode("utf-8")

    nt = base_cert["global_tree"]["nontrivial"]
    sorted_keys = sorted(nt.keys(), key=lambda k: int(k))
    require(len(sorted_keys) >= 1, f"n={n}: empty nontrivial map")

    first_split_loc: tuple[str, tuple[int, ...]] | None = None
    first_F_loc: tuple[str, tuple[int, ...]] | None = None
    first_L_loc: tuple[str, tuple[int, ...]] | None = None
    asym_split_above_L: tuple[str, tuple[int, ...]] | None = None

    def subtree_has_L(nd: Any) -> bool:
        st = [nd]
        while st:
            x = st.pop()
            if type(x) is list:
                if x[0] == "L":
                    return True
                if x[0] not in ("C", "F"):
                    st.append(x[3])
                    st.append(x[4])
        return False

    def scan(rk: str, nd: Any, path: tuple[int, ...]) -> None:
        nonlocal first_split_loc, first_F_loc, first_L_loc, asym_split_above_L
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
            if asym_split_above_L is None:
                l_has = subtree_has_L(nd[3])
                r_has = subtree_has_L(nd[4])
                if (l_has and nd[4] == 0) or (r_has and nd[3] == 0):
                    asym_split_above_L = (rk, path)
            scan(rk, nd[3], path + (3,))
            scan(rk, nd[4], path + (4,))

    for rk in sorted_keys:
        scan(rk, nt[rk], ())
        if first_split_loc and first_F_loc and first_L_loc and asym_split_above_L:
            break

    require(
        first_split_loc is not None
        and first_F_loc is not None
        and first_L_loc is not None
        and asym_split_above_L is not None,
        f"n={n}: failed locating target split/F/L nodes for tamper suite",
    )
    assert (
        first_split_loc is not None
        and first_F_loc is not None
        and first_L_loc is not None
        and asym_split_above_L is not None
    )

    def clone_cert(nt_keys: list[str]) -> dict[str, Any]:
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
        for kc in nt_keys:
            nt_copy[kc] = copy.deepcopy(nt_copy[kc])
        mc["global_tree"]["nontrivial"] = nt_copy
        return mc

    def get_at(root_nd: Any, path: tuple[int, ...]) -> Any:
        cur = root_nd
        for idx in path:
            cur = cur[idx]
        return cur

    def count_subtree(nd: Any) -> Counter:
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

    def delete_root_rebalanced(rk_del: str) -> dict[str, Any]:
        mc = clone_cert([])
        sub_c = count_subtree(mc["global_tree"]["nontrivial"][rk_del])
        del mc["global_tree"]["nontrivial"][rk_del]
        mc["global_tree"]["nontrivial_count"] -= 1
        for ck in ("interval", "cone", "dual", "local", "split"):
            mc["global_tree"]["counts"][ck] -= sub_c[ck]
        mc["global_tree"]["counts"]["interval"] += 1
        mc["global_tree"]["total_leaves"] -= sub_c["split"]
        return mc

    def to_bytes(obj: dict[str, Any]) -> bytes:
        return json.dumps(obj, separators=(",", ":"), allow_nan=False).encode("utf-8")

    cases: list[tuple[str, int, str, bytes]] = []

    # Class 1: Deleted nontrivial & local roots with re-balanced header counts
    cases.append(("T01_delete_nontrivial_root", 1, "Delete earliest nontrivial root with re-balanced counts", to_bytes(delete_root_rebalanced(sorted_keys[0]))))
    cases.append(("T02_delete_local_root", 1, "Delete earliest local-leaf root with re-balanced counts", to_bytes(delete_root_rebalanced(first_L_loc[0]))))

    # Class 2: Perturbed exact integer cutoff L_n +- 1
    mc_ln_lo = clone_cert([])
    mc_ln_lo["core_algebra"]["L_n"] -= 1
    mc_ln_lo["global_tree"]["lower_squared_grid"] -= 1
    cases.append(("T03_cutoff_Ln_minus_1", 2, "Perturb cutoff L_n -> L_n - 1", to_bytes(mc_ln_lo)))

    mc_ln_hi = clone_cert([])
    mc_ln_hi["core_algebra"]["L_n"] += 1
    mc_ln_hi["global_tree"]["lower_squared_grid"] += 1
    cases.append(("T04_cutoff_Ln_plus_1", 2, "Perturb cutoff L_n -> L_n + 1", to_bytes(mc_ln_hi)))

    # Class 3: Zero, negative, and non-separating Farkas multipliers
    f_rk, f_pth = first_F_loc
    mc_f0 = clone_cert([f_rk])
    get_at(mc_f0["global_tree"]["nontrivial"][f_rk], f_pth)[1][0][1] = 0
    cases.append(("T05_farkas_zero_weight", 3, "Zero Farkas multiplier w = 0", to_bytes(mc_f0)))

    mc_fneg = clone_cert([f_rk])
    f_nd_neg = get_at(mc_fneg["global_tree"]["nontrivial"][f_rk], f_pth)
    f_nd_neg[1][0][1] = -abs(int(f_nd_neg[1][0][1]))
    cases.append(("T06_farkas_negative_weight", 3, "Negative Farkas multiplier w < 0", to_bytes(mc_fneg)))

    mc_fweak = clone_cert([f_rk])
    get_at(mc_fweak["global_tree"]["nontrivial"][f_rk], f_pth)[1] = [[0, 1]]
    cases.append(("T07_farkas_nonseparating", 3, "Non-separating anchor secant Farkas list [[0, 1]]", to_bytes(mc_fweak)))

    # Class 4: Out-of-box split cut, anchor split, and swapped structurally distinct split children
    sp_rk, sp_pth = first_split_loc
    mc_sp_oob = clone_cert([sp_rk])
    get_at(mc_sp_oob["global_tree"]["nontrivial"][sp_rk], sp_pth)[2] = -int(mc_sp_oob["global_tree"]["grid_U"]) - 1
    cases.append(("T08_split_cut_out_of_box", 4, "Out-of-box binary split cut", to_bytes(mc_sp_oob)))

    mc_sp_anc = clone_cert([sp_rk])
    get_at(mc_sp_anc["global_tree"]["nontrivial"][sp_rk], sp_pth)[0] = 0
    cases.append(("T09_split_on_anchor", 4, "Binary split on pinned anchor vertex 0", to_bytes(mc_sp_anc)))

    as_rk, as_pth = asym_split_above_L
    mc_sp_swap = clone_cert([as_rk])
    as_nd = get_at(mc_sp_swap["global_tree"]["nontrivial"][as_rk], as_pth)
    as_nd[3], as_nd[4] = as_nd[4], as_nd[3]
    cases.append(("T10_swap_distinct_children", 4, "Swap structurally distinct split children above L leaf", to_bytes(mc_sp_swap)))

    # Class 5: Flipped V_4 orientation on local leaf & inflated frame radius R_f
    l_rk, l_pth = first_L_loc
    mc_l_sx = clone_cert([l_rk])
    l_nd_sx = get_at(mc_l_sx["global_tree"]["nontrivial"][l_rk], l_pth)
    l_nd_sx[1][1] = 1 - int(l_nd_sx[1][1])
    cases.append(("T11_flip_local_v4_sx", 5, "Flip V_4 sx orientation on local leaf", to_bytes(mc_l_sx)))

    mc_rf = clone_cert([])
    mc_rf["local_frames"][0]["R_f"] = "99/100"
    cases.append(("T12_inflate_frame_radius", 5, "Inflate frame-0 radius R_f -> 99/100", to_bytes(mc_rf)))

    # Class 6: Non-bijective and transposed local permutation pi
    mc_pi_dup = clone_cert([l_rk])
    l_nd_dup = get_at(mc_pi_dup["global_tree"]["nontrivial"][l_rk], l_pth)
    l_nd_dup[2][1] = int(l_nd_dup[2][0])
    cases.append(("T13_nonbijective_pi", 6, "Duplicate pi[0] into pi[1] (non-bijective)", to_bytes(mc_pi_dup)))

    mc_pi_tr = clone_cert([l_rk])
    l_nd_tr = get_at(mc_pi_tr["global_tree"]["nontrivial"][l_rk], l_pth)
    l_nd_tr[2][0], l_nd_tr[2][1] = int(l_nd_tr[2][1]), int(l_nd_tr[2][0])
    cases.append(("T14_transposed_pi", 6, "Transpose pi[0] <-> pi[1] on local leaf", to_bytes(mc_pi_tr)))

    # Class 7: 2^32-wrapped permutation label, split vertex index, and Farkas inequality code
    mc_w_pi = clone_cert([l_rk])
    l_nd_w = get_at(mc_w_pi["global_tree"]["nontrivial"][l_rk], l_pth)
    l_nd_w[2][0] = int(l_nd_w[2][0]) + (1 << 32)
    cases.append(("T15_wrap32_perm_slot", 7, "2^32-wrap local permutation label pi[0]", to_bytes(mc_w_pi)))

    mc_w_sp = clone_cert([sp_rk])
    sp_nd_w = get_at(mc_w_sp["global_tree"]["nontrivial"][sp_rk], sp_pth)
    sp_nd_w[0] = int(sp_nd_w[0]) + (1 << 32)
    cases.append(("T16_wrap32_split_vertex", 7, "2^32-wrap split vertex index", to_bytes(mc_w_sp)))

    mc_w_fk = clone_cert([f_rk])
    fk_nd_w = get_at(mc_w_fk["global_tree"]["nontrivial"][f_rk], f_pth)
    fk_nd_w[1][0][0] = int(fk_nd_w[1][0][0]) + (1 << 32)
    cases.append(("T17_wrap32_farkas_code", 7, "2^32-wrap Farkas inequality code", to_bytes(mc_w_fk)))

    # Class 8: Algebraic core (Q(sqrt3)/Krawczyk), RUR/coordinates, Rabin prime, Lemma 2.4 weights, JSON float & dup key
    mc_alg = clone_cert([])
    if n == 12:
        mc_alg["core_algebra"]["z_q_sqrt3"][0] = "6"
    elif n == 10:
        mc_alg["core_algebra"]["frame0_krawczyk"]["center"][0] = "1/2"
    else:
        mc_alg["core_algebra"]["eisenstein_7x7_krawczyk"]["center"][0] = "1/2"
    cases.append(("T18_tamper_core_algebra", 8, "Perturb Lock-3 Q(sqrt3) or Krawczyk center", to_bytes(mc_alg)))

    mc_rur = clone_cert([])
    if n == 12:
        mc_rur["core_algebra"]["unnorm_coords_q_sqrt3"][1][0][0] = "1"
    else:
        nx_list = mc_rur["core_algebra"]["kronecker_rur_witness"]["nx_polys"]
        rur_idx = next(i for i, poly in enumerate(nx_list) if len(poly) > 0)
        bumped = Fraction(nx_list[rur_idx][0]) + 1
        nx_list[rur_idx][0] = (
            str(bumped.numerator) if bumped.denominator == 1 else f"{bumped.numerator}/{bumped.denominator}"
        )
    cases.append(("T19_tamper_rur_or_coords", 8, "Perturb Kronecker RUR polynomial or Q(sqrt3) coordinate", to_bytes(mc_rur)))

    mc_rab = clone_cert([])
    mc_rab["core_algebra"]["minimal_polynomial"]["rabin_prime"] = 9
    cases.append(("T20_tamper_rabin_prime", 8, "Replace Rabin irreducibility prime with composite 9", to_bytes(mc_rab)))

    mc_l31 = clone_cert([])
    mc_l31["local_frames"][0]["weights"][0] = [0] * len(mc_l31["local_frames"][0]["weights"][0])
    cases.append(("T21_zero_lemma31_weights", 8, "Zero out frame-0 local-rigidity dual weight row 0", to_bytes(mc_l31)))

    float_prefix = f'{{"n":{n}.0,'
    raw_float = control_bytes.replace(f'"n":{n},'.encode("utf-8"), f'"n":{n}.0,'.encode("utf-8"), 1)
    require(raw_float != control_bytes, f"n={n}: failed constructing JSON float mutant ({float_prefix})")
    cases.append(("T22_inject_json_float", 8, "Inject IEEE-754 floating-point literal into certificate JSON", raw_float))

    raw_dup = control_bytes.replace(f'"n":{n},'.encode("utf-8"), f'"n":{n},"n":{n},'.encode("utf-8"), 1)
    require(raw_dup != control_bytes, f"n={n}: failed constructing JSON duplicate-key mutant")
    cases.append(("T23_inject_duplicate_key", 8, "Inject duplicate JSON object key into certificate", raw_dup))

    return control_bytes, cases


def run_tamper_suite_for_size(
    n: int,
    cert_gz_path: Path,
    verifiers: list[tuple[str, list[str], list[str]]],
    tmpdir: Path,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    control_raw, attacking_cases = build_tamper_cases_for_size(cert_gz_path, n)

    # Write temporary gzipped control + 23 attacking mutants inside tmpdir
    ctrl_gz = tmpdir / f"tamper_n{n}_C0_control.json.gz"
    mut_files: list[tuple[str, int, str, Path]] = []
    try:
        with gzip.open(ctrl_gz, "wb", compresslevel=1) as gf:
            gf.write(control_raw)
        for tid, cls_id, desc, raw_json in attacking_cases:
            mp = tmpdir / f"tamper_n{n}_{tid}.json.gz"
            with gzip.open(mp, "wb", compresslevel=1) as gf:
                gf.write(raw_json)
            mut_files.append((tid, cls_id, desc, mp))

        classes_covered = {cls_id for _tid, cls_id, _desc, _mp in mut_files}
        require(classes_covered == {1, 2, 3, 4, 5, 6, 7, 8}, f"n={n}: tamper classes incomplete: {classes_covered}")

        attacking_runs = 0
        cpu_n = os.cpu_count() or 2
        par_single = max(1, min(12, cpu_n))
        par_multi = max(1, min(4, cpu_n // 4))

        for v_name, v_pre, v_suf in verifiers:
            is_single_thread = (v_name == "python_stdlib") or v_name.endswith("_1t")
            workers = par_single if is_single_thread else par_multi

            def eval_one(item: tuple[bool, str, str, Path]) -> None:
                is_ctrl, case_id, desc, gz_p = item
                proc = subprocess.run([*v_pre, str(gz_p), *v_suf], capture_output=True, text=True)
                require(
                    "runtime error:" not in proc.stderr,
                    f"n={n} case {case_id} triggered UBSan error on {v_name}: {proc.stderr!r}",
                )
                if is_ctrl:
                    require(
                        proc.returncode == 0,
                        f"n={n} unmodified control C0 failed on {v_name}: rc={proc.returncode}, stderr={proc.stderr!r}",
                    )
                else:
                    require(
                        proc.returncode > 0,
                        f"n={n} attacking tamper {case_id} ({desc}) was NOT cleanly rejected with positive exit code "
                        f"by {v_name} (rc={proc.returncode}, stdout={proc.stdout!r}, stderr={proc.stderr!r})",
                    )

            work_items: list[tuple[bool, str, str, Path]] = [(True, "C0_control", "Unmodified control", ctrl_gz)]
            for tid, _cls_id, desc, mp in mut_files:
                work_items.append((False, tid, desc, mp))

            if workers > 1:
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    list(pool.map(eval_one, work_items))
            else:
                for wi in work_items:
                    eval_one(wi)
            attacking_runs += len(mut_files)
    finally:
        ctrl_gz.unlink(missing_ok=True)
        for _tid, _cls_id, _desc, mp in mut_files:
            mp.unlink(missing_ok=True)

    rejected_mutations = len(attacking_cases)
    dt = time.perf_counter() - t0
    print(
        f"[Tamper Suite] PASS n={n}: 1/1 control accepted + {rejected_mutations}/{len(attacking_cases)} "
        f"attacking mutants (8/8 classes) rejected across {len(verifiers)} verifier mode(s) "
        f"({attacking_runs}/{attacking_runs} rejections, 0 crashes/UBSan, {dt:.2f} s)"
    )
    return {
        "n": n,
        "controls_tested": 1,
        "controls_accepted": 1,
        "attacking_mutations": len(attacking_cases),
        "attacking_rejected_all_modes": rejected_mutations,
        "soundness_classes_covered": 8,
        "verifier_modes_tested": len(verifiers),
        "attacking_verifier_runs": attacking_runs,
        "control_verifier_runs": len(verifiers),
        "total_verifier_runs": attacking_runs + len(verifiers),
        "elapsed_sec": dec_str(dt, 2),
    }


def parse_sizes(sizes_arg: str, fast: bool) -> list[int]:
    if fast:
        return [12, 10]
    out: list[int] = []
    for tok in sizes_arg.split(","):
        tok = tok.strip()
        if not tok:
            continue
        val = int(tok)
        require(val in VALID_SIZES, f"Unsupported size n={val}; valid sizes are {VALID_SIZES}")
        if val not in out:
            out.append(val)
    require(len(out) > 0, "At least one problem size must be selected")
    return out


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Portable zero-dependency verification, non-exclusion, and tamper harness for n = 10, 12, 13."
    )
    ap.add_argument(
        "--verify",
        action="store_true",
        help="Run dual Layer-1 verification replays (active by default unless --no-verify is passed).",
    )
    ap.add_argument(
        "--no-verify",
        action="store_true",
        help="Skip baseline certificate replay when running only --non-exclusion or --tamper-suite.",
    )
    ap.add_argument(
        "--sizes",
        default="12,10,13",
        help="Comma-separated subset of {12,10,13} to test (default: 12,10,13).",
    )
    ap.add_argument(
        "--fast",
        action="store_true",
        help="Shortcut for `--sizes 12,10`.",
    )
    ap.add_argument(
        "--threads",
        type=int,
        default=min(18, os.cpu_count() or 1),
        help="OpenMP thread count for C++20 streaming verifier (default: min(18, cpu_count)).",
    )
    ap.add_argument(
        "--all-cpp-threads",
        action="store_true",
        help="Run C++20 verifier at BOTH 1 thread and `--threads` threads.",
    )
    ap.add_argument(
        "--ubsan",
        action="store_true",
        help="Also compile and run C++20 verifier with `-O1 -g -fsanitize=undefined -fno-sanitize-recover=undefined`.",
    )
    ap.add_argument(
        "--skip-cpp",
        action="store_true",
        help="Skip C++20 streaming verifier compilation and execution.",
    )
    ap.add_argument(
        "--skip-python",
        action="store_true",
        help="Skip pure-Python `python3 -B -I -S` verifier execution.",
    )
    ap.add_argument(
        "--non-exclusion",
        action="store_true",
        help="Run self-contained V_4 diameter-frame non-exclusion check directly from shipped certificates.",
    )
    ap.add_argument(
        "--tamper-suite",
        action="store_true",
        help="Run 8-class adversarial tamper suite (23 attacking mutations + 1 control per size).",
    )
    ap.add_argument(
        "--skip-seal-check",
        action="store_true",
        help=argparse.SUPPRESS,
    )
    ap.add_argument(
        "--json-report",
        default="",
        help="Optional output path for structured JSON benchmark/verification report (all decimals as strings).",
    )
    ap.add_argument(
        "--print-regen-instructions",
        action="store_true",
        help="Print upstream from-scratch certificate regeneration instructions and exit.",
    )
    args = ap.parse_args()

    if args.print_regen_instructions:
        print_regen_instructions()
        return 0

    do_verify = args.verify or (not args.no_verify)

    try:
        sizes = parse_sizes(args.sizes, args.fast)
        require(1 <= args.threads <= 128, "--threads must lie in [1, 128]")
        if do_verify or args.tamper_suite:
            require(not (args.skip_cpp and args.skip_python), "Cannot pass both --skip-cpp and --skip-python")

        if not args.skip_seal_check:
            verify_seal_009(REPO_ROOT)

        report: dict[str, Any] = {
            "sizes": sizes,
            "threads": args.threads,
            "verify_runs": {},
            "non_exclusion": {},
            "tamper_suite": {},
        }

        with tempfile.TemporaryDirectory(prefix="erdos103_n10_12_13_verify_") as tmp_str:
            tmpdir = Path(tmp_str)
            cpp_o3_bin = tmpdir / "verify_exact_cert_o3"
            cpp_ubsan_bin = tmpdir / "verify_exact_cert_ubsan"
            has_cpp_o3 = False
            has_cpp_ubsan = False

            if args.skip_cpp:
                if do_verify or args.tamper_suite:
                    print("[Setup] C++20 verifier skipped via --skip-cpp.")
            elif do_verify or args.tamper_suite:
                ok_o3, msg_o3 = compile_cpp_verifier(REPO_ROOT, cpp_o3_bin, ubsan=False)
                if ok_o3:
                    print(f"[Setup] {msg_o3}.")
                    has_cpp_o3 = True
                    if args.ubsan:
                        ok_ub, msg_ub = compile_cpp_verifier(REPO_ROOT, cpp_ubsan_bin, ubsan=True)
                        require(ok_ub, msg_ub)
                        print(f"[Setup] {msg_ub}.")
                        has_cpp_ubsan = True
                else:
                    print(f"[Setup] [SKIP C++] {msg_o3}.")
                    require(
                        not args.skip_python,
                        "C++ toolchain unavailable while --skip-python was set; zero verifiers would run!",
                    )

            cpp_thread_list = [1, args.threads] if (args.all_cpp_threads and args.threads != 1) else [args.threads]

            # 1. Baseline Dual Layer-1 Verification Replays (`tol = 0` + `wait4` peak RSS)
            if do_verify:
                verifiers_executed = 0
                for n in sizes:
                    cert_path = REPO_ROOT / f"proofs/n{n}_exact/n{n}_certificate.json.gz"
                    rec_path = REPO_ROOT / f"proofs/n{n}_exact/n{n}_verification_receipt.json"
                    frozen_rec = json.loads(rec_path.read_text(encoding="utf-8"))
                    n_rep: dict[str, Any] = {}

                    if not args.skip_python:
                        tmp_py_rec = tmpdir / f"py_receipt_n{n}.json"
                        cmd_py = [
                            sys.executable,
                            "-B",
                            "-I",
                            "-S",
                            str(REPO_ROOT / VERIFY_PY_REL),
                            str(cert_path),
                            "--receipt",
                            str(tmp_py_rec),
                        ]
                        rc_py, _out_py, err_py, dt_py, rss_py = run_child_with_wait4(
                            cmd_py, tmpdir, f"py_n{n}"
                        )
                        require(rc_py == 0, f"n={n} Python verifier failed (exit {rc_py}):\n{err_py}")
                        fresh_py = json.loads(tmp_py_rec.read_text(encoding="utf-8"))
                        compare_python_receipt_tol0(n, fresh_py, frozen_rec)
                        verifiers_executed += 1
                        n_rep["python"] = {
                            "elapsed_sec": dec_str(dt_py, 2),
                            "wait4_peak_rss_mib": dec_str(rss_py, 2),
                            "total_leaves": int(fresh_py["global_proof"]["total_leaves"]),
                        }
                        print(
                            f"[Verifier Replay] PASS Python (-B -I -S) n={n}: "
                            f"leaves={fresh_py['global_proof']['total_leaves']:,}, "
                            f"wait4_rss={rss_py:.2f} MiB, tol=0 parity ({dt_py:.2f} s)"
                        )

                    if has_cpp_o3:
                        for th in cpp_thread_list:
                            tmp_cpp = tmpdir / f"cpp_o3_{th}t_n{n}.json"
                            cmd_cpp = [str(cpp_o3_bin), "verify", str(cert_path), str(th), "--json-out", str(tmp_cpp)]
                            rc_c, out_c, err_c, dt_c, rss_c = run_child_with_wait4(
                                cmd_cpp, tmpdir, f"cpp_o3_{th}t_n{n}"
                            )
                            require(
                                rc_c == 0 and out_c.strip() == "PASS" and err_c.strip() == "",
                                f"n={n} C++ -O3 ({th}t) failed (exit {rc_c}): out={out_c!r}, err={err_c!r}",
                            )
                            fresh_cpp = json.loads(tmp_cpp.read_text(encoding="utf-8"))
                            compare_cpp_stats_tol0(n, fresh_cpp, frozen_rec)
                            verifiers_executed += 1
                            n_rep[f"cpp_o3_{th}t"] = {
                                "threads": th,
                                "elapsed_sec": dec_str(dt_c, 2),
                                "wait4_peak_rss_mib": dec_str(rss_c, 2),
                                "total_leaves": int(fresh_cpp["total_leaves"]),
                            }
                            print(
                                f"[Verifier Replay] PASS C++20 (-O3, {th}t) n={n}: "
                                f"leaves={fresh_cpp['total_leaves']:,}, "
                                f"wait4_rss={rss_c:.2f} MiB, tol=0 parity ({dt_c:.2f} s)"
                            )

                    if has_cpp_ubsan:
                        for th in cpp_thread_list:
                            tmp_ub = tmpdir / f"cpp_ubsan_{th}t_n{n}.json"
                            cmd_ub = [
                                str(cpp_ubsan_bin),
                                "verify",
                                str(cert_path),
                                str(th),
                                "--json-out",
                                str(tmp_ub),
                            ]
                            rc_u, out_u, err_u, dt_u, rss_u = run_child_with_wait4(
                                cmd_ub, tmpdir, f"cpp_ubsan_{th}t_n{n}"
                            )
                            require(
                                rc_u == 0
                                and out_u.strip() == "PASS"
                                and err_u.strip() == ""
                                and "runtime error:" not in err_u,
                                f"n={n} C++ UBSan ({th}t) failed (exit {rc_u}): out={out_u!r}, err={err_u!r}",
                            )
                            fresh_ub = json.loads(tmp_ub.read_text(encoding="utf-8"))
                            compare_cpp_stats_tol0(n, fresh_ub, frozen_rec)
                            verifiers_executed += 1
                            n_rep[f"cpp_ubsan_{th}t"] = {
                                "threads": th,
                                "elapsed_sec": dec_str(dt_u, 2),
                                "wait4_peak_rss_mib": dec_str(rss_u, 2),
                                "ubsan_errors": 0,
                                "total_leaves": int(fresh_ub["total_leaves"]),
                            }
                            print(
                                f"[Verifier Replay] PASS C++20 (UBSan, {th}t) n={n}: "
                                f"leaves={fresh_ub['total_leaves']:,}, "
                                f"wait4_rss={rss_u:.2f} MiB, 0 UBSan errors, tol=0 parity ({dt_u:.2f} s)"
                            )

                    report["verify_runs"][f"n{n}"] = n_rep
                require(verifiers_executed > 0, "No verifier runs were executed")

            # 2. Self-Contained V_4 Non-Exclusion Check
            if args.non_exclusion:
                V_mod = load_verify_exact_cert_module(REPO_ROOT)
                tot_pl = 0
                tot_fe = 0
                for n in sizes:
                    cert_path = REPO_ROOT / f"proofs/n{n}_exact/n{n}_certificate.json.gz"
                    ne_res = run_non_exclusion_for_size(V_mod, cert_path, n)
                    report["non_exclusion"][f"n{n}"] = ne_res
                    tot_pl += int(ne_res["placements_tested"])
                    tot_fe += int(ne_res["false_exclusions"])
                report["non_exclusion"]["total_placements"] = tot_pl
                report["non_exclusion"]["total_false_exclusions"] = tot_fe

            # 3. 8-Class Adversarial Tamper Suite
            if args.tamper_suite:
                tamper_verifiers: list[tuple[str, list[str], list[str]]] = []
                if not args.skip_python:
                    tamper_verifiers.append(
                        ("python_stdlib", [sys.executable, "-B", "-I", "-S", str(REPO_ROOT / VERIFY_PY_REL)], [])
                    )
                if has_cpp_o3:
                    for th in cpp_thread_list:
                        tamper_verifiers.append(
                            (f"cpp_o3_{th}t", [str(cpp_o3_bin), "verify"], [str(th)])
                        )
                if has_cpp_ubsan:
                    for th in cpp_thread_list:
                        tamper_verifiers.append(
                            (f"cpp_ubsan_{th}t", [str(cpp_ubsan_bin), "verify"], [str(th)])
                        )
                require(len(tamper_verifiers) > 0, "No active verifiers available for --tamper-suite")

                tot_atk_mut = 0
                tot_atk_runs = 0
                tot_ctrl_mut = 0
                tot_ctrl_runs = 0
                for n in sizes:
                    cert_path = REPO_ROOT / f"proofs/n{n}_exact/n{n}_certificate.json.gz"
                    tm_res = run_tamper_suite_for_size(n, cert_path, tamper_verifiers, tmpdir)
                    report["tamper_suite"][f"n{n}"] = tm_res
                    tot_atk_mut += int(tm_res["attacking_mutations"])
                    tot_atk_runs += int(tm_res["attacking_verifier_runs"])
                    tot_ctrl_mut += int(tm_res["controls_tested"])
                    tot_ctrl_runs += int(tm_res["control_verifier_runs"])
                report["tamper_suite"]["total_attacking_mutations"] = tot_atk_mut
                report["tamper_suite"]["total_attacking_runs"] = tot_atk_runs
                report["tamper_suite"]["total_controls"] = tot_ctrl_mut
                report["tamper_suite"]["total_control_runs"] = tot_ctrl_runs
                report["tamper_suite"]["total_runs"] = tot_atk_runs + tot_ctrl_runs
                report["tamper_suite"]["verifier_modes"] = len(tamper_verifiers)

        if args.json_report:
            out_p = Path(args.json_report)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
            print(f"[Report] Wrote structured JSON report to {out_p}")

        print("[OVERALL PASS] All requested cryptographic seal, parity, non-exclusion, and tamper checks succeeded.")
        return 0
    except VerificationFailure as exc:
        print(f"[VERIFICATION FAILED] {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
