#!/usr/bin/env python3
"""
Portable Zero-Dependency Clean-Room Verification Harness for Erdos Problem #103
(n = 10, 12, 13 Exact Minimum Diameters and Congruence Uniqueness).

Implements Locks M2 and M3 of Converged Decision 016:
  1. Lock M3 (Full Seal-009 Verification):
     Verifies exact byte counts and SHA-256 digests of all 15 bit-frozen Spec 008
     artifacts (3 compressed certificates, 3 verification receipts, 8 verifier /
     generator source files and C++20 headers, and 1 Gate-0 feasibility summary),
     plus the decompressed raw JSON byte sizes and SHA-256 digests of all 3
     certificates, directly against
     `research/seals/009-spec008-n10-12-13-paper-constants.seal.json`.
  2. Lock M2 (Isolated Temp-Dir Dual Replay at tol = 0):
     Compiles the streaming C++20 verifier (`gpu_certified/phase1/cert_engine.cpp`)
     and executes fresh isolated Python (`python3 -B -I -S`) and C++20 (`-O3`)
     Layer-1 verification runs strictly inside `tempfile.TemporaryDirectory()`,
     verifying exact `tol = 0` equality on all mathematical, hash, and proof-count
     fields (ignoring wall-clock `elapsed_ms`) against the bit-frozen receipts
     `proofs/n{12,10,13}_exact/n*_verification_receipt.json` while leaving the
     repository working tree completely untouched.

Usage examples (from repository root):
  python3 paper_n10_12_13/reproduce_verify.py --fast
  python3 paper_n10_12_13/reproduce_verify.py --sizes 13 --skip-python
  python3 paper_n10_12_13/reproduce_verify.py
  python3 paper_n10_12_13/reproduce_verify.py --print-regen-instructions
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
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
CERT_ENGINE_CPP_REL = Path("gpu_certified/phase1/cert_engine.cpp")
CPP_INCLUDE_REL = Path("gpu_certified/cpp")

VALID_SIZES = (12, 10, 13)
HUANG_ZENODO_V1_DOI = "10.5281/zenodo.24812565"
HUANG_PPL083_SHA256 = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"


class VerificationFailure(RuntimeError):
    """Raised when any cryptographic seal or mathematical parity check fails."""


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


def print_regen_instructions() -> None:
    msg = f"""=== Full Certificate Regeneration Instructions (From Scratch) ===
Note: Replaying the bit-frozen proofs via `verify_exact_cert.py` or `cert_engine verify`
requires ZERO external downloads and ZERO third-party Python packages.

Only upstream regeneration of the certificate files from scratch via
`gpu_certified/phase1/build_exact_certs.py` reads Hanchu Huang's companion dataset
`ppl083_results.json` (Zenodo DOI: https://doi.org/{HUANG_ZENODO_V1_DOI}) to seed
rational Newton refinement and run the 68-placement non-exclusion stress test.

1. Download `ppl083_results.json` from https://doi.org/{HUANG_ZENODO_V1_DOI} into:
     papers_local/huang_2026/zenodo_v1/ppl083_results.json
2. Verify its exact SHA-256 digest:
     shasum -a 256 papers_local/huang_2026/zenodo_v1/ppl083_results.json
     Expected: {HUANG_PPL083_SHA256}
3. Ensure a C++20 compiler (`clang++` or `g++`), OpenMP (`libomp`), HiGHS headers/library,
   and zlib (`-lz`) are installed, then run from a scratch clone:
     python3 gpu_certified/phase1/build_exact_certs.py
"""
    print(msg, end="")


def verify_seal_009(repo_root: Path) -> dict[str, Any]:
    seal_path = repo_root / SEAL_REL
    require(seal_path.is_file(), f"Missing Seal 009 file: {SEAL_REL}")
    seal_obj = json.loads(seal_path.read_text(encoding="utf-8"))

    entries = seal_obj.get("entries")
    require(isinstance(entries, list) and len(entries) == 15, "Seal 009 must list exactly 15 frozen Spec 008 files")

    print(f"[Lock M3] Verifying 15 frozen Spec 008 files against {SEAL_REL} ...")
    for entry in entries:
        rel = entry["path"]
        exp_bytes = int(entry["bytes"])
        exp_sha = str(entry["sha256"])
        fpath = repo_root / rel
        require(fpath.is_file(), f"Missing sealed artifact: {rel}")
        got_bytes, got_sha = sha256_file(fpath)
        require(
            got_bytes == exp_bytes,
            f"Byte-count mismatch on {rel}: expected {exp_bytes}, got {got_bytes}",
        )
        require(
            got_sha == exp_sha,
            f"SHA-256 mismatch on {rel}: expected {exp_sha}, got {got_sha}",
        )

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

    print("[Lock M3] PASS: 15/15 frozen file SHA-256 digests + 3/3 raw certificate JSON digests verified.")
    return seal_obj


def probe_cpp_toolchain(repo_root: Path, out_bin: Path) -> tuple[bool, str]:
    """
    Attempt to compile `cert_engine.cpp` (`-O3 -std=c++20`) into `out_bin` inside tmpdir.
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

    # Discover standard system / package-manager prefixes for HiGHS and OpenMP (no home paths)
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
            "(needed to compile `cert_engine.cpp`; pass `--skip-cpp` or install `highs`)",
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

    cmd: list[str] = [
        cxx,
        "-O3",
        cpu_flag,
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
    cmd.append(str(repo_root / CERT_ENGINE_CPP_REL))
    if highs_lib is not None:
        cmd.extend([f"-L{highs_lib}", f"-Wl,-rpath,{highs_lib}"])
    cmd.extend(["-lhighs", "-lz", "-o", str(out_bin)])

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        # Retry once without -mcpu/-march=native and without OpenMP if toolchain differs
        cmd_fallback = [c for c in cmd if c not in (cpu_flag, "-fopenmp")]
        proc2 = subprocess.run(cmd_fallback, capture_output=True, text=True)
        if proc2.returncode != 0:
            err_snip = (proc.stderr or proc.stdout or "").strip().splitlines()[-1:]
            detail = err_snip[0] if err_snip else f"exit code {proc.returncode}"
            return False, f"C++ compilation skipped/failed ({detail})"

    return True, f"Compiled C++20 streaming verifier ({cxx} -O3) inside isolated tempdir"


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
        description="Portable zero-dependency verification harness for Erdos #103 (n = 10, 12, 13)."
    )
    ap.add_argument(
        "--sizes",
        default="12,10,13",
        help="Comma-separated subset of {12,10,13} to replay (default: 12,10,13).",
    )
    ap.add_argument(
        "--fast",
        action="store_true",
        help="Shortcut for `--sizes 12,10` (completes dual Python + C++ replay in ~90 s).",
    )
    ap.add_argument(
        "--threads",
        type=int,
        default=min(18, os.cpu_count() or 1),
        help="OpenMP thread count for C++20 streaming verifier (default: min(18, cpu_count)).",
    )
    ap.add_argument(
        "--skip-cpp",
        action="store_true",
        help="Skip C++20 streaming verifier compilation and replay.",
    )
    ap.add_argument(
        "--skip-python",
        action="store_true",
        help="Skip pure-Python `python3 -B -I -S` verifier replay.",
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

    try:
        sizes = parse_sizes(args.sizes, args.fast)
        require(not (args.skip_cpp and args.skip_python), "Cannot pass both --skip-cpp and --skip-python")
        require(1 <= args.threads <= 128, "--threads must lie in [1, 128]")

        # Step 1 (Lock M3): Always verify all 15 frozen files + 3 raw JSON digests against Seal 009
        verify_seal_009(REPO_ROOT)

        # Step 2 (Lock M2): Execute all compilations and verifier replays strictly inside a temp dir
        with tempfile.TemporaryDirectory(prefix="erdos103_spec008_verify_") as tmp_str:
            tmpdir = Path(tmp_str)
            cpp_bin = tmpdir / "cert_engine_o3"
            run_cpp = False
            if args.skip_cpp:
                print("[Lock M2] C++20 replay skipped via --skip-cpp.")
            else:
                ok_cpp, cpp_msg = probe_cpp_toolchain(REPO_ROOT, cpp_bin)
                if ok_cpp:
                    print(f"[Lock M2] {cpp_msg}.")
                    run_cpp = True
                else:
                    print(f"[Lock M2] [SKIP C++] {cpp_msg}.")
                    require(
                        not args.skip_python,
                        "C++ toolchain unavailable while --skip-python was set; zero verifiers would run!",
                    )

            verifiers_executed = 0
            for n in sizes:
                cert_path = REPO_ROOT / f"proofs/n{n}_exact/n{n}_certificate.json.gz"
                rec_path = REPO_ROOT / f"proofs/n{n}_exact/n{n}_verification_receipt.json"
                frozen_rec = json.loads(rec_path.read_text(encoding="utf-8"))

                if not args.skip_python:
                    tmp_py_rec = tmpdir / f"py_receipt_n{n}.json"
                    t0 = time.monotonic()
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
                    proc_py = subprocess.run(cmd_py, capture_output=True, text=True)
                    dt_py = time.monotonic() - t0
                    require(
                        proc_py.returncode == 0,
                        f"n={n} Python verifier failed (exit {proc_py.returncode}):\n{proc_py.stderr}",
                    )
                    fresh_py = json.loads(tmp_py_rec.read_text(encoding="utf-8"))
                    compare_python_receipt_tol0(n, fresh_py, frozen_rec)
                    verifiers_executed += 1
                    print(
                        f"[Lock M2] PASS Python (-B -I -S) n={n}: "
                        f"leaves={fresh_py['global_proof']['total_leaves']}, tol=0 receipt parity ({dt_py:.2f} s)"
                    )

                if run_cpp:
                    tmp_cpp_json = tmpdir / f"cpp_stats_n{n}.json"
                    t0 = time.monotonic()
                    cmd_cpp = [
                        str(cpp_bin),
                        "verify",
                        str(cert_path),
                        str(args.threads),
                        "--json-out",
                        str(tmp_cpp_json),
                    ]
                    proc_cpp = subprocess.run(cmd_cpp, capture_output=True, text=True)
                    dt_cpp = time.monotonic() - t0
                    require(
                        proc_cpp.returncode == 0,
                        f"n={n} C++ verifier failed (exit {proc_cpp.returncode}):\n{proc_cpp.stderr}",
                    )
                    fresh_cpp = json.loads(tmp_cpp_json.read_text(encoding="utf-8"))
                    compare_cpp_stats_tol0(n, fresh_cpp, frozen_rec)
                    verifiers_executed += 1
                    rss = fresh_cpp.get("self_reported_peak_rss_mib", "?")
                    print(
                        f"[Lock M2] PASS C++20 (-O3, {args.threads}t) n={n}: "
                        f"leaves={fresh_cpp['total_leaves']}, peak_rss={rss} MiB, tol=0 parity ({dt_cpp:.2f} s)"
                    )

            require(verifiers_executed > 0, "No verifier runs were executed")

        print(f"[OVERALL PASS] Verified Seal 009 (15/15 files) and {verifiers_executed} isolated Layer-1 replay(s) at tol = 0.")
        return 0
    except VerificationFailure as exc:
        print(f"[VERIFICATION FAILED] {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
