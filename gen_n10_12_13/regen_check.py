#!/usr/bin/env python3
"""regen_check.py -- soundness evidence for a regenerated program (Decision 018 section 2.6).

For the build `gen_n10_12_13/build/n<N><tag>` (stdlib only; the reference verifier is
imported read-only and never modified):

  1. every chunk is run by the independent emulator (emulate.run_chunk) with the harness
     leaf hook (ISA 9.1); each Farkas, cone and local leaf it reaches is handed, on its own
     box, to the UNMODIFIED reference functions `verify_farkas_flat`, `verify_cone_flat`,
     `verify_local_flat` of gpu_certified/phase1/verify_exact_cert.py;
  2. when the build has a core table, every core body is run the same way and its Farkas
     leaves go to `verify_farkas_flat` with the core's own point count (codes re-indexed);
  3. the emulator verdict of the same build (results/n<N><tag>_emulate.json, written by
     emulate.py) is read back: ACCEPT, cover conservation (every listed root-layer box has
     a chunk; leaves = roots + splits), and the chunk/word counts must agree with this run.

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/regen_check.py --n 13 --tag _g1_both [--jobs 16] [--timeout 3600]
Writes  gen_n10_12_13/results/n<N><tag>_check.json
"""
from __future__ import annotations

import argparse
import gzip
import importlib.util
import json
import multiprocessing as mp
import os
import signal
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
from emulate import Env, Reject, read_chunks, read_cores_bin, run_chunk  # noqa: E402

_G: dict = {}


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "refv_readonly", str(REPO / "gpu_certified" / "phase1" / "verify_exact_cert.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _shard(path: str):
    env: Env = _G["env"]
    refv = _G["refv"]
    frames = _G["frames"]
    n, U, U2, L = env.n, env.U, env.U2, env.L
    c = Counter()
    fails = []

    def hook(kind, box, data):
        try:
            if kind == "F":
                refv.verify_farkas_flat(box, n, [[code, w] for code, w in data], L, U2)
            elif kind == "C":
                refv.verify_cone_flat(box, n, data[0], data[1], data[2], U, U2)
            else:
                refv.verify_local_flat(box, n, frames, [data[0], data[1], data[2]], list(data[3]), U)
            c["ref_ok_" + kind] += 1
        except Exception as exc:  # the reference raises VerifyError
            c["ref_fail_" + kind] += 1
            if len(fails) < 5:
                fails.append(f"{Path(path).name}: {kind} leaf rejected by the reference: {exc}")

    for ci, (key, deps, words) in enumerate(read_chunks(Path(path), env.k)):
        c["chunks"] += 1
        c["words"] += len(words)
        try:
            run_chunk(env, key, deps, words, trace=False, hook=hook)
        except Reject as exc:
            c["emulator_reject"] += 1
            if len(fails) < 5:
                fails.append(f"{Path(path).name}#{ci}: emulator REJECT {exc}")
    return dict(c), fails


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--tag", required=True)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--timeout", type=int, default=3600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    build = HERE / "build" / f"n{n}{args.tag}"
    env = Env(json.loads((build / "env.json").read_text()))
    refv = load_reference()
    cert = refv.strict_json_loads(gzip.decompress(
        (REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes()))
    hdr = refv.verify_header_and_frames(cert)
    del cert
    _G.update(env=env, refv=refv, frames=hdr["frames"])
    tot = Counter()
    problems = []
    ctx = mp.get_context("fork")
    with ctx.Pool(args.jobs) as pool:
        for c, fails in pool.imap_unordered(_shard, sorted(str(p) for p in build.glob("chunks_*.bin"))):
            tot.update(c)
            problems.extend(fails)

    core = Counter()
    if (build / "cores.bin").exists():
        for cid, (cells, words) in enumerate(read_cores_bin(build / "cores.bin")):
            q = len(cells)
            key = []
            for cell in cells:
                key.extend(env.cells[cell])

            def hook(kind, box, data, q=q, cid=cid):
                terms = []
                for code, w in data:
                    i, j = divmod(code >> 1, n)
                    terms.append([2 * (i * (q + 2) + j) + (code & 1), w])
                try:
                    refv.verify_farkas_flat(box, q + 2, terms, env.L, env.U2)
                    core["ref_ok_F"] += 1
                except Exception as exc:
                    core["ref_fail_F"] += 1
                    if len(problems) < 20:
                        problems.append(f"core {cid}: Farkas leaf rejected by the reference: {exc}")

            core["cores"] += 1
            core["words"] += len(words)
            try:
                run_chunk(env, key, [], words, trace=False, hook=hook, core_q=q)
            except Reject as exc:
                core["emulator_reject"] += 1
                if len(problems) < 20:
                    problems.append(f"core {cid}: emulator REJECT {exc}")

    emu_path = HERE / "results" / f"n{n}{args.tag}_emulate.json"
    emu = json.loads(emu_path.read_text()) if emu_path.exists() else None
    if emu is None:
        problems.append("no emulator result for this build (run emulate.py first)")
    else:
        if emu["verdict"] != "ACCEPT":
            problems.append("emulator verdict is not ACCEPT")
        if not emu["leaves_eq_roots_plus_splits"]:
            problems.append("cover conservation: leaves != roots + splits")
        if emu["tree"].get("words", 0) != tot["words"] or emu["tree"].get("chunks", 0) != tot["chunks"]:
            problems.append("emulator result belongs to a different build (word / chunk counts differ)")
        for kind in "FCL":
            if emu["tree"].get("nodes_" + kind, 0) != tot["ref_ok_" + kind]:
                problems.append(f"{kind} leaves: emulator saw {emu['tree'].get('nodes_' + kind, 0)}, "
                                f"reference accepted {tot['ref_ok_' + kind]}")
    for key in ("emulator_reject", "ref_fail_F", "ref_fail_C", "ref_fail_L"):
        if tot[key] or core[key]:
            problems.append(f"{key}: {tot[key] + core[key]}")
    out = {
        "schema": "erdos103_n10_12_13_regen_check_v1",
        "n": n, "tag": args.tag,
        "verdict": "PASS" if not problems else "FAIL",
        "problems": problems[:40],
        "chunks": tot["chunks"], "tree_words": tot["words"],
        "reference_accepted": {"farkas": tot["ref_ok_F"], "cone": tot["ref_ok_C"], "local": tot["ref_ok_L"]},
        "core_table": dict(core),
        "emulator": None if emu is None else {
            "verdict": emu["verdict"], "scope": emu["scope"], "roots_covered": emu["roots_covered"],
            "roots_emitted": emu["root_layer"]["roots"], "leaves": emu["leaves"], "splits": emu["splits"],
            "leaves_eq_roots_plus_splits": emu["leaves_eq_roots_plus_splits"],
            "total_words": emu["total_words"], "max_depth": emu["max_depth"],
            "field_maxima": emu["field_maxima"]},
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "results" / f"n{n}{args.tag}_check.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
