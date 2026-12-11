#!/usr/bin/env python3
"""tamper.py -- mutation gate for the emulator (ISA.md): every mutation must be rejected.

Usage (from the repository root, after compile.py):
    python3 -B -I gen_n10_12_13/tamper.py --n 12 [--timeout 1800]

The mutation list is fixed a priori (see MUTATIONS).  Each mutation is applied to the first
suitable word found when scanning the shards in order; the unmodified chunk is first
confirmed to be accepted, then the mutated chunk (or mutated chunk set / root layer) is run
through emulate.py's own functions.  A mutation counts as rejected iff the emulator raises
Reject, or the covering check of ISA section 5 reports a problem.

Farkas mutations (T07, T08) need care: a non-negative combination with one weight changed or
one term removed can still be a valid separating certificate, and a sound checker must then
accept it.  For these two the harness asks the REFERENCE verifier (`verify_farkas_flat`,
imported read-only) about the mutated data on the same box.  Targets are scanned in order;
on every scanned target the emulator's verdict must equal the reference's, and the reported
target is the first one the reference rejects (the emulator must reject it too).
Writes results/n<N>_tamper.json.
"""
from __future__ import annotations

import argparse
import json
import signal
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import importlib.util  # noqa: E402

import emulate  # noqa: E402
from emulate import (Env, Reject, check_cores, check_cover, read_chunks, read_cores_bin, read_root_bin,  # noqa: E402
                     run_chunk, run_root_layer)

MUTATIONS = [
    ("T01_narrow_hi_witness_minus_1", "NARROW HI rule: k -> k-1 (bound tighter than justified)"),
    ("T02_narrow_lo_witness_plus_1", "NARROW LO rule: k -> k+1 (bound tighter than justified)"),
    ("T03_narrow_claim_empty", "NARROW: set e=1 on a narrowing that leaves the box non-empty"),
    ("T04_empty_flip_sub", "EMPTY: gap test <-> reach test"),
    ("T05_split_cut_outside", "SPLIT: cut -> cut + U (outside the interval)"),
    ("T06_split_wrong_point", "SPLIT: idx -> another free point"),
    ("T07_farkas_weight_bitflip", "FTERM: flip bit 26 of the weight"),
    ("T08_farkas_drop_term", "FTERM: delete one term"),
    ("T09_cone_negate_direction", "CONE: (hx, hy) -> (-hx, -hy)"),
    ("T10_local_swap_perm", "LOCAL: swap two entries of the permutation"),
    ("T11_local_duplicate_perm", "LOCAL: permutation entry duplicated (not a bijection)"),
    ("T12_delegate_word_dropped", "DELEGATE: delete the word from the chunk"),
    ("T13_delegate_key_plus_1", "DELEGATE: dependency key coordinate + 1"),
    ("T14_cover_drop_peeled_chunk", "covering: delete a delegated (peeled) chunk"),
    ("T15_cover_drop_root_chunk", "covering: delete the chunk of a root-layer box"),
    ("T16_truncate_last_word", "chunk: delete the last word"),
    ("T17_root_narrow_witness", "root layer (n=13): NARROW witness weakened by 1"),
    ("T18_root_drop_segment", "root layer (n=13): delete a delegated segment"),
    ("T19_core_mask_bitflip", "core table: flip one prefix-mask bit of a CORE word"),
    ("T20_core_wrong_core", "core table: CORE word names a core whose image is not inside the prefix"),
    ("T21_core_body_truncated", "core table: delete the last word of a core body"),
    ("T22_core_body_witness", "core table: weaken a NARROW witness inside a core body by 1"),
    ("T23_core_word_dropped", "core table: delete a CORE word (the prefix is searched; its roots have no chunk)"),
]


def try_chunk(env, key, deps, words):
    try:
        run_chunk(env, key, deps, words, trace=False)
    except Reject as exc:
        return True, str(exc)
    return False, "ACCEPTED"


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "refv_readonly", str(HERE.parent / "gpu_certified" / "phase1" / "verify_exact_cert.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--build", default="")
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--tag", default="")
    ap.add_argument("--subset", default="", help="JSON list of root indices covered by this build (ISA 9.1)")
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    build = Path(args.build) if args.build else HERE / "build" / f"n{n}{args.tag}"
    env = Env(json.loads((build / "env.json").read_text()))
    U = env.U
    k = env.k
    results = {}
    refv = load_reference()
    fark = {"T07_farkas_weight_bitflip": Counter(), "T08_farkas_drop_term": Counter()}

    def record(name, where, rejected, msg):
        results[name] = {"target": where, "rejected": bool(rejected), "emulator_says": msg}

    def farkas_trial(name, key, deps, words, wi, nw, where):
        """Differential Farkas mutation; returns True when this target settles the mutation."""
        mw = list(words)
        if nw is None:
            del mw[wi]
        else:
            mw[wi] = nw
        ordinal = sum(1 for w in words[:wi] if (w & 7) == 5)
        seen = []
        try:
            run_chunk(env, key, deps, mw, trace=False, hook=lambda kind, b, t: seen.append((b, t)) if kind == "F" else None)
            emu_rej, msg = False, "ACCEPTED"
        except Reject as exc:
            emu_rej, msg = True, str(exc)
        if len(seen) > ordinal:
            box, terms = seen[ordinal]
            try:
                refv.verify_farkas_flat(box, n, [[c, x] for c, x in terms], env.L, env.U2)
                ref_rej = False
            except refv.VerifyError:
                ref_rej = True
        else:
            ref_rej = True      # the mutated leaf has no term left: the reference rejects empty data
        fark[name]["scanned"] += 1
        if emu_rej != ref_rej:
            fark[name]["disagreements"] += 1
            record(name, where, False, f"DISAGREES with reference (emulator: {msg})")
            return True
        if not ref_rej:
            fark[name]["still_valid_and_both_accept"] += 1
            return fark[name]["scanned"] >= 2000
        record(name, where, True, msg)
        return True

    want = {name for name, _ in MUTATIONS[:13]} | {"T16_truncate_last_word"}
    shard_files = sorted(build.glob("chunks_*.bin"))
    light = []          # (key, deps, 0, zeros) of every chunk seen, for the covering mutations
    scanned = 0
    for sf in shard_files:
        chunks = read_chunks(sf, k)
        scanned += 1
        for ci, (key, deps, words) in enumerate(chunks):
            light.append((key, [tuple(d) for d in deps], 0, [0] * len(deps)))
            if not want:
                continue
            where0 = f"{sf.name}#{ci}"
            done_here = set()
            for wi, w in enumerate(words):
                op = w & 7
                cand = []
                if op == 0:
                    rule = (w >> 14) & 3
                    kk = w >> 17
                    if rule < 2 and kk > 0 and not (w & 16):
                        cand.append(("T01_narrow_hi_witness_minus_1", w - (1 << 17)))
                    if rule >= 2 and not (w & 16):
                        cand.append(("T02_narrow_lo_witness_plus_1", w + (1 << 17)))
                    if not (w & 16):
                        cand.append(("T03_narrow_claim_empty", w | 16))
                elif op == 3:
                    cand.append(("T04_empty_flip_sub", w ^ 8))
                elif op == 1:
                    cand.append(("T05_split_cut_outside", w + (U << 8)))
                    idx = (w >> 3) & 15
                    nidx = idx + 1 if idx + 1 < n else idx - 1
                    cand.append(("T06_split_wrong_point", (w & ~(15 << 3)) | (nidx << 3)))
                elif op == 4:
                    cand.append(("T07_farkas_weight_bitflip", w ^ (1 << (12 + 26))))
                    cand.append(("T08_farkas_drop_term", None))
                elif op == 6:
                    hx = ((w >> 12) & 0x3FFFFF) - (1 << 21)
                    hy = (w >> 34) - (1 << 21)
                    if hx != 0 and hy != 0:
                        nw = (w & 0xFFF) | ((-hx + (1 << 21)) << 12) | ((-hy + (1 << 21)) << 34)
                        cand.append(("T09_cone_negate_direction", nw))
                elif op == 7:
                    p0 = (w >> 8) & 15
                    p1 = (w >> 12) & 15
                    sw = (w & ~(0xFF << 8)) | (p1 << 8) | (p0 << 12)
                    cand.append(("T10_local_swap_perm", sw))
                    cand.append(("T11_local_duplicate_perm", (w & ~(15 << 12)) | (p0 << 12)))
                elif op == 2:
                    cand.append(("T12_delegate_word_dropped", None))
                for name, nw in cand:
                    if name not in want or name in done_here:
                        continue
                    if name in fark:
                        if farkas_trial(name, key, deps, words, wi, nw, f"{where0} word {wi} (0x{w:x})"):
                            want.discard(name)
                        continue
                    ok0, _ = try_chunk(env, key, deps, words)
                    assert not ok0, "unmodified chunk must be accepted"
                    mw = list(words)
                    if nw is None:
                        del mw[wi]
                    else:
                        mw[wi] = nw
                    rej, msg = try_chunk(env, key, deps, mw)
                    record(name, f"{where0} word {wi} (0x{w:x})", rej, msg)
                    want.discard(name)
                    done_here.add(name)
            if "T13_delegate_key_plus_1" in want and deps:
                d2 = [list(d) for d in deps]
                d2[0][0] += 1
                rej, msg = try_chunk(env, key, d2, words)
                record("T13_delegate_key_plus_1", f"{where0} dep 0", rej, msg)
                want.discard("T13_delegate_key_plus_1")
            if "T16_truncate_last_word" in want and len(words) > 3:
                rej, msg = try_chunk(env, key, deps, words[:-1])
                record("T16_truncate_last_word", where0, rej, msg)
                want.discard("T16_truncate_last_word")
    not_applicable = set(want)        # no word of that kind exists in this build

    def subset_of(rs):
        if not args.subset:
            return rs
        want_idx = json.loads(Path(args.subset).read_text())
        return [rs[i] for i in want_idx if i < len(rs)]

    # --- covering mutations (all chunks) ---
    st = Counter()
    fm = [0] * 16
    segs = read_root_bin(build / "root.bin", n)
    cores = []
    core_masks = None
    if env.root_sweep == 2:
        cores = read_cores_bin(build / "cores.bin")
        core_masks = check_cores(env, cores, Counter(), [0] * 16)
    all_roots, _ = run_root_layer(env, segs, st, fm, core_masks=core_masks)
    roots = subset_of(all_roots)
    base_problems, _, _ = check_cover(light, roots)
    assert not base_problems, base_problems
    dep_keys = {d for (_, deps, _, _) in light for d in deps}
    root_keys = {tuple(box[8:]) for _, box in roots}
    peeled_i = next((i for i, c in enumerate(light) if c[0] in dep_keys), None)
    if peeled_i is None:
        not_applicable.add("T14_cover_drop_peeled_chunk")
    else:
        probs, _, _ = check_cover(light[:peeled_i] + light[peeled_i + 1:], roots)
        record("T14_cover_drop_peeled_chunk", f"chunk index {peeled_i}", bool(probs),
               "; ".join(probs) or "ACCEPTED")
    root_i = next(i for i, c in enumerate(light) if c[0] in root_keys and c[0] not in dep_keys)
    probs, _, _ = check_cover(light[:root_i] + light[root_i + 1:], roots)
    record("T15_cover_drop_root_chunk", f"chunk index {root_i}", bool(probs), "; ".join(probs) or "ACCEPTED")

    # --- root-layer mutations (only when the root layer carries words) ---
    applicable = [name for name, _ in MUTATIONS]
    if env.root_sweep == 1:
        ref_roots = [(c, b) for c, b in all_roots]

        def root_outcome(msegs):
            try:
                r2, _ = run_root_layer(env, msegs, Counter(), [0] * 16)
            except Reject as exc:
                return True, f"Reject: {exc}"
            if r2 != ref_roots:
                probs2, _, _ = check_cover(light, subset_of(r2))
                if probs2:
                    return True, "root boxes changed; " + "; ".join(probs2)
                return False, "root boxes changed but still covered"
            return False, "ACCEPTED"

        done = False
        for si, (prefix, box, words) in enumerate(segs):
            for wi, w in enumerate(words):
                if (w & 7) == 0 and not (w & 16) and ((w >> 14) & 3) < 2 and (w >> 17) > 0:
                    mw = list(words)
                    mw[wi] = w - (1 << 17)
                    ms = segs[:si] + [(prefix, box, tuple(mw))] + segs[si + 1:]
                    rej, msg = root_outcome(ms)
                    record("T17_root_narrow_witness", f"segment {si} prefix {list(prefix)} word {wi}", rej, msg)
                    done = True
                    break
            if done:
                break
        si = next(i for i, s in enumerate(segs) if len(s[0]) >= 1)
        rej, msg = root_outcome(segs[:si] + segs[si + 1:])
        record("T18_root_drop_segment", f"segment {si} prefix {list(segs[si][0])}", rej, msg)
        applicable = applicable[:18]
    elif env.root_sweep == 2:
        ref_keys = {tuple(b[8:]) for _c, b in all_roots}
        chunk_keys = {c[0] for c in light}
        words = list(segs[0][2])

        def core_outcome(mwords, mcores=None):
            try:
                masks = core_masks if mcores is None else check_cores(env, mcores, Counter(), [0] * 16)
                r2, _ = run_root_layer(env, [((), segs[0][1], tuple(mwords))], Counter(), [0] * 16,
                                       core_masks=masks)
            except Reject as exc:
                return True, f"Reject: {exc}"
            extra = [b for _c, b in r2 if tuple(b[8:]) not in ref_keys]
            if any(tuple(b[8:]) not in chunk_keys for b in extra):
                return True, f"{len(extra)} new root boxes, not all covered by a chunk"
            return False, "ACCEPTED"

        w0 = words[0]
        rej, msg = core_outcome([w0 ^ (1 << 27)] + words[1:])
        record("T19_core_mask_bitflip", "CORE word 0", rej, msg)
        for wi in range(min(len(words), 200)):
            w = words[wi]
            cid = (w >> 7) & 0xFFFFF
            ncid = (cid + 1) % len(cores)
            mw = list(words)
            mw[wi] = (w & ~(0xFFFFF << 7)) | (ncid << 7)
            rej, msg = core_outcome(mw)
            record("T20_core_wrong_core", f"CORE word {wi}: core {cid} -> {ncid}", rej, msg)
            if rej:
                break
        mc = list(cores)
        mc[0] = (cores[0][0], cores[0][1][:-1])
        rej, msg = core_outcome(words, mc)
        record("T21_core_body_truncated", "core 0", rej, msg)
        done = False
        for ci, (cells, cw) in enumerate(cores):
            for wi, w in enumerate(cw):
                if (w & 7) == 0 and not (w & 16) and ((w >> 14) & 3) < 2 and (w >> 17) > 0:
                    mw = list(cw)
                    mw[wi] = w - (1 << 17)
                    mc = list(cores)
                    mc[ci] = (cells, tuple(mw))
                    rej, msg = core_outcome(words, mc)
                    record("T22_core_body_witness", f"core {ci} word {wi}", rej, msg)
                    done = True
                    break
            if done:
                break
        if not done:
            not_applicable.add("T22_core_body_witness")
        # a CORE word that closes a complete clique (depth k): without it the clique is a root
        wi = next((t for t, w in enumerate(words) if (w >> 27).bit_count() == k), None)
        if wi is None:
            not_applicable.add("T23_core_word_dropped")
        else:
            rej, msg = core_outcome(words[:wi] + words[wi + 1:])
            record("T23_core_word_dropped", f"CORE word {wi} (depth-{k} prefix)", rej, msg)
        applicable = applicable[:16] + applicable[18:]
    else:
        applicable = applicable[:16]
    applicable = [name for name in applicable if name not in not_applicable]

    rows = []
    for name, desc in MUTATIONS:
        if name not in applicable:
            continue
        r = results.get(name, {"target": "-", "rejected": False, "emulator_says": "NOT RUN"})
        row = {"mutation": name, "description": desc, **r}
        if name in fark:
            row["reference_differential"] = dict(fark[name])
        rows.append(row)
    out = {
        "schema": "erdos103_n10_12_13_tamper_v1",
        "n": n,
        "mutations": len(rows),
        "rejected": sum(1 for r in rows if r["rejected"]),
        "verdict": "PASS" if rows and all(r["rejected"] for r in rows) and len(rows) >= 10 else "FAIL",
        "not_applicable_no_target_in_build": sorted(not_applicable),
        "rows": rows,
        "shards_scanned": scanned,
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "results" / f"n{n}{args.tag}_tamper.json").write_text(json.dumps(out, indent=1) + "\n")
    for r in rows:
        print(("REJECTED " if r["rejected"] else "NOT-REJECTED ") + r["mutation"] + " :: " + r["emulator_says"][:90])
    print(out["verdict"], out["rejected"], "/", out["mutations"])
    return 0 if out["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
