#!/usr/bin/env python3
"""rechunk_diff.py -- diff gate: two builds hold the same trees up to chunk boundaries (M4b).

Standard library only; uses `emulate.py` (readers, `run_chunk`) and nothing of the
regenerator or of `rechunk.py`.

    python3 -B -I gen_n10_12_13/rechunk_diff.py --n 10 --a _regen --b _regen_b1000 [--jobs 6]

For every root of both builds:
  D1  the root chunk keys are equal (same root box);
  D2  the preorder word stream with every `DELEGATE` replaced by the chunk it points to is
      equal, word for word (same nodes, same words, same order);
  D3  under `emulate.run_chunk` every chunk of both builds is accepted, and the multisets of
      (leaf type, leaf box after narrowing, leaf payload) over all Farkas, cone and local
      leaves of the root are equal (ISA 9.1 leaf hook);
  D4  the per-root counts of split, interval, Farkas, cone, local nodes and the maximal depth
      of the joined tree are equal.
Globally: D5 both builds have the same root set, `env.json`, `root.bin`, `cores.bin`; D6 the emulator
reports of both builds say ACCEPT with the same root-list SHA-256 and node counts.
Writes results/n<N><b>_rechunk_diff.json.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import signal
import struct
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import emulate as E  # noqa: E402

SHARDS = 64
_G: dict = {}


def load_shard(build: Path, sh: int, k: int):
    """{root: {path: (key, deps, words)}}"""
    side = (build / f"sidecar_{sh:03d}.txt").read_text().split("\n")
    out = {}
    for ci, (key, deps, words) in enumerate(E.read_chunks(build / f"chunks_{sh:03d}.bin", k)):
        r_s, path = side[ci].split(" ")
        out.setdefault(int(r_s), {})["" if path == "-" else path] = (key, deps, words)
    return out


def joined(cmap):
    """Word stream of the whole tree (delegates expanded), node type counts, maximal depth."""
    out = []
    cnt = Counter()
    maxd = 0
    seen = 1
    # frames: (chunk, position, dependency position); one pending subtree per stack entry
    cur = [cmap[""], 0, 0]
    todo = [("", 0, cur)]
    while todo:
        path, depth, src = todo.pop()
        maxd = max(maxd, depth)
        chunk = src[0]
        if chunk[2][src[1]] == 2:
            sub = cmap[path]
            assert chunk[1][src[2]] == sub[0], "dependency key differs from the chunk key"
            src[1] += 1
            src[2] += 1
            src = [sub, 0, 0]
            chunk = sub
            seen += 1
        words = chunk[2]
        while True:
            w = words[src[1]]
            src[1] += 1
            out.append(w)
            op = w & 7
            if op == 1:
                cnt["S"] += 1
                todo.append((path + "R", depth + 1, src))
                todo.append((path + "L", depth + 1, src))
                break
            if op == 3 or (op == 0 and w & 16):
                cnt["I"] += 1
                break
            if op >= 5:
                cnt["FCL"[op - 5]] += 1
                break
            assert op in (0, 4), "unexpected control word"
    assert seen == len(cmap), "unreached chunks"
    return out, cnt, maxd


def leaf_multiset(env, cmap):
    """SHA-256 over the sorted (type, box, payload) records of all F/C/L leaves of a root."""
    recs = []

    def hook(kind, box, data):
        recs.append(kind.encode() + E.ser(box, env.S) + repr(data).encode())

    for key, deps, words in cmap.values():
        E.run_chunk(env, key, deps, words, trace=False, hook=hook)
    recs.sort()
    h = hashlib.sha256()
    for b in recs:
        h.update(struct.pack("<I", len(b)) + b)
    return len(recs), h.hexdigest()


def _shard(sh: int):
    env = _G["env"]
    A = load_shard(_G["a"], sh, env.k)
    Bm = load_shard(_G["b"], sh, env.k)
    res = Counter()
    bad = []
    digests = {}
    if set(A) != set(Bm):
        res["root_set_mismatch"] += 1
        return sh, dict(res), bad, digests
    for r in A:
        res["roots"] += 1
        ca, cb = A[r], Bm[r]
        ok = True
        if ca[""][0] != cb[""][0]:
            res["D1_root_key_mismatch"] += 1
            ok = False
        try:
            wa, na, da = joined(ca)
            wb, nb, db = joined(cb)
        except (AssertionError, KeyError, IndexError) as exc:
            res["D2_join_error"] += 1
            bad.append((r, f"join: {exc}"))
            continue
        if wa != wb:
            res["D2_stream_mismatch"] += 1
            ok = False
        if na != nb or da != db:
            res["D4_count_mismatch"] += 1
            ok = False
        try:
            la = leaf_multiset(env, ca)
            lb = leaf_multiset(env, cb)
        except E.Reject as exc:
            res["D3_reject"] += 1
            bad.append((r, f"reject: {exc}"))
            continue
        if la != lb:
            res["D3_leaf_mismatch"] += 1
            ok = False
        res["words"] += len(wa)
        res["leaves_FCL"] += la[0]
        res["chunks_a"] += len(ca)
        res["chunks_b"] += len(cb)
        for t, v in na.items():
            res["nodes_" + t] += v
        res["max_depth"] = max(res["max_depth"], da)
        digests[r] = (len(wa), hashlib.sha256(struct.pack(f"<{len(wa)}Q", *wa)).hexdigest())
        if not ok and len(bad) < 5:
            bad.append((r, "mismatch"))
    return sh, dict(res), bad, digests


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--a", required=True, help="tag of the first build")
    ap.add_argument("--b", required=True, help="tag of the second build (names the report)")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--timeout", type=int, default=3600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    a = HERE / "build" / f"n{n}{args.a}"
    b = HERE / "build" / f"n{n}{args.b}"
    env = E.Env(json.loads((a / "env.json").read_text()))
    _G.update(env=env, a=a, b=b)
    tot = Counter()
    bad = []
    digests = {}
    with mp.get_context("fork").Pool(min(args.jobs, SHARDS)) as pool:
        for sh, res, bd, dg in pool.imap_unordered(_shard, range(SHARDS)):
            for key, v in res.items():
                tot[key] = max(tot[key], v) if key == "max_depth" else tot[key] + v
            bad.extend(bd)
            digests.update(dg)
    h = hashlib.sha256()
    for r in sorted(digests):
        h.update(struct.pack("<II", r, digests[r][0]) + bytes.fromhex(digests[r][1]))
    ea = json.loads((HERE / "results" / f"n{n}{args.a}_emulate.json").read_text())
    eb = json.loads((HERE / "results" / f"n{n}{args.b}_emulate.json").read_text())
    node_keys = ("nodes_S", "nodes_I", "nodes_F", "nodes_C", "nodes_L", "w_split", "w_fterm", "w_ffin",
                 "w_cone", "w_local", "w_empty")
    gates = {
        "D1_root_keys_equal": tot["D1_root_key_mismatch"] == 0,
        "D2_joined_word_streams_equal": tot["D2_stream_mismatch"] == 0 and tot["D2_join_error"] == 0,
        "D3_leaf_boxes_equal_under_emulator": tot["D3_leaf_mismatch"] == 0 and tot["D3_reject"] == 0,
        "D4_node_counts_and_depth_equal": tot["D4_count_mismatch"] == 0,
        "D5_same_roots_env_root_layer": (
            tot["root_set_mismatch"] == 0 and len(digests) == tot["roots"]
            and (a / "env.json").read_bytes() == (b / "env.json").read_bytes()
            and (a / "root.bin").read_bytes() == (b / "root.bin").read_bytes()
            and ((a / "cores.bin").read_bytes() if (a / "cores.bin").exists() else b"")
            == ((b / "cores.bin").read_bytes() if (b / "cores.bin").exists() else b"")),
        "D6_emulator_reports_agree": (
            ea["verdict"] == eb["verdict"] == "ACCEPT"
            and ea["root_layer"] == eb["root_layer"]
            and ea["scope"] == eb["scope"] and ea["leaves"] == eb["leaves"]
            and ea["max_depth"] == eb["max_depth"] == tot["max_depth"]
            and all(ea["tree"].get(key2, 0) == eb["tree"].get(key2, 0) for key2 in node_keys)
            and eb["tree"]["nodes_S"] == tot["nodes_S"] and eb["tree"]["nodes_I"] == tot["nodes_I"]
            and eb["tree"]["nodes_F"] == tot["nodes_F"] and eb["tree"]["nodes_C"] == tot["nodes_C"]
            and eb["tree"].get("nodes_L", 0) == tot["nodes_L"]
            and eb["tree"]["words"] - eb["tree"]["chunks"] + eb["root_layer"]["roots"] == tot["words"]
            and ea["tree"]["words"] - ea["tree"]["chunks"] + ea["root_layer"]["roots"] == tot["words"]),
    }
    out = {
        "schema": "erdos103_n10_12_13_rechunk_diff_v1",
        "n": n, "a": a.name, "b": b.name,
        "verdict": "PASS" if all(gates.values()) else "FAIL",
        "gates": gates,
        "compared": {
            "roots": tot["roots"], "tree_words": tot["words"], "chunks_a": tot["chunks_a"],
            "chunks_b": tot["chunks_b"], "leaves_FCL": tot["leaves_FCL"],
            "nodes": {t: tot["nodes_" + t] for t in "SIFCL"}, "max_depth": tot["max_depth"],
            "first_problems": bad[:10],
        },
        "tree_sha256": h.hexdigest(),
        "roots_sha256": eb["root_layer"]["roots_sha256"],
        "total_words": {"a": ea["total_words"], "b": eb["total_words"]},
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "results" / f"n{n}{args.b}_rechunk_diff.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0 if out["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
