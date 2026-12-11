#!/usr/bin/env python3
"""rechunk.py -- re-peel a regenerated program with a smaller chunk budget (Milestone M4b).

Standard library only.  The covering trees are not searched again: every root's tree is read
back from an existing build (`regen.py` output), re-emitted with the M0b emitter and cut into
chunks with `regen_core.chunk_recs` (the policy of `compile.py --budget`).

    python3 -B -I gen_n10_12_13/rechunk.py --n 10 --src-tag _regen --tag _regen_b1000 \
        --budget 1000 [--jobs 6] [--timeout 3600]

Per root:
  1. the chunks of the source build are joined into one preorder word stream (every `DELEGATE`
     is replaced by the words of the chunk it points to; the dependency key is checked);
  2. the stream is parsed into a tree (`regen.recs_to_tree`) and emitted again from the root
     box with `regen_core.emit_tree`; the emitted words must equal the source words, node by
     node, and the entry box of every node that was a chunk root must equal that chunk's key;
  3. `regen_core.chunk_recs(recs, budget)` cuts the tree; chunks are written in the layout of
     `regen.py` (`chunks_<s>.bin`, `sidecar_<s>.txt`, shard = root index mod 64).

`env.json`, `root.bin`, `cores.bin` and `subset.json` are copied unchanged (the root layer and
the core table are not touched; only tree chunks are cut again).  The report
`results/n<N><tag>_rechunk.json` holds the word and chunk counts and a SHA-256 over the joined
word streams of all roots (`tree_sha256`, in increasing root order; see `rechunk_diff.py`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import shutil
import signal
import struct
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from regen_core import W_DELEGATE, Ctx, chunk_recs, emit_tree  # noqa: E402
from regen import classify, recs_to_tree  # noqa: E402

SHARDS = 64


def read_shard(build: Path, sh: int, kl: int):
    """{root: {path: (key, deps, words)}} of one shard, roots in file order."""
    data = (build / f"chunks_{sh:03d}.bin").read_bytes()
    side = (build / f"sidecar_{sh:03d}.txt").read_text().split("\n")
    out = {}
    pos = 0
    ci = 0
    while pos < len(data):
        nw, nd = struct.unpack_from("<II", data, pos)
        pos += 8
        key = struct.unpack_from(f"<{kl}I", data, pos)
        pos += 4 * kl
        deps = []
        for _ in range(nd):
            deps.append(struct.unpack_from(f"<{kl}I", data, pos))
            pos += 4 * kl
        words = struct.unpack_from(f"<{nw}Q", data, pos)
        pos += 8 * nw
        r_s, path = side[ci].split(" ")
        ci += 1
        cm = out.setdefault(int(r_s), {})
        path = "" if path == "-" else path
        if path in cm:
            raise SystemExit(f"root {r_s}: two chunks at path {path!r}")
        cm[path] = (key, deps, words)
    return out


def join_chunks(r: int, cmap):
    """Preorder records [words, left, right, None, typ, 0, 0] of the whole tree of a root and
    {path of a chunk root: record index}."""
    if "" not in cmap:
        raise SystemExit(f"root {r}: no root chunk")
    recs = []
    at = {"": 0}
    src0 = [cmap[""], 0, 0]                       # chunk, word position, dependency position
    used = 1
    stack = [("", -1, 0, src0)]
    srcs = [src0]
    while stack:
        path, parent, side, src = stack.pop()
        if src[0][2][src[1]] == W_DELEGATE:
            sub = cmap.get(path)
            if sub is None or src[2] >= len(src[0][1]) or src[0][1][src[2]] != sub[0]:
                raise SystemExit(f"root {r}: DELEGATE at {path!r} without matching chunk")
            src[1] += 1
            src[2] += 1
            src = [sub, 0, 0]
            srcs.append(src)
            used += 1
            at[path] = len(recs)
        words = src[0][2]
        p0 = src[1]
        p = p0
        typ = None
        while typ is None:
            if p >= len(words):
                raise SystemExit(f"root {r}: chunk ends inside a node at {path!r}")
            w = words[p]
            p += 1
            op = w & 7
            if op == 0:
                if w & 16:
                    typ = "I"
            elif op == 1:
                typ = "S"
            elif op == 3:
                typ = "I"
            elif op == 5:
                typ = "F"
            elif op == 6:
                typ = "C"
            elif op == 7:
                typ = "L"
            elif op == 2:
                raise SystemExit(f"root {r}: control word inside a node at {path!r}")
        src[1] = p
        idx = len(recs)
        recs.append([list(words[p0:p]), -1, -1, None, typ, 0, 0])
        if parent >= 0:
            recs[parent][side] = idx
        if typ == "S":
            stack.append((path + "R", idx, 2, src))
            stack.append((path + "L", idx, 1, src))
    if used != len(cmap):
        raise SystemExit(f"root {r}: {len(cmap) - used} chunks are not reached")
    for src in srcs:
        if src[1] != len(src[0][2]) or src[2] != len(src[0][1]):
            raise SystemExit(f"root {r}: unread words or dependencies in a chunk")
    return recs, at


_G: dict = {}


def _shard(sh: int):
    cfg = _G["cfg"]
    env = cfg["env"]
    S, U, k = env["S"], env["U"], env["k"]
    kl = 4 * k
    ctx = _G.get("ctx")
    if ctx is None:
        T = [[[[[e[0] - S, e[1] - S, e[2] - S, e[3] - S] for e in tab] for tab in row] for row in fr["T"]]
             for fr in env["frames"]]
        ctx = _G["ctx"] = Ctx(env["n"], env["L"], env["U"], T)
    src = Path(cfg["src"])
    out = Path(cfg["out"])
    tot = Counter()
    digests = {}
    sizes = Counter()
    with open(out / f"chunks_{sh:03d}.bin", "wb") as fb, open(out / f"sidecar_{sh:03d}.txt", "w") as fs:
        for r, cmap in read_shard(src, sh, kl).items():
            recs, at = join_chunks(r, cmap)
            box = [0, 0, 0, 0, U, U, 0, 0] + [v - S for v in cmap[""][0]]
            recs2, st = emit_tree(ctx, recs_to_tree(recs, k, S), box)
            if len(recs2) != len(recs):
                raise SystemExit(f"root {r}: the emitter changed the tree")
            h = hashlib.sha256()
            nw = 0
            for a, b in zip(recs, recs2):
                if a[0] != b[0] or a[1] != b[1] or a[2] != b[2] or a[4] != b[4]:
                    raise SystemExit(f"root {r}: the emitter changed a node")
                h.update(struct.pack(f"<{len(a[0])}Q", *a[0]))
                nw += len(a[0])
            for path, idx in at.items():
                if tuple(v + S for v in recs2[idx][3][8:]) != tuple(cmap[path][0]):
                    raise SystemExit(f"root {r}: entry box at {path!r} differs from the chunk key")
            digests[r] = (nw, h.hexdigest())
            tot["tree_words"] += nw
            tot["nodes"] += len(recs)
            tot["chunks_in"] += len(cmap)
            tot["words_in"] += sum(len(c[2]) for c in cmap.values())
            chunks = chunk_recs(recs2, cfg["budget"])
            for path, key, deps, words in chunks:
                fb.write(struct.pack("<II", len(words), len(deps)))
                fb.write(struct.pack(f"<{kl}I", *[v + S for v in key[8:]]))
                for d in deps:
                    fb.write(struct.pack(f"<{kl}I", *[v + S for v in d[8:]]))
                fb.write(struct.pack(f"<{len(words)}Q", *words))
                fs.write(f"{r} {path or '-'}\n")
                classify(words, tot)
                tot["words"] += len(words)
                tot["chunks"] += 1
                tot["peeled"] += 1 if path else 0
                sizes[len(words)] += 1
            tot["roots"] += 1
    return sh, dict(tot), digests, dict(sizes)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--src-tag", required=True, help="source build build/n<N><src-tag> (regen.py output)")
    ap.add_argument("--tag", required=True, help="output build build/n<N><tag>")
    ap.add_argument("--budget", type=int, default=1000, help="max words per tree chunk")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--timeout", type=int, default=3600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    src = HERE / "build" / f"n{n}{args.src_tag}"
    out = HERE / "build" / f"n{n}{args.tag}"
    if src == out:
        raise SystemExit("source and output build must differ")
    env = json.loads((src / "env.json").read_text())
    out.mkdir(parents=True, exist_ok=True)
    for old in list(out.glob("chunks_*.bin")) + list(out.glob("sidecar_*.txt")) + list(out.glob("trace_*.txt")):
        old.unlink()
    for name in ("env.json", "root.bin", "cores.bin", "subset.json"):
        if (src / name).exists():
            shutil.copyfile(src / name, out / name)
    _G["cfg"] = {"env": env, "src": str(src), "out": str(out), "budget": args.budget}
    tot = Counter()
    digests = {}
    sizes = Counter()
    ctx = mp.get_context("fork")
    with ctx.Pool(min(args.jobs, SHARDS)) as pool:
        for sh, t, dg, sz in pool.imap_unordered(_shard, range(SHARDS)):
            tot.update(t)
            digests.update(dg)
            sizes.update(sz)
    h = hashlib.sha256()
    for r in sorted(digests):
        h.update(struct.pack("<II", r, digests[r][0]) + bytes.fromhex(digests[r][1]))
    rep = {
        "schema": "erdos103_n10_12_13_rechunk_v1",
        "n": n, "source": src.name, "build": out.name, "budget": args.budget,
        "roots": tot["roots"], "tree_nodes": tot["nodes"], "tree_words": tot["tree_words"],
        "source_words": tot["words_in"], "source_chunks": tot["chunks_in"],
        "source_delegates": tot["words_in"] - tot["tree_words"],
        "words": tot["words"], "chunks": tot["chunks"], "peeled": tot["peeled"],
        "classes": {c: tot[c] for c in ("narrow", "split", "fterm", "terminal", "delegate")},
        "max_chunk_words": max(sizes), "chunks_above_budget": sum(v for s, v in sizes.items() if s > args.budget),
        "tree_sha256": h.hexdigest(),
        "checks": {
            "emitter_reproduces_every_node": True,
            "entry_boxes_equal_source_chunk_keys": True,
            "words_equal_tree_words_plus_delegates": tot["words"] == tot["tree_words"] + tot["delegate"],
            "peeled_equal_delegates": tot["peeled"] == tot["delegate"],
        },
        "seconds": round(time.time() - t0, 1),
    }
    rep["verdict"] = "PASS" if all(rep["checks"].values()) and not rep["chunks_above_budget"] else "FAIL"
    (HERE / "results" / f"n{n}{args.tag}_rechunk.json").write_text(json.dumps(rep, indent=1) + "\n")
    print(json.dumps(rep, indent=1))
    return 0 if rep["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
