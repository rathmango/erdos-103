#!/usr/bin/env python3
"""m0index.py -- per-root index of the M0 exact-replay build (harness, stdlib only).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/m0index.py --n 13 [--timeout 1800]

Reads   gen_n10_12_13/build/n<N>/{env.json, chunks_*.bin, sidecar_*.txt}   (compile.py output)
Writes  gen_n10_12_13/build/n<N>/root_index.json :
            {"S": shift, "roots": {"<root_idx>": [exact_words, exact_chunks, [signed key, 4k ints]]}}
        gen_n10_12_13/build/n<N>/root_cells.json : pool cells of every root (root-index order)
        gen_n10_12_13/build/n<N>/nontrivial.json : indices of the roots with a nontrivial certificate tree
and prints the heaviest roots.  The key of the chunk with path "-" is the root box (free
points) the exact replay starts from; signed coordinates are `stored - S`.
"""
from __future__ import annotations

import argparse
import json
import signal
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build_index(n: int, tag: str = "") -> dict:
    build = HERE / "build" / f"n{n}{tag}"
    env = json.loads((build / "env.json").read_text())
    k, S = env["k"], env["S"]
    kl = 4 * k
    roots: dict[int, list] = {}
    for cpath in sorted(build.glob("chunks_*.bin")):
        side = (cpath.parent / cpath.name.replace("chunks_", "sidecar_").replace(".bin", ".txt")).read_text().split("\n")
        data = cpath.read_bytes()
        pos = 0
        ci = 0
        while pos < len(data):
            nw, nd = struct.unpack_from("<II", data, pos)
            pos += 8
            r_s, path = side[ci].split(" ")
            r = int(r_s)
            ent = roots.setdefault(r, [0, 0, None])
            ent[0] += nw
            ent[1] += 1
            if path == "-":
                ent[2] = [v - S for v in struct.unpack_from(f"<{kl}I", data, pos)]
            pos += 4 * kl * (1 + nd) + 8 * nw
            ci += 1
    return {"n": n, "S": S, "roots": {str(r): v for r, v in sorted(roots.items())}}


def load_index(n: int) -> dict:
    p = HERE / "build" / f"n{n}" / "root_index.json"
    if not p.exists():
        idx = build_index(n)
        p.write_text(json.dumps(idx))
        return idx
    return json.loads(p.read_text())


def load_cells(n: int) -> list:
    """Pool cells of every M0 root, in root-index order (cached in build/n<N>/root_cells.json)."""
    p = HERE / "build" / f"n{n}" / "root_cells.json"
    if p.exists():
        return json.loads(p.read_text())
    sys.path.insert(0, str(HERE))
    import compile as cc
    env = json.loads((HERE / "build" / f"n{n}" / "env.json").read_text())
    roots, _segs, _st = cc.compile_root_layer(env, 6000)
    cells = [list(c) for c, _b in roots]
    p.write_text(json.dumps(cells))
    return cells


def load_nontrivial(n: int) -> list:
    """Indices of the roots with a nontrivial certificate tree (cached in build/n<N>/nontrivial.json)."""
    p = HERE / "build" / f"n{n}" / "nontrivial.json"
    if p.exists():
        return json.loads(p.read_text())
    import gzip
    sys.path.insert(0, str(HERE))
    import compile as cc
    refv = cc.load_reference()
    cert = refv.strict_json_loads(gzip.decompress(
        (HERE.parent / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes()))
    out = sorted(int(r) for r in cert["global_tree"]["nontrivial"])
    p.write_text(json.dumps(out))
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--timeout", type=int, default=1800)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    idx = build_index(args.n)
    (HERE / "build" / f"n{args.n}" / "root_index.json").write_text(json.dumps(idx))
    rows = sorted(((v[0], int(r)) for r, v in idx["roots"].items()), reverse=True)
    print("roots", len(rows), "total words", sum(w for w, _ in rows))
    print("heaviest (words, root_idx):", rows[:10])
    print("root cells:", len(load_cells(args.n)))
    print("nontrivial roots:", len(load_nontrivial(args.n)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
