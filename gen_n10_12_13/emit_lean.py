#!/usr/bin/env python3
"""emit_lean.py -- Lean 4 emitter for the n = 10, 12, 13 replay VM (Milestone M1, Decision 018).

Standard library only.  Reads the output of compile.py (never the certificate) and writes
Lean sources for the libraries `N101213VM` (environment constants) and `N12Replay` (shards).

Usage (from the repository root; `--tag T` selects `build/n<N>T`, as in compile.py):
    python3 -B -I gen_n10_12_13/emit_lean.py env --n 12            # N101213VM/Env12.lean
    python3 -B -I gen_n10_12_13/emit_lean.py shards --n 12         # N12Replay/{P,S}*.lean, Top
    python3 -B -I gen_n10_12_13/emit_lean.py check --n 12          # decode the emitted text
    python3 -B -I gen_n10_12_13/emit_lean.py bench --n 12          # N12Replay/Bench/*.lean
    python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 12 --run   # mutated copies must fail

Layout of the emitted program (see N101213VM/Root.lean):
  * the root layer is not emitted: the Lean checker runs the prefix search itself;
  * a *segment* is a run of consecutive root-layer leaves (search order = lexicographic
    order of the prefixes) with the chunk of each leaf; one theorem per segment,
    `segOK env p q seg = true`, where `p`, `q` are packed prefixes (`0` = start / exhausted);
  * a chunk that is the target of a `DELEGATE` (a peeled subtree) gets an explicit packed
    root key and its own theorem `BoxCovered env key`;
  * words are packed 48 per 2880-bit literal, first word in the low 60 bits.

Core-table mode (`root_sweep = 2`, ISA 6.5 / 6.6; Milestone M5b), selected by the build:
    python3 -B -I gen_n10_12_13/emit_lean.py shards --n 13 --tag _regen_b1000   # N13Replay/*
    python3 -B -I gen_n10_12_13/emit_lean.py check --n 13 --tag _regen_b1000
    python3 -B -I gen_n10_12_13/emit_lean.py bench --n 13 --tag _regen_b1000    # N13Replay/Bench
    python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 13 --tag _regen_b1000 --run
  * `Pool.lean`: the pool cells as named records; `C*.lean`: the cores of `cores.bin` in
    groups (`CoreTree`), one theorem `treeOK env t = true` per group; `Tab.lean`: `coreTab`
    and `cores_refuted`;
  * the `CORE` stream of `root.bin` is segmented along the search (ISA 6.6): one item per
    event (`CSeg.close w` / `CSeg.leaf w deps code`), one theorem
    `csegOK env coreTab p h q h' seg = true` per segment (`N101213CoreVM/Root.lean`);
  * `check` re-derives the unsegmented stream from the emitted text and compares it with
    `root.bin` (the emulator itself is not changed by the segmentation).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import emulate as E  # noqa: E402  (independent emulator: environment, readers, run_chunk)

B = 32                 # digit base of the count-rule dot product (pool size m <= 31)
WORDS_PER_LIT = 48     # 2880-bit literals
FP_P = (1 << 255) - 19 # modulus of the leaf-box fingerprint (N12Replay/Bench/Defs.lean)
FP_M = (1 << 64) + 13  # multiplier of the leaf-box fingerprint


# ---------------------------------------------------------------------------------------
# Environment and the Lean-faithful model of the prefix search (N101213VM/Root.lean)
# ---------------------------------------------------------------------------------------

def load_env(n: int, build: Path) -> E.Env:
    return E.Env(json.loads((build / "env.json").read_text()))


class Pool:
    """Per-cell constants of `N101213VM.Cell`."""

    def __init__(self, env: E.Env) -> None:
        m = env.m
        self.m = m
        self.bm = B ** (m - 1)
        self.bitB = [B ** v for v in range(m)]
        self.row = [sum(B ** u for u in range(m) if (env.compat[v] >> u) & 1) for v in range(m)]
        self.rowRev = [sum(B ** (m - 1 - u) for u in range(m) if (env.compat[v] >> u) & 1)
                       for v in range(m)]
        self.w = [2 ** (m - v) for v in range(m)]
        self.rbit = [2 ** (m - 1 - v) for v in range(m)]
        self.g = [[2 ** (m - 1 - env.g[t][v]) for v in range(m)] for t in range(3)]


def walk_leaves(env, pool):
    """The search of `advance` (arithmetic rules only).  Returns (leaves, visited nodes,
    candidate evaluations, frame pops).  `env` supplies `m`, `k` only."""
    m, k = env.m, env.k
    leaves = []
    visits = evals = pops = 0
    stack = [[list(range(m)), m, sum(pool.bitB), k, 0, 0, 0, 0, ()]]
    while stack:
        f = stack[-1]
        tmp, cnt, x, need, code, i1, i2, i3, P = f
        if cnt < need:
            stack.pop()
            pops += 1
            continue
        c = tmp[0]
        tl = tmp[1:]
        f[0] = tl
        f[1] = cnt - 1
        f[2] = x - pool.bitB[c]
        evals += 1
        nc = None
        if need != 1:
            nc = ((f[2] * pool.rowRev[c]) // pool.bm) % B
            if nc < need - 1:
                continue
        lim = code + pool.w[c]
        c1 = i1 + pool.g[0][c]
        c2 = i2 + pool.g[1][c]
        c3 = i3 + pool.g[2][c]
        if lim <= c1 or lim <= c2 or lim <= c3:
            continue
        visits += 1
        if need == 1:
            leaves.append(P + (c,))
            continue
        nt = [u for u in tl if (pool.row[c] // pool.bitB[u]) % 2 == 1]
        assert len(nt) == nc
        stack.append([nt, nc, sum(pool.bitB[u] for u in nt), need - 1, code + pool.rbit[c],
                      c1, c2, c3, P + (c,)])
    return leaves, visits, evals, pops


def pack_prefix(P) -> int:
    pc = 0
    for c in P:
        pc = pc * 32 + c
    return pc


def unpack_prefix(pc: int, k: int):
    out = []
    for _ in range(k):
        out.append(pc % 32)
        pc //= 32
    return tuple(reversed(out))


def leaf_box(env: E.Env, P):
    box = list(env.A0) + list(env.A1)
    for c in P:
        box.extend(env.cells[c])
    return box


def roots_sha(env: E.Env, leaves) -> str:
    h = hashlib.sha256()
    for P in leaves:
        h.update(E.ser(leaf_box(env, P), env.S))
    return h.hexdigest()


# ---------------------------------------------------------------------------------------
# Lean text helpers
# ---------------------------------------------------------------------------------------

def nl(v: int) -> str:
    return f"(nat_lit {v})"


def pack_words(words):
    """48 words per literal, first word lowest."""
    out = []
    for s in range(0, len(words), WORDS_PER_LIT):
        v = 0
        for t, w in enumerate(words[s:s + WORDS_PER_LIT]):
            assert 0 < w < (1 << 60)
            v |= w << (60 * t)
        out.append(v)
    return out


def pack_key(key, k: int):
    """The four naturals of `N101213VM.Key` (128 bits per free point, x0 lowest)."""
    pts = []
    for t in range(k):
        x0, x1, y0, y1 = key[4 * t:4 * t + 4]
        assert max(x0, x1, y0, y1) < (1 << 32)
        pts.append(x0 | (x1 << 32) | (y0 << 64) | (y1 << 96))
    pts += [0] * (14 - k)
    k0 = pts[0] | (pts[1] << 128)
    ks = [k0]
    for g in range(3):
        v = 0
        for t in range(4):
            v |= pts[2 + 4 * g + t] << (128 * t)
        ks.append(v)
    return ks


def unpack_key(ks, k: int):
    pts = [ks[0] & ((1 << 128) - 1), ks[0] >> 128]
    for g in range(3):
        for t in range(4):
            pts.append((ks[1 + g] >> (128 * t)) & ((1 << 128) - 1))
    assert all(p == 0 for p in pts[k:])
    out = []
    for p in pts[:k]:
        out.extend([p & 0xFFFFFFFF, (p >> 32) & 0xFFFFFFFF, (p >> 64) & 0xFFFFFFFF, p >> 96])
    return tuple(out)


# ---------------------------------------------------------------------------------------
# env: N101213VM/Env<n>.lean
# ---------------------------------------------------------------------------------------

def box_term(b) -> str:
    return "⟨%s, %s, %s, %s⟩" % tuple(nl(v) for v in b)


def emit_env(n: int, build: Path, out: Path) -> None:
    env = load_env(n, build)
    pool = Pool(env)
    L = []
    L.append("module\n")
    L.append("public import N101213VM.Env\n")
    L.append("/-!")
    L.append(f"# `N101213VM.Env{n}`: environment constants for `n = {n}` (ISA section 2)")
    L.append("")
    L.append(f"Generated by `gen_n10_12_13/emit_lean.py env --n {n}` from `env.json`; do not edit.")
    L.append(f"`U = {env.U}`, `L = {env.L}`, `ny = {env.ny}`, `{len(env.T)}` frames, `{env.m}` pool cells.")
    L.append("-/\n")
    L.append("namespace N101213VM\n")
    L.append("public section\n")
    L.append(f"@[expose] public def env{n} : Env :=")
    L.append(f"  ⟨⟨{nl(env.n)}, {nl(env.U2)}, {nl(env.L)}⟩,")
    L.append(f"   {nl(env.U)}, {nl(env.S)}, {nl(env.S + env.U)}, {nl(env.k)},")
    frs = []
    for f in range(len(env.T)):
        tabs = []
        for sx in range(2):
            for sy in range(2):
                rows = ",\n       ".join(box_term(b) for b in env.T[f][sx][sy])
                assert len(env.T[f][sx][sy]) == env.k
                tabs.append("[" + rows + "]")
        frs.append("⟨" + ",\n      ".join(tabs) + "⟩")
    L.append("   [" + ",\n     ".join(frs) + "],")
    L.append(f"   {nl(env.m)},")
    L.append(f"   {nl(pool.bm)},")
    cells = []
    for v in range(env.m):
        cells.append("⟨%s, %s,\n      %s,\n      %s,\n      %s,\n      %s, %s, %s, %s, %s⟩" % (
            box_term(env.cells[v]), nl(v), nl(pool.bitB[v]), nl(pool.row[v]), nl(pool.rowRev[v]),
            nl(pool.w[v]), nl(pool.rbit[v]), nl(pool.g[0][v]), nl(pool.g[1][v]), nl(pool.g[2][v])))
    L.append("   [" + ",\n     ".join(cells) + "]⟩\n")
    L.append(f"/-- Scalar consistency of `env{n}` (`U2 = U²`, `S = 2U`, `SU = S + U`, `k + 2 = n`). -/")
    L.append(f"public theorem env{n}_wfScalars : env{n}.wfScalars = true := by decide\n")
    L.append("end\n")
    L.append("end N101213VM")
    text = "\n".join(L) + "\n"
    assert max(len(s) for s in text.split("\n")) <= 120
    out.write_text(text)
    print(f"wrote {out} ({len(text)} bytes)")


# ---------------------------------------------------------------------------------------
# Program model: chunks of compile.py in emission order
# ---------------------------------------------------------------------------------------

def load_program(n: int, build: Path):
    """Returns (env, pool, leaves, root_chunks, peeled) where
    root_chunks[r] = (deps, words) for the r-th root-layer leaf (search order) and
    peeled = list of (key, deps, words) in dependency order (dependencies first)."""
    env = load_env(n, build)
    if env.root_sweep != 0:
        raise SystemExit("emit_lean.py: the Lean root layer implements root_sweep = 0 only")
    pool = Pool(env)
    leaves, visits, evals, pops = walk_leaves(env, pool)
    by_key = {}
    order = []
    for f in sorted(build.glob("chunks_*.bin")):
        for key, deps, words in E.read_chunks(f, env.k):
            if key in by_key:
                raise SystemExit("duplicate chunk key")
            by_key[key] = (tuple(deps), tuple(words))
            order.append(key)
    root_keys = [tuple(leaf_box(env, P)[8:]) for P in leaves]
    root_set = set(root_keys)
    for rk in root_keys:
        if rk not in by_key:
            raise SystemExit("root-layer box without chunk")
    root_chunks = [by_key[rk] for rk in root_keys]
    # peeled chunks in dependency order (iterative post-order)
    peeled = []
    seen = set()

    def visit(key0):
        st = [(key0, 0)]
        while st:
            key, state = st.pop()
            if state == 1:
                if key not in seen:
                    seen.add(key)
                    peeled.append((key, by_key[key][0], by_key[key][1]))
                continue
            if key in seen:
                continue
            if key not in by_key:
                raise SystemExit("dependency key without chunk")
            st.append((key, 1))
            for d in reversed(by_key[key][0]):
                if d not in seen:
                    st.append((d, 0))

    for deps, _ in root_chunks:
        for d in deps:
            if d in root_set:
                raise SystemExit("a root-layer box is used as a dependency (unsupported)")
            visit(d)
    used = set(root_keys) | seen
    if len(used) != len(by_key):
        raise SystemExit(f"{len(by_key) - len(used)} chunks are unreachable from the root layer")
    stats = {"visits": visits, "evals": evals, "pops": pops, "leaves": len(leaves),
             "roots_sha256": roots_sha(env, leaves)}
    return env, pool, leaves, root_chunks, peeled, stats


# ---------------------------------------------------------------------------------------
# Flow layout: terms are written as a token stream wrapped below 120 columns
# ---------------------------------------------------------------------------------------

class Flow:
    """Greedy line filling.  Every line starts with one space (Lean wants continuation lines of
    a declaration body to the right of column 0); hexadecimal strings may be cut anywhere."""

    W = 118

    def __init__(self) -> None:
        self.lines = []
        self.cur = " "

    def newline(self) -> None:
        self.lines.append(self.cur.rstrip())
        self.cur = " "

    def tok(self, s: str) -> None:
        if self.cur == " ":
            self.cur += s
        elif len(self.cur) + 1 + len(s) > self.W:
            self.newline()
            self.cur += s
        else:
            self.cur += " " + s

    def glue(self, s: str) -> None:
        if len(self.cur) + len(s) > 120:
            self.newline()
        self.cur += s

    def nat(self, v: int) -> None:
        if v < (1 << 60):
            self.tok("(nat_lit 0x%x)" % v if v else "(nat_lit 0)")
            return
        h = "%x" % v
        opener = "(hex_pack!["
        if self.cur != " " and len(self.cur) + 1 + len(opener) + 20 > self.W:
            self.newline()
        self.tok(opener)
        while h:
            room = self.W - len(self.cur) - 3
            if room < 16:
                self.newline()
                room = self.W - len(self.cur) - 3
            piece, h = h[:room], h[room:]
            self.cur += '"' + piece + '"' + ("," if h else "")
        self.cur += "])"

    def done(self):
        if self.cur != " ":
            self.newline()
        assert all(len(s) <= 120 for s in self.lines)
        return self.lines


def flow_code(fl: Flow, words) -> None:
    """A balanced `Code` term for a word list."""
    lits = pack_words(words)
    if not lits:
        fl.tok("Code.empty")
        return
    groups = []
    for s in range(0, len(lits), 8):
        g = lits[s:s + 8]
        if len(g) == 1:
            groups.append(("lit1", g))
        elif len(g) <= 4:
            groups.append(("lit4", g + [0] * (4 - len(g))))
        else:
            groups.append(("lit8", g + [0] * (8 - len(g))))

    def leaf(g):
        fl.tok("(." + g[0])
        for v in g[1]:
            fl.nat(v)
        fl.glue(")")

    def tree(gs):
        if len(gs) == 1:
            leaf(gs[0])
            return
        if len(gs) <= 4:
            parts = [[g] for g in gs]
            if len(gs) == 3:
                parts = [gs[:2], gs[2:]]
        else:
            q = (len(gs) + 3) // 4
            parts = [gs[s:s + q] for s in range(0, len(gs), q)]
            if len(parts) == 3:
                h = (len(gs) + 1) // 2
                parts = [gs[:h], gs[h:]]
        assert len(parts) in (2, 4)
        fl.tok("(.node%d" % len(parts))
        for pt in parts:
            tree(pt)
        fl.glue(")")

    tree(groups)


def flow_names(fl: Flow, names) -> None:
    if not names:
        fl.tok("[]")
        return
    for t, nm in enumerate(names):
        fl.tok(("[" if t == 0 else "") + nm + ("]" if t + 1 == len(names) else ","))


def flow_seg(fl: Flow, items) -> None:
    """Balanced `Seg` term; items = list of (dep names, words)."""
    if len(items) == 1:
        fl.tok("(.leaf")
        flow_names(fl, items[0][0])
        flow_code(fl, items[0][1])
        fl.glue(")")
        return
    h = (len(items) + 1) // 2
    fl.tok("(.node")
    flow_seg(fl, items[:h])
    flow_seg(fl, items[h:])
    fl.glue(")")


def flow_key(fl: Flow, ks) -> None:
    fl.tok("⟨")
    for t, v in enumerate(ks):
        fl.nat(v)
        fl.glue("," if t + 1 < len(ks) else "⟩")


def term_lines(fn, *args):
    fl = Flow()
    fn(fl, *args)
    return fl.done()


# ---------------------------------------------------------------------------------------
# shards: N12Replay
# ---------------------------------------------------------------------------------------

HEADER = """module

public import N101213VM
{imports}
/-! {doc}
Generated by `gen_n10_12_13/emit_lean.py`; do not edit. -/

namespace {ns}

open N101213VM

public section

"""

FOOTER = """
end

end {ns}
"""

PROOF = "by decide +kernel"


def cover_lines(names):
    """Proof of `BoxListCovered P [k_a, k_b, ...]` from the theorems `names`."""
    fl = Flow()
    for nm in names:
        fl.tok("(BoxListCovered.cons " + nm)
    fl.tok("BoxListCovered.nil")
    for _ in names:
        fl.glue(")")
    return fl.done()


def plan_segments(root_chunks, budget: int, max_leaves: int = 0):
    """Greedy packing of consecutive leaves; a segment holds at most `budget` words unless it
    is a single chunk, and at most `max_leaves` leaves (`0`: no leaf cap, the M1 layout).
    Returns list of (first_leaf, last_leaf_exclusive)."""
    segs = []
    s = 0
    acc = 0
    for r, (deps, words) in enumerate(root_chunks):
        w = len(words)
        if r > s and (acc + w > budget or (max_leaves and r - s >= max_leaves)):
            segs.append((s, r))
            s = r
            acc = 0
        acc += w
    segs.append((s, len(root_chunks)))
    return segs


def write_module(outdir: Path, name: str, ns: str, doc: str, imports, body, manifest) -> None:
    text = HEADER.format(doc=doc, ns=ns, imports="".join(f"public import {m}\n" for m in imports))
    text += "\n".join(body) + FOOTER.format(ns=ns)
    lines = text.split("\n")
    assert max(len(s) for s in lines) <= 120, name
    assert len(lines) <= 10000, (name, len(lines))
    path = outdir / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    if manifest is not None:
        manifest["files"].append({"module": f"{ns}.{name}", "lines": len(lines), "bytes": len(text)})


ROOT_DOC = {
    # n: (title of the library root module, README it points to); default: the M1 pilot text
    10: ("replay of the regenerated `n = 10` program (Milestone M4b, Decision 018)", "README_M4b.md"),
}


def emit_shards(n: int, build: Path, outdir: Path, budget: int, max_lines: int, ns: str,
                limit_segments: int = 0, max_leaves: int = 0) -> dict:
    env, pool, leaves, root_chunks, peeled, stats = load_program(n, build)
    envname = f"env{n}"
    outdir.mkdir(parents=True, exist_ok=True)
    for old in list(outdir.glob("S[0-9]*.lean")) + list(outdir.glob("P[0-9]*.lean")):
        old.unlink()
    manifest = {"n": n, "build": build.name, "budget": budget, "namespace": ns, "files": [],
                "theorems": [], "search": stats}
    if max_leaves:
        manifest["max_leaves"] = max_leaves
    key_name = {}

    # ---- peeled chunks: explicit keys, one theorem each -------------------------------
    blocks = []
    for j, (key, deps, words) in enumerate(peeled):
        key_name[key] = f"k{j}"
        dn = [key_name[d] for d in deps]
        blk = [f"@[expose] public def k{j} : Key :="]
        blk += term_lines(flow_key, pack_key(key, env.k))
        blk.append(f"@[expose] public def c{j} : Code :=")
        blk += term_lines(flow_code, words)
        blk.append(f"@[expose] public def d{j} : List Key :=")
        blk += term_lines(flow_names, dn)
        blk.append(f"public theorem ok{j} : verifyChunk {envname} k{j} d{j} c{j} = true :=")
        blk.append(f"  {PROOF}")
        blk.append(f"public theorem cov{j} : BoxCovered {envname} k{j} :=")
        blk.append(f"  BoxCovered.chunk k{j} d{j} c{j} ok{j}")
        blk += cover_lines(["cov" + d[1:] for d in dn])
        blk.append("")
        blocks.append((blk, [int(d[1:]) for d in dn], len(words)))
    file_of = {}
    groups = [[]]
    nlines = 0
    for j, (blk, dj, nw) in enumerate(blocks):
        if groups[-1] and nlines + len(blk) > max_lines - 60:
            groups.append([])
            nlines = 0
        groups[-1].append(j)
        file_of[j] = len(groups) - 1
        nlines += len(blk)
    pfiles = []
    for gi, g in enumerate(groups):
        if not g:
            continue
        need = sorted({file_of[d] for j in g for d in blocks[j][1]} - {gi})
        body = []
        for j in g:
            body.extend(blocks[j][0])
            manifest["theorems"].append({"name": f"{ns}.ok{j}", "module": f"{ns}.P{gi}",
                                         "kind": "peeled", "words": blocks[j][2], "leaves": 0})
        write_module(outdir, f"P{gi}", ns, f"Peeled chunks (targets of `DELEGATE`), part {gi}.",
                     [f"{ns}.P{t}" for t in need], body, manifest)
        pfiles.append(f"P{gi}")

    # ---- root segments -----------------------------------------------------------------
    segs = plan_segments(root_chunks, budget, max_leaves)
    if limit_segments:
        segs = segs[:limit_segments]

    def seg_pos(i):
        a, b = segs[i]
        p = pack_prefix(leaves[a - 1]) if a > 0 else 0
        q = pack_prefix(leaves[b - 1]) if b < len(root_chunks) else 0
        return p, q

    chains = []          # (file name, p, q or None for last, index)
    state = {"body": [], "first": 0, "sidx": 0}

    def close_file(upto):
        first, sidx = state["first"], state["sidx"]
        p0, _ = seg_pos(first)
        _, qlast = seg_pos(upto - 1)
        is_last = (upto == len(segs)) and qlast == 0
        lines = []
        if is_last:
            lines.append(f"public theorem chain{sidx} : RootCovered {envname} {nl(p0)} :=")
        else:
            lines.append(f"public theorem chain{sidx} (h : RootCovered {envname} {nl(qlast)}) :")
            lines.append(f"    RootCovered {envname} {nl(p0)} :=")
        for i in range(first, upto):
            p, q = seg_pos(i)
            a, b = segs[i]
            dn = [key_name[d] for r in range(a, b) for d in root_chunks[r][0]]
            last = i == upto - 1 and is_last
            if last:
                lines.append(f"  (RootCovered.last {nl(p)} s{i} seg{i}")
            else:
                lines.append(f"  (RootCovered.seg {nl(p)} {nl(q)} s{i} seg{i}")
            cl = cover_lines(["cov" + d[1:] for d in dn])
            if len(cl) == 1 and len(lines[-1]) + len(cl[0]) <= 118:
                lines[-1] += cl[0]
            else:
                lines += cl
            if last:
                lines[-1] += ")"
        tail = "" if is_last else "  h"
        closing = ")" * (upto - first - (1 if is_last else 0))
        while len(closing) > 100:
            lines.append("  " + closing[:100])
            closing = closing[100:]
        lines.append(f"{tail}{closing}" if (tail or closing) else "")
        body = state["body"] + lines
        write_module(outdir, f"S{sidx}", ns,
                     f"Root-layer segments {first} … {upto - 1} and their chain theorem.",
                     [f"{ns}.{pf}" for pf in pfiles], body, manifest)
        chains.append((f"S{sidx}", p0, None if is_last else qlast, sidx))
        state["body"] = []
        state["first"] = upto
        state["sidx"] = sidx + 1

    for i, (a, b) in enumerate(segs):
        p, q = seg_pos(i)
        items = [([key_name[d] for d in root_chunks[r][0]], root_chunks[r][1]) for r in range(a, b)]
        blk = [f"@[expose] public def s{i} : Seg :="]
        blk += term_lines(flow_seg, items)
        blk.append(f"public theorem seg{i} : segOK {envname} {nl(p)} {nl(q)} s{i} = true :=")
        blk.append(f"  {PROOF}")
        blk.append("")
        # room for the chain theorem: at most 3 lines per segment plus dependency lists
        ndeps = sum(len(it[0]) for it in items)
        extra = 3 * (i - state["first"] + 1) + 30 + state.get("deps", 0) // 2 + ndeps // 2
        if state["body"] and len(state["body"]) + len(blk) + extra > max_lines:
            close_file(i)
            state["deps"] = 0
        state["deps"] = state.get("deps", 0) + ndeps
        state["body"].extend(blk)
        manifest["theorems"].append({
            "name": f"{ns}.seg{i}", "module": f"{ns}.S{state['sidx']}", "kind": "segment",
            "words": sum(len(root_chunks[r][1]) for r in range(a, b)), "leaves": b - a,
            "p": p, "q": q})
    close_file(len(segs))

    # ---- top ---------------------------------------------------------------------------
    tw = sum(len(w) for _, w in root_chunks) + sum(len(w) for _, _, w in peeled)
    complete = chains[-1][2] is None
    top = ["module\n"]
    for name, _, _, _ in chains:
        top.append(f"public import {ns}.{name}")
    top.append("")
    top.append("/-!")
    top.append(f"# `{ns}.Top`: the whole `n = {n}` replay program is accepted")
    top.append("")
    top.append(f"Root layer: {stats['visits']} visited prefixes, {stats['leaves']} leaves")
    top.append(f"(root-list SHA-256 `{stats['roots_sha256']}`).")
    top.append(f"Words: {tw} in {len(root_chunks) + len(peeled)} chunks "
               f"({len(segs)} segments, {len(peeled)} peeled chunks).")
    top.append("Generated by `gen_n10_12_13/emit_lean.py`; do not edit.")
    top.append("-/\n")
    top.append(f"namespace {ns}\n")
    top.append("open N101213VM\n")
    top.append("public section\n")
    if complete:
        top.append(f"/-- The `n = {n}` program (root layer and all chunks) is accepted. -/")
        top.append(f"public theorem n{n}_program_accepted : ProgramAccepted {envname} :=")
        fl = Flow()
        for name, _, q, si in chains:
            fl.tok(f"chain{si}" if q is None else f"(chain{si}")
        for _ in chains[:-1]:
            fl.glue(")")
        top += [" " + s for s in fl.done()]
    top.append("\nend\n")
    top.append(f"end {ns}")
    (outdir / "Top.lean").write_text("\n".join(top) + "\n")
    manifest["files"].append({"module": f"{ns}.Top", "lines": len(top) + 8, "bytes": 0})
    title, readme = ROOT_DOC.get(
        n, (f"exact replay of the `n = {n}` program (Milestone M1, Decision 018)", "README_M1.md"))
    (outdir.parent / f"{ns}.lean").write_text(
        f"module\n\npublic import {ns}.Top\n\n/-! # `{ns}`: {title}\n\nSee `{ns}/{readme}`. -/\n")
    manifest["total_words"] = tw
    manifest["chunks"] = len(root_chunks) + len(peeled)
    manifest["segments"] = len(segs)
    manifest["peeled"] = len(peeled)
    manifest["chains"] = len(chains)
    manifest["complete"] = complete
    (outdir / "shards.json").write_text(json.dumps(manifest, indent=1) + "\n")
    print(json.dumps({k: v for k, v in manifest.items() if k not in ("files", "theorems")}, indent=1))
    print(f"files: {len(manifest['files'])}, max lines "
          f"{max(f['lines'] for f in manifest['files'])}, bytes {sum(f['bytes'] for f in manifest['files'])}")
    return manifest


# ---------------------------------------------------------------------------------------
# check: decode the emitted Lean text and compare with compile.py / emulate.py
# ---------------------------------------------------------------------------------------

TOK = re.compile(r'\s+|"([0-9a-f]+)"|(0x[0-9a-f]+|[0-9]+)|([A-Za-z_][A-Za-z0-9_.!]*|\.[A-Za-z0-9]+)'
                 r'|(:=|[()\[\],⟨⟩:=])')
DECL = re.compile(r'^(?:@\[expose\] public def|public theorem) (\w+)', re.M)


class Toks:
    def __init__(self, text: str) -> None:
        self.t = []
        pos = 0
        while pos < len(text):
            mo = TOK.match(text, pos)
            if not mo:
                raise SystemExit("check: cannot tokenise %r" % text[pos:pos + 40])
            pos = mo.end()
            if mo.group(1) is not None:
                self.t.append(("s", mo.group(1)))
            elif mo.group(2) is not None:
                self.t.append(("n", int(mo.group(2), 0)))
            elif mo.group(3) is not None:
                self.t.append(("i", mo.group(3)))
            elif mo.group(4) is not None:
                self.t.append(("p", mo.group(4)))
        self.i = 0

    def peek(self):
        return self.t[self.i]

    def take(self, kind=None, val=None):
        tk = self.t[self.i]
        if (kind is not None and tk[0] != kind) or (val is not None and tk[1] != val):
            raise SystemExit(f"check: unexpected token {tk}, wanted {kind} {val}")
        self.i += 1
        return tk[1]

    def end(self) -> bool:
        return self.i == len(self.t)


def parse_nat(tk: Toks) -> int:
    tk.take("p", "(")
    head = tk.take("i")
    if head == "nat_lit":
        v = tk.take("n")
    elif head == "hex_pack!":
        tk.take("p", "[")
        h = tk.take("s")
        while tk.peek() == ("p", ","):
            tk.take()
            h += tk.take("s")
        tk.take("p", "]")
        v = int(h, 16)
    else:
        raise SystemExit(f"check: bad literal head {head}")
    tk.take("p", ")")
    return v


def parse_code(tk: Toks, out) -> None:
    if tk.peek() == ("i", "Code.empty"):
        tk.take()
        return
    tk.take("p", "(")
    head = tk.take("i")
    if head in (".lit1", ".lit4", ".lit8"):
        for _ in range(int(head[4:])):
            out.append(parse_nat(tk))
    elif head in (".node2", ".node4"):
        for _ in range(int(head[5:])):
            parse_code(tk, out)
    else:
        raise SystemExit(f"check: bad Code head {head}")
    tk.take("p", ")")


def lits_to_words(lits):
    """The word stream the VM sees: 48 words per literal, lowest first, `0` = NOP (dropped)."""
    words = []
    for v in lits:
        if v >> (60 * WORDS_PER_LIT):
            raise SystemExit("check: literal wider than 2880 bits")
        seen_zero = False
        for t in range(WORDS_PER_LIT):
            w = (v >> (60 * t)) & ((1 << 60) - 1)
            if w == 0:
                seen_zero = True
            else:
                if seen_zero:
                    raise SystemExit("check: NOP inside a literal")
                words.append(w)
    return tuple(words)


def parse_names(tk: Toks):
    tk.take("p", "[")
    out = []
    while tk.peek() != ("p", "]"):
        out.append(tk.take("i"))
        if tk.peek() == ("p", ","):
            tk.take()
    tk.take("p", "]")
    return out


def parse_seg(tk: Toks, out) -> None:
    tk.take("p", "(")
    head = tk.take("i")
    if head == ".leaf":
        names = parse_names(tk)
        lits = []
        parse_code(tk, lits)
        out.append((names, lits_to_words(lits)))
    elif head == ".node":
        parse_seg(tk, out)
        parse_seg(tk, out)
    else:
        raise SystemExit(f"check: bad Seg head {head}")
    tk.take("p", ")")


def split_decls(text: str):
    """(name, header line, body text) of every `def` / `theorem` of a generated module."""
    ms = list(DECL.finditer(text))
    out = []
    for t, mo in enumerate(ms):
        stop = ms[t + 1].start() if t + 1 < len(ms) else text.index("\nend\n", mo.start())
        blockt = text[mo.start():stop]
        cut = blockt.index(":=")
        out.append((mo.group(1), blockt[:cut], blockt[cut + 2:]))
    return out


def decode_shards(outdir: Path, envname: str, k: int):
    """Returns (peeled {name: (key, dep names, words)}, segments [(p, q, leaves)])."""
    peeled = {}
    cur = {}
    segs = {}
    sdef = {}
    oks = set()
    files = sorted(outdir.glob("P[0-9]*.lean"), key=lambda f: int(f.stem[1:])) + \
        sorted(outdir.glob("S[0-9]*.lean"), key=lambda f: int(f.stem[1:]))
    for f in files:
        for name, head, body in split_decls(f.read_text()):
            kind = re.match(r"[a-z]+", name).group(0)
            num = name[len(kind):]
            if kind == "k" and ": Key" in head:
                tk = Toks(body)
                tk.take("p", "⟨")
                ks = []
                for t in range(4):
                    ks.append(parse_nat(tk))
                    tk.take("p", "," if t < 3 else "⟩")
                assert tk.end()
                cur[("k", num)] = unpack_key(ks, k)
            elif kind == "c" and ": Code" in head:
                tk = Toks(body)
                lits = []
                parse_code(tk, lits)
                assert tk.end()
                cur[("c", num)] = lits_to_words(lits)
            elif kind == "d" and ": List Key" in head:
                tk = Toks(body)
                cur[("d", num)] = parse_names(tk)
                assert tk.end()
            elif kind == "ok":
                want = f"ok{num} : verifyChunk {envname} k{num} d{num} c{num} = true"
                if " ".join(head.split()[2:]) != want or body.split() != PROOF.split():
                    raise SystemExit(f"check: unexpected statement of ok{num} in {f.name}")
                oks.add(num)
            elif kind == "cov":
                want = f"cov{num} : BoxCovered {envname} k{num}"
                if " ".join(head.split()[2:]) != want:
                    raise SystemExit(f"check: unexpected statement of cov{num}")
                names = re.findall(r"BoxListCovered\.cons (cov\d+)", body)
                if ["k" + s[3:] for s in names] != cur[("d", num)]:
                    raise SystemExit(f"check: cov{num} does not cover d{num}")
                peeled["k" + num] = (cur[("k", num)], cur[("d", num)], cur[("c", num)])
            elif kind == "s" and ": Seg" in head:
                tk = Toks(body)
                lv = []
                parse_seg(tk, lv)
                assert tk.end()
                sdef[num] = lv
            elif kind == "seg":
                mo = re.fullmatch(
                    rf"seg{num} : segOK {envname} \(nat_lit (\d+)\) \(nat_lit (\d+)\) s{num} = true",
                    " ".join(head.split()[2:]))
                if not mo or body.split() != PROOF.split():
                    raise SystemExit(f"check: unexpected statement of seg{num}")
                segs[int(num)] = (int(mo.group(1)), int(mo.group(2)), sdef[num])
            elif kind == "chain":
                pass
            else:
                raise SystemExit(f"check: unexpected declaration {name} in {f.name}")
    if set(n_[1:] for n_ in peeled) != oks:
        raise SystemExit("check: ok/cov theorems do not match")
    if sorted(segs) != list(range(len(segs))):
        raise SystemExit("check: segment numbering")
    return peeled, [segs[i] for i in range(len(segs))]


def read_roots_bin(build: Path, env: E.Env):
    """emulate.py's own root list (shifted coordinates), in its order."""
    data = (build / "roots.bin").read_bytes()
    rec = 5 * 4 * env.n
    assert len(data) % rec == 0
    out = []
    for s in range(0, len(data), rec):
        out.append(tuple(int.from_bytes(data[s + 5 * t:s + 5 * t + 5], "big", signed=True) + env.S
                         for t in range(4 * env.n)))
    return out, hashlib.sha256(data).hexdigest()


def decode_env(path: Path, env: E.Env):
    """The numbers of `N101213VM/Env<n>.lean`, regrouped (frame count taken from env.json)."""
    text = path.read_text()
    body = text[text.index("@[expose] public def env"):text.index("/-- Scalar consistency")]
    nums = [int(x) for x in re.findall(r"\(nat_lit (\d+)\)", body)]
    it = iter(nums)
    d = {"n": next(it), "U2": next(it), "L": next(it), "U": next(it), "S": next(it), "SU": next(it),
         "k": next(it)}
    d["frames"] = [[[tuple(next(it) for _ in range(4)) for _ in range(d["k"])] for _ in range(4)]
                   for _ in range(len(env.T))]
    d["m"] = next(it)
    d["bm"] = next(it)
    d["cells"] = [[next(it) for _ in range(13)] for _ in range(d["m"])]
    assert next(it, None) is None, "Env file has extra numbers"
    return d


class DecPool:
    """Pool constants as decoded from the Lean text (same interface as `Pool`)."""

    def __init__(self, d) -> None:
        cs = d["cells"]
        self.m = d["m"]
        self.k = d["k"]
        self.bm = d["bm"]
        assert [c[4] for c in cs] == list(range(self.m))
        self.box = [tuple(c[0:4]) for c in cs]
        self.bitB = [c[5] for c in cs]
        self.row = [c[6] for c in cs]
        self.rowRev = [c[7] for c in cs]
        self.w = [c[8] for c in cs]
        self.rbit = [c[9] for c in cs]
        self.g = [[c[10 + t] for c in cs] for t in range(3)]


def fingerprint(boxes, acc: int = 0):
    """The leaf-box fingerprint of `N12Replay.Bench.walkFp` over full boxes (4n numbers)."""
    for box in boxes:
        key = 0
        for t in range(len(box) // 4):
            x0, x1, y0, y1 = box[4 * t:4 * t + 4]
            key |= (x0 | (x1 << 32) | (y0 << 64) | (y1 << 96)) << (128 * t)
        acc = (acc * FP_M + key) % FP_P
    return acc


def run_check(n: int, build: Path, outdir: Path, tag: str) -> int:
    t0 = time.time()
    env = load_env(n, build)
    problems = []
    rep = {"schema": "erdos103_n10_12_13_lean_check_v1", "n": n, "build": build.name}

    # 1. independent data: compile.py chunks, emulate.py traces and root list
    by_key = {}
    trace = {}
    for f in sorted(build.glob("chunks_*.bin")):
        tl = (f.parent / f.name.replace("chunks_", "trace_").replace(".bin", ".txt")).read_text()
        tl = tl.split("\n")
        for ci, (key, deps, words) in enumerate(E.read_chunks(f, env.k)):
            by_key[key] = (tuple(tuple(d) for d in deps), tuple(words))
            trace[key] = tl[ci]
    roots, sha_file = read_roots_bin(build, env)
    emu = json.loads((HERE / "results" / f"n{n}{tag}_emulate.json").read_text())
    rep["roots_sha256_emulate_json"] = emu["root_layer"]["roots_sha256"]
    rep["roots_sha256_roots_bin"] = sha_file
    if sha_file != emu["root_layer"]["roots_sha256"]:
        problems.append("roots.bin does not match the emulator report")

    # 2. environment text: numbers equal env.json, and the Lean-faithful search over the
    #    decoded constants reproduces the root list
    dec = decode_env(REPO / "N101213VM" / f"Env{n}.lean", env)
    pool = Pool(env)
    ok_env = (dec["n"] == env.n and dec["U2"] == env.U2 and dec["L"] == env.L and dec["U"] == env.U
              and dec["S"] == env.S and dec["SU"] == env.S + env.U and dec["k"] == env.k
              and dec["m"] == env.m and dec["bm"] == pool.bm
              and dec["frames"] == [[[tuple(b) for b in env.T[f][sx][sy]] for sx in range(2)
                                     for sy in range(2)] for f in range(len(env.T))])
    dp = DecPool(dec)
    ok_env = ok_env and dp.box == [tuple(c) for c in env.cells] and dp.bitB == pool.bitB \
        and dp.row == pool.row and dp.rowRev == pool.rowRev and dp.w == pool.w \
        and dp.rbit == pool.rbit and dp.g == pool.g
    rep["env_text_equals_env_json"] = ok_env
    if not ok_env:
        problems.append("Env text differs from env.json")
    leaves, visits, evals, pops = walk_leaves(dp, dp)
    S, SU = dec["S"], dec["SU"]
    h = hashlib.sha256()
    dec_boxes = []
    for P in leaves:
        box = [S, S, S, S, SU, SU, S, S]
        for c in P:
            box.extend(dp.box[c])
        dec_boxes.append(tuple(box))
        h.update(E.ser(box, S))
    rep["search_over_decoded_env"] = {"visits": visits, "leaves": len(leaves), "evals": evals,
                                      "pops": pops, "roots_sha256": h.hexdigest()}
    if h.hexdigest() != sha_file or dec_boxes != roots:
        problems.append("search over the decoded environment does not reproduce the root list")
    if visits != emu["root_layer"]["nodes_total"] or len(leaves) != emu["root_layer"]["roots"]:
        problems.append("search node counts differ from the emulator")

    # 3. shards text
    peeled, segs = decode_shards(outdir, f"env{n}", env.k)
    rep["segments"] = len(segs)
    rep["peeled"] = len(peeled)
    cell_of = {tuple(c): v for v, c in enumerate(env.cells)}

    def code_of(box):
        return pack_prefix([cell_of[tuple(box[4 * t:4 * t + 4])] for t in range(2, env.n)])

    decoded = {}
    r = 0
    for i, (p, q, lv) in enumerate(segs):
        want_p = code_of(roots[r - 1]) if r > 0 else 0
        for names, words in lv:
            if r >= len(roots):
                problems.append("more leaves in the segments than root boxes")
                break
            key = roots[r][8:]
            if key in decoded:
                problems.append("duplicate root key")
            decoded[key] = (tuple(peeled[nm][0] for nm in names), words)
            r += 1
        want_q = code_of(roots[r - 1]) if r < len(roots) else 0
        if (p, q) != (want_p, want_q):
            problems.append(f"segment {i}: positions ({p}, {q}) != ({want_p}, {want_q})")
    rep["root_leaves_in_segments"] = r
    if r != len(roots):
        problems.append("segments do not cover the root list")
    for nm, (key, names, words) in peeled.items():
        if key in decoded:
            problems.append(f"peeled key {nm} duplicates another chunk")
        decoded[key] = (tuple(peeled[x][0] for x in names), words)
    rep["chunks_decoded"] = len(decoded)
    rep["words_decoded"] = sum(len(v[1]) for v in decoded.values())
    rep["chunks_compiled"] = len(by_key)
    rep["words_compiled"] = sum(len(v[1]) for v in by_key.values())
    rep["text_equals_compile_output"] = decoded == by_key
    if decoded != by_key:
        problems.append("decoded chunks differ from compile.py output")

    # 4. per-chunk verdicts and digests of the decoded chunks under emulate.py
    agree = rejects = 0
    for key, (deps, words) in decoded.items():
        try:
            sd, bd, md, dd = E.run_chunk(env, key, deps, words)
            line = f"{sd} {bd} {md} {' '.join(map(str, dd))}"
        except E.Reject as exc:
            rejects += 1
            line = "REJECT"
        if trace.get(key, "").strip() == line.strip():
            agree += 1
    rep["emulate_rejects_on_decoded_chunks"] = rejects
    rep["trace_digests_equal"] = agree
    if agree != len(decoded) or rejects:
        problems.append("per-chunk verdicts/digests differ from the emulator traces")
    rep["problems"] = problems
    rep["verdict"] = "PASS" if not problems else "FAIL"
    rep["seconds"] = round(time.time() - t0, 1)
    (HERE / "results" / f"n{n}{tag}_lean_check.json").write_text(json.dumps(rep, indent=1) + "\n")
    print(json.dumps(rep, indent=1))
    return 0 if not problems else 1


# ---------------------------------------------------------------------------------------
# bench: N12Replay/Bench (search-only walks, fingerprint chain, size-specialised VM copy)
# ---------------------------------------------------------------------------------------

BENCH_HEADER = """module

{imports}
/-! {doc}
Generated by `gen_n10_12_13/emit_lean.py bench`; do not edit.  Not part of the default build. -/

namespace {ns}

open N101213VM

public section

"""

SPEC_DECLS = ("execNarrow", "execEmpty", "execSplit", "execDelegate", "execFTerm", "coneOk",
              "execCone", "localOk", "execLocal", "stepCold", "stepFar", "vmStep", "runWord180",
              "runWord360", "runWord720", "runWord1440", "runWord2880", "runCode", "verifyFrom",
              "verifyChunk")


def specialise_vm(n: int, env: E.Env) -> str:
    """A copy of the env/geo-dependent part of `N101213VM/VM.lean` with the size constants
    inlined as literals (no `Env` / `Geo` argument on the word path)."""
    src = (REPO / "N101213VM" / "VM.lean").read_text()
    blocks = src.split("\n\n")
    out = []
    for name in SPEC_DECLS:
        hit = [b for b in blocks if re.search(r"def %s\b" % name, b)]
        assert len(hit) == 1, name
        b = hit[0]
        b = b.replace("(env : Env) ", "").replace("(geo : Geo) ", "")
        if name == "execNarrow":
            assert "@Geo.rec (fun _ => VM) (fun n U2 L =>" in b and b.rstrip().endswith(") geo")
            b = b.replace("@Geo.rec (fun _ => VM) (fun n U2 L =>", "(fun (n U2 L : Nat) =>")
            b = b.rstrip()[:-len(" geo")] + f"\n    {nl(env.n)} {nl(env.U2)} {nl(env.L)}"
        if name == "verifyFrom":
            b = ("/-- Runs `code` from the box `st` and tests acceptance. -/\n"
                 "@[expose] public noncomputable def verifyFrom (st : State) (deps : List Key)\n"
                 "    (code : Code) : Bool :=\n"
                 "  vmAccepted (runCode code (VM.run st st [] deps))")
        b = b.replace("match geo with", "match geoS with")
        b = b.replace(" env geo", "")
        b = re.sub(r"\b(execEmpty|execFTerm|execSplit|stepFar|execNarrow) geo\b", r"\1", b)
        b = re.sub(r"\b(execCone|execDelegate|execLocal|coneOk|localOk|verifyFrom) env\b", r"\1", b)
        b = re.sub(r"\benv\.", f"env{n}.", b)
        assert not re.search(r"(?<![.\w])(env|geo)\b", re.sub(r"/--.*?-/", "", b, flags=re.S)), name
        out.append(b)
    head = (f"/-- The three scalars of `env{n}.geo`, as a closed term (cold paths only). -/\n"
            f"@[expose] public def geoS : Geo := ⟨{nl(env.n)}, {nl(env.U2)}, {nl(env.L)}⟩")
    return head + "\n\n" + "\n\n".join(out) + "\n"


def flow_keys(fl: Flow, keys, k: int) -> None:
    if not keys:
        fl.tok("[]")
        return
    fl.tok("[")
    for t, key in enumerate(keys):
        flow_key(fl, pack_key(key, k))
        fl.glue("," if t + 1 < len(keys) else "]")


def write_bench(outdir: Path, name: str, ns: str, doc: str, imports, body: str) -> None:
    text = BENCH_HEADER.format(doc=doc, ns=ns, imports="".join(f"public import {m}\n" for m in imports))
    text += body + f"\nend\n\nend {ns}\n"
    lines = text.split("\n")
    assert max(len(s) for s in lines) <= 120, (name, max(lines, key=len))
    assert len(lines) <= 10000, (name, len(lines))
    (outdir / "Bench" / f"{name}.lean").write_text(text)
    print(f"wrote {outdir.name}/Bench/{name}.lean ({len(lines)} lines)")


def emit_bench(n: int, build: Path, outdir: Path, ns: str, pieces: int = 16, frag: int = 32,
               walk_only: bool = False) -> int:
    env, pool, leaves, root_chunks, peeled, stats = load_program(n, build)
    envname = f"env{n}"
    (outdir / "Bench").mkdir(parents=True, exist_ok=True)
    if ns != "N12Replay":
        # the search-only walk definitions are size-generic: same text, other namespace
        defs = (REPO / "N12Replay" / "Bench" / "Defs.lean").read_text()
        assert "namespace N12Replay.Bench" in defs
        (outdir / "Bench" / "Defs.lean").write_text(defs.replace("N12Replay", ns))
    roots, sha = read_roots_bin(build, env)
    assert sha == stats["roots_sha256"]
    cell_of = {tuple(c): v for v, c in enumerate(env.cells)}
    codes = [pack_prefix([cell_of[tuple(b[4 * t:4 * t + 4])] for t in range(2, env.n)]) for b in roots]
    N = len(roots)
    step = -(-N // pieces)
    walk = []
    fp = []
    acc = 0
    info = {"pieces": [], "roots_sha256": sha, "leaves": N, "visits": stats["visits"]}
    for i, a in enumerate(range(0, N, step)):
        b = min(N, a + step)
        p = codes[a - 1] if a > 0 else 0
        q = codes[b - 1] if b < N else 0
        acc2 = fingerprint(roots[a:b], acc)
        cnt = b - a
        ls = "[" + ", ".join(nl(t) for t in range(cnt.bit_length() - 1, -1, -1) if (cnt >> t) & 1) + "]"
        walk.append(f"/-- Leaves {a} … {b - 1} ({cnt} leaves). -/\n"
                    f"public theorem walk{i} :\n    walkN {envname} {nl(p)} {nl(q)}\n      {ls} = true :=\n"
                    f"  {PROOF}\n")
        fp.append(f"/-- Leaves {a} … {b - 1} ({cnt} leaves). -/\n"
                  f"public theorem fp{i} :\n    walkFp {envname} {nl(p)} {nl(q)}\n      {ls}\n"
                  f"      {nl(acc)}\n      {nl(acc2)} = true :=\n  {PROOF}\n")
        info["pieces"].append({"i": i, "first": a, "count": b - a, "p": p, "q": q,
                               "fp_in": str(acc), "fp_out": str(acc2)})
        acc = acc2
    info["fingerprint"] = str(acc)
    bns = f"{ns}.Bench"
    write_bench(outdir, "Walk", bns,
                f"Search only: the {N} root-layer leaves of `n = {n}` in {len(walk)} pieces "
                f"({stats['visits']} visited prefixes).",
                [f"{bns}.Defs"], "\n".join(walk))
    write_bench(outdir, "Fp", bns,
                f"Search with the leaf-box fingerprint; expected values computed from the emulator's\n"
                f"root list (`roots.bin`, SHA-256 `{sha}`).",
                [f"{bns}.Defs"], "\n".join(fp))
    if walk_only:
        (outdir / "Bench" / "bench.json").write_text(json.dumps(info, indent=1) + "\n")
        return 0

    # size-specialised copy of the VM and a word-heavy fragment for the paired comparison
    write_bench(outdir, f"Spec{n}", f"{bns}.Spec{n}",
                f"Size-specialised copy of the env/geo-dependent part of `N101213VM.VM` for `n = {n}`\n"
                f"(derived mechanically from `N101213VM/VM.lean`; measurement only).",
                ["N101213VM"], specialise_vm(n, env))
    order = sorted(range(len(peeled)), key=lambda j: (-len(peeled[j][2]), j))[:frag]
    order.sort()
    data = []
    gen = []
    spec = []
    fw = 0
    for t, j in enumerate(order):
        key, deps, words = peeled[j]
        fw += len(words)
        data.append(f"@[expose] public def fk{t} : Key :=")
        data += term_lines(flow_key, pack_key(key, env.k))
        data.append(f"@[expose] public def fd{t} : List Key :=")
        data += term_lines(flow_keys, deps, env.k)
        data.append(f"@[expose] public def fc{t} : Code :=")
        data += term_lines(flow_code, words)
        data.append("")
        gen.append(f"public theorem g{t} : verifyChunk {envname} fk{t} fd{t} fc{t} = true :=\n  {PROOF}\n")
        spec.append(f"public theorem s{t} : Spec{n}.verifyChunk fk{t} fd{t} fc{t} = true :=\n  {PROOF}\n")
    write_bench(outdir, "FragData", bns,
                f"Word-heavy fragment: the {len(order)} largest peeled chunks ({fw} words).",
                ["N101213VM"], "\n".join(data))
    write_bench(outdir, "FragGen", bns, "The fragment under the size-generic VM (`env` as data).",
                [f"{bns}.FragData"], "\n".join(gen))
    write_bench(outdir, "FragSpec", bns, "The fragment under the size-specialised copy.",
                [f"{bns}.FragData", f"{bns}.Spec{n}"], "\n".join(spec))
    info["fragment"] = {"chunks": len(order), "words": fw, "peeled_indices": order}

    # the largest chunks of the default peeling (compile.py without --budget), for the
    # per-theorem memory evidence behind the choice of the 1000-word budget
    big_build = build.parent / f"n{n}"
    if big_build != build and (big_build / "env.json").exists():
        _, _, _, _, peeled6, _ = load_program(n, big_build)
        order = sorted(range(len(peeled6)), key=lambda j: (-len(peeled6[j][2]), j))[:16]
        order.sort()
        info["big"] = {"build": big_build.name, "chunks": len(order), "words": [], "files": 0}
        per_file = 4
        for fi in range(0, len(order), per_file):
            body = []
            for t in range(fi, min(len(order), fi + per_file)):
                key, deps, words = peeled6[order[t]]
                info["big"]["words"].append(len(words))
                body.append(f"@[expose] public def bk{t} : Key :=")
                body += term_lines(flow_key, pack_key(key, env.k))
                body.append(f"@[expose] public def bd{t} : List Key :=")
                body += term_lines(flow_keys, deps, env.k)
                body.append(f"@[expose] public def bc{t} : Code :=")
                body += term_lines(flow_code, words)
                body.append(f"/-- {len(words)} words in one theorem. -/")
                body.append(f"public theorem big{t} : verifyChunk {envname} bk{t} bd{t} bc{t} = true :=")
                body.append(f"  {PROOF}\n")
            write_bench(outdir, f"Big{fi // per_file}", bns,
                        f"Large chunks of the default peeling (`build/{big_build.name}`), one theorem each.",
                        ["N101213VM"], "\n".join(body))
            info["big"]["files"] += 1
    (outdir / "Bench" / "bench.json").write_text(json.dumps(info, indent=1) + "\n")
    return 0


# ---------------------------------------------------------------------------------------
# tamper: single-word mutations of emitted chunks must fail to check
# ---------------------------------------------------------------------------------------

def _fld(w: int, off: int, bits: int) -> int:
    return (w >> off) & ((1 << bits) - 1)


def _swap_ij(w: int) -> int:
    i, j = _fld(w, 6, 4), _fld(w, 10, 4)
    return w - (i << 6) - (j << 10) + (j << 6) + (i << 10)


WORD_MUTATIONS = [
    # (name, opcode, mutation of one word)
    ("narrow_witness_plus1", 0, lambda w: w + (1 << 17) if _fld(w, 17, 32) + 1 < (1 << 32) else None),
    ("narrow_witness_minus1", 0, lambda w: w - (1 << 17) if _fld(w, 17, 32) > 0 else None),
    ("narrow_kind_bit0", 0, lambda w: w ^ (1 << 14)),
    ("narrow_swap_i_j", 0, _swap_ij),
    ("empty_sub_flip", 3, lambda w: w ^ (1 << 3)),
    ("split_cut_plus1", 1, lambda w: w + (1 << 8)),
    ("split_axis_flip", 1, lambda w: w ^ (1 << 7)),
    ("fterm_weight_plus1", 4, lambda w: w + (1 << 12)),
    ("fterm_edge_next", 4, lambda w: w + (2 << 3)),
    ("fterm_weight_double", 4, lambda w: w + (_fld(w, 12, 32) << 12) if _fld(w, 12, 32) < (1 << 31) else None),
    ("cone_hx_plus1", 6, lambda w: w + (1 << 12)),
    ("cone_hx_plus1000", 6, lambda w: w + (1000 << 12) if _fld(w, 12, 22) + 1000 < (1 << 22) else None),
    ("cone_wi_plus1", 6, lambda w: w + (1 << 4)),
    ("cone_side_flip", 6, lambda w: w ^ (1 << 3)),
    ("local_sx_flip", 7, lambda w: w ^ (1 << 6)),
]

TAMPER_HEAD = """module

public import N101213VM

/-! Tamper experiment `{name}` (expected: {expect}).  {doc}
Generated by `gen_n10_12_13/emit_lean.py tamper`; not part of any library. -/

namespace N12Tamper

open N101213VM

public section

"""


def run_tamper(n: int, build: Path, outdir: Path, tag: str, run: bool, maxw: int = 400) -> int:
    env, pool, leaves, root_chunks, peeled, stats = load_program(n, build)
    envname = f"env{n}"
    tdir = REPO / "scratch" / f"tamper_n{n}{tag}"
    tdir.mkdir(parents=True, exist_ok=True)
    for old in tdir.glob("*.lean"):
        old.unlink()
    chunks = [(key, tuple(deps), tuple(words)) for key, deps, words in peeled]
    chunks += [(tuple(leaf_box(env, P)[8:]), tuple(d), tuple(w)) for P, (d, w) in zip(leaves, root_chunks)]

    def emu(key, deps, words):
        try:
            E.run_chunk(env, key, list(deps), list(words))
            return "ACCEPT", ""
        except E.Reject as exc:
            return "REJECT", str(exc)
        except Exception as exc:                      # malformed input for the emulator
            return "REJECT", f"{type(exc).__name__}: {exc}"

    cases = []

    def chunk_file(name, expect, doc, key, deps, words):
        body = ["@[expose] public def k : Key :="] + term_lines(flow_key, pack_key(key, env.k))
        body += ["@[expose] public def d : List Key :="] + term_lines(flow_keys, deps, env.k)
        body += ["@[expose] public def c : Code :="] + term_lines(flow_code, words)
        body += [f"public theorem t : verifyChunk {envname} k d c = true :=", f"  {PROOF}"]
        text = TAMPER_HEAD.format(name=name, expect=expect, doc=doc) + "\n".join(body)
        text += "\n\nend\n\nend N12Tamper\n"
        (tdir / f"{name}.lean").write_text(text)

    def add(name, expect, doc, key, deps, words, emu_verdict, emu_msg, extra=None):
        chunk_file(name, expect, doc, key, deps, words)
        c = {"name": name, "file": f"scratch/{tdir.name}/{name}.lean", "expect_lean": expect,
             "emulate": emu_verdict, "emulate_message": emu_msg, "doc": doc, "words": len(words)}
        c.update(extra or {})
        cases.append(c)

    controls = {}

    def control(ci):
        if ci not in controls:
            key, deps, words = chunks[ci]
            v, msg = emu(key, deps, words)
            assert v == "ACCEPT"
            controls[ci] = True
            add(f"control_{ci}", "PASS", f"Unmutated chunk {ci} ({len(words)} words).", key, deps,
                words, v, msg)

    # --- single-word mutations (first chunk / first word the emulator rejects) ---------------
    for name, op, fn in WORD_MUTATIONS:
        found = False
        tried = 0
        benign = None
        for ci, (key, deps, words) in enumerate(chunks):
            if len(words) > (maxw if op < 4 else 1000) or not any(w & 7 == op for w in words):
                continue
            for t, w in enumerate(words):
                if w & 7 != op:
                    continue
                w2 = fn(w)
                if w2 is None or w2 == w or not 0 < w2 < (1 << 60):
                    continue
                mut = words[:t] + (w2,) + words[t + 1:]
                v, msg = emu(key, deps, mut)
                tried += 1
                if v == "ACCEPT":
                    if benign is None:
                        benign = (ci, t, w, w2, mut)
                    continue
                control(ci)
                add(name, "FAIL", f"Chunk {ci}, word {t}: {w:#x} -> {w2:#x}.", key, deps, mut, v, msg,
                    {"chunk": ci, "word_index": t, "old": hex(w), "new": hex(w2),
                     "emulator_accepting_candidates_skipped": tried - 1})
                found = True
                break
            if found or tried > 20000:
                break
        if not found and benign is not None:
            # the emulator accepts every candidate of this kind (slack in the certificate):
            # the mutation is benign and the Lean VM has to accept it as well
            ci, t, w, w2, mut = benign
            key, deps, words = chunks[ci]
            control(ci)
            add("benign_" + name, "PASS",
                f"Chunk {ci}, word {t}: {w:#x} -> {w2:#x}; the emulator accepts all {tried} "
                f"candidates of this kind that were tried.", key, deps, mut,
                "ACCEPT", "", {"chunk": ci, "word_index": t, "old": hex(w), "new": hex(w2),
                               "candidates_tried": tried})

    # --- structural mutations --------------------------------------------------------------
    ci = next(c for c, (key, deps, words) in enumerate(chunks) if 40 <= len(words) <= maxw)
    key, deps, words = chunks[ci]
    control(ci)
    v, msg = emu(key, deps, words[:-1])
    add("drop_last_word", "FAIL", f"Chunk {ci} without its last word.", key, deps, words[:-1], v, msg,
        {"chunk": ci})
    for t in range(len(words) - 1):
        mut = words[:t] + (words[t + 1], words[t]) + words[t + 2:]
        v, msg = emu(key, deps, mut)
        if mut != words and v == "REJECT":
            add("swap_adjacent_words", "FAIL", f"Chunk {ci}: words {t} and {t + 1} exchanged.", key,
                deps, mut, v, msg, {"chunk": ci, "word_index": t})
            break
    ci = next(c for c, (key, deps, words) in enumerate(chunks) if deps and len(words) <= maxw)
    key, deps, words = chunks[ci]
    control(ci)
    d0 = list(deps[0])
    d0[0] += 1
    deps2 = (tuple(d0),) + tuple(deps[1:])
    v, msg = emu(key, deps2, words)
    add("delegate_key_plus1", "FAIL", f"Chunk {ci}: first coordinate of its first dependency key + 1.",
        key, deps2, words, v, msg, {"chunk": ci})
    key2 = list(key)
    key2[1] += 1
    v, msg = emu(tuple(key2), deps, words)
    add("root_key_plus1", "FAIL", f"Chunk {ci}: second coordinate of its root key + 1.", tuple(key2),
        deps, words, v, msg, {"chunk": ci})

    # --- segment level: positions and leaf order (Lean root layer) ----------------------------
    npl = len(peeled)
    r0 = next(r for r in range(len(root_chunks) - 4)
              if all(not root_chunks[r + t][0] and len(root_chunks[r + t][1]) <= 60 for t in range(4))
              and emu(chunks[npl + r][0], (), root_chunks[r + 1][1])[0] == "REJECT")
    items = [([], root_chunks[r0 + t][1]) for t in range(3)]
    p = pack_prefix(leaves[r0 - 1]) if r0 > 0 else 0
    q = pack_prefix(leaves[r0 + 2])
    qbad = pack_prefix(leaves[r0 + 3])

    def seg_file(name, expect, doc, p_, q_, items_, emu_v, emu_msg):
        body = ["@[expose] public def s : Seg :="] + term_lines(flow_seg, items_)
        body += [f"public theorem t : segOK {envname} {nl(p_)} {nl(q_)} s = true :=", f"  {PROOF}"]
        text = TAMPER_HEAD.format(name=name, expect=expect, doc=doc) + "\n".join(body)
        text += "\n\nend\n\nend N12Tamper\n"
        (tdir / f"{name}.lean").write_text(text)
        cases.append({"name": name, "file": f"scratch/{tdir.name}/{name}.lean", "expect_lean": expect,
                      "emulate": emu_v, "emulate_message": emu_msg, "doc": doc,
                      "words": sum(len(it[1]) for it in items_)})

    seg_file("control_segment", "PASS", f"Root leaves {r0} … {r0 + 2} as one segment.", p, q, items,
             "ACCEPT", "")
    seg_file("segment_wrong_end", "FAIL", "The same segment with the end position of the next leaf.",
             p, qbad, items, "n/a", "position codes exist only in the Lean root layer")
    seg_file("segment_wrong_start", "FAIL", "The same segment resumed one leaf too late.",
             pack_prefix(leaves[r0]), q, items, "n/a", "position codes exist only in the Lean root layer")
    v, msg = emu(chunks[npl + r0][0], (), root_chunks[r0 + 1][1])
    seg_file("segment_swap_leaves", "FAIL", "The same segment with its first two chunks exchanged.",
             p, q, [items[1], items[0], items[2]], v, msg)
    seg_file("segment_drop_leaf", "FAIL", "The same segment without its last chunk.", p, q, items[:2],
             "n/a", "leaf count is checked only by the Lean root layer")

    rep = {"schema": "erdos103_n10_12_13_tamper_v1", "n": n, "build": build.name, "cases": cases}
    if run:
        for c in cases:
            if "file" not in c:
                continue
            t0 = time.time()
            pr = subprocess.run(["lake", "env", "lean", c["file"]], cwd=REPO, capture_output=True,
                                text=True)
            out = (pr.stdout + pr.stderr).strip().split("\n")
            c["lean_rc"] = pr.returncode
            c["lean_first_line"] = out[0][:300] if out and out[0] else ""
            c["lean_seconds"] = round(time.time() - t0, 2)
            c["lean"] = "PASS" if pr.returncode == 0 else "FAIL"
            c["as_expected"] = c["lean"] == c["expect_lean"] and \
                (c["emulate"] == "n/a" or (c["emulate"] == "ACCEPT") == (c["lean"] == "PASS"))
            print(f"{c['name']:28s} emulate={c['emulate']:7s} lean={c['lean']} rc={pr.returncode} "
                  f"{c['lean_first_line'][:110]}")
        done = [c for c in cases if "lean" in c]
        rep["mutations_rejected_by_lean"] = sum(1 for c in done if c["expect_lean"] == "FAIL"
                                                and c["lean"] == "FAIL")
        rep["mutations_total"] = sum(1 for c in done if c["expect_lean"] == "FAIL")
        rep["controls_accepted_by_lean"] = sum(1 for c in done if c["expect_lean"] == "PASS"
                                               and c["lean"] == "PASS")
        rep["controls_total"] = sum(1 for c in done if c["expect_lean"] == "PASS")
        rep["verdict"] = "PASS" if all(c["as_expected"] for c in done) else "FAIL"
    (HERE / "results" / f"n{n}{tag}_tamper.json").write_text(json.dumps(rep, indent=1) + "\n")
    print(json.dumps({k: v for k, v in rep.items() if k != "cases"}, indent=1))
    return 0 if rep.get("verdict", "PASS") == "PASS" else 1


# ---------------------------------------------------------------------------------------
# Core-table mode (root_sweep = 2, ISA 6.5 / 6.6): libraries N101213CoreVM and N13Replay
# ---------------------------------------------------------------------------------------

SH27 = 1 << 27
CORE_TAG = 2 | (3 << 3)        # the low five bits of a CTRL/CORE word


class CoreBad(Exception):
    """The Lean-faithful model of the core-table search rejects."""


class CoreSearch:
    """Lean-faithful model of `N101213CoreVM.Root` (`cadvanceBurst`, `cresume`): arithmetic
    rules on the per-cell constants only.  `pool` is a `Pool` or a `DecPool`, `cores` a list of
    cell-index tuples (file order).  A frame is
    `[tmp, cnt, x, need, code, i1, i2, i3, pc, mask, P]`; the top of the stack is its last
    element."""

    def __init__(self, m: int, k: int, pool, cores) -> None:
        self.m, self.k, self.pool, self.cores = m, k, pool, cores
        self.tm = 2 ** m
        self.steps = self.visits = 0

    def root(self):
        m = self.m
        return [[list(range(m)), m, sum(self.pool.bitB), self.k, 0, 0, 0, 0, 0, 0, ()]]

    def hit(self, pk: int, M: int, mrev: int) -> bool:
        """`coreHit`: False = miss, True = closed, CoreBad = bad."""
        if pk // SH27 != M or pk % 32 != CORE_TAG:
            return False
        t = (pk // 32) % 4
        cid = (pk // 128) % 1048576
        if cid >= len(self.cores):
            raise CoreBad("CORE: bad core id")
        pool = self.pool
        sel = pool.rbit if t == 0 else pool.g[t - 1]
        for c in self.cores[cid]:
            if (mrev // sel[c]) % 2 != 1:
                raise CoreBad("CORE: image of the core is not inside the prefix")
        return True

    def advance(self, stack, pk: int):
        """Continue to the next event with `pk` as the only word.  Returns `("X",)`,
        `("C", pos, P)` or `("L", pos, P)`; the stack is updated in place."""
        pool = self.pool
        while stack:
            f = stack[-1]
            tmp, cnt, x, need, code, i1, i2, i3, pc, mask, P = f
            self.steps += 1
            if cnt < need:
                stack.pop()
                continue
            c = tmp[0]
            tl = tmp[1:]
            f[0] = tl
            f[1] = cnt - 1
            f[2] = x - pool.bitB[c]
            nc = None
            if need != 1:
                nc = ((f[2] * pool.rowRev[c]) // pool.bm) % B
                if nc < need - 1:
                    continue
            lim = code + pool.w[c]
            c1 = i1 + pool.g[0][c]
            c2 = i2 + pool.g[1][c]
            c3 = i3 + pool.g[2][c]
            if lim <= c1 or lim <= c2 or lim <= c3:
                continue
            self.visits += 1
            m2 = mask + self.tm // pool.w[c]
            code2 = code + pool.rbit[c]
            pc2 = pc * 32 + c
            pos = pc2 * 16 + (len(P) + 1)
            if self.hit(pk, m2, code2):
                return ("C", pos, P + (c,))
            if need == 1:
                return ("L", pos, P + (c,))
            nt = [u for u in tl if (pool.row[c] // pool.bitB[u]) % 2 == 1]
            if len(nt) != nc:
                raise CoreBad("count rule and row filter disagree")
            stack.append([nt, nc, sum(pool.bitB[u] for u in nt), need - 1, code2, c1, c2, c3, pc2,
                          m2, P + (c,)])
        return ("X",)

    def resume(self, pos: int):
        """`cresume`: the stack after position `pos`, or None."""
        pool = self.pool
        f = self.root()[0]
        if pos == 0:
            return [f]
        d = pos % 16
        p = pos // 16
        if d == 0:
            return None
        div = 32 ** (d - 1)
        below = []
        for n in range(d - 1, -1, -1):
            tmp, cnt, x, need, code, i1, i2, i3, pc, mask, P = f
            digit = (p // div) % 32
            if digit not in tmp:
                return None
            c = digit
            tl = tmp[tmp.index(c) + 1:]
            f2 = [tl, len(tl), sum(pool.bitB[u] for u in tl), need, code, i1, i2, i3, pc, mask, P]
            if n == 0:
                return below + [f2]
            if need == 1:
                return None
            nt = [u for u in tl if (pool.row[c] // pool.bitB[u]) % 2 == 1]
            below.append(f2)
            f = [nt, len(nt), sum(pool.bitB[u] for u in nt), need - 1, code + pool.rbit[c],
                 i1 + pool.g[0][c], i2 + pool.g[1][c], i3 + pool.g[2][c], pc * 32 + c,
                 mask + self.tm // pool.w[c], P + (c,)]
            div //= 32
        return None


def event_pos(P) -> int:
    """ISA 6.6: `16 · (packed prefix) + depth`."""
    return pack_prefix(P) * 16 + len(P)


def core_events(m: int, k: int, pool, cores, stream):
    """The run of ISA 6.5 on the unsegmented stream, as a list of events
    `(kind, P, word, steps, visits)`: `word` is the consumed word of a close event and the peek
    word of a leaf event; `steps`, `visits` count the search since the previous event.
    Returns (events, tail steps, tail visits)."""
    cs = CoreSearch(m, k, pool, cores)
    stack = cs.root()
    events = []
    i = 0
    while True:
        pk = stream[i] if i < len(stream) else 0
        ev = cs.advance(stack, pk)
        st, vi = cs.steps, cs.visits
        cs.steps = cs.visits = 0
        if ev[0] == "X":
            if i != len(stream):
                raise CoreBad("root layer: stream words left over")
            return events, st, vi
        assert ev[1] == event_pos(ev[2])
        events.append((ev[0], ev[2], pk, st, vi))
        if ev[0] == "C":
            i += 1


def load_program_core(n: int, build: Path):
    """The n = 13 program in core-table mode: environment, cores, events with the chunk of
    every leaf event, peeled chunks in dependency order."""
    env = load_env(n, build)
    if env.root_sweep != 2:
        raise SystemExit("emit_lean.py: core-table mode needs root_sweep = 2")
    pool = Pool(env)
    cores = E.read_cores_bin(build / "cores.bin")
    segs = E.read_root_bin(build / "root.bin", n)
    if len(segs) != 1 or segs[0][0] != ():
        raise SystemExit("core-table mode needs exactly the top segment")
    stream = tuple(segs[0][2])
    if any(w == 0 for w in stream):
        raise SystemExit("ISA 6.6: the CORE stream contains a NOP word")
    for cells, words in cores:
        if not 1 <= len(cells) <= env.k or any(not c < env.m for c in cells) \
                or any(cells[t] >= cells[t + 1] for t in range(len(cells) - 1)):
            raise SystemExit("bad core cell list")
        if any(w == 0 for w in words):
            raise SystemExit("NOP word in a core body")
    events, tail_steps, tail_visits = core_events(env.m, env.k, pool, [c for c, _ in cores], stream)
    leaves = [ev[1] for ev in events if ev[0] == "L"]
    by_key = {}
    for f in sorted(build.glob("chunks_*.bin")):
        for key, deps, words in E.read_chunks(f, env.k):
            if key in by_key:
                raise SystemExit("duplicate chunk key")
            by_key[key] = (tuple(deps), tuple(words))
    root_keys = [tuple(leaf_box(env, P)[8:]) for P in leaves]
    root_set = set(root_keys)
    for rk in root_keys:
        if rk not in by_key:
            raise SystemExit("root-layer box without chunk")
    root_chunks = [by_key[rk] for rk in root_keys]
    peeled = []
    seen = set()

    def visit(key0):
        st = [(key0, 0)]
        while st:
            key, state = st.pop()
            if state == 1:
                if key not in seen:
                    seen.add(key)
                    peeled.append((key, by_key[key][0], by_key[key][1]))
                continue
            if key in seen:
                continue
            if key not in by_key:
                raise SystemExit("dependency key without chunk")
            st.append((key, 1))
            for d in reversed(by_key[key][0]):
                if d not in seen:
                    st.append((d, 0))

    for deps, _ in root_chunks:
        for d in deps:
            if d in root_set:
                raise SystemExit("a root-layer box is used as a dependency (unsupported)")
            visit(d)
    if len(set(root_keys) | seen) != len(by_key):
        raise SystemExit("some chunks are unreachable from the root layer")
    stats = {"visits": sum(ev[4] for ev in events) + tail_visits,
             "steps": sum(ev[3] for ev in events) + tail_steps,
             "tail_steps": tail_steps, "max_gap_steps": max(ev[3] for ev in events),
             "close_events": sum(1 for ev in events if ev[0] == "C"), "leaves": len(leaves),
             "cores": len(cores), "core_words": sum(len(w) for _, w in cores),
             "core_cells": sum(len(c) for c, _ in cores),
             "roots_sha256": roots_sha(env, leaves)}
    return env, pool, cores, stream, events, tail_steps, root_chunks, peeled, stats


# ---- shards of a core-table program ------------------------------------------------------

HEADER_CORE = """module

public import N101213VM
public import N101213CoreVM
{imports}
/-! {doc}
Generated by `gen_n10_12_13/emit_lean.py`; do not edit. -/

namespace {ns}

open N101213VM N101213CoreVM

public section

"""


def write_module_core(outdir: Path, name: str, ns: str, doc: str, imports, body, manifest) -> None:
    text = HEADER_CORE.format(doc=doc, ns=ns,
                              imports="".join(f"public import {m}\n" for m in imports))
    text += "\n".join(body) + FOOTER.format(ns=ns)
    lines = text.split("\n")
    assert max(len(s) for s in lines) <= 120, name
    assert len(lines) <= 10000, (name, len(lines))
    path = outdir / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    if manifest is not None:
        manifest["files"].append({"module": f"{ns}.{name}", "lines": len(lines), "bytes": len(text)})


def flow_toks(fl: Flow, toks) -> None:
    for t in toks:
        fl.tok(t)


def cell_term(env: E.Env, pool: Pool, v: int) -> str:
    return "⟨%s, %s,\n   %s,\n   %s,\n   %s,\n   %s, %s, %s, %s, %s⟩" % (
        box_term(env.cells[v]), nl(v), nl(pool.bitB[v]), nl(pool.row[v]), nl(pool.rowRev[v]),
        nl(pool.w[v]), nl(pool.rbit[v]), nl(pool.g[0][v]), nl(pool.g[1][v]), nl(pool.g[2][v]))


def flow_core_tree(fl: Flow, cores) -> None:
    """Balanced `CoreTree` over `cores` = list of (cells, words); nodes store the left size."""
    if len(cores) == 1:
        cells, words = cores[0]
        fl.tok("(.leaf")
        for t, c in enumerate(cells):
            fl.tok(("⟨[" if t == 0 else "") + f"pl{c}" + ("]," if t + 1 == len(cells) else ","))
        flow_code(fl, words)
        fl.glue("⟩)")
        return
    h = (len(cores) + 1) // 2
    fl.tok("(.node")
    fl.tok(nl(h))
    flow_core_tree(fl, cores[:h])
    flow_core_tree(fl, cores[h:])
    fl.glue(")")


def flow_cseg(fl: Flow, items) -> None:
    """Balanced `CSeg`; items = list of ("C", word) or ("L", word, dep names, words)."""
    if len(items) == 1:
        it = items[0]
        if it[0] == "C":
            fl.tok("(.close")
            fl.nat(it[1])
            fl.glue(")")
        else:
            fl.tok("(.leaf")
            fl.nat(it[1])
            flow_names(fl, it[2])
            flow_code(fl, it[3])
            fl.glue(")")
        return
    h = (len(items) + 1) // 2
    fl.tok("(.node")
    flow_cseg(fl, items[:h])
    flow_cseg(fl, items[h:])
    fl.glue(")")


def plan_core_groups(cores, budget: int):
    """Consecutive cores; a group holds at most `budget` units (body words + 4 per cell)
    unless it is a single core.  Returns list of (first id, last id exclusive)."""
    groups = []
    s = 0
    acc = 0
    for cid, (cells, words) in enumerate(cores):
        c = len(words) + 4 * len(cells)
        if cid > s and acc + c > budget:
            groups.append((s, cid))
            s = cid
            acc = 0
        acc += c
    groups.append((s, len(cores)))
    return groups


def plan_event_segments(events, tail_steps, leaf_words, budget, step_cost, close_cost):
    """Greedy packing of consecutive events.  The cost of an event is `step_cost` per search
    step since the previous event plus `close_cost` (close) or the words of its chunk (leaf);
    the steps of the final exhaustion are charged to the last event."""
    segs = []
    s = 0
    acc = 0.0
    li = 0
    costs = []
    for e, ev in enumerate(events):
        c = step_cost * ev[3]
        if ev[0] == "C":
            c += close_cost
        else:
            c += leaf_words[li]
            li += 1
        if e + 1 == len(events):
            c += step_cost * tail_steps
        if e > s and acc + c > budget:
            segs.append((s, e))
            costs.append(acc)
            s = e
            acc = 0.0
        acc += c
    segs.append((s, len(events)))
    costs.append(acc)
    return segs, costs


def hold_after(ev) -> int:
    return 0 if ev[0] == "C" else ev[2] + 1


def emit_shards_core(n: int, build: Path, outdir: Path, budget: int, max_lines: int, ns: str,
                     step_cost: float, close_cost: float, limit_segments: int = 0) -> dict:
    env, pool, cores, stream, events, tail_steps, root_chunks, peeled, stats = \
        load_program_core(n, build)
    envname = f"env{n}"
    outdir.mkdir(parents=True, exist_ok=True)
    for pat in ("S[0-9]*.lean", "P[0-9]*.lean", "C[0-9]*.lean"):
        for old in outdir.glob(pat):
            old.unlink()
    manifest = {"n": n, "build": build.name, "budget": budget, "step_cost": step_cost,
                "close_cost": close_cost, "namespace": ns, "files": [], "theorems": [],
                "search": stats}

    # ---- pool cells ----------------------------------------------------------------------
    body = []
    for v in range(env.m):
        body.append(f"@[expose] public def pl{v} : Cell :=")
        body.append("  " + cell_term(env, pool, v))
        body.append("")
    write_module_core(outdir, "Pool", ns,
                      f"The {env.m} pool cells of `{envname}` as named records (copies of "
                      f"`{envname}.pool`;\n`coreOK` compares every cell of a core with the pool).",
                      [], body, manifest)

    # ---- core groups: one kernel theorem per group ---------------------------------------
    groups = plan_core_groups(cores, budget)
    gname = [f"cr{a}_{b - 1}" for a, b in groups]
    cfiles = []
    cur, cur_first = [], 0

    def close_cfile(upto):
        nonlocal cur, cur_first
        if not cur:
            return
        ci = len(cfiles)
        a0, b0 = groups[cur_first][0], groups[upto - 1][1]
        write_module_core(outdir, f"C{ci}", ns,
                          f"Cores {a0} … {b0 - 1} of the core table (ISA 4.10, 8.4), in groups; "
                          f"one refutation\ntheorem per group.", [f"{ns}.Pool"], cur, manifest)
        cfiles.append(f"C{ci}")
        cur, cur_first = [], upto

    for gi, (a, b) in enumerate(groups):
        blk = [f"@[expose] public def {gname[gi]} : CoreTree :="]
        blk += term_lines(flow_core_tree, cores[a:b])
        blk.append(f"public theorem ok_{gname[gi]} : treeOK {envname} {gname[gi]} = true :=")
        blk.append(f"  {PROOF}")
        blk.append("")
        if cur and len(cur) + len(blk) > max_lines - 40:
            close_cfile(gi)
        cur.extend(blk)
        manifest["theorems"].append({
            "name": f"{ns}.ok_{gname[gi]}", "module": f"{ns}.C{len(cfiles)}", "kind": "cores",
            "cores": b - a, "first_core": a, "words": sum(len(cores[c][1]) for c in range(a, b)),
            "cells": sum(len(cores[c][0]) for c in range(a, b))})
    close_cfile(len(groups))

    # ---- the table: a tree over the groups, TreeRefuted as a proof term -------------------
    tb = []
    counter = [0]

    def build_tab(lo, hi):
        """Returns (tree name, proof name) for the groups lo … hi-1."""
        if hi - lo == 1:
            nm = gname[lo]
            tb.append(f"public theorem ref_{nm} : TreeRefuted {envname} {nm} :=")
            tb.append(f"  TreeRefuted.eval {nm} ok_{nm}")
            return nm, f"ref_{nm}"
        mid = (lo + hi + 1) // 2
        ln, lp = build_tab(lo, mid)
        rn, rp = build_tab(mid, hi)
        i = counter[0]
        counter[0] += 1
        sz = groups[mid - 1][1] - groups[lo][0]
        tb.append(f"@[expose] public def ct{i} : CoreTree := .node {nl(sz)} {ln} {rn}")
        tb.append(f"public theorem ref_ct{i} : TreeRefuted {envname} ct{i} :=")
        tb.append(f"  TreeRefuted.node {nl(sz)} {ln} {rn} (by decide +kernel) {lp} {rp}")
        return f"ct{i}", f"ref_ct{i}"

    top_tree, top_proof = build_tab(0, len(groups))
    tb.append("")
    tb.append(f"/-- The core table of `n = {n}`: `tm = 2^{env.m}` and the {len(cores)} cores of "
              f"`cores.bin` in file order. -/")
    tb.append(f"@[expose] public def coreTab : CoreTab := ⟨{nl(2 ** env.m)}, {top_tree}⟩")
    tb.append("")
    tb.append(f"/-- Every core of the table is refuted (ISA 4.10). -/")
    tb.append(f"public theorem cores_refuted : TreeRefuted {envname} coreTab.tree :=")
    tb.append(f"  {top_proof}")
    tb.append("")
    write_module_core(outdir, "Tab", ns,
                      f"The core table `coreTab` ({len(cores)} cores in {len(groups)} groups) and "
                      f"`cores_refuted`.", [f"{ns}.{cf}" for cf in cfiles], tb, manifest)

    # ---- peeled chunks: explicit keys, one theorem each ------------------------------------
    key_name = {}
    blocks = []
    for j, (key, deps, words) in enumerate(peeled):
        key_name[key] = f"k{j}"
        dn = [key_name[d] for d in deps]
        blk = [f"@[expose] public def k{j} : Key :="]
        blk += term_lines(flow_key, pack_key(key, env.k))
        blk.append(f"@[expose] public def c{j} : Code :=")
        blk += term_lines(flow_code, words)
        blk.append(f"@[expose] public def d{j} : List Key :=")
        blk += term_lines(flow_names, dn)
        blk.append(f"public theorem ok{j} : verifyChunk {envname} k{j} d{j} c{j} = true :=")
        blk.append(f"  {PROOF}")
        blk.append(f"public theorem cov{j} : BoxCovered {envname} k{j} :=")
        blk.append(f"  BoxCovered.chunk k{j} d{j} c{j} ok{j}")
        blk += cover_lines(["cov" + d[1:] for d in dn])
        blk.append("")
        blocks.append((blk, [int(d[1:]) for d in dn], len(words)))
    file_of = {}
    pgroups = [[]]
    nlines = 0
    for j, (blk, dj, nw) in enumerate(blocks):
        if pgroups[-1] and nlines + len(blk) > max_lines - 60:
            pgroups.append([])
            nlines = 0
        pgroups[-1].append(j)
        file_of[j] = len(pgroups) - 1
        nlines += len(blk)
    pfiles = []
    for gi, g in enumerate(pgroups):
        if not g:
            continue
        need = sorted({file_of[d] for j in g for d in blocks[j][1]} - {gi})
        body = []
        for j in g:
            body.extend(blocks[j][0])
            manifest["theorems"].append({"name": f"{ns}.ok{j}", "module": f"{ns}.P{gi}",
                                         "kind": "peeled", "words": blocks[j][2], "leaves": 0})
        write_module_core(outdir, f"P{gi}", ns,
                          f"Peeled chunks (targets of `DELEGATE`), part {gi}.",
                          [f"{ns}.P{t}" for t in need], body, manifest)
        pfiles.append(f"P{gi}")

    # ---- segments of events (ISA 6.6) --------------------------------------------------------
    leaf_words = [len(w) for _, w in root_chunks]
    segs, costs = plan_event_segments(events, tail_steps, leaf_words, budget, step_cost,
                                      close_cost)
    if limit_segments:
        segs = segs[:limit_segments]
    leaf_no = []
    li = 0
    for ev in events:
        leaf_no.append(li)
        if ev[0] == "L":
            li += 1

    def seg_ends(i):
        a, b = segs[i]
        p = event_pos(events[a - 1][1]) if a > 0 else 0
        h = hold_after(events[a - 1]) if a > 0 else 0
        if b < len(events):
            return p, h, event_pos(events[b - 1][1]), hold_after(events[b - 1])
        return p, h, 0, 0

    def seg_items(i):
        a, b = segs[i]
        items = []
        for e in range(a, b):
            ev = events[e]
            if ev[0] == "C":
                items.append(("C", ev[2]))
            else:
                deps, words = root_chunks[leaf_no[e]]
                items.append(("L", ev[2], [key_name[d] for d in deps], words))
        return items

    chains = []
    state = {"body": [], "first": 0, "sidx": 0, "chain": 0}

    def chain_part(i, last):
        p, h, q, h2 = seg_ends(i)
        dn = [d for it in seg_items(i) if it[0] == "L" for d in it[2]]
        fl = Flow()
        if last:
            flow_toks(fl, ["(CRootCovered.last", nl(p), nl(h), f"s{i}", f"seg{i}"])
        else:
            flow_toks(fl, ["(CRootCovered.seg", nl(p), nl(h), nl(q), nl(h2), f"s{i}", f"seg{i}"])
        for nm in dn:
            fl.tok("(BoxListCovered.cons cov" + nm[1:])
        fl.tok("BoxListCovered.nil")
        for _ in dn:
            fl.glue(")")
        if last:
            fl.glue(")")
        return fl.done()

    def close_file(upto):
        first, sidx = state["first"], state["sidx"]
        p0, h0, _, _ = seg_ends(first)
        _, _, qlast, hlast = seg_ends(upto - 1)
        is_last = (upto == len(segs)) and segs[upto - 1][1] == len(events)
        lines = []
        if is_last:
            lines.append(f"public theorem chain{sidx} :")
            lines.append(f"    CRootCovered {envname} coreTab {nl(p0)} {nl(h0)} :=")
        else:
            lines.append(f"public theorem chain{sidx}")
            lines.append(f"    (h : CRootCovered {envname} coreTab {nl(qlast)} {nl(hlast)}) :")
            lines.append(f"    CRootCovered {envname} coreTab {nl(p0)} {nl(h0)} :=")
        for i in range(first, upto):
            lines += chain_part(i, i == upto - 1 and is_last)
        closing = ")" * (upto - first - (1 if is_last else 0))
        lines.append(("" if is_last else "  h") + closing[:100])
        closing = closing[100:]
        while closing:
            lines.append("  " + closing[:100])
            closing = closing[100:]
        body = state["body"] + lines
        write_module_core(outdir, f"S{sidx}", ns,
                          f"Root-layer segments {first} … {upto - 1} (ISA 6.6) and their chain "
                          f"theorem.", [f"{ns}.Tab"] + [f"{ns}.{pf}" for pf in pfiles], body, manifest)
        chains.append((f"S{sidx}", sidx, is_last))
        state["body"] = []
        state["first"] = upto
        state["sidx"] = sidx + 1
        state["chain"] = 0

    for i, (a, b) in enumerate(segs):
        p, h, q, h2 = seg_ends(i)
        items = seg_items(i)
        blk = [f"@[expose] public def s{i} : CSeg :="]
        blk += term_lines(flow_cseg, items)
        blk.append(f"public theorem seg{i} :")
        blk += term_lines(flow_toks, ["   csegOK", envname, "coreTab", nl(p), nl(h), nl(q), nl(h2),
                                      f"s{i}", "=", "true", ":="])
        blk.append(f"  {PROOF}")
        blk.append("")
        cp = len(chain_part(i, False)) + 1
        # header and footer of the module, chain statement, closing parentheses
        fixed = 40 + (i - state["first"] + 1) // 100
        if state["body"] and len(state["body"]) + len(blk) + state["chain"] + cp + fixed > max_lines:
            close_file(i)
        state["chain"] += cp
        state["body"].extend(blk)
        nleaf = sum(1 for it in items if it[0] == "L")
        manifest["theorems"].append({
            "name": f"{ns}.seg{i}", "module": f"{ns}.S{state['sidx']}", "kind": "segment",
            "words": sum(len(it[3]) for it in items if it[0] == "L"), "leaves": nleaf,
            "closes": len(items) - nleaf,
            "steps": sum(events[e][3] for e in range(a, b)) + (tail_steps if b == len(events) else 0),
            "visits": sum(events[e][4] for e in range(a, b)),
            "p": p, "h": h, "q": q, "h2": h2})
    close_file(len(segs))

    # ---- top ---------------------------------------------------------------------------------
    tw = sum(leaf_words) + sum(len(w) for _, _, w in peeled)
    complete = chains[-1][2]
    top = ["module\n"]
    for name, _, _ in chains:
        top.append(f"public import {ns}.{name}")
    top.append("")
    top.append("/-!")
    top.append(f"# `{ns}.Top`: the whole `n = {n}` replay program (core-table root layer) is accepted")
    top.append("")
    top.append(f"Root layer (ISA 6.5, 6.6): {stats['visits']} visited prefixes, {stats['steps']} search")
    top.append(f"steps, {stats['close_events']} `CORE` words, {stats['leaves']} leaves")
    top.append(f"(root-list SHA-256 `{stats['roots_sha256']}`).")
    top.append(f"Cores: {stats['cores']} with {stats['core_words']} body words in {len(groups)} groups.")
    top.append(f"Tree words: {tw} in {len(root_chunks) + len(peeled)} chunks "
               f"({len(segs)} segments, {len(peeled)} peeled chunks).")
    top.append("Generated by `gen_n10_12_13/emit_lean.py`; do not edit.")
    top.append("-/\n")
    top.append(f"namespace {ns}\n")
    top.append("open N101213VM N101213CoreVM\n")
    top.append("public section\n")
    if complete:
        top.append(f"/-- The `n = {n}` program (core table, root layer and all chunks) is accepted. -/")
        top.append(f"public theorem n{n}_program_accepted : CoreProgramAccepted {envname} coreTab :=")
        fl = Flow()
        fl.tok("⟨cores_refuted,")
        for name, si, is_last in chains:
            fl.tok(f"chain{si}" if is_last else f"(chain{si}")
        for _ in chains[:-1]:
            fl.glue(")")
        fl.glue("⟩")
        top += fl.done()
    top.append("\nend\n")
    top.append(f"end {ns}")
    (outdir / "Top.lean").write_text("\n".join(top) + "\n")
    manifest["files"].append({"module": f"{ns}.Top", "lines": len(top) + 8, "bytes": 0})
    (outdir.parent / f"{ns}.lean").write_text(
        f"module\n\npublic import {ns}.Top\n\n/-! # `{ns}`: kernel replay of the `n = {n}` "
        f"program with the core-table root layer\n(Milestone M5b)\n\nSee `{ns}/README_M5b.md`. -/\n")
    manifest["total_tree_words"] = tw
    manifest["chunks"] = len(root_chunks) + len(peeled)
    manifest["segments"] = len(segs)
    manifest["peeled"] = len(peeled)
    manifest["core_groups"] = len(groups)
    manifest["chains"] = len(chains)
    manifest["complete"] = complete
    manifest["max_segment_cost"] = max(costs)
    (outdir / "shards.json").write_text(json.dumps(manifest, indent=1) + "\n")
    print(json.dumps({k: v for k, v in manifest.items() if k not in ("files", "theorems")}, indent=1))
    print(f"files: {len(manifest['files'])}, max lines "
          f"{max(f['lines'] for f in manifest['files'])}, bytes {sum(f['bytes'] for f in manifest['files'])}")
    return manifest


# ---- check of a core-table program -----------------------------------------------------------

def parse_core_tree(tk: Toks, out) -> int:
    """Leaves of a `CoreTree` term as (cell names, words), appended to `out`; every stored left
    size is compared with the number of leaves of the left subtree.  Returns the leaf count."""
    tk.take("p", "(")
    head = tk.take("i")
    if head == ".leaf":
        tk.take("p", "⟨")
        names = parse_names(tk)
        tk.take("p", ",")
        lits = []
        parse_code(tk, lits)
        tk.take("p", "⟩")
        out.append((names, lits_to_words(lits)))
        cnt = 1
    elif head == ".node":
        sz = parse_nat(tk)
        a = parse_core_tree(tk, out)
        b = parse_core_tree(tk, out)
        if sz != a:
            raise SystemExit("check: CoreTree node with a wrong left size")
        cnt = a + b
    else:
        raise SystemExit(f"check: bad CoreTree head {head}")
    tk.take("p", ")")
    return cnt


def parse_cseg(tk: Toks, out) -> None:
    tk.take("p", "(")
    head = tk.take("i")
    if head == ".close":
        out.append(("C", parse_nat(tk)))
    elif head == ".leaf":
        w = parse_nat(tk)
        names = parse_names(tk)
        lits = []
        parse_code(tk, lits)
        out.append(("L", w, names, lits_to_words(lits)))
    elif head == ".node":
        parse_cseg(tk, out)
        parse_cseg(tk, out)
    else:
        raise SystemExit(f"check: bad CSeg head {head}")
    tk.take("p", ")")


NL = r"\(nat_lit (\d+)\)"
DOCC = re.compile(r"/--.*?-/", re.S)


def decode_core_shards(outdir: Path, envname: str, k: int):
    """Decodes the text of a core-table library.  Returns a dict with the pool cells, the
    cores (file order of the table), `tm`, the peeled chunks and the segments."""
    def norm(s):
        return " ".join(s.split())

    def stmt(head):
        return " ".join(head.split()[2:])

    # pool
    pool = []
    for name, head, body in split_decls((outdir / "Pool.lean").read_text()):
        if name != f"pl{len(pool)}" or ": Cell" not in head:
            raise SystemExit(f"check: unexpected declaration {name} in Pool.lean")
        nums = [int(x) for x in re.findall(NL, body)]
        if len(nums) != 13 or norm(re.sub(NL, "N", body)) != \
                "⟨⟨N, N, N, N⟩, N, N, N, N, N, N, N, N, N⟩":
            raise SystemExit(f"check: bad cell record {name}")
        pool.append(nums)

    # core groups
    group = {}
    oks = set()
    for f in sorted(outdir.glob("C[0-9]*.lean"), key=lambda f: int(f.stem[1:])):
        for name, head, body in split_decls(f.read_text()):
            if name.startswith("cr") and ": CoreTree" in head:
                tk = Toks(body)
                lv = []
                parse_core_tree(tk, lv)
                assert tk.end()
                group[name] = lv
            elif name.startswith("ok_cr"):
                g = name[3:]
                if stmt(head) != f"{name} : treeOK {envname} {g} = true" or body.split() != PROOF.split() \
                        or g not in group:
                    raise SystemExit(f"check: unexpected statement of {name}")
                oks.add(g)
            else:
                raise SystemExit(f"check: unexpected declaration {name} in {f.name}")
    if oks != set(group):
        raise SystemExit("check: core groups without a theorem")

    # table
    tree = dict(group)
    refs = set()
    shape = {}
    tm = top = None
    refuted = False
    for name, head, body in split_decls(DOCC.sub("", (outdir / "Tab.lean").read_text())):
        b = norm(body)
        if name.startswith("ref_cr"):
            g = name[4:]
            if stmt(head) != f"{name} : TreeRefuted {envname} {g}" or b != f"TreeRefuted.eval {g} ok_{g}" \
                    or g not in group:
                raise SystemExit(f"check: unexpected {name}")
            refs.add(g)
        elif name.startswith("ct") and ": CoreTree" in head:
            mo = re.fullmatch(rf"\.node {NL} (\w+) (\w+)", b)
            if not mo or mo.group(2) not in tree or mo.group(3) not in tree \
                    or int(mo.group(1)) != len(tree[mo.group(2)]):
                raise SystemExit(f"check: bad table node {name}")
            tree[name] = tree[mo.group(2)] + tree[mo.group(3)]
            shape[name] = (mo.group(1), mo.group(2), mo.group(3))
        elif name.startswith("ref_ct"):
            g = name[4:]
            sz, ln, rn = shape[g]
            want = f"TreeRefuted.node (nat_lit {sz}) {ln} {rn} ({PROOF}) ref_{ln} ref_{rn}"
            if stmt(head) != f"{name} : TreeRefuted {envname} {g}" or b != want \
                    or ln not in refs or rn not in refs:
                raise SystemExit(f"check: unexpected {name}")
            refs.add(g)
        elif name == "coreTab":
            mo = re.fullmatch(rf"⟨{NL}, (\w+)⟩", b)
            if not mo or ": CoreTab" not in head:
                raise SystemExit("check: bad coreTab")
            tm, top = int(mo.group(1)), mo.group(2)
        elif name == "cores_refuted":
            if stmt(head) != f"cores_refuted : TreeRefuted {envname} coreTab.tree" or b != f"ref_{top}" \
                    or top not in refs:
                raise SystemExit("check: bad cores_refuted")
            refuted = True
        else:
            raise SystemExit(f"check: unexpected declaration {name} in Tab.lean")
    if not refuted:
        raise SystemExit("check: cores_refuted missing")

    # peeled chunks and segments
    peeled = {}
    cur = {}
    poks = set()
    sdef = {}
    segs = {}
    chains = {}
    files = sorted(outdir.glob("P[0-9]*.lean"), key=lambda f: int(f.stem[1:])) + \
        sorted(outdir.glob("S[0-9]*.lean"), key=lambda f: int(f.stem[1:]))
    for f in files:
        for name, head, body in split_decls(f.read_text()):
            kind = re.match(r"[a-z]+", name).group(0)
            num = name[len(kind):]
            if kind == "k" and ": Key" in head:
                tk = Toks(body)
                tk.take("p", "⟨")
                ks = []
                for t in range(4):
                    ks.append(parse_nat(tk))
                    tk.take("p", "," if t < 3 else "⟩")
                assert tk.end()
                cur[("k", num)] = unpack_key(ks, k)
            elif kind == "c" and ": Code" in head:
                tk = Toks(body)
                lits = []
                parse_code(tk, lits)
                assert tk.end()
                cur[("c", num)] = lits_to_words(lits)
            elif kind == "d" and ": List Key" in head:
                tk = Toks(body)
                cur[("d", num)] = parse_names(tk)
                assert tk.end()
            elif kind == "ok":
                if stmt(head) != f"ok{num} : verifyChunk {envname} k{num} d{num} c{num} = true" \
                        or body.split() != PROOF.split():
                    raise SystemExit(f"check: unexpected statement of ok{num} in {f.name}")
                poks.add(num)
            elif kind == "cov":
                if stmt(head) != f"cov{num} : BoxCovered {envname} k{num}":
                    raise SystemExit(f"check: unexpected statement of cov{num}")
                names = re.findall(r"BoxListCovered\.cons (cov\d+)", body)
                if ["k" + s[3:] for s in names] != cur[("d", num)]:
                    raise SystemExit(f"check: cov{num} does not cover d{num}")
                peeled["k" + num] = (cur[("k", num)], cur[("d", num)], cur[("c", num)])
            elif kind == "s" and ": CSeg" in head:
                tk = Toks(body)
                items = []
                parse_cseg(tk, items)
                assert tk.end()
                sdef[num] = items
            elif kind == "seg":
                mo = re.fullmatch(rf"seg{num} : csegOK {envname} coreTab {NL} {NL} {NL} {NL} s{num} = true",
                                  stmt(head))
                if not mo or body.split() != PROOF.split():
                    raise SystemExit(f"check: unexpected statement of seg{num}")
                segs[int(num)] = tuple(int(mo.group(t)) for t in range(1, 5)) + (sdef[num],)
            elif kind == "chain":
                goal = rf"CRootCovered {envname} coreTab {NL} {NL}"
                mo = re.fullmatch(rf"chain{num} (?:\(h : {goal}\) )?: {goal}", stmt(head))
                if not mo:
                    raise SystemExit(f"check: unexpected statement of chain{num}")
                hyp = (int(mo.group(1)), int(mo.group(2))) if mo.group(1) is not None else None
                parts = []
                pat = re.compile(rf"\(CRootCovered\.seg {NL} {NL} {NL} {NL} s(\d+) seg(\d+)"
                                 rf"|\(CRootCovered\.last {NL} {NL} s(\d+) seg(\d+)"
                                 r"|\(BoxListCovered\.cons cov(\d+)|BoxListCovered\.nil|h|[()]")
                pos = 0
                b = norm(body)
                while pos < len(b):
                    if b[pos] == " ":
                        pos += 1
                        continue
                    m2 = pat.match(b, pos)
                    if not m2:
                        raise SystemExit(f"check: cannot read chain{num} at {b[pos:pos + 40]!r}")
                    pos = m2.end()
                    if m2.group(1) is not None:
                        if m2.group(5) != m2.group(6):
                            raise SystemExit("check: chain uses mismatched names")
                        parts.append([int(m2.group(5)), tuple(int(m2.group(t)) for t in range(1, 5)), []])
                    elif m2.group(7) is not None:
                        if m2.group(9) != m2.group(10):
                            raise SystemExit("check: chain uses mismatched names")
                        parts.append([int(m2.group(9)), (int(m2.group(7)), int(m2.group(8)), 0, 0), []])
                    elif m2.group(11) is not None:
                        parts[-1][2].append("k" + m2.group(11))
                for si, ends, covs in parts:
                    if segs[si][:4] != ends or covs != [d for it in segs[si][4] if it[0] == "L"
                                                        for d in it[2]]:
                        raise SystemExit(f"check: chain{num} does not fit segment {si}")
                if [x[0] for x in parts] != list(range(parts[0][0], parts[0][0] + len(parts))):
                    raise SystemExit(f"check: chain{num} is not consecutive")
                first, last = segs[parts[0][0]], segs[parts[-1][0]]
                if (int(mo.group(3)), int(mo.group(4))) != first[:2] \
                        or (hyp if hyp is not None else (0, 0)) != last[2:4]:
                    raise SystemExit(f"check: chain{num} statement does not fit its segments")
                chains[int(num)] = (parts[0][0], parts[-1][0], hyp is None)
            else:
                raise SystemExit(f"check: unexpected declaration {name} in {f.name}")
    if set(n_[1:] for n_ in peeled) != poks:
        raise SystemExit("check: ok/cov theorems do not match")
    if sorted(segs) != list(range(len(segs))) or sorted(chains) != list(range(len(chains))):
        raise SystemExit("check: segment numbering")
    nxt = 0
    for ci in range(len(chains)):
        a, b, last = chains[ci]
        if a != nxt or last != (ci + 1 == len(chains)):
            raise SystemExit("check: chain files are not consecutive")
        nxt = b + 1
    if nxt != len(segs):
        raise SystemExit("check: chains do not cover the segments")
    top_text = "".join((outdir / "Top.lean").read_text().split())
    want = f"publictheoremn{envname[3:]}_program_accepted:CoreProgramAccepted{envname}coreTab:=⟨cores_refuted," \
        + "".join(("chain%d" if ci + 1 == len(chains) else "(chain%d") % ci for ci in range(len(chains))) \
        + ")" * (len(chains) - 1) + "⟩end"
    if want not in top_text:
        raise SystemExit("check: unexpected top theorem")
    return {"pool": pool, "cores": tree[top], "groups": len(group), "tm": tm, "peeled": peeled,
            "segs": [segs[i] for i in range(len(segs))], "chains": len(chains)}


def run_check_core(n: int, build: Path, outdir: Path, tag: str) -> int:
    t0 = time.time()
    env = load_env(n, build)
    problems = []
    rep = {"schema": "erdos103_n10_12_13_lean_check_core_v1", "n": n, "build": build.name}

    # 1. independent data: compile.py output, emulate.py traces, root list and report
    by_key = {}
    trace = {}
    for f in sorted(build.glob("chunks_*.bin")):
        tl = (f.parent / f.name.replace("chunks_", "trace_").replace(".bin", ".txt")).read_text()
        tl = tl.split("\n")
        for ci, (key, deps, words) in enumerate(E.read_chunks(f, env.k)):
            by_key[key] = (tuple(tuple(d) for d in deps), tuple(words))
            trace[key] = tl[ci]
    roots, sha_file = read_roots_bin(build, env)
    emu = json.loads((HERE / "results" / f"n{n}{tag}_emulate.json").read_text())
    rep["emulate_verdict"] = emu["verdict"]
    rep["roots_sha256_emulate_json"] = emu["root_layer"]["roots_sha256"]
    rep["roots_sha256_roots_bin"] = sha_file
    if sha_file != emu["root_layer"]["roots_sha256"] or emu["verdict"] != "ACCEPT":
        problems.append("roots.bin does not match an accepting emulator report")
    cores_bin = [(tuple(c), tuple(w)) for c, w in E.read_cores_bin(build / "cores.bin")]
    rsegs = E.read_root_bin(build / "root.bin", n)
    stream = tuple(rsegs[0][2])

    # 2. environment text
    dec = decode_env(REPO / "N101213VM" / f"Env{n}.lean", env)
    pool = Pool(env)
    ok_env = (dec["n"] == env.n and dec["U2"] == env.U2 and dec["L"] == env.L and dec["U"] == env.U
              and dec["S"] == env.S and dec["SU"] == env.S + env.U and dec["k"] == env.k
              and dec["m"] == env.m and dec["bm"] == pool.bm
              and dec["frames"] == [[[tuple(b) for b in env.T[f][sx][sy]] for sx in range(2)
                                     for sy in range(2)] for f in range(len(env.T))])
    dp = DecPool(dec)
    ok_env = ok_env and dp.box == [tuple(c) for c in env.cells] and dp.bitB == pool.bitB \
        and dp.row == pool.row and dp.rowRev == pool.rowRev and dp.w == pool.w \
        and dp.rbit == pool.rbit and dp.g == pool.g
    rep["env_text_equals_env_json"] = ok_env
    if not ok_env:
        problems.append("Env text differs from env.json")

    # 3. the text of the library
    D = decode_core_shards(outdir, f"env{n}", env.k)
    rep["pool_text_equals_env_text"] = D["pool"] == dec["cells"]
    if D["pool"] != dec["cells"]:
        problems.append("Pool.lean differs from the pool of the environment")
    dq = DecPool({"cells": D["pool"], "m": len(D["pool"]), "k": dec["k"], "bm": dec["bm"]})
    cores_dec = []
    for names, words in D["cores"]:
        if any(not re.fullmatch(r"pl\d+", nm) for nm in names):
            raise SystemExit("check: core cell that is not a pool constant")
        cores_dec.append((tuple(int(nm[2:]) for nm in names), words))
    rep["cores"] = {"decoded": len(cores_dec), "groups": D["groups"],
                    "body_words": sum(len(w) for _, w in cores_dec),
                    "cells": sum(len(c) for c, _ in cores_dec),
                    "text_equals_cores_bin": cores_dec == cores_bin,
                    "tm_is_2_pow_m": D["tm"] == 2 ** env.m}
    if cores_dec != cores_bin:
        problems.append("decoded cores differ from cores.bin")
    if D["tm"] != 2 ** env.m:
        problems.append("coreTab.tm is not 2^m")
    es = emu["root_layer"]["stats"]
    if (es["cores"], es["core_words"], es["core_cells"]) != \
            (len(cores_dec), rep["cores"]["body_words"], rep["cores"]["cells"]):
        problems.append("core counts differ from the emulator report")
    acc = 0
    for cid, (cells, words) in enumerate(cores_dec):
        key = []
        for c in cells:
            key.extend(dq.box[c])
        try:
            E.run_chunk(env, key, [], list(words), trace=False, core_q=len(cells))
            acc += 1
        except E.Reject as exc:
            problems.append(f"core {cid}: emulator rejects the decoded body ({exc})")
    rep["cores"]["emulator_accepts_decoded"] = acc

    # 4. segments: the unsegmented stream, the peek words, and the Lean-faithful model run of
    #    every segment over the decoded constants
    segs = D["segs"]
    closes = tuple(it[1] for sg in segs for it in sg[4] if it[0] == "C")
    rep["segments"] = len(segs)
    rep["chain_files"] = D["chains"]
    rep["close_items"] = len(closes)
    rep["stream_words_root_bin"] = len(stream)
    rep["close_words_equal_root_bin_stream"] = closes == stream
    if closes != stream:
        problems.append("the CLOSE words of the segments are not the stream of root.bin")
    ci = 0
    peek_ok = True
    for sg in segs:
        for it in sg[4]:
            want = stream[ci] if ci < len(stream) else 0
            if it[1] != want:
                peek_ok = False
            if it[0] == "C":
                ci += 1
    rep["peek_words_are_next_stream_words"] = peek_ok
    if not peek_ok:
        problems.append("an item does not carry the next word of the stream")
    cs = CoreSearch(dq.m, dq.k, dq, [c for c, _ in cores_dec])
    leaves = []
    bad = 0
    for i, (p, h, q, h2, items) in enumerate(segs):
        try:
            stack = cs.resume(p)
            if stack is None:
                raise CoreBad("the start position cannot be resumed")
            hold, last = h, p
            for it in items:
                w = it[1]
                if hold != 0 and hold != w + 1:
                    raise CoreBad("hold rule")
                ev = cs.advance(stack, w)
                if ev[0] != it[0]:
                    raise CoreBad(f"item {it[0]} meets event {ev[0]}")
                last = ev[1]
                hold = 0 if it[0] == "C" else w + 1
                if it[0] == "L":
                    leaves.append(ev[2])
            if q == 0:
                if hold > 1 or h2 != 0 or cs.advance(stack, 0) != ("X",):
                    raise CoreBad("the last segment does not end the search")
            elif (last, hold) != (q, h2):
                raise CoreBad("end position or hold")
        except CoreBad as exc:
            bad += 1
            if bad <= 5:
                problems.append(f"segment {i}: {exc}")
        nxt = segs[i + 1][:2] if i + 1 < len(segs) else (0, 0)
        if (q, h2) != nxt or (i == 0 and (p, h) != (0, 0)):
            problems.append(f"segment {i}: positions do not chain")
    rep["model"] = {"segments_accepted": len(segs) - bad, "visits": cs.visits, "steps": cs.steps,
                    "leaves": len(leaves)}
    if cs.visits != emu["root_layer"]["nodes_total"] or len(leaves) != emu["root_layer"]["roots"] \
            or len(closes) != es["rw_core"]:
        problems.append("node / leaf / CORE counts differ from the emulator report")
    S, SU = dec["S"], dec["SU"]
    hsh = hashlib.sha256()
    dec_boxes = []
    for P in leaves:
        box = [S, S, S, S, SU, SU, S, S]
        for c in P:
            box.extend(dq.box[c])
        dec_boxes.append(tuple(box))
        hsh.update(E.ser(box, S))
    rep["roots_sha256_segments"] = hsh.hexdigest()
    rep["root_boxes_equal_roots_bin"] = dec_boxes == roots
    if hsh.hexdigest() != emu["root_layer"]["roots_sha256"] or dec_boxes != roots:
        problems.append("the leaves of the segments are not the emulator's root list")

    # 5. chunks: text against compile.py, verdicts and digests against the emulator traces
    peeled = D["peeled"]
    decoded = {}
    r = 0
    for sg in segs:
        for it in sg[4]:
            if it[0] != "L":
                continue
            if r < len(roots):
                key = roots[r][8:]
                if key in decoded:
                    problems.append("duplicate root key")
                decoded[key] = (tuple(peeled[nm][0] for nm in it[2]), it[3])
            r += 1
    rep["root_leaves_in_segments"] = r
    if r != len(roots):
        problems.append("segments do not cover the root list")
    for nm, (key, names, words) in peeled.items():
        if key in decoded:
            problems.append(f"peeled key {nm} duplicates another chunk")
        decoded[key] = (tuple(peeled[x][0] for x in names), words)
    rep["peeled"] = len(peeled)
    rep["chunks_decoded"] = len(decoded)
    rep["words_decoded"] = sum(len(v[1]) for v in decoded.values())
    rep["chunks_compiled"] = len(by_key)
    rep["words_compiled"] = sum(len(v[1]) for v in by_key.values())
    rep["text_equals_compile_output"] = decoded == by_key
    if decoded != by_key:
        problems.append("decoded chunks differ from compile.py output")
    agree = rejects = 0
    for key, (deps, words) in decoded.items():
        try:
            sd, bd, md, dd = E.run_chunk(env, key, deps, words)
            line = f"{sd} {bd} {md} {' '.join(map(str, dd))}"
        except E.Reject:
            rejects += 1
            line = "REJECT"
        if trace.get(key, "").strip() == line.strip():
            agree += 1
    rep["emulate_rejects_on_decoded_chunks"] = rejects
    rep["trace_digests_equal"] = agree
    if agree != len(decoded) or rejects:
        problems.append("per-chunk verdicts/digests differ from the emulator traces")
    rep["total_words"] = rep["words_decoded"] + len(closes) + rep["cores"]["body_words"] + rep["cores"]["cells"]
    if rep["total_words"] != emu["total_words"]:
        problems.append("total word count differs from the emulator report")
    rep["problems"] = problems
    rep["verdict"] = "PASS" if not problems else "FAIL"
    rep["seconds"] = round(time.time() - t0, 1)
    (HERE / "results" / f"n{n}{tag}_lean_check.json").write_text(json.dumps(rep, indent=1) + "\n")
    print(json.dumps(rep, indent=1))
    return 0 if not problems else 1


# ---- bench of a core-table program: root layer alone, coreHit alone ----------------------------

BENCH_HEADER_CORE = """module

{imports}
/-! {doc}
Generated by `gen_n10_12_13/emit_lean.py bench`; do not edit.  Not part of the default build. -/

namespace {ns}

open N101213VM N101213CoreVM {open}

public section

"""


def event_ends(events, a: int, b: int):
    """(p, h, q, h') of the segment of the events a … b-1 (ISA 6.6)."""
    p = event_pos(events[a - 1][1]) if a > 0 else 0
    h = hold_after(events[a - 1]) if a > 0 else 0
    if b < len(events):
        return p, h, event_pos(events[b - 1][1]), hold_after(events[b - 1])
    return p, h, 0, 0


def flow_hits(fl: Flow, triples) -> None:
    if len(triples) == 1:
        fl.tok("(.one")
        for v in triples[0]:
            fl.nat(v)
        fl.glue(")")
        return
    h = (len(triples) + 1) // 2
    fl.tok("(.node")
    flow_hits(fl, triples[:h])
    flow_hits(fl, triples[h:])
    fl.glue(")")


def emit_bench_core(n: int, build: Path, outdir: Path, ns: str, stride: int = 5, per: int = 500,
                    max_lines: int = 9000) -> int:
    env, pool, cores, stream, events, tail_steps, root_chunks, peeled, stats = \
        load_program_core(n, build)
    man = json.loads((outdir / "shards.json").read_text())
    envname = f"env{n}"
    bdir = outdir / "Bench"
    bdir.mkdir(parents=True, exist_ok=True)
    for pat in ("Walk[0-9]*.lean", "Hits[0-9]*.lean"):
        for old in bdir.glob(pat):
            old.unlink()
    bns = f"{ns}.Bench"

    def write(name, doc, imports, body):
        text = BENCH_HEADER_CORE.format(doc=doc, ns=bns, open=ns,
                                        imports="".join(f"public import {m}\n" for m in imports))
        text += "\n".join(body) + f"\nend\n\nend {bns}\n"
        lines = text.split("\n")
        assert max(len(s) for s in lines) <= 120, name
        assert len(lines) <= 10000, (name, len(lines))
        (bdir / f"{name}.lean").write_text(text)
        print(f"wrote {outdir.name}/Bench/{name}.lean ({len(lines)} lines)")

    # the segments of the program without their chunks
    leaf_words = [len(w) for _, w in root_chunks]
    segs, _ = plan_event_segments(events, tail_steps, leaf_words, man["budget"], man["step_cost"],
                                  man["close_cost"])
    assert len(segs) == man["segments"]
    walk_modules = []
    cur = []
    first = 0

    def close_walk(upto):
        nonlocal cur, first
        name = f"Walk{len(walk_modules)}"
        write(name, f"Root layer alone: segments {first} … {upto - 1} of `n = {n}` without their "
              f"chunks.", [f"{bns}.Defs", f"{ns}.Tab"], cur)
        walk_modules.append(name)
        cur, first = [], upto

    for i, (a, b) in enumerate(segs):
        p, h, q, h2 = event_ends(events, a, b)
        items = [("C", ev[2]) if ev[0] == "C" else ("L", ev[2], [], ()) for ev in events[a:b]]
        blk = [f"@[expose] public def ws{i} : CSeg :="]
        blk += term_lines(flow_cseg, items)
        blk.append(f"public theorem w{i} :")
        blk += term_lines(flow_toks, ["   wsegOK", envname, "coreTab", nl(p), nl(h), nl(q), nl(h2),
                                      f"ws{i}", "=", "true", ":="])
        blk.append(f"  {PROOF}")
        blk.append("")
        if cur and len(cur) + len(blk) > max_lines - 30:
            close_walk(i)
        cur.extend(blk)
    close_walk(len(segs))

    # coreHit alone on every `stride`-th close event
    triples = []
    for e, ev in enumerate(ev for ev in events if ev[0] == "C"):
        if e % stride == 0:
            P = ev[1]
            triples.append((ev[2], sum(1 << c for c in P), sum(pool.rbit[c] for c in P)))
    cs = CoreSearch(env.m, env.k, pool, [c for c, _ in cores])
    assert all(cs.hit(*t) for t in triples)
    hit_modules = []
    cur = []
    nth = 0

    def close_hits():
        nonlocal cur
        name = f"Hits{len(hit_modules)}"
        write(name, f"`coreHit` alone on every {stride}-th close event of `n = {n}`.",
              [f"{bns}.Defs", f"{ns}.Tab"], cur)
        hit_modules.append(name)
        cur = []

    for s in range(0, len(triples), per):
        blk = [f"@[expose] public def hl{nth} : Hits :="]
        blk += term_lines(flow_hits, triples[s:s + per])
        blk.append(f"public theorem hits{nth} : hitsOK coreTab.tree hl{nth} = true :=")
        blk.append(f"  {PROOF}")
        blk.append("")
        if cur and len(cur) + len(blk) > max_lines - 30:
            close_hits()
        cur.extend(blk)
        nth += 1
    close_hits()
    info = {"n": n, "build": build.name, "visits": stats["visits"], "steps": stats["steps"],
            "closes": stats["close_events"], "leaves": stats["leaves"], "segments": len(segs),
            "walk_modules": walk_modules,
            "hits": {"stride": stride, "triples": len(triples), "theorems": nth, "modules": hit_modules}}
    (bdir / "bench.json").write_text(json.dumps(info, indent=1) + "\n")
    print(json.dumps(info, indent=1))
    return 0


# ---- tamper of a core-table program ------------------------------------------------------------

TAMPER_HEAD_CORE = """module

public import N13Replay.Tab

/-! Tamper experiment `{name}` (expected: {expect}).
{doc}
Generated by `gen_n10_12_13/emit_lean.py tamper`; not part of any library. -/

namespace N13Tamper

open N101213VM N101213CoreVM N13Replay

public section

"""


def run_tamper_core(n: int, build: Path, outdir: Path, tag: str, run: bool) -> int:
    import textwrap
    from collections import Counter
    env, pool, cores, stream, events, tail_steps, root_chunks, peeled, stats = \
        load_program_core(n, build)
    envname = f"env{n}"
    tdir = REPO / "scratch" / f"tamper_n{n}{tag}"
    tdir.mkdir(parents=True, exist_ok=True)
    for old in tdir.glob("*.lean"):
        old.unlink()
    ncores = len(cores)
    core_cells = [tuple(c) for c, _ in cores]
    masks = [sum(1 << c for c in cs_) for cs_ in core_cells]
    root_box = E.read_root_bin(build / "root.bin", n)[0][1]
    cases = []

    have_chunk = {tuple(ev[1]) for ev in events if ev[0] == "L"}

    def emu_stream(words):
        """Verdict of the independent emulator on the program with the whole stream `words`:
        its root layer (ISA 6.5), then the covering rule for the emitted roots (ISA 5; the
        chunks are those of the unmutated program)."""
        try:
            roots_, _ = E.run_root_layer(env, [((), list(root_box), tuple(words))], Counter(), [0] * 16,
                                         core_masks=masks)
            missing = sum(1 for r in roots_ if tuple(r[0]) not in have_chunk)
            if missing:
                return "REJECT", f"covering: {missing} root-layer boxes have no chunk"
            return "ACCEPT", ""
        except E.Reject as exc:
            return "REJECT", str(exc)
        except Exception as exc:                      # malformed input for the emulator
            return "REJECT", f"{type(exc).__name__}: {exc}"

    def emu_chunk(key, deps, words, core_q=None):
        try:
            E.run_chunk(env, list(key), list(deps), list(words), trace=False, core_q=core_q)
            return "ACCEPT", ""
        except E.Reject as exc:
            return "REJECT", str(exc)
        except Exception as exc:
            return "REJECT", f"{type(exc).__name__}: {exc}"

    def emit(name, expect, doc, body, emu_v, emu_msg, extra=None):
        text = TAMPER_HEAD_CORE.format(name=name, expect=expect,
                                       doc="\n".join(textwrap.wrap(doc, 100))) + "\n".join(body)
        text += "\n\nend\n\nend N13Tamper\n"
        assert max(len(s) for s in text.split("\n")) <= 120, name
        (tdir / f"{name}.lean").write_text(text)
        c = {"name": name, "file": f"scratch/{tdir.name}/{name}.lean", "expect_lean": expect,
             "emulate": emu_v, "emulate_message": emu_msg[:200], "doc": doc}
        c.update(extra or {})
        cases.append(c)

    def seg_case(name, expect, doc, ends, items, emu_v, emu_msg, extra=None):
        body = ["@[expose] public def s : CSeg :="] + term_lines(flow_cseg, items)
        body += ["public theorem t :"]
        body += term_lines(flow_toks, ["   csegOK", envname, "coreTab"] + [nl(v) for v in ends]
                           + ["s", "=", "true", ":="])
        body += [f"  {PROOF}"]
        emit(name, expect, doc, body, emu_v, emu_msg, extra)

    # ---- a window of consecutive events: at least three CORE words, small chunks without deps ---
    leaf_no = []
    li = 0
    for ev in events:
        leaf_no.append(li)
        if ev[0] == "L":
            li += 1
    close_no = []
    ci = 0
    for ev in events:
        close_no.append(ci)
        if ev[0] == "C":
            ci += 1
    cs = CoreSearch(env.m, env.k, pool, core_cells)

    def fields(w):
        return (w // 32) % 4, (w // 128) % 1048576, w // SH27

    def fits(cid, t, P):
        sel = pool.rbit if t == 0 else pool.g[t - 1]
        mrev = sum(pool.rbit[c] for c in P)
        return all((mrev // sel[c]) % 2 == 1 for c in core_cells[cid])

    def window_ok(a, b):
        evs = events[a:b]
        if sum(1 for ev in evs if ev[0] == "C") < 4 or sum(1 for ev in evs if ev[0] == "L") < 2:
            return False
        if evs[0][0] != "C" or evs[1][0] != "C" or evs[0][2] == evs[1][2]:
            return False
        for e in range(a, b):
            if events[e][0] == "L":
                deps, words = root_chunks[leaf_no[e]]
                if deps or len(words) > 150:
                    return False
        # a wrong t and a wrong id must exist for the first close event
        t, cid, _ = fields(evs[0][2])
        if all(fits(cid, t2, evs[0][1]) for t2 in range(4)):
            return False
        return evs[-1][0] == "L" and events[b][0] == "C"

    a = next(a for a in range(1, len(events) - 12) if window_ok(a, a + 10))
    b = a + 10
    ends = event_ends(events, a, b)

    def items_of(lo, hi):
        out = []
        for e in range(lo, hi):
            ev = events[e]
            if ev[0] == "C":
                out.append(("C", ev[2]))
            else:
                deps, words = root_chunks[leaf_no[e]]
                out.append(("L", ev[2], [], tuple(words)))
        return out

    items = items_of(a, b)
    si = close_no[a]                                    # index of the first CORE word in the stream
    assert stream[si] == items[0][1]
    wdoc = f"Events {a} … {b - 1} of the root layer as one segment"
    seg_case("control_segment", "PASS", wdoc + ".", ends, items, *emu_stream(stream))

    def with_word(w2):
        return stream[:si] + (w2,) + stream[si + 1:]

    w0 = items[0][1]
    t0_, cid0, m0 = fields(w0)
    P0 = events[a][1]
    # CORE word with a wrong mask
    w2 = w0 ^ (SH27 << min(P0))
    seg_case("core_wrong_mask", "FAIL", wdoc + f"; first CORE word {w0:#x} -> {w2:#x} (one mask bit).",
             ends, [("C", w2)] + items[1:], *emu_stream(with_word(w2)), {"old": hex(w0), "new": hex(w2)})
    # CORE word with a wrong core id (image not inside the prefix)
    cid2 = next(c for c in list(range(cid0 + 1, ncores)) + list(range(cid0)) if not fits(c, t0_, P0))
    w2 = w0 + (cid2 - cid0) * 128
    seg_case("core_wrong_id", "FAIL", wdoc + f"; first CORE word names core {cid2} instead of {cid0}.",
             ends, [("C", w2)] + items[1:], *emu_stream(with_word(w2)), {"old": hex(w0), "new": hex(w2)})
    w2 = w0 + (ncores - cid0) * 128
    seg_case("core_id_out_of_range", "FAIL", wdoc + f"; first CORE word names core {ncores} "
             f"(the table has {ncores} cores).", ends, [("C", w2)] + items[1:],
             *emu_stream(with_word(w2)), {"old": hex(w0), "new": hex(w2)})
    # CORE word whose g_t does not fit the prefix
    t2 = next(t for t in range(4) if not fits(cid0, t, P0))
    w2 = w0 + (t2 - t0_) * 32
    seg_case("core_wrong_gt", "FAIL", wdoc + f"; first CORE word with t = {t2} instead of {t0_}: "
             f"g_t(C) is not inside the prefix.", ends, [("C", w2)] + items[1:],
             *emu_stream(with_word(w2)), {"old": hex(w0), "new": hex(w2)})
    # dropped / exchanged / repeated CORE words
    seg_case("core_dropped", "FAIL", wdoc + "; first CORE word dropped.", ends, items[1:],
             *emu_stream(stream[:si] + stream[si + 1:]))
    seg_case("core_swapped", "FAIL", wdoc + "; first two CORE words exchanged.", ends,
             [items[1], items[0]] + items[2:],
             *emu_stream(stream[:si] + (stream[si + 1], stream[si]) + stream[si + 2:]))
    seg_case("core_repeated", "FAIL", wdoc + "; first CORE word repeated.", ends, [items[0]] + items,
             *emu_stream(stream[:si + 1] + stream[si:]))
    # a tree word of a leaf chunk
    done = False
    for e in range(a, b):
        if events[e][0] != "L" or done:
            continue
        deps, words = root_chunks[leaf_no[e]]
        key = tuple(leaf_box(env, events[e][1])[8:])
        for mname, op, fn in WORD_MUTATIONS:
            for t, w in enumerate(words):
                if w & 7 != op:
                    continue
                w2 = fn(w)
                if w2 is None or w2 == w or not 0 < w2 < (1 << 60):
                    continue
                mut = tuple(words[:t]) + (w2,) + tuple(words[t + 1:])
                v, msg = emu_chunk(key, (), mut)
                if v == "REJECT":
                    it2 = list(items)
                    it2[e - a] = ("L", items[e - a][1], [], mut)
                    seg_case("tree_word", "FAIL", wdoc + f"; chunk of event {e}, word {t}: {w:#x} -> "
                             f"{w2:#x} ({mname}).", ends, it2, v, msg, {"old": hex(w), "new": hex(w2)})
                    done = True
                    break
            if done:
                break
    assert done
    # layout rules of ISA 6.6 (no counterpart in the unsegmented stream)
    na = "layout rule of ISA 6.6 only"
    le = next(e for e in range(a, b) if events[e][0] == "L")
    it2 = list(items)
    it2[le - a] = ("L", 0, [], items[le - a][3])
    seg_case("leaf_peek_wrong", "FAIL", wdoc + f"; the leaf item of event {le} carries the peek word 0 "
             f"instead of {items[le - a][1]:#x}.", ends, it2, "n/a", na)
    seg_case("leaf_dropped", "FAIL", wdoc + f"; the leaf item of event {le} dropped.", ends,
             items[:le - a] + items[le - a + 1:], "n/a", na)
    seg_case("segment_wrong_start", "FAIL", wdoc + ", resumed one event too late.",
             event_ends(events, a + 1, b), items, "n/a", na)
    seg_case("segment_wrong_end", "FAIL", wdoc + ", with the end position of the next event.",
             ends[:2] + event_ends(events, a, b + 1)[2:], items, "n/a", na)
    seg_case("segment_wrong_hold_in", "FAIL", wdoc + ", entered with a hold that is not the first word.",
             (ends[0], items[0][1] + 2) + ends[2:], items, "n/a", na)
    seg_case("segment_wrong_hold_out", "FAIL", wdoc + ", left with hold 0 after a leaf.",
             ends[:3] + (0,), items, "n/a", na)

    # ---- cores -----------------------------------------------------------------------------
    def core_case(name, expect, doc, tree_lines, emu_v, emu_msg, extra=None):
        body = ["@[expose] public def c : CoreTree :="] + tree_lines
        body += [f"public theorem t : treeOK {envname} c = true :=", f"  {PROOF}"]
        emit(name, expect, doc, body, emu_v, emu_msg, extra)

    def emu_core(cells, words):
        if not 1 <= len(cells) <= env.k or any(not c < env.m for c in cells) \
                or any(cells[t] >= cells[t + 1] for t in range(len(cells) - 1)):
            return "REJECT", "bad cell list"
        key = []
        for c in cells:
            key.extend(env.cells[c])
        return emu_chunk(key, (), words, core_q=len(cells))

    cid = next(c for c, (cl, w) in enumerate(cores) if len(cl) >= 3 and 12 <= len(w) <= 60)
    cells, words = tuple(cores[cid][0]), tuple(cores[cid][1])
    cdoc = f"Core {cid} ({len(cells)} cells, {len(words)} words)"
    core_case("control_core", "PASS", cdoc + ".", term_lines(flow_core_tree, [(cells, words)]),
              *emu_core(cells, words))
    done = False
    for mname, op, fn in WORD_MUTATIONS:
        for t, w in enumerate(words):
            if w & 7 != op or done:
                continue
            w2 = fn(w)
            if w2 is None or w2 == w or not 0 < w2 < (1 << 60):
                continue
            mut = words[:t] + (w2,) + words[t + 1:]
            v, msg = emu_core(cells, mut)
            if v == "REJECT":
                core_case("core_body_word", "FAIL", cdoc + f"; body word {t}: {w:#x} -> {w2:#x} ({mname}).",
                          term_lines(flow_core_tree, [(cells, mut)]), v, msg,
                          {"old": hex(w), "new": hex(w2)})
                done = True
        if done:
            break
    assert done
    core_case("core_body_dropped_word", "FAIL", cdoc + "; last body word dropped.",
              term_lines(flow_core_tree, [(cells, words[:-1])]), *emu_core(cells, words[:-1]))
    ctrl = 2 | (3 << 3) | (cid << 7)                   # a CTRL/CORE word inside a body
    mut = (ctrl,) + words[1:]
    core_case("core_body_ctrl_word", "FAIL", cdoc + f"; first body word replaced by the CTRL word "
              f"{ctrl:#x}.", term_lines(flow_core_tree, [(cells, mut)]), *emu_core(cells, mut))
    for c2 in range(env.m):
        cl2 = tuple(sorted(set(cells[:-1]) | {c2}))
        if c2 in cells or len(cl2) != len(cells):
            continue
        v, msg = emu_core(cl2, words)
        if v == "REJECT":
            core_case("core_cell_replaced", "FAIL", cdoc + f"; cell {cells[-1]} replaced by cell {c2}.",
                      term_lines(flow_core_tree, [(cl2, words)]), v, msg)
            break
    cl2 = (cells[1], cells[0]) + cells[2:]
    core_case("core_cells_unsorted", "FAIL", cdoc + "; first two cells exchanged.",
              term_lines(flow_core_tree, [(cl2, words)]), *emu_core(cl2, words))
    # a cell record that is not a pool record: `w` of the last cell doubled
    v = cells[-1]
    rec = "⟨%s, %s,\n   %s,\n   %s,\n   %s,\n   %s, %s, %s, %s, %s⟩" % (
        box_term(env.cells[v]), nl(v), nl(pool.bitB[v]), nl(pool.row[v]), nl(pool.rowRev[v]),
        nl(2 * pool.w[v]), nl(pool.rbit[v]), nl(pool.g[0][v]), nl(pool.g[1][v]), nl(pool.g[2][v]))
    body = ["@[expose] public def bad : Cell :=", "  " + rec, "@[expose] public def c : CoreTree :="]
    lines = term_lines(flow_core_tree, [(cells, words)])
    joined = "\n".join(lines)
    assert joined.count(f"pl{v}]") == 1
    body += joined.replace(f"pl{v}]", "bad]").split("\n")
    body += [f"public theorem t : treeOK {envname} c = true :=", f"  {PROOF}"]
    emit("core_cell_record_altered", "FAIL", cdoc + f"; the record of cell {v} with its `w` field "
         f"doubled (not a pool record).", body, "n/a", "cell records exist only in the Lean text")
    # the table: stored sizes
    two = [(tuple(cores[cid][0]), tuple(cores[cid][1])), (tuple(cores[cid + 1][0]), tuple(cores[cid + 1][1]))]
    good = term_lines(flow_core_tree, two)
    assert good[0].startswith(" (.node (nat_lit 1)")
    both = [emu_core(*c2) for c2 in two]
    core_case("control_table", "PASS", f"Cores {cid}, {cid + 1} as a table with the stored left size 1.",
              good, "ACCEPT" if all(v_ == "ACCEPT" for v_, _ in both) else "REJECT", "")
    core_case("table_wrong_size", "FAIL", f"Cores {cid}, {cid + 1} as a table with the stored left size 2.",
              [good[0].replace(" (.node (nat_lit 1)", " (.node (nat_lit 2)", 1)] + good[1:], "n/a",
              "stored sizes exist only in the Lean text")

    rep = {"schema": "erdos103_n10_12_13_tamper_core_v1", "n": n, "build": build.name,
           "window": {"first_event": a, "events": b - a}, "cases": cases}
    if run:
        for c in cases:
            t0 = time.time()
            pr = subprocess.run(["lake", "env", "lean", c["file"]], cwd=REPO, capture_output=True,
                                text=True)
            out = (pr.stdout + pr.stderr).strip().split("\n")
            c["lean_rc"] = pr.returncode
            c["lean_first_line"] = out[0][:300] if out and out[0] else ""
            c["lean_seconds"] = round(time.time() - t0, 2)
            c["lean"] = "PASS" if pr.returncode == 0 else "FAIL"
            c["as_expected"] = c["lean"] == c["expect_lean"] and \
                (c["emulate"] == "n/a" or (c["emulate"] == "ACCEPT") == (c["lean"] == "PASS"))
            print(f"{c['name']:26s} emulate={c['emulate']:7s} lean={c['lean']} rc={pr.returncode} "
                  f"{c['lean_first_line'][:110]}")
        done_ = [c for c in cases if "lean" in c]
        rep["mutations_rejected_by_lean"] = sum(1 for c in done_ if c["expect_lean"] == "FAIL"
                                                and c["lean"] == "FAIL")
        rep["mutations_total"] = sum(1 for c in done_ if c["expect_lean"] == "FAIL")
        rep["controls_accepted_by_lean"] = sum(1 for c in done_ if c["expect_lean"] == "PASS"
                                               and c["lean"] == "PASS")
        rep["controls_total"] = sum(1 for c in done_ if c["expect_lean"] == "PASS")
        rep["verdict"] = "PASS" if all(c["as_expected"] for c in done_) else "FAIL"
    (HERE / "results" / f"n{n}{tag}_tamper.json").write_text(json.dumps(rep, indent=1) + "\n")
    print(json.dumps({k: v for k, v in rep.items() if k != "cases"}, indent=1))
    return 0 if rep.get("verdict", "PASS") == "PASS" else 1


# ---------------------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("env", "shards", "check", "bench", "tamper"))
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--tag", default="", help="build directory suffix, as in compile.py")
    ap.add_argument("--build", default="")
    ap.add_argument("--out", default="")
    ap.add_argument("--budget", type=int, default=1000, help="max words per segment theorem")
    ap.add_argument("--max-lines", type=int, default=9000)
    ap.add_argument("--limit-segments", type=int, default=0)
    ap.add_argument("--max-leaves", type=int, default=0,
                    help="shards: max root leaves per segment theorem (0: no cap)")
    ap.add_argument("--pieces", type=int, default=16, help="bench: number of search-only walk theorems")
    ap.add_argument("--walk-only", action="store_true", help="bench: only Defs, Walk and Fp")
    ap.add_argument("--run", action="store_true", help="tamper: also run Lean on the copies")
    ap.add_argument("--timeout", type=int, default=7200)
    ap.add_argument("--step-cost", type=float, default=1.0,
                    help="core-table mode: planning cost of one search step, in words")
    ap.add_argument("--close-cost", type=float, default=1.0,
                    help="core-table mode: planning cost of one CORE word, in words")
    args = ap.parse_args()
    signal.alarm(args.timeout)
    n = args.n
    build = Path(args.build) if args.build else HERE / "build" / f"n{n}{args.tag}"
    if args.mode == "env":
        out = Path(args.out) if args.out else REPO / "N101213VM" / f"Env{n}.lean"
        emit_env(n, build, out)
        return 0
    out = Path(args.out) if args.out else REPO / f"N{n}Replay"
    if load_env(n, build).root_sweep == 2:        # core-table mode (ISA 6.5, 6.6)
        if args.mode == "shards":
            emit_shards_core(n, build, out, args.budget, args.max_lines, f"N{n}Replay",
                             args.step_cost, args.close_cost, args.limit_segments)
            return 0
        if args.mode == "check":
            return run_check_core(n, build, out, args.tag)
        if args.mode == "bench":
            return emit_bench_core(n, build, out, f"N{n}Replay")
        return run_tamper_core(n, build, out, args.tag, args.run)
    if args.mode == "shards":
        emit_shards(n, build, out, args.budget, args.max_lines, f"N{n}Replay", args.limit_segments,
                    args.max_leaves)
        return 0
    if args.mode == "check":
        return run_check(n, build, out, args.tag)
    if args.mode == "bench":
        return emit_bench(n, build, out, f"N{n}Replay", pieces=args.pieces, walk_only=args.walk_only)
    if args.mode == "tamper":
        return run_tamper(n, build, out, args.tag, args.run)
    return 1


if __name__ == "__main__":
    sys.exit(main())
