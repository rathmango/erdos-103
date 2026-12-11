#!/usr/bin/env python3
"""coretable.py -- core-table root layer for n = 13 (Decision 018 sections 2.3-2.4).

Builds the `root_sweep = 2` root layer of ISA.md (sections 4.10, 6.5, 8.4):

  * a table of **cores**: cell subsets whose box (anchors + the cells) is refuted by
    interval / Farkas infeasibility alone, each with its own refutation program;
  * the `CTRL/CORE` word stream of the prefix walk: one word per closed prefix, naming a
    core and a V4 image index `t` with `g_t(core) inside prefix`;
  * the list of surviving canonical cliques (raw cell boxes), which need covering trees.

Pass 1 walks the deterministic prefix DFS of ISA 6.1 and grows the table online: a prefix
that no known core closes is tested (FBBT fixpoint on the prefix box, then the Farkas LP;
optionally a small split tree with interval/Farkas leaves only); a refuted prefix is shrunk
by a deletion filter and the resulting core is added with its four V4 images.  Pass 2 walks
again with the complete table and emits the words; only referenced cores are written.

SEARCH ORACLE NOTE.  numpy / HiGHS are used to find refutations.  Every core body is
re-checked here with the exact engine and afterwards by emulate.py (ISA 4.10).

Usage (from the repository root):
    uv run --no-project --python 3.13 --with highspy==1.11.0 --with numpy==2.3.3 \
        python -B gen_n10_12_13/coretable.py --n 13 --tag _core --timeout 7200
Reads   gen_n10_12_13/build/n<N>/env.json
Writes  gen_n10_12_13/build/n<N><tag>/{env.json, root.bin, cores.bin, survivors.json}
        gen_n10_12_13/results/n<N><tag>_coretable.json
"""
from __future__ import annotations

import argparse
import json
import signal
import struct
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compile as cc  # noqa: E402  (grid() only)
from regen_core import OP_CTRL, OP_FTERM, Ctx, emit_tree, fbbt, lazy_delete, tree_size, verify_tree  # noqa: E402
from regen_search import Opts, Searcher  # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=13, choices=(10, 12, 13))
    ap.add_argument("--tag", default="_core")
    ap.add_argument("--thr", type=int, default=10, help="FBBT threshold shift used for refutations")
    ap.add_argument("--lp-depth", type=int, default=2, help="first prefix depth at which the Farkas LP is tried")
    ap.add_argument("--split-nodes", type=int, default=0,
                    help="> 0: also try a split tree with at most this many nodes (interval/Farkas leaves)")
    ap.add_argument("--split-depth", type=int, default=99, help="first prefix depth at which split trees are tried")
    ap.add_argument("--body-opt", type=int, default=24,
                    help="core bodies longer than this many words are also regenerated as a small "
                         "covering tree (thr 6, splits allowed, lazy narrowing); the shorter body is kept")
    ap.add_argument("--body-nodes", type=int, default=31, help="node budget of a regenerated core body")
    ap.add_argument("--timeout", type=int, default=7200)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    env = json.loads((HERE / "build" / f"n{n}" / "env.json").read_text())
    k, U, L, S = env["k"], env["U"], env["L"], env["S"]
    U2 = U * U
    pool, compat, g = cc.grid(env)
    m = len(pool)
    if m > 30:
        raise SystemExit("pool does not fit the CORE mask field")
    sys.setrecursionlimit(10000)

    searchers: dict[int, Searcher] = {}

    def searcher(npts: int) -> Searcher:
        s = searchers.get(npts)
        if s is None:
            s = Searcher(Ctx(npts, L, U), Opts(use_cone=False, use_local=False, thr=args.thr, max_sweeps=60,
                                                 topk=1, defer_leaf=False))
            searchers[npts] = s
        return s

    def raw_box(cells):
        b = [0, 0, 0, 0, U, U, 0, 0]
        for c in cells:
            b.extend(pool[c])
        return b

    st = Counter()

    def refute(cells, allow_split):
        """Fresh refutation of the raw box of `cells`.  Returns a verified tree (Node) or None."""
        npts = len(cells) + 2
        s = searcher(npts)
        box = raw_box(cells)
        pr = s.cheap(box[:], -1)
        if pr.kind == "O" and npts - 2 >= args.lp_depth:
            pr = s.lp_close(pr)
        if pr.kind != "O":
            return s.leaf(pr)
        if allow_split and args.split_nodes:
            s.nodes = 0
            s.o.max_nodes = args.split_nodes
            try:
                root = s._build(s.lp_close(pr))
            except RuntimeError:
                return None
            finally:
                s.o.max_nodes = 0
            return root
        return None

    # --- core table -----------------------------------------------------------------------
    cores = []            # (cells tuple, words, nodes)
    core_of = {}          # cells tuple -> id
    by_max = [[] for _ in range(m)]     # max cell of an image -> [(image mask, core id, t)]

    body_searchers: dict[int, Searcher] = {}

    def regen_body(cells):
        """A covering tree for the core box built like a regenerated tree (no cone / local)."""
        npts = len(cells) + 2
        s2 = body_searchers.get(npts)
        if s2 is None:
            s2 = Searcher(Ctx(npts, L, U), Opts(use_cone=False, use_local=False, topk=1,
                                                 max_nodes=args.body_nodes))
            body_searchers[npts] = s2
        box = raw_box(cells)
        s2.nodes = 0
        s2.o.defer_leaf = True
        try:
            root = s2.build(box)
        except RuntimeError:
            return None
        s2.o.defer_leaf = False
        root = s2.optimise_leaves(root, box)
        if not verify_tree(s2.ctx, root, box):
            return None
        s2.ctx.repair = s2.repair
        lazy_delete(s2.ctx, root, box)
        s2.ctx.repair = None
        s2.polish(root, box)
        return root

    def body_words(cells, tree):
        npts = len(cells) + 2
        ctx = searcher(npts).ctx
        box = raw_box(cells)
        if not verify_tree(ctx, tree, box):
            raise SystemExit("coretable: core refutation does not verify")
        recs, _est = emit_tree(ctx, tree, box)
        words = []
        stack = [0]
        while stack:
            rec = recs[stack.pop()]
            for w in rec[0]:
                if (w & 7) == OP_FTERM:
                    code = (w >> 3) & 511
                    i, j = divmod(code >> 1, npts)
                    w = OP_FTERM | ((2 * (i * n + j) + (code & 1)) << 3) | ((w >> 12) << 12)
                words.append(w)
            if rec[1] >= 0:
                stack.append(rec[2])
                stack.append(rec[1])
        return words, recs

    def add_core(cells, tree):
        cells = tuple(cells)
        if cells in core_of:
            return core_of[cells]
        words, recs = body_words(cells, tree)
        if args.body_opt and len(words) > args.body_opt:
            st["body_regen_tried"] += 1
            alt = regen_body(cells)
            if alt is not None:
                w2, r2 = body_words(cells, alt)
                if len(w2) < len(words):
                    st["body_regen_won"] += 1
                    st["body_words_saved"] += len(words) - len(w2)
                    words, recs = w2, r2
        cid = len(cores)
        cores.append((cells, words, len(recs)))
        core_of[cells] = cid
        seen = set()
        for t in range(4):
            im = 0
            for c in cells:
                im |= 1 << (c if t == 0 else g[t - 1][c])
            if im in seen:
                continue
            seen.add(im)
            by_max[im.bit_length() - 1].append((im, cid, t))
        st["core_kind_" + ("split" if len(recs) > 1 else recs[0][4])] += 1
        return cid

    def lookup(v, mask):
        for im, cid, t in by_max[v]:
            if not im & ~mask:
                return cid, t
        return None

    # --- the walk -------------------------------------------------------------------------
    survivors = []
    closures = []         # (mask, cid, t)
    visits = Counter()
    closed_at = Counter()
    grow = [True]

    def has_child(P, mask, imgs, avail):
        """Does the walk of ISA 6.1 visit any child of P?  (A childless prefix below depth k
        needs no CORE word: the checker finds no child and emits nothing.)"""
        need = k - len(P)
        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if nxt.bit_count() < need - 1:
                continue
            nm = mask | lsb
            ni = (imgs[0] | (1 << g[0][v]), imgs[1] | (1 << g[1][v]), imgs[2] | (1 << g[2][v]))
            below = lsb - 1
            skip = False
            for t in range(3):
                E = (ni[t] & ~nm) & below
                if E:
                    e = E & -E
                    if not ((nm & ~ni[t]) & (e - 1)):
                        skip = True
                        break
            if not skip:
                return True
        return False

    def child(P, mask, imgs, avail, sbox):
        d = len(P)
        v = P[-1]
        visits[d] += 1
        if d < k and not has_child(P, mask, imgs, avail):
            st["childless_prefixes"] += 1
            return
        hit = lookup(v, mask)
        if hit is not None:
            closures.append((mask, hit[0], hit[1]))
            closed_at[d] += 1
            return
        nb = sbox
        if grow[0]:
            nb = sbox + list(pool[v])
            s = searcher(d + 2)
            closing, _tr = fbbt(nb, d + 2, L, U2, 1 << (d + 1), 60, args.thr)
            refuted = closing is not None
            if not refuted and d >= args.lp_depth:
                st["lp_tests"] += 1
                t_star, y, _x = s.lp.solve(nb)
                refuted = y is not None and t_star > s.o.min_margin
            tree = None
            if refuted or (args.split_nodes and d >= args.split_depth):
                tree = refute(P, True)
                if tree is None and refuted:
                    st["not_reproduced"] += 1
            if tree is not None:
                cells = list(P)
                for c in reversed(P[:-1]):
                    trial = [x for x in cells if x != c]
                    st["filter_tests"] += 1
                    tt = refute(trial, tree_size(tree)[0] > 1)
                    if tt is not None:
                        cells = trial
                        tree = tt
                cid = add_core(cells, tree)
                closures.append((mask, cid, 0))
                closed_at[d] += 1
                return
        if d == k:
            survivors.append(P)
            return
        descend(P, mask, imgs, avail, nb)

    def descend(P, mask, imgs, avail, sbox):
        need = k - len(P)
        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if nxt.bit_count() < need - 1:
                continue
            nm = mask | lsb
            ni = (imgs[0] | (1 << g[0][v]), imgs[1] | (1 << g[1][v]), imgs[2] | (1 << g[2][v]))
            below = lsb - 1
            skip = False
            for t in range(3):
                E = (ni[t] & ~nm) & below
                if E:
                    e = E & -E
                    if not ((nm & ~ni[t]) & (e - 1)):
                        skip = True
                        break
            if skip:
                continue
            child(P + (v,), nm, ni, nxt, sbox)

    descend((), 0, (0, 0, 0), (1 << m) - 1, [0, 0, 0, 0, U, U, 0, 0])
    t1 = time.time()
    pass1 = {"visits": sum(visits.values()), "closures": len(closures), "survivors": len(survivors),
             "cores": len(cores), "childless_prefixes": st["childless_prefixes"], "seconds": round(t1 - t0, 1)}
    print("pass 1:", pass1, dict(st), flush=True)

    # --- pass 2: final walk with the complete table ---------------------------------------
    # smaller cores first, so that the walk prefers cores that close many prefixes
    for lst in by_max:
        lst.sort(key=lambda e: (len(cores[e[1]][0]), e[1], e[2]))
    grow[0] = False
    st["childless_prefixes"] = 0
    survivors.clear()
    closures.clear()
    visits.clear()
    closed_at.clear()
    descend((), 0, (0, 0, 0), (1 << m) - 1, [])
    t2 = time.time()

    used = {}
    refs = Counter()
    words = []
    for mask, cid, t in closures:
        nid = used.setdefault(cid, len(used))
        refs[nid] += 1
        words.append(OP_CTRL | (3 << 3) | (t << 5) | (nid << 7) | (mask << 27))
    order = sorted(used, key=lambda c: used[c])
    out = HERE / "build" / f"n{n}{args.tag}"
    out.mkdir(parents=True, exist_ok=True)
    env2 = dict(env)
    env2["root_sweep"] = 2
    (out / "env.json").write_text(json.dumps(env2, indent=1) + "\n")
    with open(out / "cores.bin", "wb") as f:
        f.write(struct.pack("<I", len(order)))
        for cid in order:
            cells, cw, _nn = cores[cid]
            f.write(struct.pack("<I", len(cells)))
            f.write(struct.pack(f"<{len(cells)}I", *cells))
            f.write(struct.pack("<I", len(cw)))
            f.write(struct.pack(f"<{len(cw)}Q", *cw))
    with open(out / "root.bin", "wb") as f:
        f.write(struct.pack("<I", 1))
        f.write(struct.pack("<I", 0))
        f.write(struct.pack(f"<{4 * n}I", *([S, S, S, S, S + U, S + U, S, S] + [0] * (4 * n - 8))))
        f.write(struct.pack("<I", len(words)))
        f.write(struct.pack(f"<{len(words)}Q", *words))
    (out / "survivors.json").write_text(json.dumps([list(p) for p in survivors]))

    body_words = sum(len(cores[c][1]) for c in order)
    cell_words = sum(len(cores[c][0]) for c in order)
    size_hist = Counter(len(cores[c][0]) for c in order)
    body_hist = Counter(min(len(cores[c][1]), 100) // 5 * 5 for c in order)
    ref_sorted = sorted(refs.values(), reverse=True)
    summary = {
        "schema": "erdos103_n13_coretable_v1",
        "n": n,
        "options": {"thr": args.thr, "lp_depth": args.lp_depth, "split_nodes": args.split_nodes,
                    "split_depth": args.split_depth, "body_opt": args.body_opt, "body_nodes": args.body_nodes},
        "pass1": pass1,
        "pass1_stats": {a: b for a, b in st.items() if a != "childless_prefixes"},
        "childless_prefixes_without_word": st["childless_prefixes"],
        "cores_built": len(cores),
        "cores_referenced": len(order),
        "core_body_words": body_words,
        "core_cell_entries": cell_words,
        "core_cells_hist": {str(q): c for q, c in sorted(size_hist.items())},
        "core_body_words_hist_by_5": {str(q): c for q, c in sorted(body_hist.items())},
        "core_tree_nodes_max": max((cores[c][2] for c in order), default=0),
        "cores_with_split": sum(1 for c in order if cores[c][2] > 1),
        "closed_prefixes": len(words),
        "closed_prefixes_by_depth": [closed_at[d] for d in range(1, k + 1)],
        "closures_by_image": {str(t): c for t, c in sorted(Counter(t for _m, _c, t in closures).items())},
        "references_per_core": {"max": ref_sorted[0] if ref_sorted else 0,
                                "median": ref_sorted[len(ref_sorted) // 2] if ref_sorted else 0,
                                "top10": ref_sorted[:10]},
        "prefix_visits": sum(visits.values()),
        "prefix_visits_by_depth": [visits[d] for d in range(1, k + 1)],
        "surviving_roots": len(survivors),
        "root_layer_data_words": len(words) + body_words + cell_words,
        "seconds": {"pass1": round(t1 - t0, 1), "pass2": round(t2 - t1, 1)},
    }
    res = HERE / "results"
    (res / f"n{n}{args.tag}_coretable.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
