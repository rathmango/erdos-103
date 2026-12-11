#!/usr/bin/env python3
"""lemma_log.py -- G1 side measurement (Decision 018 section 3, Debate 012 Stage-2 attack).

On the exact replay of one root tree (default: the heaviest n = 13 root), extract the
**slice-derived lemma** of every interval leaf and test every split node of the same tree
against all of them.

Lemma of an interval leaf: run the leaf's own narrowing words (the reference 5-sweep trace,
snapshot semantics of ISA 4.2) with provenance tracking; take the backward slice from the
closing word; the hypothesis H is the set of *entry* interval ends read by the sliced words
(with their entry values) and the support is the set of points owning those ends.  By
isotonicity the sliced words refute every box that is at least as tight as H on those ends
(lower ends >= H, upper ends <= H), whatever the other points do.

For every split node of the tree we test (a) its entry box and (b) its post-pass box (after
its own 5-sweep, where the reference splits) against all lemmas.

Usage (numpy is used for the exact integer comparisons only):
    uv run --no-project --python 3.13 --with numpy==2.3.3 python -B \
        gen_n10_12_13/lemma_log.py --n 13 --root 122824 [--jobs 12] [--timeout 3600]
Writes gen_n10_12_13/results/n<N>_lemma_log_root<R>.json.
"""
from __future__ import annotations

import argparse
import gzip
import json
import multiprocessing as mp
import signal
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import compile as comp  # noqa: E402
from m0index import load_index  # noqa: E402
from sweeps import sweep5  # noqa: E402


def leaf_lemma(n, entry, words):
    """Backward slice of one interval leaf.  Returns (ends, kept_words): `ends` = sorted
    entry-end indices read by the slice; `kept_words` = number of sliced words."""
    cur = entry[:]
    snap = cur
    prov = [-1] * (4 * n)        # op id that last wrote the end, -1 = entry value
    psnap = prov
    deps = []                    # per op: list of (prov, end)
    for w in words:
        d = []
        if (w & 7) == 0:
            if w & 8:
                snap = cur[:]
                psnap = prov[:]
            i = (w >> 6) & 15
            j = (w >> 10) & 15
            kind = (w >> 14) & 7
            k = w >> 17
            if kind < 4:
                ta = i << 2; pa = j << 2; io = ta + 2; jo = pa + 2
            else:
                io = i << 2; jo = j << 2; ta = io + 2; pa = jo + 2
            rule = kind & 3
            e = w & 16
            oid = len(deps)
            if rule < 2:
                if snap[io] - snap[jo + 1] > 0:
                    d.append((psnap[io], io)); d.append((psnap[jo + 1], jo + 1))
                elif snap[jo] - snap[io + 1] > 0:
                    d.append((psnap[jo], jo)); d.append((psnap[io + 1], io + 1))
                if rule == 0:
                    d.append((psnap[pa], pa))
                    if e:
                        d.append((prov[ta + 1], ta + 1))
                    else:
                        cur[ta] = snap[pa] - k
                        prov[ta] = oid
                else:
                    d.append((psnap[pa + 1], pa + 1))
                    if e:
                        d.append((prov[ta], ta))
                    else:
                        cur[ta + 1] = snap[pa + 1] + k
                        prov[ta + 1] = oid
            else:
                for t in (io, io + 1, jo, jo + 1, pa, pa + 1):
                    d.append((psnap[t], t))
                if rule == 2:
                    d.append((prov[ta + 1], ta + 1))
                    if e:
                        d.append((prov[ta], ta))
                    else:
                        cur[ta + 1] = snap[pa + 1] - k
                        prov[ta + 1] = oid
                else:
                    d.append((prov[ta], ta))
                    if e:
                        d.append((prov[ta + 1], ta + 1))
                    else:
                        cur[ta] = snap[pa] + k
                        prov[ta] = oid
        else:
            sub = (w >> 3) & 1
            i = (w >> 4) & 15
            j = (w >> 8) & 15
            io = i << 2
            jo = j << 2
            if sub == 0:
                for o in (0, 2):
                    if cur[io + o] - cur[jo + o + 1] > 0:
                        d.append((prov[io + o], io + o)); d.append((prov[jo + o + 1], jo + o + 1))
                    elif cur[jo + o] - cur[io + o + 1] > 0:
                        d.append((prov[jo + o], jo + o)); d.append((prov[io + o + 1], io + o + 1))
            else:
                for t in range(4):
                    d.append((prov[io + t], io + t))
                    d.append((prov[jo + t], jo + t))
        deps.append(d)
    kept = set()
    ends = set()
    work = [len(deps) - 1]
    while work:
        x = work.pop()
        if x in kept:
            continue
        kept.add(x)
        for p, e in deps[x]:
            if p < 0:
                ends.add(e)
            else:
                work.append(p)
    return sorted(ends), len(kept)


_G = {}


def _hits(rng):
    lo, hi = rng
    Hp = _G["Hp"]
    desc_lo = _G["leaf_pre"]
    out = []
    for t in range(lo, hi):
        res = []
        for B in (_G["entry"][t], _G["post"][t]):
            m = np.all(B[None, :] >= Hp, axis=1)
            idx = np.nonzero(m)[0]
            a, b = _G["span"][t]
            below = int(np.count_nonzero((desc_lo[idx] >= a) & (desc_lo[idx] < b)))
            res.append((int(idx.size), below))
        out.append(res)
    return lo, out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=13)
    ap.add_argument("--root", type=int, default=122824)
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--timeout", type=int, default=3600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    env = json.loads((HERE / "build" / f"n{n}" / "env.json").read_text())
    U, L, S = env["U"], env["L"], env["S"]
    U2 = U * U
    idx = load_index(n)
    words_exact, _nch, key = idx["roots"][str(args.root)]
    box = [0, 0, 0, 0, U, U, 0, 0] + key
    cert = json.loads(gzip.decompress((REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes()))
    node = cert["global_tree"]["nontrivial"][str(args.root)]
    del cert
    recs, st = comp.build_recs(n, L, U2, S, box, node)
    total_words = sum(len(r[0]) for r in recs)

    # preorder index spans (recs are in preorder): span[t] = [t, end) of the subtree of t
    end = [0] * len(recs)
    for t in range(len(recs) - 1, -1, -1):
        end[t] = end[recs[t][2]] if recs[t][1] >= 0 else t + 1

    lemmas = []
    sup_free = []
    sup_all = []
    nends = []
    kept_words = []
    leaf_words = []
    for t, r in enumerate(recs):
        if r[4] != "I":
            continue
        ends, kw = leaf_lemma(n, r[3], r[0])
        pts = {e >> 2 for e in ends}
        sup_all.append(len(pts))
        sup_free.append(len([p for p in pts if p >= 2]))
        nends.append(len(ends))
        kept_words.append(kw)
        leaf_words.append(len(r[0]))
        lemmas.append((t, ends, [r[3][e] for e in ends]))

    K = len(lemmas)
    BIG = 1 << 40
    # B' = box with upper ends negated; hit iff all(B' >= H')
    Hp = np.full((K, 4 * n), -BIG, dtype=np.int64)
    for row, (t, ends, vals) in enumerate(lemmas):
        for e, v in zip(ends, vals):
            Hp[row, e] = v if (e & 1) == 0 else -v
    sign = np.array([1 if (e & 1) == 0 else -1 for e in range(4 * n)], dtype=np.int64)
    split_ids = [t for t, r in enumerate(recs) if r[4] == "S"]
    entry = np.array([recs[t][3] for t in split_ids], dtype=np.int64) * sign
    post_boxes = []
    for t in split_ids:
        pts = sweep5(recs[t][3], n, L, U2, [])
        post_boxes.append(pts)
    post = np.array(post_boxes, dtype=np.int64) * sign
    _G.update(Hp=Hp, entry=entry, post=post, span=[(t, end[t]) for t in split_ids],
              leaf_pre=np.array([t for t, _, _ in lemmas], dtype=np.int64))
    step = 64
    ranges = [(a, min(a + step, len(split_ids))) for a in range(0, len(split_ids), step)]
    res = [None] * len(split_ids)
    ctx = mp.get_context("fork")
    with ctx.Pool(args.jobs) as pool:
        for lo, out in pool.imap_unordered(_hits, ranges):
            for off, r in enumerate(out):
                res[lo + off] = r

    def med(xs):
        s = sorted(xs)
        return s[len(s) // 2] if s else 0

    entry_nodes = sum(1 for r in res if r[0][0] > 0)
    post_nodes = sum(1 for r in res if r[1][0] > 0)
    out = {
        "schema": "erdos103_n13_lemma_log_v1",
        "n": n, "root": args.root, "exact_words_m0": words_exact, "replayed_words": total_words,
        "tree": {"nodes": len(recs), "splits": len(split_ids), "interval_leaves": K,
                 "leaf_counts": {k: v for k, v in st.items() if k.startswith("nodes_")}},
        "lemmas": {
            "count": K,
            "support_points_free": {"median": med(sup_free), "mean_x100": sum(sup_free) * 100 // K,
                                    "hist": dict(sorted(Counter(sup_free).items()))},
            "support_points_incl_anchors": {"median": med(sup_all),
                                            "hist": dict(sorted(Counter(sup_all).items()))},
            "hypothesis_ends": {"median": med(nends), "max": max(nends)},
            "sliced_words": {"median": med(kept_words), "sum": sum(kept_words)},
            "leaf_words_unsliced": {"median": med(leaf_words), "sum": sum(leaf_words)},
        },
        "split_nodes_tested": len(split_ids),
        "entry_bounds": {
            "split_nodes_with_a_hit": entry_nodes,
            "total_hits": sum(r[0][0] for r in res),
            "hits_by_lemmas_of_own_descendants": sum(r[0][1] for r in res),
        },
        "post_pass_bounds": {
            "split_nodes_with_a_hit": post_nodes,
            "share_of_split_nodes_x10000": post_nodes * 10000 // max(1, len(split_ids)),
            "total_hits": sum(r[1][0] for r in res),
            "hits_by_lemmas_of_own_descendants": sum(r[1][1] for r in res),
        },
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "results" / f"n{n}_lemma_log_root{args.root}.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
