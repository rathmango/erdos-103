#!/usr/bin/env python3
"""nogood.py -- offline measurement of the minimal-infeasible-cell-subset ("nogood") option
for the n = 13 root layer (Decision 017 item 6, Debate 011 card 2).  Measurement only: it
produces no VM program and nothing here is consumed by the gates.

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/nogood.py [--sample 10000] [--timeout 3600]

Population: the canonical 11-cliques that the certificate refutes at depth 0, i.e. the
1,133,982 canonical cliques minus the 33,660 nontrivial roots (1,001,454 killed by the
2-sweep pre-filter + 98,868 implicit interval roots = 1,100,322).

For a sampled clique C a **core** is found by deletion filtering: T := C; for each cell c of
C in increasing order, drop c when the box (anchors + raw cells of T minus c) is still
refuted by FBBT (the 5-sweep of sweeps.py iterated to emptiness, at most ROUNDS rounds of 5
sweeps).  A core is inclusion-minimal for this order and this refuter, not minimum.

Reports: core-size histogram; distinct cores (raw and modulo V4); growth when the sample is
doubled; hit rate of the V4-closed table on a disjoint held-out sample; the prefix-DFS node
count when prefixes containing a table nogood are pruned; words of one refutation per core.
"""
from __future__ import annotations

import argparse
import gzip
import json
import random
import signal
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import compile as comp  # noqa: E402
from sweeps import sweep5  # noqa: E402

ROUNDS = 6


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sample", type=int, default=10000)
    ap.add_argument("--seed", type=int, default=103)
    ap.add_argument("--timeout", type=int, default=3600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n, k = 13, 11
    U = 9 * (1 << 25)
    L = 9184044689683951
    U2 = U * U
    env = {"n": n, "k": k, "U": U, "L": L, "nx": 4, "ny": 9, "root_sweep": 1}
    pool, compat, g = comp.grid(env)
    m = len(pool)

    # canonical cliques (count rule + irreparable symmetry rule, no sweeps)
    canon: list[tuple[int, ...]] = []
    survivors: list[tuple[int, ...]] = []
    nodes_plain = 0

    def dfs(depth, cells, mask, imgs, avail, table_by_max=None, counter=None):
        nonlocal nodes_plain
        need = k - depth
        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            c = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[c]
            if nxt.bit_count() < need - 1:
                continue
            nm = mask | lsb
            ni = (imgs[0] | (1 << g[0][c]), imgs[1] | (1 << g[1][c]), imgs[2] | (1 << g[2][c]))
            below = lsb - 1
            dead = False
            for t in range(3):
                e_set = (ni[t] & ~nm) & below
                if e_set:
                    e = e_set & -e_set
                    if not ((nm & ~ni[t]) & (e - 1)):
                        dead = True
                        break
            if dead:
                continue
            if table_by_max is None:
                nodes_plain += 1
                if depth + 1 == k:
                    canon.append(cells + (c,))
                else:
                    dfs(depth + 1, cells + (c,), nm, ni, nxt)
            else:
                counter["nodes"] += 1
                hit = False
                for ng in table_by_max[c]:
                    if not (ng & ~nm):
                        hit = True
                        break
                if hit:
                    counter["pruned_prefixes"] += 1
                    counter["pruned_at_depth_%d" % (depth + 1)] += 1
                    continue
                if depth + 1 == k:
                    counter["surviving_leaves"] += 1
                    survivors.append(cells + (c,))
                else:
                    dfs(depth + 1, cells + (c,), nm, ni, nxt, table_by_max, counter)

    dfs(0, (), 0, (0, 0, 0), (1 << m) - 1)
    assert len(canon) == 1133982, len(canon)

    # nontrivial roots (as cell tuples): replay the exact root layer to index the roots
    roots, _segs, _st = comp.compile_root_layer(env, 6000)
    cert = json.loads(gzip.decompress((REPO / "proofs" / "n13_exact" / "n13_certificate.json.gz").read_bytes()))
    nontrivial = {roots[int(key)][0] for key in cert["global_tree"]["nontrivial"]}
    assert len(nontrivial) == 33660
    killed = [c for c in canon if c not in nontrivial]
    assert len(killed) == 1100322, len(killed)

    rng = random.Random(args.seed)
    perm = killed[:]
    rng.shuffle(perm)
    N = args.sample
    sample_a = perm[:N]
    sample_b = perm[N:2 * N]
    held_out = perm[2 * N:3 * N]

    stat = Counter()

    def refuted(cells) -> tuple[bool, int]:
        box = [0, 0, 0, 0, U, U, 0, 0]
        for c in cells:
            box.extend(pool[c])
        nn = 2 + len(cells)
        words = 0
        for _ in range(ROUNDS):
            ops: list[int] = []
            out = sweep5(box, nn, L, U2, ops)
            words += len(ops)
            stat["fbbt_runs"] += 1
            if out is None:
                return True, words
            if out == box:
                return False, words
            box = out
        return False, words

    def core_of(cells):
        ok, _ = refuted(cells)
        if not ok:
            stat["full_clique_not_refuted_within_rounds"] += 1
            return None
        T = list(cells)
        for c in cells:
            T2 = [x for x in T if x != c]
            if refuted(T2)[0]:
                T = T2
        return tuple(T)

    def v4_min(cells):
        best = tuple(sorted(cells))
        for t in range(3):
            img = tuple(sorted(g[t][c] for c in cells))
            if img < best:
                best = img
        return best

    def measure(sample):
        cores = []
        for cells in sample:
            cr = core_of(cells)
            if cr is not None:
                cores.append(cr)
        return cores

    cores_a = measure(sample_a)
    t_a = time.time() - t0
    cores_b = measure(sample_b)

    def summarize(cores):
        raw = set(cores)
        mod = {v4_min(c) for c in raw}
        return {"cores_found": len(cores), "distinct_raw": len(raw), "distinct_mod_V4": len(mod),
                "size_hist_over_sampled_cliques": dict(sorted(Counter(len(c) for c in cores).items())),
                "size_hist_over_distinct_mod_V4": dict(sorted(Counter(len(c) for c in mod).items()))}

    sum_a = summarize(cores_a)
    sum_ab = summarize(cores_a + cores_b)
    new_in_b = len({v4_min(c) for c in cores_b} - {v4_min(c) for c in cores_a})

    def closed_table(cores):
        tab = set()
        for c in cores:
            tab.add(sum(1 << x for x in c))
            for t in range(3):
                tab.add(sum(1 << g[t][x] for x in c))
        return tab

    def hit_rate(tab, cliques):
        hits = 0
        for cells in cliques:
            mk = sum(1 << x for x in cells)
            if any(not (ng & ~mk) for ng in tab):
                hits += 1
        return hits

    tabs = {
        "first_quarter": closed_table(cores_a[:len(cores_a) // 4]),
        "first_half": closed_table(cores_a[:len(cores_a) // 2]),
        "sample": closed_table(cores_a),
        "sample_doubled": closed_table(cores_a + cores_b),
    }
    hits = {name: {"table_masks_V4_closed": len(tab), "held_out_hits": hit_rate(tab, held_out),
                   "held_out_size": len(held_out)} for name, tab in tabs.items()}

    # prefix DFS with nogood pruning (table from the doubled sample), then CLOSURE over the
    # whole population: cores of every killed clique that survives are added (V4-closed) and
    # the DFS is repeated until no killed clique survives.
    def run_dfs(tab):
        by_max = [[] for _ in range(m)]
        for ng in tab:
            by_max[ng.bit_length() - 1].append(ng)
        survivors.clear()
        c2 = Counter()
        dfs(0, (), 0, (0, 0, 0), (1 << m) - 1, by_max, c2)
        surv_killed = [c for c in survivors if c not in nontrivial]
        return c2, surv_killed

    tab = set(tabs["sample_doubled"])
    ctr, surv_killed = run_dfs(tab)
    first = {"nodes_visited": ctr["nodes"], "pruned_prefixes": ctr["pruned_prefixes"],
             "surviving_leaves": ctr["surviving_leaves"], "surviving_killed": len(surv_killed),
             "surviving_nontrivial": ctr["surviving_leaves"] - len(surv_killed),
             "pruned_per_depth": [ctr["pruned_at_depth_%d" % d] for d in range(1, k + 1)]}
    all_cores = list(cores_a + cores_b)
    closure_rounds = []
    unrefuted: set = set()
    while True:
        todo = [c for c in surv_killed if c not in unrefuted]
        if not todo:
            break
        new_cores = []
        for cells in todo:
            cr = core_of(cells)
            if cr is None:
                unrefuted.add(cells)
            else:
                new_cores.append(cr)
        all_cores.extend(new_cores)
        tab |= closed_table(new_cores)
        ctr, surv_killed = run_dfs(tab)
        closure_rounds.append({"cores_added_from_survivors": len(new_cores), "table_masks_V4_closed": len(tab),
                               "nodes_visited": ctr["nodes"], "pruned_prefixes": ctr["pruned_prefixes"],
                               "surviving_leaves": ctr["surviving_leaves"],
                               "surviving_killed": len(surv_killed),
                               "surviving_nontrivial": ctr["surviving_leaves"] - len(surv_killed)})
        if len(closure_rounds) > 20:
            break
    final_pruned_per_depth = [ctr["pruned_at_depth_%d" % d] for d in range(1, k + 1)]

    # words of one FBBT refutation per nogood (exact 5-sweep words; anchors + core cells)
    def word_stats(masks_as_cells):
        ws, fail = [], 0
        for c in masks_as_cells:
            ok, w = refuted(c)
            if ok:
                ws.append(w)
            else:
                fail += 1
        ws.sort()
        return {"nogoods": len(ws), "not_refuted_by_this_fbbt": fail, "sum_words": sum(ws),
                "median": ws[len(ws) // 2] if ws else 0, "p90": ws[len(ws) * 9 // 10] if ws else 0,
                "max": ws[-1] if ws else 0}

    def cells_of(mask):
        return tuple(i for i in range(m) if mask >> i & 1)

    words_sample_mod = word_stats(sorted({v4_min(c) for c in cores_a + cores_b}))
    words_final_mod = word_stats(sorted({v4_min(c) for c in all_cores}))
    words_final_closed = word_stats(sorted(cells_of(x) for x in tab))
    final_mod = {v4_min(c) for c in all_cores}

    out = {
        "schema": "erdos103_n13_nogood_measurement_v1",
        "population": {"canonical_cliques": len(canon), "nontrivial_roots": len(nontrivial),
                       "killed_at_depth_0": len(killed)},
        "sample_size": N, "seed": args.seed, "refuter": f"5-sweep FBBT iterated, at most {ROUNDS} rounds",
        "sample": sum_a,
        "sample_doubled": sum_ab,
        "new_distinct_mod_V4_in_second_half": new_in_b,
        "saturates": new_in_b * 10 < sum_a["distinct_mod_V4"],
        "held_out_hit_rates": hits,
        "prefix_dfs_with_table_from_doubled_sample": first,
        "plain_dfs_nodes_no_sweep_no_nogood": nodes_plain,
        "closure_over_whole_population": {
            "rounds": closure_rounds,
            "killed_cliques_not_refuted_by_this_fbbt": len(unrefuted),
            "final_table_masks_V4_closed": len(tab),
            "final_distinct_cores_mod_V4": len(final_mod),
            "final_core_size_hist_mod_V4": dict(sorted(Counter(len(c) for c in final_mod).items())),
            "final_pruned_per_depth": final_pruned_per_depth,
            "nontrivial_roots_hit_by_table": len(nontrivial) - (ctr["surviving_leaves"] - len(surv_killed)),
        },
        "refutation_words": {
            "distinct_mod_V4_cores_of_doubled_sample": words_sample_mod,
            "distinct_mod_V4_cores_after_closure": words_final_mod,
            "V4_closed_table_after_closure": words_final_closed,
        },
        "notes": dict(stat),
        "seconds": {"first_sample": round(t_a, 1), "total": round(time.time() - t0, 1)},
    }
    (HERE / "results" / "n13_nogood.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
