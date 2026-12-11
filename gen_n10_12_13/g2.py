#!/usr/bin/env python3
"""g2.py -- stratified n = 13 projection for gate G2 of Decision 018 (harness, stdlib only).

    python3 -B -I gen_n10_12_13/g2.py sample --n 13 [--seed 20261211] [--timeout 1800]
        strata over the M0 exact-replay words of the roots (pre-registered):
          A  nontrivial roots at or above p99 (>= 43,007 words): all of them (census)
          B  nontrivial roots in [p90, p99) = [3,067, 43,007): 300 at random
          C  nontrivial roots below p90: 300 at random
          D  trivial roots (certificate tree = one interval leaf): 1,000 at random
        writes gen_n10_12_13/results/n<N>_g2_sample.json

    python3 -B -I gen_n10_12_13/g2.py report --n 13 --regen TAG [--name NAME]
        reads results/n<N><TAG>_regen.json (regen.py run on the sample) and writes
        results/n<N>_g2<NAME>.json: stratum-weighted totals with a 95 % interval
        (expansion estimator with finite-population correction).
"""
from __future__ import annotations

import argparse
import json
import math
import random
import signal
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import m0index  # noqa: E402

P90, P99 = 3067, 43007
CLASSES = ("narrow", "split", "fterm", "terminal", "delegate")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=("sample", "report"))
    ap.add_argument("--n", type=int, default=13)
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--regen", default="")
    ap.add_argument("--name", default="")
    ap.add_argument("--timeout", type=int, default=1800)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    n = args.n
    res = HERE / "results"
    sample_path = res / f"n{n}_g2_sample.json"
    if args.cmd == "sample":
        idx = m0index.load_index(n)
        words = {int(r): v[0] for r, v in idx["roots"].items()}
        nontriv = set(m0index.load_nontrivial(n))
        pop = {"A": [], "B": [], "C": [], "D": []}
        for r in sorted(words):
            if r not in nontriv:
                pop["D"].append(r)
            elif words[r] >= P99:
                pop["A"].append(r)
            elif words[r] >= P90:
                pop["B"].append(r)
            else:
                pop["C"].append(r)
        rng = random.Random(args.seed)
        want = {"A": len(pop["A"]), "B": 300, "C": 300, "D": 1000}
        strata = {}
        for h in "ABCD":
            roots = pop[h] if want[h] >= len(pop[h]) else sorted(rng.sample(pop[h], want[h]))
            strata[h] = {"N": len(pop[h]), "exact_words": sum(words[r] for r in pop[h]),
                         "n": len(roots), "roots": roots}
        out = {"schema": "erdos103_n13_g2_sample_v1", "n": n, "seed": args.seed, "p90": P90, "p99": P99,
               "exact_tree_words_total": sum(words.values()), "strata": strata}
        sample_path.write_text(json.dumps(out) + "\n")
        for h in "ABCD":
            print(h, "N =", strata[h]["N"], "n =", strata[h]["n"], "exact words =", strata[h]["exact_words"])
        return 0

    sample = json.loads(sample_path.read_text())
    regen = json.loads((res / f"n{n}{args.regen}_regen.json").read_text())
    by_m0 = {v["m0_root"]: v for v in regen["roots"].values()}
    closed = set(regen.get("roots_closed_by_core") or [])
    total = 0.0
    var = 0.0
    cls_total = {c: 0.0 for c in CLASSES}
    rows = {}
    for h, sv in sample["strata"].items():
        ys = []
        cl = {c: 0 for c in CLASSES}
        nclosed = 0
        for r in sv["roots"]:
            if r in closed:
                ys.append(0)
                nclosed += 1
            else:
                st = by_m0[r]
                ys.append(st["words"])
                for c in CLASSES:
                    cl[c] += st["classes"].get(c, 0)
        N, nh = sv["N"], len(ys)
        mean = sum(ys) / nh
        s2 = sum((y - mean) ** 2 for y in ys) / (nh - 1) if nh > 1 else 0.0
        th = N * mean
        vh = N * N * s2 / nh * (1 - nh / N) if nh < N else 0.0
        total += th
        var += vh
        for c in CLASSES:
            cls_total[c] += N * cl[c] / nh
        rows[h] = {"N": N, "n": nh, "closed_by_core_in_sample": nclosed, "sample_words": sum(ys),
                   "mean": round(mean, 3), "sd": round(math.sqrt(s2), 3), "max": max(ys),
                   "stratum_total": round(th), "stratum_se": round(math.sqrt(vh)),
                   "exact_words_stratum": sv["exact_words"],
                   "classes_estimate": {c: round(N * cl[c] / nh) for c in CLASSES}}
    se = math.sqrt(var)
    out = {
        "schema": "erdos103_n13_g2_report_v1", "n": n, "regen_tag": args.regen, "arm": regen["arm"],
        "input": regen["input"], "core_tag": regen.get("core_tag"), "options": regen["options"],
        "sample_seed": sample["seed"],
        "tree_words_estimate": round(total), "se": round(se),
        "ci95": [round(total - 1.96 * se), round(total + 1.96 * se)],
        "classes_estimate": {c: round(v) for c, v in cls_total.items()},
        "exact_tree_words_total": sample["exact_tree_words_total"],
        "strata": rows,
        "regen_seconds": regen["seconds"],
    }
    (res / f"n{n}_g2{args.name}.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
