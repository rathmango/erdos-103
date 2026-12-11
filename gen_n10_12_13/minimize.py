#!/usr/bin/env python3
"""minimize.py -- offline measurement: how short can a depth-0 interval refutation be?

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/minimize.py [--sample 2000] [--timeout 1800]

Measurement only (no VM program is produced, nothing here is consumed by the gates).

Population per size: the "trivial" roots, i.e. root-layer boxes that are not keys of
`global_tree.nontrivial` and are therefore closed by the reference 5-sweep alone
(n = 12: 73,470; n = 10: 57,216; n = 13: 98,868 post-2-sweep roots).

For a sampled root the exact replay (compile.py) spends one NARROW word per effective
interval-end update of the reference 5-sweep plus the closing word.  Here the same step list
`(i, j, kind)` is re-executed **sequentially with recomputed witnesses** (the largest valid
witness for the current box, ISA 4.2), and steps are deleted greedily (last to first, repeated
until no deletion succeeds) as long as the box is still proved empty.  The result is a
1-minimal sub-list of the reference trace: an upper bound on the shortest witnessed
refutation, and a direct measure of how far a dependency slice is from minimal.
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
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import compile as comp  # noqa: E402
from sweeps import sweep5  # noqa: E402

CONST = {
    12: (1 << 25, 133020603725856, 8, 0),
    10: (1 << 25, 145965703161741, 8, 0),
    13: (9 * (1 << 25), 9184044689683951, 9, 1),
}


def decode(words):
    """NARROW -> (i, j, kind); the closing EMPTY word is dropped (re-derived by `run`)."""
    out = []
    for w in words:
        if w & 7 == 0:
            out.append(((w >> 6) & 15, (w >> 10) & 15, (w >> 14) & 7))
    return out


def run(box0, n, L, U2, steps):
    """Sequential replay with recomputed witnesses.  Returns the number of words of the
    refutation (effective NARROW words + 1 closing EMPTY when needed) or None."""
    b = box0[:]
    used = 0
    for (i, j, kind) in steps:
        ax = (kind >> 2) << 1
        ox = 2 - ax
        rule = kind & 3
        io, jo = i << 2, j << 2
        a, bb = b[io + ax], b[io + ax + 1]
        c, d = b[jo + ax], b[jo + ax + 1]
        if rule < 2:
            g = max(b[io + ox] - b[jo + ox + 1], b[jo + ox] - b[io + ox + 1], 0)
            rem = U2 - g * g
            k = 0 if rem <= 0 else isqrt(rem - 1) + 1
            if rule == 0:
                v = c - k
                if v <= a:
                    continue
                a = v
            else:
                v = d + k
                if v >= bb:
                    continue
                bb = v
        else:
            r = max(b[io + ox + 1] - b[jo + ox], b[jo + ox + 1] - b[io + ox])
            z = L - r * r
            if z <= 0:
                continue
            k = isqrt(z)
            if rule == 2:
                if not (bb < c + k) or d - k >= bb:
                    continue
                bb = d - k
            else:
                if not (d < a + k) or c + k <= a:
                    continue
                a = c + k
        used += 1
        if a > bb:
            return used
        b[io + ax], b[io + ax + 1] = a, bb
    for i in range(1, n):
        io = i << 2
        for j in range(i):
            jo = j << 2
            gx = max(b[io] - b[jo + 1], b[jo] - b[io + 1], 0)
            gy = max(b[io + 2] - b[jo + 3], b[jo + 2] - b[io + 3], 0)
            if gx * gx + gy * gy > U2:
                return used + 1
            rx = max(b[io + 1] - b[jo], b[jo + 1] - b[io])
            ry = max(b[io + 3] - b[jo + 2], b[jo + 3] - b[io + 2])
            if rx * rx + ry * ry < L:
                return used + 1
    return None


def minimise(box0, n, L, U2, steps):
    cur = steps[:]
    best = run(box0, n, L, U2, cur)
    if best is None:
        return None, None
    progress = True
    while progress:
        progress = False
        idx = len(cur) - 1
        while idx >= 0:
            trial = cur[:idx] + cur[idx + 1:]
            r = run(box0, n, L, U2, trial)
            if r is not None:
                cur = trial
                best = r
                progress = True
            idx -= 1
    return best, cur


def pct(xs, p):
    return xs[min(len(xs) - 1, len(xs) * p // 100)]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sample", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=103)
    ap.add_argument("--timeout", type=int, default=1800)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    out = {"schema": "erdos103_n10_12_13_depth0_minimisation_v1", "sample_size": args.sample,
           "seed": args.seed, "sizes": {}}
    for n in (12, 10, 13):
        t0 = time.time()
        U, L, ny, rs = CONST[n]
        U2 = U * U
        env = {"n": n, "k": n - 2, "U": U, "L": L, "nx": 4, "ny": ny, "root_sweep": rs}
        roots, _segs, _st = comp.compile_root_layer(env, 6000)
        cert = json.loads(gzip.decompress(
            (REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes()))
        nontrivial = {int(key) for key in cert["global_tree"]["nontrivial"]}
        del cert
        trivial = [r for r in range(len(roots)) if r not in nontrivial]
        rng = random.Random(args.seed)
        sample = rng.sample(trivial, min(args.sample, len(trivial)))
        exact_w, seq_w, min_w = [], [], []
        size_hist = Counter()
        not_closed = 0
        for r in sample:
            box = roots[r][1]
            ops: list[int] = []
            res = sweep5(box, n, L, U2, ops)
            assert res is None, "trivial root not closed by the 5-sweep"
            steps = decode(ops)
            best, _kept = minimise(box, n, L, U2, steps)
            if best is None:
                not_closed += 1
                continue
            exact_w.append(len(ops))
            seq_w.append(run(box, n, L, U2, steps))
            min_w.append(best)
            size_hist[best] += 1
        exact_w.sort(); seq_w.sort(); min_w.sort()
        m = len(min_w)
        out["sizes"][str(n)] = {
            "trivial_roots_population": len(trivial), "sampled": len(sample), "minimised": m,
            "sequential_replay_did_not_close": not_closed,
            "words_exact_replay": {"mean_x1000": sum(exact_w) * 1000 // m, "p50": pct(exact_w, 50),
                                   "p90": pct(exact_w, 90), "max": exact_w[-1]},
            "words_sequential_all_steps": {"mean_x1000": sum(seq_w) * 1000 // m, "p50": pct(seq_w, 50),
                                           "p90": pct(seq_w, 90), "max": seq_w[-1]},
            "words_after_greedy_deletion": {"mean_x1000": sum(min_w) * 1000 // m, "p50": pct(min_w, 50),
                                            "p90": pct(min_w, 90), "max": min_w[-1]},
            "minimised_words_hist": dict(sorted(size_hist.items())),
            "projected_words_all_trivial_roots_exact": sum(exact_w) * len(trivial) // m,
            "projected_words_all_trivial_roots_minimised": sum(min_w) * len(trivial) // m,
            "seconds": round(time.time() - t0, 1),
        }
        print(n, json.dumps(out["sizes"][str(n)]), flush=True)
    (HERE / "results" / "depth0_minimisation.json").write_text(json.dumps(out, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
