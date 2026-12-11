#!/usr/bin/env python3
"""regen.py -- Lean-cost-aware regeneration of covering trees (Decision 018, Milestone M0b).

From a root box, build a covering tree whose every terminal is an existing ISA leaf op
(`NARROW`/`EMPTY` interval closure, `SPLIT`, `FTERM`+`FFIN`, `CONE`, `LOCAL`, `DELEGATE`),
with far fewer words than the exact replay of the certificate tree.

Arms (all emit ISA programs for emulate.py; `--arm`):
  exact     the M0 exact-replay chunks of the selected roots, copied unchanged (baseline)
  collapse  terminal-first collapse alone: new tree structure (FBBT to fixpoint, Farkas LP,
            cone, local; split only on failure; subtree portfolio), every FBBT step emitted,
            first certificate found, no deletion
  delete    lazy narrowing alone: the certificate's own tree and terminals; narrowing steps
            executed sequentially with recomputed largest witnesses and deleted bottom-up
            whenever every descendant terminal still closes
  both      collapse, then leaf optimisation, lazy narrowing with terminal repair, and
            Farkas-term sparsification

`--guide` (both arm, `--input m0`): certificate-guided fallback.  The free search is given
the node count of the certificate's own tree for that root as its budget; if it needs more,
the certificate tree (as in the delete arm) becomes the skeleton and the search only
replaces subtrees that it can close with fewer nodes.  The result therefore never has more
nodes than the certificate tree.  (Needed for the two heaviest n = 10 roots, where the
free search is far worse than the certificate.)

Inputs (`--input`):
  m0        the root boxes of the M0 build (n = 13: after the reference's root sweeps;
            n = 10: raw cell boxes); root layer = the M0 root layer, root index = M0 index
  core      raw cell boxes of the cliques that survive the core table `--core-tag`
            (coretable.py); `--roots` still names M0 root indices, which are mapped to the
            survivor list by their cells (an M0 root closed by a core costs 0 tree words)

SEARCH ORACLE NOTE.  numpy and HiGHS only propose; everything emitted is exact integer
data that regen_core.py re-checks before emission and emulate.py checks afterwards.

Usage (from the repository root):
    uv run --no-project --python 3.13 --with highspy==1.11.0 --with numpy==2.3.3 \
        python -B gen_n10_12_13/regen.py --n 13 --arm both --roots idx:122824 --tag _g1_both --timeout 7200
Writes  gen_n10_12_13/build/n<N><tag>/{env.json, root.bin[, cores.bin], chunks_*.bin,
                                        sidecar_*.txt, subset.json}
        gen_n10_12_13/results/n<N><tag>_regen.json
"""
from __future__ import annotations

import argparse
import gzip
import json
import multiprocessing as mp
import os
import shutil
import signal
import struct
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import m0index  # noqa: E402
from regen_core import (CONE_OFF, Ctx, Node, apply_steps, chunk_recs, cone_ok, emit_tree, farkas_ok,  # noqa: E402
                        lazy_delete, tree_size, verify_tree)

SHARDS = 64

# Search settings of the subtree portfolio (regen_search.Searcher.improve): the base search
# uses the cheap FBBT-shrink score only (topk = 1); alternatives add an LP lookahead.
VARIANTS = [
    dict(topk=9, score="pow", pw=1.5),
    dict(topk=6, score="prod"),
    dict(topk=6, score="pow", pw=1.5),
    dict(topk=1, thr=5),
    dict(topk=4, score="prod"),
    dict(topk=1, thr=7),
]


def classify(words, c: Counter) -> None:
    """Word classes used in every report: narrowing / split / Farkas-term / terminal / delegate."""
    for w in words:
        op = w & 7
        if op == 0:
            c["terminal" if w & 16 else "narrow"] += 1
        elif op == 1:
            c["split"] += 1
        elif op == 2:
            c["delegate"] += 1
        elif op == 4:
            c["fterm"] += 1
        else:
            c["terminal"] += 1


# ---------------------------------------------------------------------------------------
# Workers
# ---------------------------------------------------------------------------------------

_G: dict = {}


def _init(cfg):
    _G["cfg"] = cfg
    env = cfg["env"]
    S = env["S"]
    T = [[[[[e[0] - S, e[1] - S, e[2] - S, e[3] - S] for e in tab] for tab in row] for row in fr["T"]]
         for fr in env["frames"]]
    ctx = Ctx(env["n"], env["L"], env["U"], T)
    _G["ctx"] = ctx
    if cfg["arm"] in ("both", "collapse", "delete"):
        from regen_search import Opts, Searcher
        _G["searcher"] = Searcher(ctx, Opts(topk=1, defer_leaf=True, **cfg["opts"]))


def build_structure(s, box, cfg):
    s.nodes = 0
    s.o.defer_leaf = True
    root = s.build(box)
    reps = []
    for lo, hi in cfg["scales"]:
        root, rep = s.improve(root, box, VARIANTS[:cfg["nv"]], lo, hi)
        reps.append(rep)
    return root, reps


def recs_to_tree(recs, k, S):
    """Certificate tree (compile.build_recs output) -> Node tree with step identities."""
    nodes = [None] * len(recs)
    for idx in range(len(recs) - 1, -1, -1):
        words, left, right, _entry, typ, _res, _nn = recs[idx]
        steps = [(((w >> 6) & 15) << 7) | (((w >> 10) & 15) << 3) | ((w >> 14) & 7) for w in words if (w & 7) == 0]
        last = words[-1]
        if typ == "S":
            nd = Node(steps, "S", ((last >> 3) & 15, (last >> 7) & 1, (last >> 8) - S), nodes[left], nodes[right])
        elif typ == "I":
            nd = Node(steps, "I", None)
        elif typ == "F":
            nd = Node(steps, "F", [((w >> 3) & 511, w >> 12) for w in words if (w & 7) == 4])
        elif typ == "C":
            nd = Node(steps, "C", ((last >> 3) & 1, ((last >> 12) & 0x3FFFFF) - CONE_OFF, (last >> 34) - CONE_OFF))
        else:
            nd = Node(steps, "L", ((last >> 3) & 7, (last >> 6) & 1, (last >> 7) & 1,
                                   [(last >> (8 + 4 * t)) & 15 for t in range(k)]))
        nodes[idx] = nd
    return nodes[0]


def fix_sequential(ctx, s, root, box, info):
    """The certificate words use snapshot semantics; executed sequentially with the largest
    witnesses every box is contained in the certificate's box.  Repair the two things that
    containment does not preserve: a cut that is no longer strictly inside (splice the
    surviving child) and a Farkas / cone terminal that fails on the smaller box (re-optimise)."""
    holder = Node([], "S", None, root, None)
    stack = [(root, box, holder, 0)]
    while stack:
        node, b_in, parent, side = stack.pop()
        while True:
            b = b_in[:]
            emptied = apply_steps(b, node.steps, ctx.L, ctx.U2) >= 0
            if emptied or node.kind != "S":
                break
            p, ax, cut = node.data
            off = (p << 2) + (ax << 1)
            if b[off] < cut < b[off + 1]:
                break
            keep = node.right if cut <= b[off] else node.left
            info["spliced"] += 1
            node = Node(node.steps + keep.steps, keep.kind, keep.data, keep.left, keep.right)
            if side == 0:
                parent.left = node
            else:
                parent.right = node
        if emptied:
            continue
        if node.kind == "S":
            p, ax, cut = node.data
            off = (p << 2) + (ax << 1)
            rb = b[:]
            rb[off] = cut
            b[off + 1] = cut
            stack.append((node.right, rb, node, 1))
            stack.append((node.left, b, node, 0))
        elif node.kind == "F":
            if not farkas_ok(b, ctx.n, node.data, ctx.L, ctx.U2):
                new = s.repair(node, b)
                if new is None:
                    raise SystemExit("delete arm: Farkas leaf cannot be repaired on the sequential box")
                node.data = new
                info["repaired_F"] += 1
        elif node.kind == "C":
            a, hx, hy = node.data
            if not cone_ok(b, ctx.n, a, hx, hy, ctx.U, ctx.U2):
                new = s.repair(node, b)
                if new is None:
                    raise SystemExit("delete arm: cone leaf cannot be repaired on the sequential box")
                node.data = new
                info["repaired_C"] += 1
    return holder.left


def certificate_tree(ctx, s, cfg, r, box, aux, info):
    """The certificate's tree for this root as a sequentially valid Node tree."""
    import compile as cc
    env = cfg["env"]
    recs, _st = cc.build_recs(env["n"], env["L"], env["U2"], env["S"], box, aux)
    info["certificate_nodes"] = len(recs)
    root = recs_to_tree(recs, env["k"], env["S"])
    del recs
    root = fix_sequential(ctx, s, root, box, info)
    if not verify_tree(ctx, root, box):
        raise SystemExit(f"root {r}: the certificate tree does not verify sequentially")
    return root


def _work(task):
    r, box, aux = task
    cfg = _G["cfg"]
    ctx = _G["ctx"]
    arm = cfg["arm"]
    t0 = time.time()
    info = Counter()
    s = _G["searcher"]
    for key in list(s.stat):
        s.stat[key] = 0
    ctx.repair = None
    if arm == "delete":
        root = certificate_tree(ctx, s, cfg, r, box, aux, info)
        info["steps_before"] = tree_size(root)[2]
        info["deleted"] = lazy_delete(ctx, root, box)
    else:
        root = None
        if cfg.get("guide"):
            skeleton = certificate_tree(ctx, s, cfg, r, box, aux, info)
            s.o.max_nodes = info["certificate_nodes"]
            try:
                root, reps = build_structure(s, box, cfg)
            except RuntimeError:
                # the free search needs more nodes than the certificate: keep the certificate
                # tree and let the search replace only the subtrees it closes with fewer nodes
                info["guided"] = 1
                root = skeleton
                reps = []
                for lo, hi in cfg["scales"] + [(512, 4096)]:
                    root, rep = s.improve(root, box, [dict(topk=1)] + VARIANTS[:2], lo, hi)
                    reps.append(rep)
            finally:
                s.o.max_nodes = 0
            del skeleton
        else:
            root, reps = build_structure(s, box, cfg)
        info["portfolio_replaced"] = sum(reps)
        if arm == "both":
            s.o.defer_leaf = False
            root = s.optimise_leaves(root, box)
            if not verify_tree(ctx, root, box):
                raise SystemExit(f"both arm: root {r} does not verify after leaf optimisation")
            if cfg["repair"]:
                ctx.repair = s.repair
            info["deleted"] = lazy_delete(ctx, root, box)
            ctx.repair = None
            info["sparsified_terms"] = s.polish(root, box)
    if not verify_tree(ctx, root, box):
        raise SystemExit(f"{arm} arm: root {r} does not verify before emission")
    recs, st = emit_tree(ctx, root, box)
    chunks = chunk_recs(recs, cfg["budget"])
    cls = Counter()
    for _path, _key, _deps, words in chunks:
        classify(words, cls)
    nar = Counter()
    for rec in recs:
        nar[rec[4]] += rec[6]
    stat = {
        "words": sum(len(c[3]) for c in chunks),
        "classes": dict(cls),
        "nodes": {t: st["nodes_" + t] for t in "SIFCL"},
        "narrow_by_node_type": dict(nar),
        "max_depth": st["max_depth"],
        "chunks": len(chunks),
        "seconds": round(time.time() - t0, 2),
        "search": {k2: v for k2, v in s.stat.items() if v},
        "info": dict(info),
    }
    S = cfg["env"]["S"]
    out = [(path, [v + S for v in key[8:]], [[v + S for v in d[8:]] for d in deps], words)
           for path, key, deps, words in chunks]
    return r, out, stat


# ---------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------

def parse_roots(spec: str, universe):
    if spec == "all":
        return list(universe)
    if spec.startswith("idx:"):
        return [int(x) for x in spec[4:].split(",")]
    if spec.startswith("file:"):
        d = json.loads(Path(spec[5:]).read_text())
        if isinstance(d, dict):
            out = []
            for v in d["strata"].values():
                out.extend(v["roots"])
            return out
        return [int(x) for x in d]
    raise SystemExit("bad --roots")


def m0_chunks_of(n, wanted):
    """Exact-replay chunks of the wanted roots: {root: [(path, key, deps, words)]}."""
    build = HERE / "build" / f"n{n}"
    env = json.loads((build / "env.json").read_text())
    kl = 4 * env["k"]
    out = {r: [] for r in wanted}
    for cpath in sorted(build.glob("chunks_*.bin")):
        side = (build / cpath.name.replace("chunks_", "sidecar_").replace(".bin", ".txt")).read_text().split("\n")
        data = cpath.read_bytes()
        pos = 0
        ci = 0
        while pos < len(data):
            nw, nd = struct.unpack_from("<II", data, pos)
            r_s, path = side[ci].split(" ")
            ci += 1
            r = int(r_s)
            if r in out:
                p2 = pos + 8
                key = list(struct.unpack_from(f"<{kl}I", data, p2))
                p2 += 4 * kl
                deps = []
                for _ in range(nd):
                    deps.append(list(struct.unpack_from(f"<{kl}I", data, p2)))
                    p2 += 4 * kl
                words = list(struct.unpack_from(f"<{nw}Q", data, p2))
                out[r].append(("" if path == "-" else path, key, deps, words))
            pos += 8 + 4 * kl * (1 + nd) + 8 * nw
    return out


COMPACT_COLUMNS = ["root", "exact_words", "words", "narrow", "split", "fterm", "terminal", "delegate",
                   "nodes_S", "nodes_I", "nodes_F", "nodes_C", "nodes_L", "max_depth", "seconds", "guided"]


def compact(summary: dict, limit: int = 5000) -> None:
    """Runs over more than `limit` roots store one row per root instead of one dict per root."""
    roots = summary.get("roots")
    if roots is None or len(roots) <= limit:
        return
    rows = []
    for r, v in sorted(roots.items(), key=lambda kv: int(kv[0])):
        c, nd = v["classes"], v["nodes"]
        rows.append([int(r), v["exact_words"], v["words"], c.get("narrow", 0), c.get("split", 0), c.get("fterm", 0),
                     c.get("terminal", 0), c.get("delegate", 0), nd.get("S", 0), nd.get("I", 0), nd.get("F", 0),
                     nd.get("C", 0), nd.get("L", 0), v.get("max_depth", 0), v["seconds"],
                     v.get("info", {}).get("guided", 0)])
    del summary["roots"]
    summary["roots_compact"] = {"columns": COMPACT_COLUMNS, "rows": rows}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--arm", required=True, choices=("exact", "collapse", "delete", "both"))
    ap.add_argument("--input", default="m0", choices=("m0", "core"))
    ap.add_argument("--core-tag", default="_core")
    ap.add_argument("--roots", required=True, help="all | idx:a,b,... | file:PATH (JSON list or g2 sample)")
    ap.add_argument("--tag", required=True)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--timeout", type=int, default=7200)
    ap.add_argument("--budget", type=int, default=6000, help="max words per tree chunk")
    ap.add_argument("--scales", default="4-64,64-512", help="portfolio subtree-size windows (nodes)")
    ap.add_argument("--nv", type=int, default=4, help="portfolio variants per subtree")
    ap.add_argument("--no-repair", action="store_true", help="both arm: no terminal re-optimisation during deletion")
    ap.add_argument("--guide", action="store_true",
                    help="both arm, input m0: certificate-guided fallback when the free search needs more "
                         "nodes than the certificate tree")
    ap.add_argument("--opt", action="append", default=[], help="search option key=value (regen_search.Opts)")
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    src = HERE / "build" / (f"n{n}" if args.input == "m0" else f"n{n}{args.core_tag}")
    env = json.loads((src / "env.json").read_text())
    S, U = env["S"], env["U"]
    idx = m0index.load_index(n)
    m0_words = {int(r): v[0] for r, v in idx["roots"].items()}
    wanted = parse_roots(args.roots, sorted(m0_words))
    opts = {}
    for kv in args.opt:
        key, val = kv.split("=")
        opts[key] = float(val) if "." in val else int(val)
    scales = [tuple(int(x) for x in a.split("-")) for a in args.scales.split(",") if a]

    # --- tasks: (emulator root index, signed box, aux) ---
    tasks = []
    closed_by_core = []
    root_of = {}                      # emulator root index -> M0 root index
    if args.input == "m0":
        nt = None
        if args.arm == "delete" or args.guide:
            if args.arm not in ("delete", "both"):
                raise SystemExit("--guide needs --arm both")
            import compile as cc
            refv = cc.load_reference()
            cert = refv.strict_json_loads(gzip.decompress(
                (REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes()))
            nt = cert["global_tree"]["nontrivial"]
        for r in wanted:
            box = [0, 0, 0, 0, U, U, 0, 0] + idx["roots"][str(r)][2]
            tasks.append((r, box, nt.get(str(r), 0) if nt is not None else None))
            root_of[r] = r
    else:
        if args.arm in ("exact", "delete") or args.guide:
            raise SystemExit("--input core supports the collapse and both arms only (no --guide)")
        import compile as cc
        pool, _compat, _g = cc.grid(env)
        surv = json.loads((src / "survivors.json").read_text())
        pos = {tuple(c): i for i, c in enumerate(surv)}
        cells = m0index.load_cells(n)
        for r in wanted:
            si = pos.get(tuple(cells[r]))
            if si is None:
                closed_by_core.append(r)
                continue
            box = [0, 0, 0, 0, U, U, 0, 0]
            for c in cells[r]:
                box.extend(pool[c])
            tasks.append((si, box, None))
            root_of[si] = r
    tasks.sort(key=lambda t: -m0_words.get(root_of[t[0]], 0))

    out = HERE / "build" / f"n{n}{args.tag}"
    out.mkdir(parents=True, exist_ok=True)
    for old in list(out.glob("chunks_*.bin")) + list(out.glob("sidecar_*.txt")) + list(out.glob("trace_*.txt")):
        old.unlink()
    for name in ("env.json", "root.bin", "cores.bin"):
        if (src / name).exists():
            shutil.copyfile(src / name, out / name)
    (out / "subset.json").write_text(json.dumps(sorted(t[0] for t in tasks)))

    kl = 4 * env["k"]
    fb = [open(out / f"chunks_{sh:03d}.bin", "wb") for sh in range(SHARDS)]
    fs = [open(out / f"sidecar_{sh:03d}.txt", "w") for sh in range(SHARDS)]
    per_root = {}
    totals = Counter()

    def store(r, chunks, stat):
        sh = r % SHARDS
        for path, key, deps, words in chunks:
            fb[sh].write(struct.pack("<II", len(words), len(deps)))
            fb[sh].write(struct.pack(f"<{kl}I", *key))
            for d in deps:
                fb[sh].write(struct.pack(f"<{kl}I", *d))
            fb[sh].write(struct.pack(f"<{len(words)}Q", *words))
            fs[sh].write(f"{r} {path or '-'}\n")
        stat["m0_root"] = root_of[r]
        stat["exact_words"] = m0_words.get(root_of[r], 0)
        per_root[str(r)] = stat
        totals["words"] += stat["words"]
        totals["chunks"] += stat["chunks"]
        for key2, v in stat["classes"].items():
            totals[key2] += v
        for key2, v in stat["nodes"].items():
            totals["nodes_" + key2] += v
        if stat.get("info", {}).get("guided"):
            totals["guided_roots"] += 1

    if args.arm == "exact":
        got = m0_chunks_of(n, {t[0] for t in tasks})
        for r, _box, _aux in tasks:
            cls = Counter()
            for _p, _k, _d, words in got[r]:
                classify(words, cls)
            store(r, got[r], {"words": sum(len(c[3]) for c in got[r]), "classes": dict(cls), "nodes": {},
                              "chunks": len(got[r]), "seconds": 0.0})
    else:
        cfg = {"env": env, "arm": args.arm, "opts": opts, "scales": scales, "nv": args.nv,
               "budget": args.budget, "repair": not args.no_repair, "guide": args.guide}
        ctx = mp.get_context("fork")
        done = 0
        with ctx.Pool(min(args.jobs, max(1, len(tasks))), initializer=_init, initargs=(cfg,)) as pool:
            for r, chunks, stat in pool.imap_unordered(_work, tasks, chunksize=1):
                store(r, chunks, stat)
                done += 1
                if done % 200 == 0 or stat["seconds"] > 120:
                    print(f"[{time.time() - t0:8.1f}s] {done}/{len(tasks)} roots, last root {r} "
                          f"({stat['words']} words, {stat['seconds']} s), total {totals['words']} words", flush=True)
    for f in fb + fs:
        f.close()

    summary = {
        "schema": "erdos103_n10_12_13_regen_v1",
        "n": n, "arm": args.arm, "input": args.input, "tag": args.tag,
        "core_tag": args.core_tag if args.input == "core" else None,
        "options": {"opts": opts, "scales": scales, "nv": args.nv, "variants": VARIANTS[:args.nv],
                    "budget": args.budget, "repair": not args.no_repair, "guide": args.guide},
        "roots_requested": len(wanted),
        "roots_regenerated": len(tasks),
        "roots_closed_by_core": closed_by_core,
        "totals": dict(totals),
        "exact_words_of_regenerated_roots": sum(m0_words.get(root_of[t[0]], 0) for t in tasks),
        "seconds": round(time.time() - t0, 1),
        "roots": per_root,
    }
    compact(summary)
    (HERE / "results" / f"n{n}{args.tag}_regen.json").write_text(json.dumps(summary) + "\n")
    short = {k2: v for k2, v in summary.items() if k2 not in ("roots", "roots_compact", "roots_closed_by_core")}
    short["roots_closed_by_core"] = len(closed_by_core)
    print(json.dumps(short, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
