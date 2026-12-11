#!/usr/bin/env python3
"""diffgate.py -- differential gate: emulator traces vs the reference verifier.

Usage (from the repository root, after compile.py and emulate.py):
    python3 -B -I gen_n10_12_13/diffgate.py --n 12 [--jobs 16] [--timeout 3600]

For every chunk of the compiled build this recomputes, with the UNMODIFIED reference
functions (`enumerate_canonical_roots_exact`, `propagate_5sweep_flat` imported read-only
from gpu_certified/phase1/verify_exact_cert.py) and the certificate JSON, the two digests of
ISA.md section 9 and compares them with what the emulator wrote (trace_<s>.txt).  The
sidecar only says where in the certificate a chunk sits; a wrong sidecar can only produce a
mismatch.  Coverage is checked by counting: every certificate node must be visited once.

Gates (all must hold):
  G1 emulator verdict ACCEPT             G5 struct digest equal for every chunk
  G2 I/C/F/L/split counts == certificate G6 box digest equal for every chunk (every node)
  G3 max depth == certificate            G7 every node of every root visited exactly once
  G4 root boxes bit-identical to the reference list (count and SHA-256)
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
import multiprocessing as mp
import os
import signal
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "refv_readonly", str(REPO / "gpu_certified" / "phase1" / "verify_exact_cert.py")
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def ser(box):
    return b"".join([v.to_bytes(5, "big", signed=True) for v in box])


_G: dict = {}


def _shard(shard_name: str):
    refv = _G["refv"]
    roots = _G["roots"]
    nt = _G["nt"]
    n = _G["n"]
    lo = _G["lo"]
    U2 = _G["U2"]
    build: Path = _G["build"]
    side = (build / f"sidecar_{shard_name}.txt").read_text().splitlines()
    trace = (build / f"trace_{shard_name}.txt").read_text().splitlines()
    res = Counter()
    if len(side) != len(trace):
        res["trace_len_mismatch"] += 1
        return shard_name, dict(res), []
    by_root: dict[int, dict[str, int]] = {}
    for ci, line in enumerate(side):
        r_s, path = line.split(" ")
        by_root.setdefault(int(r_s), {})["" if path == "-" else path] = ci
    bad = []
    for r, cmap in by_root.items():
        if "" not in cmap:
            res["root_without_chunk"] += 1
            continue
        res["roots"] += 1
        hashers = {ci: [hashlib.sha256(), hashlib.sha256(), 0, [], 0] for ci in cmap.values()}
        stack = [(roots[r], nt.get(str(r), 0), "", 0, cmap[""])]
        hashers[cmap[""]][4] = 0
        maxd = 0
        while stack:
            bs, nd, path, depth, ci = stack.pop()
            if depth > maxd:
                maxd = depth
            cj = cmap.get(path, ci)
            if cj != ci:
                hp = hashers[ci]
                hp[0].update(b"D")
                b = ser(bs)
                hp[1].update(b"N" + b + b)
                hp[3].append(depth - hp[4])
                hashers[cj][4] = depth
                ci = cj
                res["delegates"] += 1
            hc = hashers[ci]
            rel = depth - hc[4]
            if rel > hc[2]:
                hc[2] = rel
            pts = refv.propagate_5sweep_flat(bs, n, lo, U2)
            res["nodes"] += 1
            if type(nd) is int:
                if pts is not None:
                    res["ref_interval_not_empty"] += 1
                hc[0].update(b"I")
                hc[1].update(b"N" + ser(bs))
                res["I"] += 1
                continue
            head = nd[0]
            hc[1].update(b"N" + ser(bs) + ser(pts))
            if head == "C":
                hc[0].update(b"C" + bytes((nd[1],)) + nd[2].to_bytes(4, "big", signed=True)
                             + nd[3].to_bytes(4, "big", signed=True))
                res["C"] += 1
            elif head == "F":
                hc[0].update(b"F" + bytes((len(nd[1]),)) + b"".join(
                    c.to_bytes(2, "big") + w.to_bytes(4, "big") for c, w in nd[1]))
                res["F"] += 1
            elif head == "L":
                hc[0].update(b"L" + bytes(nd[1]) + bytes(nd[2]))
                res["L"] += 1
            else:
                idx, axis, cut = nd[0], nd[1], nd[2]
                hc[0].update(b"S" + bytes((idx, axis)) + cut.to_bytes(8, "big", signed=True))
                res["S"] += 1
                off = (idx << 2) + (axis << 1)
                lbs = pts[:]
                rbs = pts[:]
                lbs[off + 1] = cut
                rbs[off] = cut
                stack.append((rbs, nd[4], path + "R", depth + 1, ci))
                stack.append((lbs, nd[3], path + "L", depth + 1, ci))
        if maxd > res["max_depth"]:
            res["max_depth"] = maxd
        for ci, (h_s, h_b, mrel, dd, _base) in hashers.items():
            exp = f"{h_s.hexdigest()} {h_b.hexdigest()} {mrel} {' '.join(map(str, dd))}".rstrip()
            got = trace[ci].rstrip()
            res["chunks"] += 1
            e_s, e_b = exp.split(" ")[:2]
            g = got.split(" ")
            if g[0] != e_s:
                res["struct_mismatch"] += 1
            if len(g) < 2 or g[1] != e_b:
                res["box_mismatch"] += 1
            if exp.split(" ")[2:] != g[2:]:
                res["depth_mismatch"] += 1
            if got != exp and len(bad) < 5:
                bad.append((shard_name, ci, r))
    res["sidecar_chunks"] = len(side)
    return shard_name, dict(res), bad


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--build", default="")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--tag", default="", help="'_sliced' for a build made with compile.py --slice")
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    build = Path(args.build) if args.build else HERE / "build" / f"n{n}{args.tag}"
    sliced = args.tag == "_sliced"
    refv = load_reference()
    cert = refv.strict_json_loads(gzip.decompress(
        (REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes()))
    hdr = refv.verify_header_and_frames(cert)
    tot_cliques, canon, roots = refv.enumerate_canonical_roots_exact(hdr)
    gt = cert["global_tree"]
    emu = json.loads((HERE / "results" / f"n{n}{args.tag}_emulate.json").read_text())

    h = hashlib.sha256()
    ref_bytes = bytearray()
    for b in roots:
        s = ser(b)
        h.update(s)
        ref_bytes += s
    ref_roots_sha = h.hexdigest()
    emu_bytes = (build / "roots.bin").read_bytes()

    _G.update(refv=refv, roots=roots, nt=gt["nontrivial"], n=n, lo=hdr["L_n"], U2=hdr["U2"], build=build)
    names = sorted(p.name[len("chunks_"):-len(".bin")] for p in build.glob("chunks_*.bin"))
    tot = Counter()
    bad = []
    ctx = mp.get_context("fork")
    with ctx.Pool(args.jobs) as pool:
        for name, res, b in pool.imap_unordered(_shard, names):
            for key, v in res.items():
                if key == "max_depth":
                    tot[key] = max(tot[key], v)
                else:
                    tot[key] += v
            bad.extend(b)

    counts = gt["counts"]
    et = emu["tree"]
    nodes_expected = gt["total_leaves"] + counts["split"]
    gates = {
        "G1_emulator_accept": emu["verdict"] == "ACCEPT",
        "G2_counts": (
            et.get("nodes_I", 0) == counts["interval"] == tot["I"]
            and et.get("nodes_C", 0) == counts["cone"] == tot["C"]
            and et.get("nodes_F", 0) == counts["dual"] == tot["F"]
            and et.get("nodes_L", 0) == counts["local"] == tot["L"]
            and et.get("nodes_S", 0) == counts["split"] == tot["S"]
            and emu["leaves"] == gt["total_leaves"]
            and emu["leaves_eq_roots_plus_splits"]
        ),
        "G3_depth": emu["max_depth"] == gt["depth"] == tot["max_depth"],
        "G4_root_boxes_bit_identical": (
            emu["root_layer"]["roots"] == len(roots) == gt["roots"]
            and emu["root_layer"]["roots_sha256"] == ref_roots_sha
            and bytes(ref_bytes) == emu_bytes
        ),
        "G5_struct_digests": tot["struct_mismatch"] == 0 and tot["trace_len_mismatch"] == 0,
        # sliced builds leave unread interval ends wider on purpose: box digests are not gated
        "G6_box_digests_all_nodes": (True if sliced else tot["box_mismatch"] == 0) and tot["depth_mismatch"] == 0,
        "G7_coverage": (
            tot["nodes"] == nodes_expected
            and tot["roots"] == len(roots)
            and tot["root_without_chunk"] == 0
            and tot["chunks"] == tot["sidecar_chunks"] == et.get("chunks", -1)
            and tot["ref_interval_not_empty"] == 0
        ),
    }
    out = {
        "schema": "erdos103_n10_12_13_diffgate_v1",
        "n": n,
        "mode": "sliced (G6 box equality not applicable; boxes are supersets by design)" if sliced else "exact",
        "verdict": "PASS" if all(gates.values()) else "FAIL",
        "gates": gates,
        "reference": {
            "total_cliques": tot_cliques, "v4_canonical_cliques": canon, "roots": len(roots),
            "roots_sha256": ref_roots_sha, "counts": counts, "depth": gt["depth"],
            "total_leaves": gt["total_leaves"],
        },
        "compared": {
            "roots": tot["roots"], "chunks": tot["chunks"], "nodes": tot["nodes"],
            "nodes_with_box_equality": 0 if sliced else tot["nodes"] - tot["box_mismatch"], "delegates": tot["delegates"],
            "struct_mismatch": tot["struct_mismatch"], "box_mismatch": tot["box_mismatch"],
            "depth_mismatch": tot["depth_mismatch"],
            "leaf_type_counts_ref_replay": {t: tot[t] for t in "ICFLS"},
            "first_mismatches": bad[:10],
        },
        "emulator": {"roots_sha256": emu["root_layer"]["roots_sha256"], "max_depth": emu["max_depth"],
                     "total_words": emu["total_words"]},
        "seconds": round(time.time() - t0, 1),
    }
    (HERE / "results" / f"n{n}{args.tag}_diffgate.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))
    return 0 if out["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
