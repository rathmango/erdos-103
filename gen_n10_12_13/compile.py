#!/usr/bin/env python3
"""compile.py -- Spec 008 certificate JSON -> witness-carrying VM programs (ISA.md).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/compile.py --n 12 [--budget 6000] [--jobs 16] [--timeout 3600]

`--slice` writes the dependency-closed slice of the tree programs (see `slice_recs`) to
build/n<N>_sliced/ instead; the root layer is always exact.

Outputs under gen_n10_12_13/build/n<N>/ (not committed):
    env.json              VM constants (ISA.md section 2): shift, cells, frame tables
    root.bin              root-layer segments (ISA.md section 6 / 8.2)
    chunks_<s>.bin        tree chunks, shard s (ISA.md section 8.1)
    sidecar_<s>.txt       harness-only: "<root_idx> <path>" per chunk, same order
and a small summary gen_n10_12_13/results/n<N>_compile_stats.json (committed).

The reference verifier is imported read-only for exactly two things: strict JSON loading
and `verify_header_and_frames` (the rational frame enclosures needed for the LOCAL table).
All sweeps and the root enumeration are re-implemented here (sweeps.py) with witness
recording; equality with the reference is established by the differential gate
(emulate.py + ref_trace.py), not assumed.

Exact integers / fractions only.  No floats in any decision path.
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
import struct
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import sweeps  # noqa: E402
from sweeps import (  # noqa: E402
    OP_CONE, OP_DELEGATE, OP_FFIN, OP_FTERM, OP_LOCAL, OP_SPLIT, sweep5, sweep_row2, w_narrow,
)

R_BIT = 1 << 5
W_DELEGATE = OP_DELEGATE | (0 << 3)
W_PASS = OP_DELEGATE | (1 << 3)
W_SEG = OP_DELEGATE | (2 << 3)
CONE_OFF = 1 << 21


def load_reference():
    spec = importlib.util.spec_from_file_location(
        "refv_readonly", str(REPO / "gpu_certified" / "phase1" / "verify_exact_cert.py")
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fits(v: int, bits: int) -> int:
    if not (0 <= v < (1 << bits)):
        raise SystemExit(f"OPERAND OVERFLOW: {v} does not fit {bits} bits")
    return v


# ---------------------------------------------------------------------------------------
# Environment (ISA.md section 2)
# ---------------------------------------------------------------------------------------

def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


def floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


def build_env(hdr: dict) -> dict:
    n = hdr["n"]
    U = hdr["U"]
    L = hdr["L_n"]
    S = 2 * U
    nx, ny = hdr["nx"], hdr["ny"]
    frames = []
    for fr in hdr["frames"]:
        R_f = fr["R_f"]
        tab = []
        for sx in (0, 1):
            row = []
            for sy in (0, 1):
                ent = []
                for (qx_lo, qx_hi, qy_lo, qy_hi) in fr["tilde_q"][sx][sy]:
                    # reference test:  hx/U - q_lo <= R_f  and  q_hi - lx/U <= R_f
                    #   <=>  hx <= floor(U*(q_lo + R_f))  and  lx >= ceil(U*(q_hi - R_f))
                    ent.append([
                        ceil_frac(U * (qx_hi - R_f)) + S,
                        floor_frac(U * (qx_lo + R_f)) + S,
                        ceil_frac(U * (qy_hi - R_f)) + S,
                        floor_frac(U * (qy_lo + R_f)) + S,
                    ])
                row.append(ent)
            tab.append(row)
        frames.append({"frame_id": fr["frame_id"], "anchor": list(fr["anchor"]), "R_f": fr["R_f_str"], "T": tab})
    return {
        "schema": "erdos103_n10_12_13_vm_env_v1",
        "n": n, "k": n - 2, "U": U, "U2": U * U, "L": L, "S": S,
        "nx": nx, "ny": ny, "root_sweep": 1 if hdr["root_pre_sweeps"] == 2 else 0,
        "frames": frames,
    }


def grid(env: dict):
    """Valid cell pool (signed reference coordinates), compat masks and V4 images."""
    n, U, L, nx, ny = env["n"], env["U"], env["L"], env["nx"], env["ny"]
    U2 = U * U
    dx = U // nx
    dy = (7 * U) // (4 * ny)
    ymax = (7 * U) // 8

    def poss(p, q):
        gx = max(0, p[0] - q[1], q[0] - p[1])
        gy = max(0, p[2] - q[3], q[2] - p[3])
        if gx * gx + gy * gy > U2:
            return False
        fx = max(p[1] - q[0], q[1] - p[0])
        fy = max(p[3] - q[2], q[3] - p[2])
        return fx >= 0 and fy >= 0 and fx * fx + fy * fy >= L

    e0 = (0, 0, 0, 0)
    e1 = (U, U, 0, 0)
    pool, cids = [], []
    pos = [-1] * (nx * ny)
    for ix in range(nx):
        for iy in range(ny):
            cb = (ix * dx, (ix + 1) * dx, -ymax + iy * dy, -ymax + (iy + 1) * dy)
            if poss(cb, e0) and poss(cb, e1):
                pos[ny * ix + iy] = len(pool)
                pool.append(cb)
                cids.append(ny * ix + iy)
    m = len(pool)
    compat = [0] * m
    for a in range(m):
        for b in range(a + 1, m):
            if poss(pool[a], pool[b]):
                compat[a] |= 1 << b
                compat[b] |= 1 << a
    g = [[], [], []]
    for a in range(m):
        ix, iy = divmod(cids[a], ny)
        g[0].append(pos[ny * (nx - 1 - ix) + iy])
        g[1].append(pos[ny * ix + (ny - 1 - iy)])
        g[2].append(pos[ny * (nx - 1 - ix) + (ny - 1 - iy)])
        assert min(g[0][-1], g[1][-1], g[2][-1]) >= 0
    return pool, compat, g


# ---------------------------------------------------------------------------------------
# Root layer (ISA.md section 6)
# ---------------------------------------------------------------------------------------

def seal_sequence(ops: list[int], dead: bool) -> list[int]:
    """Terminate a root-layer narrowing sequence (ISA 6.3)."""
    if dead:
        return ops
    if not ops:
        return [W_PASS]
    ops[-1] |= R_BIT
    return ops


def compile_root_layer(env: dict, root_budget: int):
    """Kernel-order prefix DFS.  Returns (roots, segments, stats).

    roots    : list of (cells tuple, flat signed box) in DFS (= lexicographic) order
    segments : list of (prefix cells tuple, entry flat signed box, words)
    """
    n, k, U, L = env["n"], env["k"], env["U"], env["L"]
    U2 = U * U
    sweep = env["root_sweep"] == 1
    pool, compat, g = grid(env)
    m = len(pool)
    roots: list[tuple[tuple[int, ...], list[int]]] = []
    segments: list[tuple[tuple[int, ...], list[int], list[int]]] = []
    st = Counter()
    nodes_per_depth = Counter()
    words_per_depth = Counter()
    sys.setrecursionlimit(10000)

    def node(depth, cells, mask, imgs, avail, box):
        """Visit prefix node `cells` (len == depth >= 1); `box` = parent's state.
        Returns this subtree's word list."""
        v = cells[-1]
        nodes_per_depth[depth] += 1
        nb = box
        own: list[int] = []
        if sweep:
            nb = box[:]
            off = (1 + depth) << 2
            cb = pool[v]
            nb[off] = cb[0]; nb[off + 1] = cb[1]; nb[off + 2] = cb[2]; nb[off + 3] = cb[3]
            ok, _ = sweep_row2(nb, 1 + depth, L, U2, own)
            own = seal_sequence(own, not ok)
            words_per_depth[depth] += len(own)
            st["row_words"] += len(own)
            if not ok:
                st["dead_prefix"] += 1
                return own
        if depth == k:
            st["canonical_leaves"] += 1
            if sweep:
                fin: list[int] = []
                ok = True
                for i_pt in range(1, n):
                    ok, _ = sweep_row2(nb, i_pt, L, U2, fin)
                    if not ok:
                        break
                fin = seal_sequence(fin, not ok)
                st["final_words"] += len(fin)
                own = own + fin
                if not ok:
                    st["dead_leaf"] += 1
                    return own
                roots.append((cells, nb))
            else:
                flat = [0, 0, 0, 0, U, U, 0, 0]
                for c in cells:
                    flat.extend(pool[c])
                roots.append((cells, flat))
            return own
        kids: list[tuple[tuple[int, ...], list[int]]] = []
        need = k - depth
        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            c = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[c]
            if nxt.bit_count() < need - 1:
                st["count_pruned"] += 1
                continue
            nm = mask | lsb
            ni = (imgs[0] | (1 << g[0][c]), imgs[1] | (1 << g[1][c]), imgs[2] | (1 << g[2][c]))
            below = lsb - 1
            symdead = False
            for t in range(3):
                e_set = (ni[t] & ~nm) & below
                if e_set:
                    e = e_set & -e_set
                    if not ((nm & ~ni[t]) & (e - 1)):
                        symdead = True
                        break
            if symdead:
                st["sym_pruned"] += 1
                continue
            ccells = cells + (c,)
            kids.append((ccells, node(depth + 1, ccells, nm, ni, nxt, nb)))
        total = len(own) + sum(len(w) for _, w in kids)
        if sweep and total > root_budget:
            order = sorted(range(len(kids)), key=lambda t: -len(kids[t][1]))
            for t in order:
                if total <= root_budget:
                    break
                ccells, w = kids[t]
                if len(w) <= 1:
                    break
                segments.append((ccells, nb[:], w))
                total -= len(w) - 1
                kids[t] = (ccells, [W_SEG])
        out = own
        for _, w in kids:
            out = out + w
        return out

    # top level: the empty prefix
    top_box = [0, 0, 0, 0, U, U, 0, 0] + [0] * (4 * k)
    top_words: list[int] = []
    kids = []
    tmp = (1 << m) - 1
    need = k
    while tmp.bit_count() >= need:
        lsb = tmp & -tmp
        c = lsb.bit_length() - 1
        tmp ^= lsb
        nxt = tmp & compat[c]
        if nxt.bit_count() < need - 1:
            st["count_pruned"] += 1
            continue
        nm = lsb
        ni = (1 << g[0][c], 1 << g[1][c], 1 << g[2][c])
        # irreparable-symmetry rule at depth 1 can never fire (no bits below... e < c needed)
        below = lsb - 1
        symdead = False
        for t in range(3):
            e_set = (ni[t] & ~nm) & below
            if e_set:
                e = e_set & -e_set
                if not ((nm & ~ni[t]) & (e - 1)):
                    symdead = True
                    break
        if symdead:
            st["sym_pruned"] += 1
            continue
        w = node(1, (c,), nm, ni, nxt, top_box)
        if sweep and len(w) > 1:
            segments.append(((c,), top_box[:], w))
            w = [W_SEG]
        kids.append(w)
    for w in kids:
        top_words = top_words + w
    segments.append(((), top_box[:], top_words))
    st["segments"] = len(segments)
    st["root_words_total"] = sum(len(s[2]) for s in segments)
    st["max_segment_words"] = max(len(s[2]) for s in segments)
    stats = dict(st)
    stats["pool_cells"] = m
    stats["nodes_per_depth"] = [nodes_per_depth[d] for d in range(1, k + 1)]
    stats["nodes_total"] = sum(nodes_per_depth.values())
    stats["row_words_per_depth"] = [words_per_depth[d] for d in range(1, k + 1)]
    stats["roots"] = len(roots)
    return roots, segments, stats


def shifted_key(box: list[int], S: int, n: int) -> list[int]:
    return [fits(v + S, 32) for v in box[8:4 * n]]


def write_root_bin(path: Path, env: dict, segments) -> None:
    n, S = env["n"], env["S"]
    with open(path, "wb") as f:
        f.write(struct.pack("<I", len(segments)))
        for cells, box, words in segments:
            f.write(struct.pack("<I", len(cells)))
            f.write(struct.pack(f"<{len(cells)}I", *cells))
            placed = 2 + max(0, len(cells) - 1)  # points defined in the entry box
            ent = [(box[t] + S) if t < 4 * placed else 0 for t in range(4 * n)]
            f.write(struct.pack(f"<{4 * n}I", *ent))
            f.write(struct.pack("<I", len(words)))
            f.write(struct.pack(f"<{len(words)}Q", *words))


# ---------------------------------------------------------------------------------------
# Trees (ISA.md sections 4, 5, 7)
# ---------------------------------------------------------------------------------------

def cone_word(pts: list[int], n: int, a: int, hx: int, hy: int) -> int:
    best = None
    bi = bj = 0
    for i in range(n):
        io = i << 2
        ix0, ix1, iy0, iy1 = pts[io], pts[io + 1], pts[io + 2], pts[io + 3]
        for j in range(i + 1, n):
            jo = j << 2
            dxm = max(ix1 - pts[jo], pts[jo + 1] - ix0)
            dym = max(iy1 - pts[jo + 2], pts[jo + 3] - iy0)
            d2 = dxm * dxm + dym * dym
            if best is None or d2 < best:
                best = d2
                bi, bj = i, j
    return (OP_CONE | (fits(a, 1) << 3) | (bi << 4) | (bj << 8)
            | (fits(hx + CONE_OFF, 22) << 12) | (fits(hy + CONE_OFF, 22) << 34))


def build_recs(n: int, lo: int, U2: int, S: int, root_flat: list[int], root_node):
    """Exact replay of one root tree.  Returns (recs, stat).
    rec = [words, left, right, entry_box_signed, typ, residual, n_narrow_words]."""
    recs = []
    stack = [(root_flat, root_node, 0, -1, 0)]
    st = Counter()
    max_depth = 0
    while stack:
        bs, nd, depth, parent, side = stack.pop()
        if depth > max_depth:
            max_depth = depth
        ops: list[int] = []
        pts = sweep5(bs, n, lo, U2, ops)
        nnar = len(ops)
        idx = len(recs)
        if type(nd) is int:
            if nd != 0 or pts is not None:
                raise SystemExit("compile: interval leaf not empty under 5-sweep")
            typ = "I"
        else:
            if pts is None:
                raise SystemExit("compile: non-interval node empty under 5-sweep")
            head = nd[0]
            if head == "C":
                typ = "C"
                ops.append(cone_word(pts, n, nd[1], nd[2], nd[3]))
            elif head == "F":
                typ = "F"
                for code, w in nd[1]:
                    ops.append(OP_FTERM | (fits(code, 9) << 3) | (fits(w, 32) << 12))
                ops.append(OP_FFIN)
                st["fterm_words"] += len(nd[1])
            elif head == "L":
                typ = "L"
                f_idx, sx, sy = nd[1]
                word = OP_LOCAL | (fits(f_idx, 3) << 3) | (fits(sx, 1) << 6) | (fits(sy, 1) << 7)
                for sl, v in enumerate(nd[2]):
                    word |= fits(v, 4) << (8 + 4 * sl)
                ops.append(word)
            else:
                typ = "S"
                pidx, axis, cut = nd[0], nd[1], nd[2]
                off = (pidx << 2) + (axis << 1)
                if not (pts[off] < cut < pts[off + 1]):
                    raise SystemExit("compile: cut outside contracted box")
                ops.append(OP_SPLIT | (fits(pidx, 4) << 3) | (fits(axis, 1) << 7) | (fits(cut + S, 32) << 8))
                lbs = pts[:]
                rbs = pts[:]
                lbs[off + 1] = cut
                rbs[off] = cut
                stack.append((rbs, nd[4], depth + 1, idx, 2))
                stack.append((lbs, nd[3], depth + 1, idx, 1))
        st["nodes_" + typ] += 1
        recs.append([ops, -1, -1, bs, typ, 0, nnar])
        if parent >= 0:
            recs[parent][side] = idx
    st["max_depth"] = max_depth
    st["tree_nodes"] = len(recs)
    return recs, st


def slice_recs(n: int, S: int, recs) -> None:
    """Dependency-closed backward slice of the narrowing words of one root tree (in place).

    A NARROW / EMPTY word is kept iff its result is (transitively) read by a terminal check:
    an emptiness close, a Farkas leaf (the 8 interval ends of every edge), a cone leaf or a
    local leaf (all ends).  SPLIT reads nothing: a cut strictly inside the reference interval
    is strictly inside any larger one.  Kept words see, for every interval end they read,
    exactly the value the reference had, so every VM requirement still holds; ends nobody
    reads stay wider.  Soundness never depends on this pass: the VM checks each word.
    Entry boxes of the nodes are recomputed for the sliced program (delegate keys)."""
    op_deps: list[tuple] = []
    need: list[int] = []
    node_ids: list[list[int]] = [[] for _ in recs]
    stack = [(0, [-1] * (4 * n))]
    while stack:
        idx, prov = stack.pop()
        rec = recs[idx]
        cur = rec[3][:]
        snap = cur
        psnap = prov
        ids = node_ids[idx]
        words = rec[0]
        for t in range(rec[6]):
            w = words[t]
            d: list[int] = []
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
                oid = len(op_deps)
                if rule < 2:
                    g1 = snap[io] - snap[jo + 1]
                    g2 = snap[jo] - snap[io + 1]
                    if g1 > 0:
                        d.append(psnap[io]); d.append(psnap[jo + 1])
                    elif g2 > 0:
                        d.append(psnap[jo]); d.append(psnap[io + 1])
                    if rule == 0:
                        d.append(psnap[pa])
                        if e:
                            d.append(prov[ta + 1])
                        else:
                            cur[ta] = snap[pa] - k
                            prov[ta] = oid
                    else:
                        d.append(psnap[pa + 1])
                        if e:
                            d.append(prov[ta])
                        else:
                            cur[ta + 1] = snap[pa + 1] + k
                            prov[ta + 1] = oid
                else:
                    d.extend((psnap[io], psnap[io + 1], psnap[jo], psnap[jo + 1], psnap[pa], psnap[pa + 1]))
                    if rule == 2:
                        d.append(prov[ta + 1])
                        if e:
                            d.append(prov[ta])
                        else:
                            cur[ta + 1] = snap[pa + 1] - k
                            prov[ta + 1] = oid
                    else:
                        d.append(prov[ta])
                        if e:
                            d.append(prov[ta + 1])
                        else:
                            cur[ta] = snap[pa] + k
                            prov[ta] = oid
                if e:
                    need.append(oid)
            else:  # EMPTY (reads cur)
                sub = (w >> 3) & 1
                i = (w >> 4) & 15
                j = (w >> 8) & 15
                io = i << 2
                jo = j << 2
                oid = len(op_deps)
                if sub == 0:
                    for o in (0, 2):
                        if cur[io + o] - cur[jo + o + 1] > 0:
                            d.append(prov[io + o]); d.append(prov[jo + o + 1])
                        elif cur[jo + o] - cur[io + o + 1] > 0:
                            d.append(prov[jo + o]); d.append(prov[io + o + 1])
                else:
                    d.extend(prov[io:io + 4])
                    d.extend(prov[jo:jo + 4])
                need.append(oid)
            op_deps.append(tuple(x for x in d if x >= 0))
            ids.append(oid)
        typ = rec[4]
        if typ == "F":
            for w in words[rec[6]:-1]:
                e2 = ((w >> 3) & 511) >> 1
                i, j = divmod(e2, n)
                need.extend(x for x in prov[i << 2:(i << 2) + 4] if x >= 0)
                need.extend(x for x in prov[j << 2:(j << 2) + 4] if x >= 0)
        elif typ == "C" or typ == "L":
            need.extend(x for x in prov if x >= 0)
        elif typ == "S":
            w = words[-1]
            off = (((w >> 3) & 15) << 2) + (((w >> 7) & 1) << 1)
            lp = prov[:]
            lp[off + 1] = -1
            prov[off] = -1
            stack.append((rec[2], prov))
            stack.append((rec[1], lp))
    kept = bytearray(len(op_deps))
    work = need
    while work:
        x = work.pop()
        if not kept[x]:
            kept[x] = 1
            work.extend(op_deps[x])
    # emission + sliced forward simulation (entry boxes for delegate keys)
    stack2 = [(0, recs[0][3])]
    while stack2:
        idx, entry = stack2.pop()
        rec = recs[idx]
        rec[3] = entry
        cur = entry[:]
        snap = cur
        words = rec[0]
        ids = node_ids[idx]
        out: list[int] = []
        group_kept = False
        for t in range(rec[6]):
            w = words[t]
            if (w & 7) == 0:
                if w & 8:
                    group_kept = False
                if not kept[ids[t]]:
                    continue
                if not group_kept:
                    w |= 8
                    snap = cur[:]
                    group_kept = True
                else:
                    w &= ~8
                out.append(w)
                if w & 16:
                    continue
                i = (w >> 6) & 15
                j = (w >> 10) & 15
                kind = (w >> 14) & 7
                k = w >> 17
                ta = (i << 2) + (2 if kind >= 4 else 0)
                pa = (j << 2) + (2 if kind >= 4 else 0)
                rule = kind & 3
                if rule == 0:
                    v = snap[pa] - k
                    if v > cur[ta]:
                        cur[ta] = v
                elif rule == 1:
                    v = snap[pa + 1] + k
                    if v < cur[ta + 1]:
                        cur[ta + 1] = v
                elif rule == 2:
                    v = snap[pa + 1] - k
                    if v < cur[ta + 1]:
                        cur[ta + 1] = v
                else:
                    v = snap[pa] + k
                    if v > cur[ta]:
                        cur[ta] = v
            else:
                out.append(w)   # EMPTY words are always needed
        nkept = len(out)
        out.extend(words[rec[6]:])
        rec[0] = out
        rec[6] = nkept
        if rec[4] == "S":
            w = words[-1]
            off = (((w >> 3) & 15) << 2) + (((w >> 7) & 1) << 1)
            cut = (w >> 8) - S
            rb = cur[:]
            rb[off] = cut
            cur[off + 1] = cut
            stack2.append((rec[2], rb))
            stack2.append((rec[1], cur))


def chunk_recs(recs, budget: int):
    """Greedy bottom-up peeling by word budget.  Returns list of (path, key_box, dep_boxes, words)."""
    peeled = set()
    for idx in range(len(recs) - 1, -1, -1):
        rec = recs[idx]
        r = len(rec[0])
        if rec[1] >= 0:
            a, b = rec[1], rec[2]
            ra, rb = recs[a][5], recs[b][5]
            if r + ra + rb > budget:
                big, small = (a, b) if ra >= rb else (b, a)
                if recs[big][5] > 1:
                    peeled.add(big)
                    recs[big][5] = 1
                if r + recs[a][5] + recs[b][5] > budget and recs[small][5] > 1:
                    peeled.add(small)
                    recs[small][5] = 1
            r += recs[a][5] + recs[b][5]
        rec[5] = r
    paths = {0: ""}
    for idx in range(len(recs)):
        rec = recs[idx]
        if rec[1] >= 0:
            paths[rec[1]] = paths[idx] + "L"
            paths[rec[2]] = paths[idx] + "R"
    chunks = []
    for croot in [0] + sorted(peeled):
        words: list[int] = []
        deps = []
        stk = [croot]
        while stk:
            idx = stk.pop()
            if idx != croot and idx in peeled:
                words.append(W_DELEGATE)
                deps.append(recs[idx][3])
                continue
            rec = recs[idx]
            words.extend(rec[0])
            if rec[1] >= 0:
                stk.append(rec[2])
                stk.append(rec[1])
        chunks.append((paths[croot], recs[croot][3], deps, words))
    return chunks


def compile_tree(n: int, k: int, lo: int, U2: int, S: int, root_flat: list[int], root_node, budget: int,
                 do_slice: bool = False):
    """Compile one root tree.  Returns (chunks, stat)."""
    recs, st = build_recs(n, lo, U2, S, root_flat, root_node)
    if do_slice:
        slice_recs(n, S, recs)
    for rec in recs:
        st["narrow_" + rec[4]] += rec[6]
    return chunk_recs(recs, budget), st


_G: dict = {}


def _shard_worker(shard: int):
    env = _G["env"]
    n, k, S, U = env["n"], env["k"], env["S"], env["U"]
    U2, lo = env["U2"], env["L"]
    roots = _G["roots"]
    nt = _G["nt"]
    budget = _G["budget"]
    out = _G["out"]
    nroots = len(roots)
    ns = _G["shards"]
    tot = Counter()
    tree_words = []      # (words, nodes) per nontrivial root tree
    triv_hist = Counter()
    chunk_hist = Counter()
    maxdepth = 0
    kl = 4 * k
    with open(out / f"chunks_{shard:03d}.bin", "wb") as fb, open(out / f"sidecar_{shard:03d}.txt", "w") as fs:
        for r in range(shard, nroots, ns):
            node = nt.get(str(r), 0)
            chunks, st = compile_tree(n, k, lo, U2, S, roots[r][1], node, budget, _G["slice"])
            if st["max_depth"] > maxdepth:
                maxdepth = st["max_depth"]
            for key, v in st.items():
                if key != "max_depth":
                    tot[key] += v
            tw = sum(len(c[3]) for c in chunks)
            if type(node) is int:
                triv_hist[min(tw, 400) // 10] += 1
                tot["trivial_root_words"] += tw
            else:
                tree_words.append((tw, st["tree_nodes"]))
            tot["chunks"] += len(chunks)
            tot["delegates"] += len(chunks) - 1
            tot["words"] += tw
            for path, key_box, deps, words in chunks:
                chunk_hist[min(len(words), 99999) // 500] += 1
                if len(words) > tot["max_chunk_words"]:
                    tot["max_chunk_words"] = len(words)
                fb.write(struct.pack("<II", len(words), len(deps)))
                fb.write(struct.pack(f"<{kl}I", *shifted_key(key_box, S, n)))
                for d in deps:
                    fb.write(struct.pack(f"<{kl}I", *shifted_key(d, S, n)))
                fb.write(struct.pack(f"<{len(words)}Q", *words))
                fs.write(f"{r} {path or '-'}\n")
    return shard, dict(tot), tree_words, dict(triv_hist), dict(chunk_hist), maxdepth


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--cert", default="")
    ap.add_argument("--out", default="")
    ap.add_argument("--budget", type=int, default=6000, help="max words per tree chunk")
    ap.add_argument("--root-budget", type=int, default=6000, help="max words per root-layer segment")
    ap.add_argument("--shards", type=int, default=64)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--slice", action="store_true",
                    help="emit the dependency-closed slice of the tree narrowing words (tag _sliced)")
    ap.add_argument("--tag", default=None)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    tag = args.tag if args.tag is not None else ("_sliced" if args.slice else "")
    cert_path = Path(args.cert) if args.cert else REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz"
    out = Path(args.out) if args.out else HERE / "build" / f"n{n}{tag}"
    out.mkdir(parents=True, exist_ok=True)
    for old in list(out.glob("chunks_*.bin")) + list(out.glob("sidecar_*.txt")):
        old.unlink()

    refv = load_reference()
    file_bytes = cert_path.read_bytes()
    cert_sha = hashlib.sha256(file_bytes).hexdigest()
    cert = refv.strict_json_loads(gzip.decompress(file_bytes))
    hdr = refv.verify_header_and_frames(cert)
    env = build_env(hdr)
    (out / "env.json").write_text(json.dumps(env, indent=1) + "\n")
    t_hdr = time.time() - t0

    t1 = time.time()
    roots, segments, rstats = compile_root_layer(env, args.root_budget)
    gt = cert["global_tree"]
    if len(roots) != gt["roots"]:
        raise SystemExit(f"root count {len(roots)} != certificate {gt['roots']}")
    write_root_bin(out / "root.bin", env, segments)
    t_root = time.time() - t1

    t2 = time.time()
    _G.update(env=env, roots=roots, nt=gt["nontrivial"], budget=args.budget, out=out, shards=args.shards,
              slice=args.slice)
    ctx = mp.get_context("fork")
    tot = Counter()
    tree_words = []
    triv_hist = Counter()
    chunk_hist = Counter()
    maxdepth = 0
    with ctx.Pool(args.jobs) as pool:
        for shard, t, tw, th, ch, md in pool.imap_unordered(_shard_worker, range(args.shards)):
            for key, v in t.items():
                if key == "max_chunk_words":
                    tot[key] = max(tot[key], v)
                else:
                    tot[key] += v
            tree_words.extend(tw)
            triv_hist.update(th)
            chunk_hist.update(ch)
            maxdepth = max(maxdepth, md)
    t_tree = time.time() - t2

    tree_words.sort()
    tw_only = [w for w, _ in tree_words]

    def pct(p):
        return tw_only[min(len(tw_only) - 1, (len(tw_only) * p) // 100)] if tw_only else 0

    stats = {
        "schema": "erdos103_n10_12_13_compile_stats_v1",
        "n": n,
        "mode": "sliced" if args.slice else "exact",
        "certificate_gz_sha256": cert_sha,
        "budget_words_per_chunk": args.budget,
        "root_budget_words_per_segment": args.root_budget,
        "shards": args.shards,
        "root_layer": rstats,
        "tree": dict(tot),
        "max_depth": maxdepth,
        "nontrivial_tree_words": {
            "count": len(tw_only), "sum": sum(tw_only), "min": tw_only[0] if tw_only else 0,
            "p50": pct(50), "p90": pct(90), "p99": pct(99), "max": tw_only[-1] if tw_only else 0,
            "largest_10": tree_words[-10:],
        },
        "trivial_root_words_hist_bucket10": dict(sorted(triv_hist.items())),
        "chunk_words_hist_bucket500": dict(sorted(chunk_hist.items())),
        "total_words": tot["words"] + rstats["root_words_total"],
        "seconds": {"header": round(t_hdr, 1), "root_layer": round(t_root, 1), "trees": round(t_tree, 1)},
    }
    res = HERE / "results"
    res.mkdir(exist_ok=True)
    (res / f"n{n}{tag}_compile_stats.json").write_text(json.dumps(stats, indent=1) + "\n")
    print(json.dumps({k: stats[k] for k in ("n", "root_layer", "tree", "max_depth", "total_words", "seconds")}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
