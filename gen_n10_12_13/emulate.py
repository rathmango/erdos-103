#!/usr/bin/env python3
"""emulate.py -- independent emulator of the n = 10, 12, 13 replay VM, written from ISA.md.

It does NOT import compile.py, sweeps.py or the reference verifier.  All arithmetic is on
natural numbers (Python ints that are never negative; `a - b if a > b else 0` is the
truncated subtraction of the ISA).  No floats, no square roots, no data division.

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/emulate.py --n 12 [--jobs 16] [--timeout 3600]

Reads   gen_n10_12_13/build/n<N>/{env.json, root.bin, chunks_*.bin}  (+ cores.bin when
        root_sweep = 2, ISA 6.5; + the JSON given by --subset, ISA 9.1, harness only)
Writes  gen_n10_12_13/build/n<N>/trace_<s>.txt   per chunk: struct digest, box digest,
                                                  max relative depth, delegate depths
        gen_n10_12_13/build/n<N>/roots.bin       emitted root boxes (ISA 6), sorted
        gen_n10_12_13/results/n<N>_emulate.json  verdict, counts, operand maxima
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import os
import signal
import struct
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


class Reject(Exception):
    pass


# ---------------------------------------------------------------------------------------
# Environment (ISA section 2)
# ---------------------------------------------------------------------------------------

class Env:
    def __init__(self, d: dict) -> None:
        self.n = d["n"]
        self.k = d["k"]
        self.U = d["U"]
        self.U2 = d["U2"]
        self.L = d["L"]
        self.S = d["S"]
        self.nx = d["nx"]
        self.ny = d["ny"]
        self.root_sweep = d["root_sweep"]
        self.T = [fr["T"] for fr in d["frames"]]
        n, U, S = self.n, self.U, self.S
        assert self.k == n - 2 and self.U2 == U * U and S == 2 * U and self.nx == 4
        assert U % (4 * self.ny) == 0 and (7 * U) % (4 * self.ny) == 0 and (7 * U) % 8 == 0
        self.A0 = [S, S, S, S]
        self.A1 = [S + U, S + U, S, S]
        dx = U // 4
        dy = (7 * U) // (4 * self.ny)
        ymax = (7 * U) // 8
        assert dx * dx + dy * dy < self.L
        cells = []
        ids = []
        pos = {}
        for ix in range(4):
            for iy in range(self.ny):
                cb = [S + ix * dx, S + (ix + 1) * dx, S - ymax + iy * dy, S - ymax + (iy + 1) * dy]
                if self.compatible(cb, self.A0) and self.compatible(cb, self.A1):
                    pos[(ix, iy)] = len(cells)
                    cells.append(cb)
                    ids.append((ix, iy))
        self.cells = cells
        self.m = len(cells)
        self.compat = [0] * self.m
        for a in range(self.m):
            for b in range(self.m):
                if a != b and self.compatible(cells[a], cells[b]):
                    self.compat[a] |= 1 << b
        self.g = [[], [], []]
        for (ix, iy) in ids:
            self.g[0].append(pos[(3 - ix, iy)])
            self.g[1].append(pos[(ix, self.ny - 1 - iy)])
            self.g[2].append(pos[(3 - ix, self.ny - 1 - iy)])

    def compatible(self, p, q) -> bool:
        gx = max(p[0] - q[1] if p[0] > q[1] else 0, q[0] - p[1] if q[0] > p[1] else 0)
        gy = max(p[2] - q[3] if p[2] > q[3] else 0, q[2] - p[3] if q[2] > p[3] else 0)
        if gx * gx + gy * gy > self.U2:
            return False
        fx = max(p[1] - q[0] if p[1] > q[0] else 0, q[1] - p[0] if q[1] > p[0] else 0)
        fy = max(p[3] - q[2] if p[3] > q[2] else 0, q[3] - p[2] if q[3] > p[2] else 0)
        return fx * fx + fy * fy >= self.L


# ---------------------------------------------------------------------------------------
# Shared word semantics: NARROW (4.2) and EMPTY (4.3)
# ---------------------------------------------------------------------------------------

def narrow(cur, snap, w, nlim, U2, L, fm):
    """Execute one NARROW word (the s bit is handled by the caller).
    Returns True when the box became empty (e = 1 honoured), False when `cur` was updated."""
    if w >> 49:
        raise Reject("NARROW: bits above field")
    i = (w >> 6) & 15
    j = (w >> 10) & 15
    kind = (w >> 14) & 7
    k = w >> 17
    if i == j or i >= nlim or j >= nlim:
        raise Reject("NARROW: bad point indices")
    if k > fm[0]:
        fm[0] = k
    if kind < 4:
        ta = i << 2
        pa = j << 2
        io = ta + 2
        jo = pa + 2
    else:
        io = i << 2
        jo = j << 2
        ta = io + 2
        pa = jo + 2
    rule = kind & 3
    a = cur[ta]
    b = cur[ta + 1]
    c = snap[pa]
    d = snap[pa + 1]
    o0 = snap[io]
    o1 = snap[io + 1]
    q0 = snap[jo]
    q1 = snap[jo + 1]
    if rule < 2:
        g = o0 - q1 if o0 > q1 else 0
        t = q0 - o1 if q0 > o1 else 0
        if t > g:
            g = t
        if U2 > k * k + g * g:
            raise Reject("NARROW HI: witness too small")
        if rule == 0:
            v = c - k if c > k else 0
            if v > a:
                a = v
        else:
            v = d + k
            if v < b:
                b = v
    else:
        r = o1 - q0 if o1 > q0 else 0
        t = q1 - o0 if q1 > o0 else 0
        if t > r:
            r = t
        if k * k + r * r > L:
            raise Reject("NARROW LO: witness too large")
        if rule == 2:
            if not b < c + k:
                raise Reject("NARROW LO_HI: side condition")
            v = d - k if d > k else 0
            if v < b:
                b = v
        else:
            if not d < a + k:
                raise Reject("NARROW LO_LO: side condition")
            v = c + k
            if v > a:
                a = v
    if a > b:
        if not w & 16:
            raise Reject("NARROW: empty without e bit")
        return True
    if w & 16:
        raise Reject("NARROW: e bit but box not empty")
    cur[ta] = a
    cur[ta + 1] = b
    return False


def empty_check(cur, w, nlim, U2, L):
    if w >> 12:
        raise Reject("EMPTY: bits above field")
    sub = (w >> 3) & 1
    i = (w >> 4) & 15
    j = (w >> 8) & 15
    if i == j or i >= nlim or j >= nlim:
        raise Reject("EMPTY: bad point indices")
    p = cur[i << 2:(i << 2) + 4]
    q = cur[j << 2:(j << 2) + 4]
    if sub == 0:
        gx = max(p[0] - q[1] if p[0] > q[1] else 0, q[0] - p[1] if q[0] > p[1] else 0)
        gy = max(p[2] - q[3] if p[2] > q[3] else 0, q[2] - p[3] if q[2] > p[3] else 0)
        if not U2 < gx * gx + gy * gy:
            raise Reject("EMPTY gap: not separated")
    else:
        fx = max(p[1] - q[0] if p[1] > q[0] else 0, q[1] - p[0] if q[1] > p[0] else 0)
        fy = max(p[3] - q[2] if p[3] > q[2] else 0, q[3] - p[2] if q[3] > p[2] else 0)
        if not fx * fx + fy * fy < L:
            raise Reject("EMPTY reach: not too close")


# ---------------------------------------------------------------------------------------
# Tree VM (ISA section 4)
# ---------------------------------------------------------------------------------------

def ser(box, S):
    return b"".join([(v - S).to_bytes(5, "big", signed=True) for v in box])


def signed_products(A, b0, b1, hneg, habs):
    """(A - b0)*h and (A - b1)*h as (pos, neg) pairs of naturals."""
    out = []
    for bv in (b0, b1):
        if A >= bv:
            mag = (A - bv) * habs
            out.append((0, mag) if hneg else (mag, 0))
        else:
            mag = (bv - A) * habs
            out.append((mag, 0) if hneg else (0, mag))
    return out


def pn_less(x, y):
    """x < y for (pos, neg) pairs."""
    return x[0] + y[1] < y[0] + x[1]


def run_chunk(env: Env, key, deps, words, st=None, fm=None, trace=True, hook=None, core_q=None):
    """Run one chunk.  Returns (struct_hex, box_hex, max_rel_depth, delegate_depths).
    Raises Reject.  `st` (Counter) and `fm` (list) collect statistics / field maxima.
    `hook(kind, box, data)` (harness only, ISA 9.1) is called before the terminal test of
    every Farkas, cone and local leaf.
    `core_q` (ISA 4.10): run a core body on q + 2 points; `key` holds the q cell boxes."""
    k, U, U2, L, S = env.k, env.U, env.U2, env.L, env.S
    nenv = env.n                       # FTERM codes are always decoded with the size's n
    core = core_q is not None
    if core:
        if not 1 <= core_q <= k or deps:
            raise Reject("core: bad size or dependencies")
        n = core_q + 2
        k = core_q
    else:
        n = nenv
    if st is None:
        st = Counter()
    if fm is None:
        fm = [0] * 16
    if len(key) != 4 * k:
        raise Reject("key length")
    cur = env.A0 + env.A1 + list(key)
    snap = cur[:]
    stack = []
    dep_i = 0
    active = True
    fopen = False
    F = None
    rp = rn = 0
    depth = 0
    maxdepth = 0
    ddepths = []
    hs = hashlib.sha256()
    hb = hashlib.sha256()
    pre = ser(cur, S) if trace else b""
    nnar = 0
    fterms = []
    for v in key:
        if v > fm[5]:
            fm[5] = v
        if v < fm[6] or fm[6] == 0:
            fm[6] = v
    A0, A1 = env.A0, env.A1
    for w in words:
        if w == 0:
            continue
        if not active:
            raise Reject("word after completion")
        if w >> 60:
            raise Reject("word wider than 60 bits")
        op = w & 7
        closed = None
        if op == 0:
            if fopen:
                raise Reject("NARROW while Farkas open")
            if w & 32:
                raise Reject("NARROW: r bit in tree VM")
            if w & 8:
                snap = cur[:]
            nnar += 1
            if narrow(cur, snap, w, n, U2, L, fm):
                closed = "I"
                if trace:
                    hs.update(b"I")
                    hb.update(b"N" + pre)
        elif op == 4:
            if w >> 44:
                raise Reject("FTERM: bits above field")
            code = (w >> 3) & 511
            wt = w >> 12
            if wt == 0:
                raise Reject("FTERM: zero weight")
            if wt > fm[2]:
                fm[2] = wt
            if code > fm[7]:
                fm[7] = code
            e = code >> 1
            i = e // nenv
            j = e % nenv
            if not i < j < n:
                raise Reject("FTERM: bad edge")
            if not fopen:
                fopen = True
                F = [0] * (4 * n)
                rp = rn = 0
                fterms = []
                post = ser(cur, S) if trace else b""
            fterms.append((code, wt))
            io = i << 2
            jo = j << 2
            ix0 = cur[io]; ix1 = cur[io + 1]; iy0 = cur[io + 2]; iy1 = cur[io + 3]
            jx0 = cur[jo]; jx1 = cur[jo + 1]; jy0 = cur[jo + 2]; jy1 = cur[jo + 3]
            sxp = ix0 + ix1
            sxn = jx0 + jx1
            syp = iy0 + iy1
            syn = jy0 + jy1
            xle = sxn <= sxp
            yle = syn <= syp
            ax_ = sxp - sxn if xle else sxn - sxp
            ay_ = syp - syn if yle else syn - syp
            if code & 1:
                fx = 4 * wt * ax_
                fy = 4 * wt * ay_
                # coefficient of x_i gets +4w*sx, of x_j gets -4w*sx
                if xle:
                    F[io] += fx; F[jo + 1] += fx
                else:
                    F[io + 1] += fx; F[jo] += fx
                if yle:
                    F[io + 2] += fy; F[jo + 3] += fy
                else:
                    F[io + 3] += fy; F[jo + 2] += fy
                rp += wt * (4 * U2 + ax_ * ax_ + ay_ * ay_)
            else:
                fx = wt * ax_
                fy = wt * ay_
                # coefficient of x_i gets -w*sx, of x_j gets +w*sx
                if xle:
                    F[io + 1] += fx; F[jo] += fx
                else:
                    F[io] += fx; F[jo + 1] += fx
                if yle:
                    F[io + 3] += fy; F[jo + 2] += fy
                else:
                    F[io + 2] += fy; F[jo + 3] += fy
                pos = L
                neg = 0
                if jx1 <= ix0:
                    pos += (ix0 - jx1) * (ix1 - jx0)
                elif ix1 <= jx0:
                    pos += (jx1 - ix0) * (jx0 - ix1)
                else:
                    neg += (jx1 - ix0) * (ix1 - jx0)
                if jy1 <= iy0:
                    pos += (iy0 - jy1) * (iy1 - jy0)
                elif iy1 <= jy0:
                    pos += (jy1 - iy0) * (jy0 - iy1)
                else:
                    neg += (jy1 - iy0) * (iy1 - jy0)
                rn += wt * pos
                rp += wt * neg
            st["w_fterm"] += 1
        elif op == 1:
            if fopen:
                raise Reject("SPLIT while Farkas open")
            if w >> 40:
                raise Reject("SPLIT: bits above field")
            idx = (w >> 3) & 15
            ax = (w >> 7) & 1
            cut = w >> 8
            if not 2 <= idx < n:
                raise Reject("SPLIT: bad point")
            if cut > fm[1]:
                fm[1] = cut
            off = (idx << 2) + (ax << 1)
            if not cur[off] < cut < cur[off + 1]:
                raise Reject("SPLIT: cut not strictly inside")
            if trace:
                hs.update(b"S" + bytes((idx, ax)) + (cut - S).to_bytes(8, "big", signed=True))
                hb.update(b"N" + pre + ser(cur, S))
            right = cur[:]
            right[off] = cut
            cur[off + 1] = cut
            depth += 1
            if depth > maxdepth:
                maxdepth = depth
            stack.append((right, depth))
            snap = cur[:]
            st["nodes_S"] += 1
            st["narrow_S"] += nnar
            st["w_split"] += 1
            nnar = 0
            if trace:
                pre = ser(cur, S)
        elif op == 3:
            if fopen:
                raise Reject("EMPTY while Farkas open")
            empty_check(cur, w, n, U2, L)
            st["w_empty"] += 1
            closed = "I"
            if trace:
                hs.update(b"I")
                hb.update(b"N" + pre)
        elif op == 5:
            if w >> 3:
                raise Reject("FFIN: bits above field")
            if not fopen:
                raise Reject("FFIN without terms")
            if hook is not None:
                hook("F", [v - S for v in cur], list(fterms))
            mpos = 0
            mneg = 0
            for t in range(0, 4 * n, 2):
                cp = F[t]
                cn = F[t + 1]
                if cn <= cp:
                    mpos += (cp - cn) * cur[t]
                else:
                    mneg += (cn - cp) * cur[t + 1]
            if not rp + mneg < mpos + rn:
                raise Reject("FFIN: not separating")
            st["w_ffin"] += 1
            if len(fterms) > fm[8]:
                fm[8] = len(fterms)
            closed = "F"
            if trace:
                hs.update(b"F" + bytes((len(fterms),)) + b"".join(
                    c.to_bytes(2, "big") + x.to_bytes(4, "big") for c, x in fterms))
                hb.update(b"N" + pre + post)
        elif op == 6:
            if fopen:
                raise Reject("CONE while Farkas open")
            if core:
                raise Reject("CONE in a core body")
            if w >> 56:
                raise Reject("CONE: bits above field")
            a = (w >> 3) & 1
            wi = (w >> 4) & 15
            wj = (w >> 8) & 15
            hxf = (w >> 12) & 0x3FFFFF
            hyf = w >> 34
            if cur[0:4] != A0 or cur[4:8] != A1:
                raise Reject("CONE: anchors moved")
            if not wi < wj < n:
                raise Reject("CONE: bad witness pair")
            OFF = 1 << 21
            hxneg = hxf < OFF
            hxabs = OFF - hxf if hxneg else hxf - OFF
            hyneg = hyf < OFF
            hyabs = OFF - hyf if hyneg else hyf - OFF
            if hxabs == 0 and hyabs == 0:
                raise Reject("CONE: zero direction")
            if hook is not None:
                hook("C", [v - S for v in cur], (a, hxf - OFF, hyf - OFF))
            if hxabs > fm[3]:
                fm[3] = hxabs
            if hyabs > fm[3]:
                fm[3] = hyabs
            p = cur[wi << 2:(wi << 2) + 4]
            q = cur[wj << 2:(wj << 2) + 4]
            rx = max(p[1] - q[0] if p[1] > q[0] else 0, q[1] - p[0] if q[1] > p[0] else 0)
            ry = max(p[3] - q[2] if p[3] > q[2] else 0, q[3] - p[2] if q[3] > p[2] else 0)
            smax = rx * rx + ry * ry
            AX = S + U if a else S
            AY = S
            for j in range(n):
                if j == a:
                    continue
                jo = j << 2
                bx0 = cur[jo]; bx1 = cur[jo + 1]; by0 = cur[jo + 2]; by1 = cur[jo + 3]
                dxm = max(AX - bx1 if AX > bx1 else 0, bx0 - AX if bx0 > AX else 0)
                dym = max(AY - by1 if AY > by1 else 0, by0 - AY if by0 > AY else 0)
                px = signed_products(AX, bx0, bx1, hxneg, hxabs)
                py = signed_products(AY, by0, by1, hyneg, hyabs)
                if dxm * dxm + dym * dym <= smax:
                    mx = px[0] if pn_less(px[0], px[1]) else px[1]
                    my = py[0] if pn_less(py[0], py[1]) else py[1]
                    if not mx[1] + my[1] < mx[0] + my[0]:
                        raise Reject("CONE: unit separation")
                dxM = max(AX - bx0 if AX > bx0 else 0, bx1 - AX if bx1 > AX else 0)
                dyM = max(AY - by0 if AY > by0 else 0, by1 - AY if by1 > AY else 0)
                if dxM * dxM + dyM * dyM >= U2:
                    mx = px[1] if pn_less(px[0], px[1]) else px[0]
                    my = py[1] if pn_less(py[0], py[1]) else py[0]
                    if not mx[0] + my[0] < mx[1] + my[1]:
                        raise Reject("CONE: diameter separation")
            st["w_cone"] += 1
            closed = "C"
            if trace:
                hx = hxf - OFF
                hy = hyf - OFF
                hs.update(b"C" + bytes((a,)) + hx.to_bytes(4, "big", signed=True) + hy.to_bytes(4, "big", signed=True))
                hb.update(b"N" + pre + ser(cur, S))
        elif op == 7:
            if fopen:
                raise Reject("LOCAL while Farkas open")
            if core:
                raise Reject("LOCAL in a core body")
            if w >> (8 + 4 * k):
                raise Reject("LOCAL: bits above field")
            f = (w >> 3) & 7
            sx = (w >> 6) & 1
            sy = (w >> 7) & 1
            if cur[0:4] != A0 or cur[4:8] != A1:
                raise Reject("LOCAL: anchors moved")
            if f >= len(env.T):
                raise Reject("LOCAL: bad frame")
            pi = [(w >> (8 + 4 * s)) & 15 for s in range(k)]
            seen = 0
            for v in pi:
                if v >= k or (seen >> v) & 1:
                    raise Reject("LOCAL: not a bijection")
                seen |= 1 << v
            if hook is not None:
                hook("L", [v - S for v in cur], (f, sx, sy, list(pi)))
            tab = env.T[f][sx][sy]
            for s in range(k):
                x_lo, x_hi, y_lo, y_hi = tab[pi[s]]
                so = (2 + s) << 2
                if not (x_lo <= cur[so] and cur[so + 1] <= x_hi and y_lo <= cur[so + 2] and cur[so + 3] <= y_hi):
                    raise Reject("LOCAL: outside frame radius")
            st["w_local"] += 1
            st["local_frame_%d" % f] += 1
            closed = "L"
            if trace:
                hs.update(b"L" + bytes((f, sx, sy)) + bytes(pi))
                hb.update(b"N" + pre + ser(cur, S))
        else:  # op == 2
            if fopen:
                raise Reject("CTRL while Farkas open")
            if core:
                raise Reject("CTRL in a core body")
            if w >> 5 or (w >> 3) != 0:
                raise Reject("CTRL: only DELEGATE is valid in the tree VM")
            if dep_i >= len(deps):
                raise Reject("DELEGATE: no dependency left")
            if cur[0:4] != A0 or cur[4:8] != A1 or cur[8:] != list(deps[dep_i]):
                raise Reject("DELEGATE: box differs from dependency key")
            dep_i += 1
            ddepths.append(depth)
            st["w_delegate"] += 1
            closed = "D"
            if trace:
                hs.update(b"D")
                b = ser(cur, S)
                hb.update(b"N" + b + b)
        if closed is not None:
            if closed != "D":
                st["nodes_" + closed] += 1
                st["narrow_" + closed] += nnar
            else:
                st["narrow_D"] += nnar
            nnar = 0
            fopen = False
            if stack:
                cur, depth = stack.pop()
                snap = cur[:]
                if trace:
                    pre = ser(cur, S)
            else:
                active = False
    if active or stack or fopen or dep_i != len(deps):
        raise Reject("chunk not closed")
    return hs.hexdigest(), hb.hexdigest(), maxdepth, ddepths


def read_chunks(path: Path, k: int):
    data = path.read_bytes()
    pos = 0
    kl = 4 * k
    out = []
    while pos < len(data):
        nw, nd = struct.unpack_from("<II", data, pos)
        pos += 8
        key = struct.unpack_from(f"<{kl}I", data, pos)
        pos += 4 * kl
        deps = []
        for _ in range(nd):
            deps.append(struct.unpack_from(f"<{kl}I", data, pos))
            pos += 4 * kl
        words = struct.unpack_from(f"<{nw}Q", data, pos)
        pos += 8 * nw
        out.append((key, deps, words))
    return out


# ---------------------------------------------------------------------------------------
# Root layer (ISA section 6)
# ---------------------------------------------------------------------------------------

def read_root_bin(path: Path, n: int):
    data = path.read_bytes()
    (ns,) = struct.unpack_from("<I", data, 0)
    pos = 4
    segs = []
    for _ in range(ns):
        (d,) = struct.unpack_from("<I", data, pos)
        pos += 4
        prefix = struct.unpack_from(f"<{d}I", data, pos)
        pos += 4 * d
        box = list(struct.unpack_from(f"<{4 * n}I", data, pos))
        pos += 16 * n
        (nw,) = struct.unpack_from("<I", data, pos)
        pos += 4
        words = struct.unpack_from(f"<{nw}Q", data, pos)
        pos += 8 * nw
        segs.append((tuple(prefix), box, words))
    if pos != len(data):
        raise Reject("root.bin: trailing bytes")
    return segs


def read_cores_bin(path: Path):
    """ISA 8.4.  Returns a list of (cells, words)."""
    data = path.read_bytes()
    (nc,) = struct.unpack_from("<I", data, 0)
    pos = 4
    cores = []
    for _ in range(nc):
        (q,) = struct.unpack_from("<I", data, pos)
        pos += 4
        cells = struct.unpack_from(f"<{q}I", data, pos)
        pos += 4 * q
        (nw,) = struct.unpack_from("<I", data, pos)
        pos += 4
        words = struct.unpack_from(f"<{nw}Q", data, pos)
        pos += 8 * nw
        cores.append((tuple(cells), words))
    if pos != len(data):
        raise Reject("cores.bin: trailing bytes")
    return cores


def check_cores(env: Env, cores, st: Counter, fm):
    """ISA 4.10 / 6.5: every core of the table must be refuted.  Returns the cell masks."""
    masks = []
    for cid, (cells, words) in enumerate(cores):
        q = len(cells)
        if not 1 <= q <= env.k or any(not c < env.m for c in cells) \
                or any(cells[t] >= cells[t + 1] for t in range(q - 1)):
            raise Reject(f"core {cid}: bad cell list")
        key = []
        mask = 0
        for c in cells:
            key.extend(env.cells[c])
            mask |= 1 << c
        try:
            run_chunk(env, key, [], words, st, fm, trace=False, core_q=q)
        except Reject as exc:
            raise Reject(f"core {cid}: {exc}")
        st["core_words"] += len(words)
        st["core_cells"] += q
        masks.append(mask)
    st["cores"] = len(cores)
    return masks


def is_min_lex(env: Env, cells) -> bool:
    mask = 0
    for c in cells:
        mask |= 1 << c
    for t in range(3):
        im = 0
        for c in cells:
            im |= 1 << env.g[t][c]
        if im != mask:
            d = mask ^ im
            if not mask & (d & -d):
                return False
    return True


class RootRun:
    """One segment of the root-layer DFS."""

    def __init__(self, env: Env, words, sweep: bool, st: Counter, fm, core_masks=None) -> None:
        self.env = env
        self.words = words
        self.pos = 0
        self.sweep = sweep
        self.core_masks = core_masks          # not None: core-table mode (ISA 6.5)
        self.core_hits = Counter()
        self.roots = []
        self.segdeps = []
        self.st = st
        self.fm = fm
        self.nodes = Counter()

    def next_word(self):
        while True:
            if self.pos >= len(self.words):
                raise Reject("root layer: word stream exhausted")
            w = self.words[self.pos]
            self.pos += 1
            if w != 0:
                return w

    def sequence(self, box, nplaced, w) -> bool:
        """Run a narrowing sequence starting with word w.  True = alive, False = dead."""
        env = self.env
        if (w & 7) == 2:
            if w != (2 | (1 << 3)):
                raise Reject("root layer: unexpected CTRL word in sequence")
            self.st["rw_pass"] += 1
            return True
        snap = box[:]
        while True:
            op = w & 7
            if op == 0:
                self.st["rw_narrow"] += 1
                if w & 8:
                    snap = box[:]
                if (w & 32) and (w & 16):
                    raise Reject("root layer: r and e both set")
                if narrow(box, snap, w, nplaced, env.U2, env.L, self.fm):
                    return False
                if w & 32:
                    return True
            elif op == 3:
                self.st["rw_empty"] += 1
                empty_check(box, w, nplaced, env.U2, env.L)
                return False
            else:
                raise Reject("root layer: bad word in sequence")
            w = self.next_word()

    def child(self, P, mask, imgs, avail, box):
        """Child v = P[-1] of prefix P[:-1] is reached with parent box `box`."""
        env = self.env
        d = len(P)
        v = P[-1]
        if self.core_masks is not None:
            self.nodes[d] += 1
            pos = self.pos
            words = self.words
            while pos < len(words) and words[pos] == 0:
                pos += 1
            if pos < len(words):
                w = words[pos]
                if (w & 31) == (2 | (3 << 3)) and (w >> 27) == mask:
                    if w >> 57:
                        raise Reject("CORE: bits above field")
                    self.pos = pos + 1
                    t = (w >> 5) & 3
                    cid = (w >> 7) & 0xFFFFF
                    if cid >= len(self.core_masks):
                        raise Reject("CORE: bad core id")
                    cm = self.core_masks[cid]
                    if t:
                        im = 0
                        gt = env.g[t - 1]
                        while cm:
                            lsb = cm & -cm
                            im |= 1 << gt[lsb.bit_length() - 1]
                            cm ^= lsb
                        cm = im
                    if cm & ~mask:
                        raise Reject("CORE: image of the core is not inside the prefix")
                    self.st["rw_core"] += 1
                    self.st["core_closed_depth_%d" % d] += 1
                    self.core_hits[cid] += 1
                    return
            nb = box[:4 * (d + 1)] + env.cells[v]
            if d == env.k:
                if not is_min_lex(env, P):
                    raise Reject("root layer: non-canonical clique reached a leaf")
                self.st["canonical_leaves"] += 1
                self.roots.append((P, nb))
                return
            self.descend(P, mask, imgs, avail, nb)
            return
        if self.sweep:
            w = self.next_word()
            if w == (2 | (2 << 3)):
                self.st["rw_seg"] += 1
                self.segdeps.append((P, tuple(box[:4 * (d + 1)])))
                return
            self.nodes[d] += 1
            nb = box[:4 * (d + 1)] + env.cells[v]
            if not self.sequence(nb, d + 2, w):
                self.st["dead_prefix"] += 1
                return
        else:
            self.nodes[d] += 1
            nb = box[:4 * (d + 1)] + env.cells[v]
        if d == env.k:
            if not is_min_lex(env, P):
                raise Reject("root layer: non-canonical clique reached a leaf")
            self.st["canonical_leaves"] += 1
            if self.sweep:
                if not self.sequence(nb, env.n, self.next_word()):
                    self.st["dead_leaf"] += 1
                    return
            self.roots.append((P, nb))
            return
        self.descend(P, mask, imgs, avail, nb)

    def descend(self, P, mask, imgs, avail, box):
        env = self.env
        need = env.k - len(P)
        tmp = avail
        g = env.g
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & env.compat[v]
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
            self.child(P + (v,), nm, ni, nxt, box)


def run_root_layer(env: Env, segs, st: Counter, fm, sweep=None, core_masks=None):
    """Returns (roots sorted by cells, per-depth node counts)."""
    if sweep is None:
        sweep = env.root_sweep == 1
    if env.root_sweep == 2:
        if core_masks is None:
            raise Reject("root layer: core table missing")
        if len(segs) != 1 or segs[0][0] != ():
            raise Reject("root layer: core mode needs exactly the top segment")
    else:
        core_masks = None
    by_prefix = {}
    for prefix, box, words in segs:
        if prefix in by_prefix:
            raise Reject("root layer: duplicate segment prefix")
        by_prefix[prefix] = (box, words)
    if () not in by_prefix:
        raise Reject("root layer: top segment missing")
    roots = []
    nodes = Counter()
    hit = set()
    for prefix, (box, words) in by_prefix.items():
        run = RootRun(env, words, sweep, st, fm, core_masks)
        d = len(prefix)
        if any(not c < env.m for c in prefix) or any(prefix[t] >= prefix[t + 1] for t in range(d - 1)):
            raise Reject("root layer: bad segment prefix")
        if box[0:4] != env.A0 or box[4:8] != env.A1:
            raise Reject("root layer: segment entry anchors")
        mask = 0
        imgs = [0, 0, 0]
        avail = (1 << env.m) - 1
        for t, c in enumerate(prefix):
            if t < d - 1:
                mask |= 1 << c
                for u in range(3):
                    imgs[u] |= 1 << env.g[u][c]
            avail &= env.compat[c] & ~((1 << (c + 1)) - 1)
        if d == 0:
            run.descend((), 0, (0, 0, 0), avail, box[:8])
        else:
            v = prefix[-1]
            nm = mask | (1 << v)
            ni = tuple(imgs[u] | (1 << env.g[u][v]) for u in range(3))
            run.child(prefix, nm, ni, avail, box[:4 * d + 4])
            # the first word of a segment must not be SEG: child() would have recorded it
            if run.segdeps and run.segdeps[0][0] == prefix:
                raise Reject("root layer: segment starts with SEG")
        if run.pos != len(words):
            raise Reject("root layer: segment words left over")
        roots.extend(run.roots)
        nodes.update(run.nodes)
        if core_masks is not None:
            st["cores_referenced"] = len(run.core_hits)
        for P, b in run.segdeps:
            if P not in by_prefix:
                raise Reject("root layer: SEG without segment")
            if tuple(by_prefix[P][0][:len(b)]) != b:
                raise Reject("root layer: SEG entry box mismatch")
            hit.add(P)
    for prefix in by_prefix:
        if prefix != () and prefix not in hit:
            raise Reject("root layer: orphan segment")
    roots.sort(key=lambda r: r[0])
    return roots, nodes


def check_cover(all_chunks, roots):
    """ISA section 5.  all_chunks: list of (key, deps, max_rel_depth, delegate_depths);
    roots: list of (cells, box).  Returns (problems, absolute max depth, duplicate keys)."""
    problems = []
    chunk_keys = {}
    dups = 0
    for idx, (key, deps, md, dd) in enumerate(all_chunks):
        if key in chunk_keys:
            dups += 1
        else:
            chunk_keys[key] = idx
    missing = 0
    for key, deps, md, dd in all_chunks:
        for d in deps:
            if d not in chunk_keys:
                missing += 1
    if missing:
        problems.append(f"covering: {missing} dependency keys have no chunk")
    # well-foundedness + absolute depth (iterative DFS with colours)
    colour = {}
    absdepth = 0
    cyc = False
    uncovered_roots = 0
    for cells, box in roots:
        rk = tuple(box[8:])
        if rk not in chunk_keys:
            uncovered_roots += 1
            continue
        stack = [(chunk_keys[rk], 0, 0)]
        while stack:
            ci, base, state = stack.pop()
            if state == 1:
                colour[ci] = 2
                continue
            if colour.get(ci) == 1:
                cyc = True
                continue
            key, deps, md, dd = all_chunks[ci]
            if base + md > absdepth:
                absdepth = base + md
            colour[ci] = 1
            stack.append((ci, base, 1))
            for d, rel in zip(deps, dd):
                if d in chunk_keys:
                    cj = chunk_keys[d]
                    if colour.get(cj) == 1:
                        cyc = True
                    else:
                        stack.append((cj, base + rel, 0))
    if cyc:
        problems.append("covering: dependency cycle")
    if uncovered_roots:
        problems.append(f"covering: {uncovered_roots} root-layer boxes have no chunk")
    return problems, absdepth, dups


# ---------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------

_G: dict = {}


def _shard_worker(shard_path: str):
    env: Env = _G["env"]
    p = Path(shard_path)
    st = Counter()
    fm = [0] * 16
    chunks = read_chunks(p, env.k)
    keys = []
    lines = []
    rejects = []
    sizes = Counter()
    for ci, (key, deps, words) in enumerate(chunks):
        st["chunks"] += 1
        st["words"] += len(words)
        if len(words) > st["max_chunk_words"]:
            st["max_chunk_words"] = len(words)
        try:
            sd, bd, md, dd = run_chunk(env, key, deps, words, st, fm)
        except Reject as exc:
            rejects.append((p.name, ci, str(exc)))
            sd = bd = "REJECT"
            md = 0
            dd = [0] * len(deps)
        keys.append((key, [tuple(d) for d in deps], md, dd))
        lines.append(f"{sd} {bd} {md} {' '.join(map(str, dd))}\n")
    (p.parent / p.name.replace("chunks_", "trace_").replace(".bin", ".txt")).write_text("".join(lines))
    return p.name, dict(st), fm, keys, rejects


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True, choices=(10, 12, 13))
    ap.add_argument("--build", default="")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--tag", default="")
    ap.add_argument("--subset", default="", help="harness (ISA 9.1): JSON list of root indices to cover")
    ap.add_argument("--root-only", action="store_true", help="run the root layer only (no chunks, no covering)")
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    n = args.n
    build = Path(args.build) if args.build else HERE / "build" / f"n{n}{args.tag}"
    env = Env(json.loads((build / "env.json").read_text()))
    problems = []

    # --- root layer ---
    rst = Counter()
    fm_root = [0] * 16
    roots = []
    rnodes = Counter()
    try:
        segs = read_root_bin(build / "root.bin", n)
        rst["segments"] = len(segs)
        rst["root_words"] = sum(len(s[2]) for s in segs)
        rst["max_segment_words"] = max(len(s[2]) for s in segs)
        core_masks = None
        if env.root_sweep == 2:
            core_masks = check_cores(env, read_cores_bin(build / "cores.bin"), rst, fm_root)
            rst["root_words"] += rst["core_words"] + rst["core_cells"]
        roots, rnodes = run_root_layer(env, segs, rst, fm_root, core_masks=core_masks)
    except Reject as exc:
        problems.append(f"root layer REJECT: {exc}")
    t_root = time.time() - t0
    S = env.S
    h = hashlib.sha256()
    with open(build / "roots.bin", "wb") as f:
        for cells, box in roots:
            b = ser(box, S)
            h.update(b)
            f.write(b)
    roots_sha = h.hexdigest()

    # --- chunks ---
    t1 = time.time()
    _G["env"] = env
    shard_files = [] if args.root_only else sorted(str(p) for p in build.glob("chunks_*.bin"))
    tot = Counter()
    fm = [0] * 16
    all_chunks = []
    rejects = []
    ctx = mp.get_context("fork")
    with ctx.Pool(args.jobs) as pool:
        for name, st, f_m, keys, rej in pool.imap_unordered(_shard_worker, shard_files):
            for key, v in st.items():
                if key == "max_chunk_words":
                    tot[key] = max(tot[key], v)
                else:
                    tot[key] += v
            for t in range(16):
                if t == 6:
                    if f_m[6] and (fm[6] == 0 or f_m[6] < fm[6]):
                        fm[6] = f_m[6]
                elif f_m[t] > fm[t]:
                    fm[t] = f_m[t]
            all_chunks.extend(keys)
            rejects.extend(rej)
    t_chunks = time.time() - t1
    for name, ci, msg in sorted(rejects)[:20]:
        problems.append(f"chunk REJECT {name}#{ci}: {msg}")
    if len(rejects) > 20:
        problems.append(f"... {len(rejects)} chunk rejects in total")

    # --- covering (ISA section 5) ---
    cover_roots = roots
    scope = "full"
    if args.subset:
        scope = "subset"
        want = json.loads(Path(args.subset).read_text())
        if any(not 0 <= r < len(roots) for r in want) or len(set(want)) != len(want):
            problems.append("subset: bad root index list")
            want = []
        cover_roots = [roots[r] for r in want]
    if args.root_only:
        scope = "root-only"
        cover_roots = []
    cover_problems, absdepth, dups = check_cover(all_chunks, cover_roots)
    problems.extend(cover_problems)
    tot["duplicate_root_keys"] = dups
    if not roots and not args.root_only:
        problems.append("root layer emitted no roots")

    names = ["narrow_k", "split_cut", "farkas_w", "cone_abs_h", "", "key_coord_max", "key_coord_min",
             "farkas_code", "farkas_terms"]
    fmax = {names[t]: fm[t] for t in range(len(names)) if names[t]}
    fmax["narrow_k"] = max(fm[0], fm_root[0])
    leaves = tot["nodes_I"] + tot["nodes_C"] + tot["nodes_F"] + tot["nodes_L"]
    if scope == "subset" and leaves != len(cover_roots) + tot["nodes_S"]:
        problems.append("subset: leaves != listed roots + splits (a chunk tree outside the subset)")
    summary = {
        "schema": "erdos103_n10_12_13_emulate_v1",
        "n": n,
        "verdict": "ACCEPT" if not problems else "REJECT",
        "scope": scope,
        "roots_covered": len(cover_roots),
        "problems": problems,
        "root_layer": {
            "stats": dict(rst),
            "nodes_per_depth": [rnodes[d] for d in range(1, env.k + 1)],
            "nodes_total": sum(rnodes.values()),
            "roots": len(roots),
            "roots_sha256": roots_sha,
            "pool_cells": env.m,
        },
        "tree": dict(tot),
        "leaves": leaves,
        "splits": tot["nodes_S"],
        "leaves_eq_roots_plus_splits": leaves == len(cover_roots) + tot["nodes_S"],
        "max_depth": absdepth,
        "field_maxima": fmax,
        "field_max_bits": {key: v.bit_length() for key, v in fmax.items()},
        "total_words": tot["words"] + rst["root_words"],
        "seconds": {"root_layer": round(t_root, 1), "chunks": round(t_chunks, 1)},
    }
    res = HERE / "results"
    res.mkdir(exist_ok=True)
    (res / f"n{n}{args.tag}_emulate.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary, indent=1))
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
