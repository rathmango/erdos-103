#!/usr/bin/env python3
"""regen_core.py -- exact engine of the covering-tree regenerator (Decision 018, M0b).

Standard library only, exact integers only.  Everything here works on *signed reference
coordinates* (stored coordinate minus the shift S of ISA.md section 1); a box is a flat list
of 4n integers (x0, x1, y0, y1 per point, anchors first).

A narrowing **step** is the identity of one ISA `NARROW` word without its witness:
`code = (i << 7) | (j << 3) | kind` (target point i, partner j, kind = 4*axis + rule).
Steps are always executed **sequentially** (every emitted word has the sync bit s = 1) with
the **largest valid witness** for the current box (ISA 4.2):

    HI rules:  k = ceil(sqrt(U^2 - gapO^2))      (smallest k with U^2 <= k^2 + gapO^2)
    LO rules:  k = floor(sqrt(L - reachO^2))     (largest  k with k^2 + reachO^2 <= L)

Because every rule is isotone in the box, deleting steps can only widen later boxes; this is
what makes lazy narrowing (delete a step, recompute the witnesses downstream, re-check every
descendant terminal) well defined.

Nothing in this module is trusted: the programs it emits are checked by emulate.py.
"""
from __future__ import annotations

from math import isqrt

OP_NARROW, OP_SPLIT, OP_CTRL, OP_EMPTY, OP_FTERM, OP_FFIN, OP_CONE, OP_LOCAL = range(8)
W_DELEGATE = OP_CTRL
CONE_OFF = 1 << 21


# ---------------------------------------------------------------------------------------
# FBBT to a (thresholded) fixpoint, with step recording
# ---------------------------------------------------------------------------------------

def _tgt(b, ta, pa, to, po, L, U2, thr, trace, base):
    """All four rules for target interval b[ta:ta+2] against partner b[pa:pa+2]; `to`/`po`
    are the offsets of the other-axis intervals.  Appends fired step codes (base | rule).
    Returns 0 unchanged, 1 changed, 2 emptied."""
    a = b[ta]; bb = b[ta + 1]; c = b[pa]; d = b[pa + 1]
    o0 = b[to]; o1 = b[to + 1]; q0 = b[po]; q1 = b[po + 1]
    g = o0 - q1
    t = q0 - o1
    if t > g:
        g = t
    if g < 0:
        g = 0
    r = o1 - q0
    t = q1 - o0
    if t > r:
        r = t
    th = (bb - a) >> thr
    if th < 1:
        th = 1
    ch = 0
    rem = U2 - g * g
    need = c - a - th
    if need >= 0 and rem <= need * need:
        k = 0 if rem <= 0 else isqrt(rem - 1) + 1
        a = c - k
        trace.append(base)
        ch = 1
        if a > bb:
            return 2
    need = bb - d - th
    if need >= 0 and rem <= need * need:
        k = 0 if rem <= 0 else isqrt(rem - 1) + 1
        bb = d + k
        trace.append(base | 1)
        ch = 1
        if a > bb:
            return 2
    z = L - r * r
    if z > 0:
        bc = bb - c
        da = d - a
        if bc <= 0 or da <= 0 or bc * bc < z or da * da < z:
            k = isqrt(z)
            if bc < k and bb - (d - k) >= th:
                bb = d - k
                trace.append(base | 2)
                ch = 1
                if a > bb:
                    return 2
            if d - a < k and (c + k) - a >= th:
                a = c + k
                trace.append(base | 3)
                ch = 1
                if a > bb:
                    return 2
    if ch:
        b[ta] = a
        b[ta + 1] = bb
    return ch


def fbbt(b, n, L, U2, dirty=-1, max_sweeps=40, thr=6, trace=None):
    """Sequential FBBT on `b` in place.  `dirty`: bit mask of points whose pairs must be
    (re)examined (-1 = all).  A rule fires only when it improves a bound by at least
    max(1, width >> thr), or empties the interval.
    Returns (closing, trace): closing is None (box still open), ("N",) (the last step in
    the trace emptied an interval) or ("E", sub, i, j) (pair (i, j) fails the EMPTY test)."""
    if trace is None:
        trace = []
    stamp = [1 if (dirty >> p) & 1 else 0 for p in range(n)]
    last = [0] * (n * n)
    clock = 1
    for _ in range(max_sweeps):
        progressed = False
        for i in range(1, n):
            io = i << 2
            row = i * n
            for j in range(i):
                lt = last[row + j]
                if stamp[i] <= lt and stamp[j] <= lt:
                    continue
                jo = j << 2
                clock += 1
                last[row + j] = clock
                px0 = b[io]; px1 = b[io + 1]; py0 = b[io + 2]; py1 = b[io + 3]
                qx0 = b[jo]; qx1 = b[jo + 1]; qy0 = b[jo + 2]; qy1 = b[jo + 3]
                gx = px0 - qx1
                t = qx0 - px1
                if t > gx:
                    gx = t
                if gx < 0:
                    gx = 0
                gy = py0 - qy1
                t = qy0 - py1
                if t > gy:
                    gy = t
                if gy < 0:
                    gy = 0
                if gx * gx + gy * gy > U2:
                    return ("E", 0, i, j), trace
                fx = px1 - qx0
                t = qx1 - px0
                if t > fx:
                    fx = t
                fy = py1 - qy0
                t = qy1 - py0
                if t > fy:
                    fy = t
                if fx * fx + fy * fy < L:
                    return ("E", 1, i, j), trace
                bij = (i << 7) | (j << 3)
                bji = (j << 7) | (i << 3)
                ci = cj = 0
                if i >= 2:
                    r = _tgt(b, io, jo, io + 2, jo + 2, L, U2, thr, trace, bij)
                    if r == 2:
                        return ("N",), trace
                    ci = r
                    r = _tgt(b, io + 2, jo + 2, io, jo, L, U2, thr, trace, bij | 4)
                    if r == 2:
                        return ("N",), trace
                    ci |= r
                if j >= 2:
                    r = _tgt(b, jo, io, jo + 2, io + 2, L, U2, thr, trace, bji)
                    if r == 2:
                        return ("N",), trace
                    cj = r
                    r = _tgt(b, jo + 2, io + 2, jo, io, L, U2, thr, trace, bji | 4)
                    if r == 2:
                        return ("N",), trace
                    cj |= r
                if ci or cj:
                    clock += 1
                    progressed = True
                    if ci:
                        stamp[i] = clock
                    if cj:
                        stamp[j] = clock
        if not progressed:
            break
    return None, trace


def scan_empty(b, n, L, U2):
    """First pair (sub, i, j), i > j, failing the EMPTY test, or None."""
    for i in range(1, n):
        io = i << 2
        px0 = b[io]; px1 = b[io + 1]; py0 = b[io + 2]; py1 = b[io + 3]
        for j in range(i):
            jo = j << 2
            qx0 = b[jo]; qx1 = b[jo + 1]; qy0 = b[jo + 2]; qy1 = b[jo + 3]
            gx = px0 - qx1
            t = qx0 - px1
            if t > gx:
                gx = t
            if gx < 0:
                gx = 0
            gy = py0 - qy1
            t = qy0 - py1
            if t > gy:
                gy = t
            if gy < 0:
                gy = 0
            if gx * gx + gy * gy > U2:
                return (0, i, j)
            fx = px1 - qx0
            t = qx1 - px0
            if t > fx:
                fx = t
            fy = py1 - qy0
            t = qy1 - py0
            if t > fy:
                fy = t
            if fx * fx + fy * fy < L:
                return (1, i, j)
    return None


def pair_empty(b, sub, i, j, L, U2):
    io = i << 2
    jo = j << 2
    if sub == 0:
        gx = max(b[io] - b[jo + 1], b[jo] - b[io + 1], 0)
        gy = max(b[io + 2] - b[jo + 3], b[jo + 2] - b[io + 3], 0)
        return gx * gx + gy * gy > U2
    fx = max(b[io + 1] - b[jo], b[jo + 1] - b[io])
    fy = max(b[io + 3] - b[jo + 2], b[jo + 3] - b[io + 2])
    return fx * fx + fy * fy < L


# ---------------------------------------------------------------------------------------
# Step replay with recomputed witnesses
# ---------------------------------------------------------------------------------------

def apply_steps(b, steps, L, U2):
    """Execute `steps` sequentially on `b` (in place).  Returns the index of the step that
    emptied an interval, or -1."""
    idx = 0
    for code in steps:
        kind = code & 7
        i4 = (code >> 7) << 2
        j4 = ((code >> 3) & 15) << 2
        if kind < 4:
            ta = i4; pa = j4; to = i4 + 2; po = j4 + 2
        else:
            ta = i4 + 2; pa = j4 + 2; to = i4; po = j4
        rule = kind & 3
        if rule < 2:
            g = b[to] - b[po + 1]
            t = b[po] - b[to + 1]
            if t > g:
                g = t
            rem = U2 - g * g if g > 0 else U2
            k = 0 if rem <= 0 else isqrt(rem - 1) + 1
            if rule == 0:
                v = b[pa] - k
                if v > b[ta]:
                    if v > b[ta + 1]:
                        return idx
                    b[ta] = v
            else:
                v = b[pa + 1] + k
                if v < b[ta + 1]:
                    if v < b[ta]:
                        return idx
                    b[ta + 1] = v
        else:
            r = b[to + 1] - b[po]
            t = b[po + 1] - b[to]
            if t > r:
                r = t
            z = L - r * r
            if z > 0:
                k = isqrt(z)
                if rule == 2:
                    v = b[pa + 1] - k
                    if b[ta + 1] < b[pa] + k and v < b[ta + 1]:
                        if v < b[ta]:
                            return idx
                        b[ta + 1] = v
                else:
                    v = b[pa] + k
                    if b[pa + 1] < b[ta] + k and v > b[ta]:
                        if v > b[ta + 1]:
                            return idx
                        b[ta] = v
        idx += 1
    return -1


def step_effect(b, code, L, U2):
    """Effect of one step on `b` (not modified): None when it does not move a bound, else
    (offset, new_value, emptied)."""
    kind = code & 7
    i4 = (code >> 7) << 2
    j4 = ((code >> 3) & 15) << 2
    if kind < 4:
        ta = i4; pa = j4; to = i4 + 2; po = j4 + 2
    else:
        ta = i4 + 2; pa = j4 + 2; to = i4; po = j4
    rule = kind & 3
    if rule < 2:
        g = b[to] - b[po + 1]
        t = b[po] - b[to + 1]
        if t > g:
            g = t
        rem = U2 - g * g if g > 0 else U2
        k = 0 if rem <= 0 else isqrt(rem - 1) + 1
        if rule == 0:
            v = b[pa] - k
            if v > b[ta]:
                return (ta, v, v > b[ta + 1])
        else:
            v = b[pa + 1] + k
            if v < b[ta + 1]:
                return (ta + 1, v, v < b[ta])
    else:
        r = b[to + 1] - b[po]
        t = b[po + 1] - b[to]
        if t > r:
            r = t
        z = L - r * r
        if z > 0:
            k = isqrt(z)
            if rule == 2:
                v = b[pa + 1] - k
                if b[ta + 1] < b[pa] + k and v < b[ta + 1]:
                    return (ta + 1, v, v < b[ta])
            else:
                v = b[pa] + k
                if b[pa + 1] < b[ta] + k and v > b[ta]:
                    return (ta, v, v > b[ta + 1])
    return None


def emit_steps(b, steps, L, U2, S, out):
    """Like apply_steps, but appends one NARROW word (s = 1) per *effective* step to `out`.
    Returns True when the box was emptied (the last word then carries e = 1)."""
    for code in steps:
        kind = code & 7
        i = code >> 7
        j = (code >> 3) & 15
        i4 = i << 2
        j4 = j << 2
        if kind < 4:
            ta = i4; pa = j4; to = i4 + 2; po = j4 + 2
        else:
            ta = i4 + 2; pa = j4 + 2; to = i4; po = j4
        rule = kind & 3
        a = b[ta]
        bb = b[ta + 1]
        if rule < 2:
            g = b[to] - b[po + 1]
            t = b[po] - b[to + 1]
            if t > g:
                g = t
            rem = U2 - g * g if g > 0 else U2
            k = 0 if rem <= 0 else isqrt(rem - 1) + 1
            if rule == 0:
                v = b[pa] - k
                if v <= a:
                    continue
                a = v
            else:
                v = b[pa + 1] + k
                if v >= bb:
                    continue
                bb = v
        else:
            r = b[to + 1] - b[po]
            t = b[po + 1] - b[to]
            if t > r:
                r = t
            z = L - r * r
            if z <= 0:
                continue
            k = isqrt(z)
            if rule == 2:
                v = b[pa + 1] - k
                if not (bb < b[pa] + k and v < bb):
                    continue
                bb = v
            else:
                v = b[pa] + k
                if not (b[pa + 1] < a + k and v > a):
                    continue
                a = v
        e = 1 if a > bb else 0
        if k >> 32:
            raise SystemExit("OPERAND OVERFLOW: NARROW witness")
        out.append(OP_NARROW | 8 | (e << 4) | (i << 6) | (j << 10) | (kind << 14) | (k << 17))
        if e:
            return True
        b[ta] = a
        b[ta + 1] = bb
    return False


# ---------------------------------------------------------------------------------------
# Exact terminal checks (same tests as ISA 4.6 - 4.8; mirrored on the reference semantics)
# ---------------------------------------------------------------------------------------

def farkas_ok(b, n, terms, L, U2):
    """terms: list of (code, w), code = 2*(i*n + j) + t, i < j, w > 0."""
    return farkas_gap(b, n, terms, L, U2) > 0


def farkas_gap(b, n, terms, L, U2):
    """m - rhs of the Farkas test (ISA 4.6): the certificate separates iff this is > 0."""
    cx = [0] * n
    cy = [0] * n
    rhs = 0
    for code, w in terms:
        i, j = divmod(code >> 1, n)
        io = i << 2
        jo = j << 2
        if code & 1:
            sx = b[io] - b[jo + 1] + b[io + 1] - b[jo]
            sy = b[io + 2] - b[jo + 3] + b[io + 3] - b[jo + 2]
            fx = 4 * w * sx
            fy = 4 * w * sy
            rhs += w * (4 * U2 + sx * sx + sy * sy)
        else:
            ax = b[io] - b[jo + 1]
            bx = b[io + 1] - b[jo]
            ay = b[io + 2] - b[jo + 3]
            by = b[io + 3] - b[jo + 2]
            fx = -w * (ax + bx)
            fy = -w * (ay + by)
            rhs -= w * (L + ax * bx + ay * by)
        cx[i] += fx
        cx[j] -= fx
        cy[i] += fy
        cy[j] -= fy
    m = 0
    for i in range(n):
        io = i << 2
        c = cx[i]
        m += c * (b[io] if c >= 0 else b[io + 1])
        c = cy[i]
        m += c * (b[io + 2] if c >= 0 else b[io + 3])
    return m - rhs


def min_reach_pair(b, n):
    """First pair (i < j) minimising reach^2 (the reference's S_max); returns (s_max, i, j)."""
    best = None
    bi = bj = 0
    for i in range(n):
        io = i << 2
        ix0 = b[io]; ix1 = b[io + 1]; iy0 = b[io + 2]; iy1 = b[io + 3]
        for j in range(i + 1, n):
            jo = j << 2
            dx = ix1 - b[jo]
            t = b[jo + 1] - ix0
            if t > dx:
                dx = t
            dy = iy1 - b[jo + 2]
            t = b[jo + 3] - iy0
            if t > dy:
                dy = t
            d2 = dx * dx + dy * dy
            if best is None or d2 < best:
                best = d2
                bi, bj = i, j
    return best, bi, bj


def cone_ok(b, n, a, hx, hy, U, U2, smax=None):
    if smax is None:
        smax = min_reach_pair(b, n)[0]
    ax = U if a else 0
    for j in range(n):
        if j == a:
            continue
        jo = j << 2
        bx0 = b[jo]; bx1 = b[jo + 1]; by0 = b[jo + 2]; by1 = b[jo + 3]
        dxm = max(0, ax - bx1, bx0 - ax)
        dym = max(0, -by1, by0)
        p0 = (ax - bx0) * hx
        p1 = (ax - bx1) * hx
        q0 = -by0 * hy
        q1 = -by1 * hy
        if dxm * dxm + dym * dym <= smax:
            if not (p0 if p0 < p1 else p1) + (q0 if q0 < q1 else q1) > 0:
                return False
        dxM = max(ax - bx0, bx1 - ax)
        dyM = max(-by0, by1)
        if dxM * dxM + dyM * dyM >= U2:
            if not (p0 if p0 > p1 else p1) + (q0 if q0 > q1 else q1) < 0:
                return False
    return True


def local_ok(b, n, tab, pi):
    """tab: signed table T[f][sx][sy] (list of [x_lo, x_hi, y_lo, y_hi]); pi: slot -> vertex."""
    for s in range(n - 2):
        x_lo, x_hi, y_lo, y_hi = tab[pi[s]]
        so = (2 + s) << 2
        if not (x_lo <= b[so] and b[so + 1] <= x_hi and y_lo <= b[so + 2] and b[so + 3] <= y_hi):
            return False
    return True


def local_search(b, n, T):
    """Find (f, sx, sy, pi) with every free box inside the frame table entry, or None."""
    k = n - 2
    for f, tf in enumerate(T):
        for sx in (0, 1):
            for sy in (0, 1):
                tab = tf[sx][sy]
                pi = []
                used = 0
                for s in range(k):
                    so = (2 + s) << 2
                    hit = -1
                    for t in range(k):
                        if (used >> t) & 1:
                            continue
                        x_lo, x_hi, y_lo, y_hi = tab[t]
                        if x_lo <= b[so] and b[so + 1] <= x_hi and y_lo <= b[so + 2] and b[so + 3] <= y_hi:
                            hit = t
                            break
                    if hit < 0:
                        break
                    used |= 1 << hit
                    pi.append(hit)
                if len(pi) == k:
                    return (f, sx, sy, pi)
    return None


# ---------------------------------------------------------------------------------------
# Trees
# ---------------------------------------------------------------------------------------

class Node:
    """kind: "I" interval leaf, "F" Farkas leaf, "C" cone leaf, "L" local leaf, "S" split.
    data: I: closing pair (sub, i, j) or None;  F: list of (code, w);  C: (a, hx, hy);
          L: (f, sx, sy, pi);  S: (point, axis, cut).
    entry: the last entry box for which the subtree was verified (cache)."""
    __slots__ = ("steps", "kind", "data", "left", "right", "entry", "aux")

    def __init__(self, steps, kind, data, left=None, right=None):
        self.steps = steps
        self.kind = kind
        self.data = data
        self.left = left
        self.right = right
        self.entry = None
        self.aux = None           # search metadata (never used for soundness)


class Ctx:
    __slots__ = ("n", "L", "U", "U2", "S", "T", "evals", "repair")

    def __init__(self, n, L, U, T=None):
        self.n = n
        self.L = L
        self.U = U
        self.U2 = U * U
        self.S = 2 * U
        self.T = T or []          # signed frame tables
        self.evals = 0
        self.repair = None        # optional callable(node, box) -> bool (re-optimise a failing terminal)


def evaluate(ctx, node, b_in, pend):
    """True iff the subtree of `node` closes from entry box `b_in` (not modified).
    Verified (node, entry) pairs are appended to `pend`; the caller commits them."""
    if node.entry == b_in:
        return True
    ctx.evals += 1
    b = b_in[:]
    L = ctx.L
    U2 = ctx.U2
    if node.steps and apply_steps(b, node.steps, L, U2) >= 0:
        pend.append((node, b_in, None))
        return True
    kind = node.kind
    newdata = None
    if kind == "S":
        p, ax, cut = node.data
        off = (p << 2) + (ax << 1)
        if not b[off] < cut < b[off + 1]:
            return False
        lb = b[:]                 # entry boxes are stored in `pend`: never alias them
        lb[off + 1] = cut
        if not evaluate(ctx, node.left, lb, pend):
            return False
        b[off] = cut
        if not evaluate(ctx, node.right, b, pend):
            return False
    elif kind == "I":
        d = node.data
        if d is None or not pair_empty(b, d[0], d[1], d[2], L, U2):
            d = scan_empty(b, ctx.n, L, U2)
            if d is None:
                return False
            node.data = d
    elif kind == "F":
        if not farkas_ok(b, ctx.n, node.data, L, U2):
            if ctx.repair is None:
                return False
            newdata = ctx.repair(node, b)
            if newdata is None:
                return False
    elif kind == "C":
        a, hx, hy = node.data
        if not cone_ok(b, ctx.n, a, hx, hy, ctx.U, U2):
            if ctx.repair is None:
                return False
            newdata = ctx.repair(node, b)
            if newdata is None:
                return False
    else:
        f, sx, sy, pi = node.data
        if not local_ok(b, ctx.n, ctx.T[f][sx][sy], pi):
            return False
    pend.append((node, b_in, newdata))
    return True


def commit(pend):
    """Apply a successful evaluation: cache the verified entry boxes and install terminal
    data proposed by the repair hook (the hook's proposals are exact-checked by the hook)."""
    for node, entry, newdata in pend:
        node.entry = entry
        if newdata is not None:
            node.data = newdata


def verify_tree(ctx, root, box):
    """Full re-verification from scratch (clears the caches)."""
    stack = [root]
    while stack:
        nd = stack.pop()
        nd.entry = None
        if nd.kind == "S":
            stack.append(nd.left)
            stack.append(nd.right)
    pend = []
    ok = evaluate(ctx, root, box, pend)
    if ok:
        commit(pend)
    return ok


def postorder(root):
    out = []
    stack = [(root, 0)]
    while stack:
        nd, st = stack.pop()
        if st == 0 and nd.kind == "S":
            stack.append((nd, 1))
            stack.append((nd.right, 0))
            stack.append((nd.left, 0))
        else:
            out.append(nd)
    return out


def minimise_node(ctx, node):
    """Greedy block deletion of the steps of `node` (later blocks first, bisection on
    failure).  The subtree must currently be verified from node.entry.  Returns #deleted."""
    steps = node.steps
    if not steps:
        return 0
    entry = node.entry
    keep = [True] * len(steps)

    def attempt(idxs):
        for t in idxs:
            keep[t] = False
        cur = node.steps
        node.steps = [s for s, kp in zip(steps, keep) if kp]
        node.entry = None
        pend = []
        if evaluate(ctx, node, entry, pend):
            commit(pend)
            return True
        node.steps = cur
        node.entry = entry
        for t in idxs:
            keep[t] = True
        return False

    def rec(idxs):
        if attempt(idxs):
            return
        if len(idxs) == 1:
            return
        mid = len(idxs) // 2
        rec(idxs[mid:])
        rec(idxs[:mid])

    rec(list(range(len(steps))))
    return len(steps) - len(node.steps)


def lazy_delete(ctx, root, box, nodes=None):
    """Bottom-up lazy narrowing over the whole tree (or the given post-ordered nodes)."""
    if root.entry != box:
        if not verify_tree(ctx, root, box):
            raise SystemExit("lazy_delete: tree does not verify before deletion")
    removed = 0
    for nd in (nodes if nodes is not None else postorder(root)):
        if nd.entry is None:
            continue          # unreachable (an ancestor closes the box earlier)
        removed += minimise_node(ctx, nd)
    return removed


def hoist(ctx, root, box):
    """Move a step kept by both children of a split to the split node when the subtree still
    closes (one word instead of two).  Bottom-up, so a step can climb several levels."""
    moved = 0
    for nd in postorder(root):
        if nd.kind != "S" or nd.entry is None:
            continue
        lf, rt = nd.left, nd.right
        if lf.entry is None or rt.entry is None:
            continue
        common = [s for s in dict.fromkeys(lf.steps) if s in set(rt.steps)]
        for s in common:
            ls = lf.steps[:]
            ls.remove(s)
            rs = rt.steps[:]
            rs.remove(s)
            old = (nd.steps, lf.steps, rt.steps, nd.entry, lf.entry, rt.entry)
            nd.steps = nd.steps + [s]
            lf.steps = ls
            rt.steps = rs
            entry = nd.entry
            nd.entry = lf.entry = rt.entry = None
            pend = []
            if evaluate(ctx, nd, entry, pend):
                commit(pend)
                moved += 1
            else:
                nd.steps, lf.steps, rt.steps, nd.entry, lf.entry, rt.entry = old
    return moved


# ---------------------------------------------------------------------------------------
# Emission (ISA words) and chunking
# ---------------------------------------------------------------------------------------

def emit_tree(ctx, root, box):
    """Returns (recs, stats).  rec = [words, left, right, entry_box_signed, typ, residual,
    n_narrow_words] in preorder (the format of compile.chunk_recs).  Subtrees below a node
    whose own steps already empty the box are dropped (the node becomes an interval leaf).
    stats: counts of words by class and of nodes by type; leaf payloads for the checker."""
    n, L, U2, S = ctx.n, ctx.L, ctx.U2, ctx.S
    recs = []
    st = {"narrow": 0, "split": 0, "fterm": 0, "terminal": 0,
          "nodes_I": 0, "nodes_F": 0, "nodes_C": 0, "nodes_L": 0, "nodes_S": 0, "max_depth": 0}
    stack = [(root, box, -1, 0, 0)]
    while stack:
        node, b_in, parent, side, depth = stack.pop()
        if depth > st["max_depth"]:
            st["max_depth"] = depth
        b = b_in[:]
        words = []
        emptied = emit_steps(b, node.steps, L, U2, S, words)
        nnar = len(words)
        idx = len(recs)
        typ = node.kind
        if emptied:
            typ = "I"
            nnar -= 1
            st["terminal"] += 1
        elif typ == "S":
            p, ax, cut = node.data
            off = (p << 2) + (ax << 1)
            if not b[off] < cut < b[off + 1]:
                raise SystemExit("emit: cut not strictly inside")
            c = cut + S
            if c >> 32 or c < 0:
                raise SystemExit("OPERAND OVERFLOW: SPLIT cut")
            words.append(OP_SPLIT | (p << 3) | (ax << 7) | (c << 8))
            st["split"] += 1
            rb = b[:]
            rb[off] = cut
            b[off + 1] = cut
            stack.append((node.right, rb, idx, 2, depth + 1))
            stack.append((node.left, b, idx, 1, depth + 1))
        elif typ == "I":
            d = scan_empty(b, n, L, U2)
            if d is None:
                raise SystemExit("emit: interval leaf not empty")
            words.append(OP_EMPTY | (d[0] << 3) | (d[1] << 4) | (d[2] << 8))
            st["terminal"] += 1
        elif typ == "F":
            if not farkas_ok(b, n, node.data, L, U2):
                raise SystemExit("emit: Farkas leaf not separating")
            for code, w in node.data:
                if code >> 9 or w >> 32 or w <= 0:
                    raise SystemExit("OPERAND OVERFLOW: FTERM")
                words.append(OP_FTERM | (code << 3) | (w << 12))
            words.append(OP_FFIN)
            st["fterm"] += len(node.data)
            st["terminal"] += 1
        elif typ == "C":
            a, hx, hy = node.data
            smax, wi, wj = min_reach_pair(b, n)
            if not cone_ok(b, n, a, hx, hy, ctx.U, U2, smax):
                raise SystemExit("emit: cone leaf fails")
            if abs(hx) >= CONE_OFF or abs(hy) >= CONE_OFF:
                raise SystemExit("OPERAND OVERFLOW: CONE direction")
            words.append(OP_CONE | (a << 3) | (wi << 4) | (wj << 8)
                         | ((hx + CONE_OFF) << 12) | ((hy + CONE_OFF) << 34))
            st["terminal"] += 1
        else:
            f, sx, sy, pi = node.data
            if not local_ok(b, n, ctx.T[f][sx][sy], pi):
                raise SystemExit("emit: local leaf fails")
            w = OP_LOCAL | (f << 3) | (sx << 6) | (sy << 7)
            for s, v in enumerate(pi):
                w |= v << (8 + 4 * s)
            words.append(w)
            st["terminal"] += 1
        st["narrow"] += nnar
        st["nodes_" + typ] += 1
        recs.append([words, -1, -1, b_in, typ, 0, nnar])
        if parent >= 0:
            recs[parent][side] = idx
    return recs, st


def chunk_recs(recs, budget):
    """Greedy bottom-up peeling by word budget (same policy as compile.chunk_recs).
    Returns list of (path, key_box_signed, dep_boxes_signed, words)."""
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
        words = []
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


def tree_size(root):
    nodes = leaves = steps = 0
    stack = [root]
    while stack:
        nd = stack.pop()
        nodes += 1
        steps += len(nd.steps)
        if nd.kind == "S":
            stack.append(nd.left)
            stack.append(nd.right)
        else:
            leaves += 1
    return nodes, leaves, steps
