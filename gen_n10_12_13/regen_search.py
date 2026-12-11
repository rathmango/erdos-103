#!/usr/bin/env python3
"""regen_search.py -- search side of the covering-tree regenerator (Decision 018, M0b).

SEARCH ORACLE ONLY.  This module uses floating point (numpy) and a third-party LP solver
(HiGHS through `highspy`) to *propose* terminals and splits.  Nothing it returns is trusted:
every Farkas / cone / local proposal is re-checked here with the exact integer tests of
regen_core.py before it enters a tree, the emitted program is checked by emulate.py, and
every regenerated Farkas / cone / local leaf is re-checked by the unmodified reference
functions (regen_check.py).

Run through uv with pinned versions, e.g.
    uv run --no-project --python 3.13 --with highspy==1.11.0 --with numpy==2.3.3 \
        python -B gen_n10_12_13/regen.py ...
"""
from __future__ import annotations

import math
import sys

import highspy
import numpy as np

from regen_core import (Ctx, Node, apply_steps, cone_ok, commit, evaluate, farkas_gap, farkas_ok, fbbt,
                        local_search, min_reach_pair, minimise_node, scan_empty, step_effect)


# ---------------------------------------------------------------------------------------
# Farkas LP oracle
# ---------------------------------------------------------------------------------------

class FarkasLP:
    """min t  s.t.  row_r(x) - t <= rhs_r  for the secant (lower) and tangent (upper) row of
    every pair, x in the box.  t* > 0  <=>  the relaxation is infeasible; the row duals are
    then Farkas weights.  Rows are normalised (coordinates / U; lower rows / U^2, upper rows
    / 4U^2), so an LP dual y maps to integer weights  w_lower ~ y,  w_upper ~ y / 4."""

    def __init__(self, n, L, U, wmax=1 << 27):
        self.n = n
        self.L = L
        self.U = U
        self.U2 = U * U
        self.wmax = wmax
        pi, pj = [], []
        for i in range(n):
            for j in range(i + 1, n):
                if j >= 2:
                    pi.append(i)
                    pj.append(j)
        self.pi = np.array(pi)
        self.pj = np.array(pj)
        self.P = len(pi)
        R = 2 * self.P
        self.R = R
        ncol = 2 * n + 1
        self.ncol = ncol
        idx = np.empty((R, 5), dtype=np.int32)
        for half in (0, 1):
            sl = slice(half * self.P, (half + 1) * self.P)
            idx[sl, 0] = 2 * self.pi
            idx[sl, 1] = 2 * self.pj
            idx[sl, 2] = 2 * self.pi + 1
            idx[sl, 3] = 2 * self.pj + 1
            idx[sl, 4] = 2 * n
        self.index = idx.reshape(-1)
        self.start = np.arange(0, 5 * R + 1, 5, dtype=np.int32)
        self.codes = np.concatenate([2 * (self.pi * n + self.pj), 2 * (self.pi * n + self.pj) + 1])
        self.cost = np.zeros(ncol)
        self.cost[-1] = 1.0
        self.row_lower = np.full(R, -highspy.kHighsInf)
        self.h = highspy.Highs()
        self.h.setOptionValue("output_flag", False)
        self.h.setOptionValue("threads", 1)
        self.h.setOptionValue("presolve", "off")
        self.h.setOptionValue("solver", "simplex")
        self.lu = L / self.U2
        self.solves = 0
        self.have_basis = False

    def solve(self, b, rows=None):
        """Returns (t_star, y, x): y = nonnegative row duals (length R), x = primal point
        (normalised coordinates, length 2n).  `rows`: optional index array; all other rows
        are switched off (used to sparsify a certificate)."""
        n, P = self.n, self.P
        B = np.array(b, dtype=np.float64).reshape(n, 4) / self.U
        x0 = B[:, 0]; x1 = B[:, 1]; y0 = B[:, 2]; y1 = B[:, 3]
        I, J = self.pi, self.pj
        ax = x0[I] - x1[J]
        bx = x1[I] - x0[J]
        ay = y0[I] - y1[J]
        by = y1[I] - y0[J]
        sx = ax + bx
        sy = ay + by
        val = np.empty((2 * P, 5))
        val[:P, 0] = -sx; val[:P, 1] = sx; val[:P, 2] = -sy; val[:P, 3] = sy
        val[P:, 0] = sx; val[P:, 1] = -sx; val[P:, 2] = sy; val[P:, 3] = -sy
        val[:, 4] = -1.0
        ub = np.empty(2 * P)
        ub[:P] = -(self.lu + ax * bx + ay * by)
        ub[P:] = 1.0 + (sx * sx + sy * sy) / 4.0
        if rows is not None:
            keep = np.zeros(2 * P, dtype=bool)
            keep[rows] = True
            ub[~keep] = highspy.kHighsInf
        col_lo = np.empty(self.ncol)
        col_hi = np.empty(self.ncol)
        col_lo[0:2 * n:2] = x0; col_hi[0:2 * n:2] = x1
        col_lo[1:2 * n:2] = y0; col_hi[1:2 * n:2] = y1
        col_lo[-1] = -highspy.kHighsInf
        col_hi[-1] = highspy.kHighsInf
        lp = highspy.HighsLp()
        lp.num_col_ = self.ncol
        lp.num_row_ = self.R
        lp.col_cost_ = self.cost
        lp.col_lower_ = col_lo
        lp.col_upper_ = col_hi
        lp.row_lower_ = self.row_lower
        lp.row_upper_ = ub
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_ = self.start
        lp.a_matrix_.index_ = self.index
        lp.a_matrix_.value_ = val.reshape(-1)
        h = self.h
        h.passModel(lp)
        h.run()
        self.solves += 1
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            return -1.0, None, None
        sol = h.getSolution()
        t = h.getInfo().objective_function_value
        y = np.abs(np.array(sol.row_dual))
        x = np.array(sol.col_value)[:2 * n]
        return t, y, x

    def weights(self, y, cap=1 << 27):
        """Integer weights proportional to the duals (not checked)."""
        w = y.copy()
        w[self.P:] *= 0.25
        mx = float(w.max())
        if mx <= 0.0:
            return []
        wi = np.rint(w * (cap / mx)).astype(np.int64)
        return sorted((int(self.codes[r]), int(wi[r])) for r in np.nonzero(wi)[0])

    def certificate(self, b, y, tries=(1 << 27, 1 << 30, (1 << 32) - 1)):
        """Round LP duals to integer weights and verify exactly.  Returns terms or None."""
        P = self.P
        w = y.copy()
        w[P:] *= 0.25
        mx = float(w.max())
        if mx <= 0.0:
            return None
        for cap in tries:
            wi = np.rint(w * (cap / mx)).astype(np.int64)
            nz = np.nonzero(wi)[0]
            terms = [(int(self.codes[r]), int(wi[r])) for r in nz]
            terms.sort()
            if terms and farkas_ok(b, self.n, terms, self.L, self.U2):
                return terms
        return None


# ---------------------------------------------------------------------------------------
# Cone search
# ---------------------------------------------------------------------------------------

def cone_search(b, n, U, U2, scale=1000000):
    """Find (a, hx, hy) passing the exact cone test, or None."""
    smax = min_reach_pair(b, n)[0]
    for a in (0, 1):
        ax = U if a else 0
        vecs = []
        ok = True
        for j in range(n):
            if j == a:
                continue
            jo = j << 2
            bx0 = b[jo]; bx1 = b[jo + 1]; by0 = b[jo + 2]; by1 = b[jo + 3]
            dxm = max(0, ax - bx1, bx0 - ax)
            dym = max(0, -by1, by0)
            near = dxm * dxm + dym * dym <= smax
            dxM = max(ax - bx0, bx1 - ax)
            dyM = max(-by0, by1)
            far = dxM * dxM + dyM * dyM >= U2
            if near and far:
                ok = False
                break
            if near:
                for cx in (bx0, bx1):
                    for cy in (by0, by1):
                        vecs.append((ax - cx, -cy))
            elif far:
                for cx in (bx0, bx1):
                    for cy in (by0, by1):
                        vecs.append((cx - ax, cy))
        if not ok or not vecs:
            continue
        angs = sorted(math.atan2(vy, vx) for vx, vy in vecs if vx or vy)
        if len(angs) != len(vecs):
            continue
        best_gap = -1.0
        best_end = 0.0
        m = len(angs)
        for t in range(m):
            nxt = angs[(t + 1) % m] + (2 * math.pi if t == m - 1 else 0.0)
            gap = nxt - angs[t]
            if gap > best_gap:
                best_gap = gap
                best_end = nxt
        if best_gap <= math.pi + 1e-9:
            continue
        mid = best_end + (2 * math.pi - best_gap) / 2.0
        hx = int(round(math.cos(mid) * scale))
        hy = int(round(math.sin(mid) * scale))
        if (hx or hy) and cone_ok(b, n, a, hx, hy, U, U2, smax):
            return (a, hx, hy)
    return None


# ---------------------------------------------------------------------------------------
# Tree search
# ---------------------------------------------------------------------------------------

def _postorder(root):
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


class Opts:
    def __init__(self, **kw):
        self.thr = 6            # FBBT threshold shift
        self.max_sweeps = 40
        self.topk = 6           # candidates that get an LP lookahead
        self.use_lp = True
        self.use_cone = True
        self.use_local = True
        self.max_nodes = 0      # 0 = unlimited
        self.min_margin = 1e-7
        self.i_max = 8          # interval leaves costing more words than this try a Farkas leaf
        self.cuts = (0.5,)      # cut positions tried per (point, axis), as fractions of the width
        self.score = "prod"     # "prod": product of LP-margin gains; "pow": minimise sum |margin|^p
        self.pw = 1.0
        self.cw = 20.0          # "pow": estimated extra leaves of an open child at the parent's margin
        self.cl = 0.5           # "pow"/"cal": cost of a closed child
        self.m0 = 5e-4          # "cal": LP deficit at which a box needs about two leaves
        self.greedy = 0         # > 0: try steepest-step Farkas chains of at most this many steps
        self.defer_leaf = False # build raw leaves; optimise_leaves() is run afterwards
        self.verbose = False
        self.__dict__.update(kw)


class Probe:
    __slots__ = ("kind", "trace", "data", "box", "margin", "x", "entry")

    def __init__(self, kind, trace, data, box, margin=0.0, x=None, entry=None):
        self.kind = kind
        self.trace = trace
        self.data = data
        self.box = box
        self.margin = margin
        self.x = x
        self.entry = entry


class Searcher:
    def __init__(self, ctx: Ctx, opts: Opts):
        self.ctx = ctx
        self.o = opts
        self.lp = FarkasLP(ctx.n, ctx.L, ctx.U) if opts.use_lp else None
        self.nodes = 0
        self.stat = {"probe": 0, "lp": 0, "lp_fail_exact": 0}
        tw = 0
        for tf in ctx.T:
            for row in tf:
                for tab in row:
                    for e in tab:
                        tw = max(tw, e[1] - e[0], e[3] - e[2])
        self.local_w = tw

    def cheap(self, b, dirty):
        """FBBT + cone + local.  Returns a closed Probe, or an open Probe without LP data."""
        ctx = self.ctx
        self.stat["probe"] += 1
        entry = b[:]
        closing, trace = fbbt(b, ctx.n, ctx.L, ctx.U2, dirty, self.o.max_sweeps, self.o.thr)
        if closing is not None:
            return Probe("I", trace, closing[1:] if closing[0] == "E" else None, None, entry=entry)
        if self.o.use_cone:
            c = cone_search(b, ctx.n, ctx.U, ctx.U2)
            if c is not None:
                return Probe("C", trace, c, b, entry=entry)
        if self.o.use_local and ctx.T:
            wmax = 0
            for t in range(8, 4 * ctx.n, 2):
                w = b[t + 1] - b[t]
                if w > wmax:
                    wmax = w
            if wmax <= self.local_w:
                l = local_search(b, ctx.n, ctx.T)
                if l is not None:
                    return Probe("L", trace, l, b, entry=entry)
        return Probe("O", trace, None, b, None, entry=entry)

    def lp_close(self, pr):
        """Add LP information to an open probe; turns it into an F probe when it closes."""
        if pr.kind != "O" or pr.margin is not None or self.lp is None:
            if pr.margin is None:
                pr.margin = -1.0
            return pr
        self.stat["lp"] += 1
        t, y, x = self.lp.solve(pr.box)
        pr.margin = t
        pr.x = x
        if y is not None and t > self.o.min_margin:
            terms = self.lp.certificate(pr.box, y)
            if terms is not None:
                pr.kind = "F"
                pr.data = terms
            else:
                self.stat["lp_fail_exact"] += 1
        return pr

    def probe(self, b, dirty):
        return self.lp_close(self.cheap(b, dirty))

    def candidates(self, b):
        n = self.ctx.n
        out = []
        for p in range(2, n):
            for ax in (0, 1):
                off = (p << 2) + (ax << 1)
                w = b[off + 1] - b[off]
                if w >= 2:
                    seen = set()
                    for fr in self.o.cuts:
                        cut = b[off] + min(w - 1, max(1, int(w * fr)))
                        if cut not in seen:
                            seen.add(cut)
                            out.append((w, p, ax, cut))
        return out

    def choose(self, pr):
        """Pick a split for the open probe `pr`.  Returns (p, ax, cut, left_probe, right_probe)."""
        b = pr.box
        cands = self.candidates(b)
        if not cands:
            raise SystemExit("regen: open box with no splittable interval")
        tot_w = 0
        for t in range(8, 4 * self.ctx.n, 2):
            tot_w += b[t + 1] - b[t]
        scored = []
        for w, p, ax, cut in cands:
            off = (p << 2) + (ax << 1)
            lb = b[:]
            lb[off + 1] = cut
            rb = b[:]
            rb[off] = cut
            pl = self.cheap(lb, 1 << p)
            prr = self.cheap(rb, 1 << p)
            ncl = (pl.kind != "O") + (prr.kind != "O")
            # cheap gain: relative shrink of the total width of each open child beyond the cut
            g = []
            for q in (pl, prr):
                if q.kind != "O":
                    g.append(1.0)
                else:
                    tw = 0
                    qb = q.box
                    for t in range(8, 4 * self.ctx.n, 2):
                        tw += qb[t + 1] - qb[t]
                    g.append(max(0.0, 1.0 - tw / max(1, tot_w - (w - (w >> 1)))))
            scored.append((ncl, (g[0] + 1e-3) * (g[1] + 1e-3), w, p, ax, cut, pl, prr))
        scored.sort(key=lambda s: (s[0], s[1], s[2]), reverse=True)
        if self.lp is None or scored[0][0] == 2:
            s = scored[0]
            return s[3], s[4], s[5], s[6], s[7]
        mp = pr.margin if pr.margin is not None else -1.0
        den = max(1e-12, -mp)
        best = None
        for s in scored[:self.o.topk]:
            pl, prr = self.lp_close(s[6]), self.lp_close(s[7])
            ncl = (pl.kind != "O") + (prr.kind != "O")
            gs = []
            for q in (pl, prr):
                if q.kind != "O":
                    gs.append(1.0)
                else:
                    gs.append(min(1.0, max(0.0, (q.margin - mp) / den)))
            if self.o.score == "pow":
                est = 0.0
                for q in (pl, prr):
                    if q.kind == "O":
                        est += 1.0 + (max(0.0, -q.margin) / den) ** self.o.pw * self.o.cw
                    else:
                        est += self.o.cl
                key = (-est, s[1], s[2])
            elif self.o.score == "cal":
                # calibrated size model: an open box of LP deficit m needs about 1 + (m / m0)^pw leaves
                est = 0.0
                for q in (pl, prr):
                    if q.kind == "O":
                        est += 2.0 + (max(0.0, -q.margin) / self.o.m0) ** self.o.pw
                    else:
                        est += self.o.cl
                key = (-est, s[1], s[2])
            else:
                key = (ncl, (gs[0] + 1e-3) * (gs[1] + 1e-3), s[1], s[2])
            if best is None or key > best[0]:
                best = (key, s)
            if ncl == 2 and self.o.score == "prod":
                break
        s = best[1]
        return s[3], s[4], s[5], s[6], s[7]

    def build(self, box, dirty=-1):
        """Regenerate a covering tree for `box`.  Returns the root Node (eager traces)."""
        sys.setrecursionlimit(20000)
        pr = self.probe(box[:], dirty)
        return self._build(pr)

    def _build(self, pr):
        self.nodes += 1
        if self.o.max_nodes and self.nodes > self.o.max_nodes:
            raise RuntimeError("node budget exceeded")
        if pr.kind != "O":
            if self.o.defer_leaf:
                return Node(pr.trace, pr.kind, pr.data)
            return self.leaf(pr)
        p, ax, cut, pl, prr = self.choose(pr)
        pl = self.lp_close(pl)
        prr = self.lp_close(prr)
        node = Node(pr.trace, "S", (p, ax, cut))
        node.aux = pr.margin
        pr.box = None
        node.left = self._build(pl)
        node.right = self._build(prr)
        return node

    # -----------------------------------------------------------------------------------
    # Portfolio: rebuild medium-size subtrees with other search settings, keep the smallest
    # -----------------------------------------------------------------------------------

    def improve(self, root, box, variants, lo, hi, slack=1.0):
        """For every split node whose subtree has between `lo` and `hi` nodes (outermost
        first), rebuild the subtree from its entry box with each option set in `variants`
        (node budget = current best size * slack) and keep the smallest.  Returns the new
        root and the number of replaced subtrees."""
        ctx = self.ctx
        base = self.o
        size = {}
        for nd in _postorder(root):
            size[id(nd)] = 1 if nd.kind != "S" else 1 + size[id(nd.left)] + size[id(nd.right)]
        holder = Node([], "S", None, root, None)
        stack = [(root, box, holder, 0)]
        replaced = 0
        while stack:
            node, b_in, parent, side = stack.pop()
            if node.kind != "S":
                continue
            sz = size[id(node)]
            if sz < lo:
                continue
            if sz < hi:
                best = node
                best_sz = sz
                for v in variants:
                    kw = dict(base.__dict__)
                    kw.update(v)
                    kw["defer_leaf"] = True
                    kw["max_nodes"] = int(best_sz * slack) - 1
                    self.o = Opts(**kw)
                    self.nodes = 0
                    try:
                        cand = self.build(b_in)
                    except RuntimeError:
                        continue
                    finally:
                        self.o = base
                    csz = self.nodes
                    if csz < best_sz:
                        best, best_sz = cand, csz
                if best is not node:
                    replaced += 1
                    if side == 0:
                        parent.left = best
                    else:
                        parent.right = best
                continue
            b = b_in[:]
            if apply_steps(b, node.steps, ctx.L, ctx.U2) >= 0:
                continue
            p, ax, cut = node.data
            off = (p << 2) + (ax << 1)
            rb = b[:]
            rb[off] = cut
            b[off + 1] = cut
            stack.append((node.right, rb, node, 1))
            stack.append((node.left, b, node, 0))
        return holder.left, replaced

    def optimise_leaves(self, root, box):
        """Replace every raw leaf by its optimised form (leaf())."""
        ctx = self.ctx
        if root.kind != "S":
            return self.leaf(Probe(root.kind, root.steps, root.data, None, entry=box[:]))
        stack = [(root, box)]
        while stack:
            node, b_in = stack.pop()
            b = b_in[:]
            if apply_steps(b, node.steps, ctx.L, ctx.U2) >= 0:
                node.kind = "I"
                node.data = None
                node.left = node.right = None
                continue
            p, ax, cut = node.data
            off = (p << 2) + (ax << 1)
            rb = b[:]
            rb[off] = cut
            b[off + 1] = cut
            for side, ch, cb in ((0, node.left, b), (1, node.right, rb)):
                if ch.kind == "S":
                    stack.append((ch, cb))
                else:
                    new = self.leaf(Probe(ch.kind, ch.steps, ch.data, None, entry=cb))
                    if side == 0:
                        node.left = new
                    else:
                        node.right = new
        return root

    # -----------------------------------------------------------------------------------
    # Leaf optimisation (word lookahead at the terminals)
    # -----------------------------------------------------------------------------------

    def lp_terms(self, box, rows=None):
        """Max-margin Farkas certificate for `box` (exact-checked), or None."""
        if self.lp is None:
            return None
        self.stat["lp"] += 1
        t, y, _x = self.lp.solve(box, rows)
        if y is None or t <= self.o.min_margin:
            return None
        return self.lp.certificate(box, y)

    def sparsify(self, box, terms):
        """Greedy removal of Farkas terms (smallest weight first) while a re-optimised
        certificate on the remaining rows still closes `box`.  Exact-checked."""
        lp = self.lp
        if lp is None:
            return terms
        row_of = {int(c): r for r, c in enumerate(lp.codes)}
        cur = terms
        changed = True
        while changed and len(cur) > 1:
            changed = False
            for code, _w in sorted(cur, key=lambda cw: cw[1]):
                rows = np.array([row_of[c] for c, _ in cur if c != code])
                cand = self.lp_terms(box, rows)
                if cand is not None and len(cand) < len(cur):
                    cur = cand
                    changed = True
                    break
        return cur

    def reduce_steps(self, entry, steps, closes):
        """Greedy block deletion of `steps` (later blocks first) such that the box obtained
        from `entry` is still empty or `closes(box)` holds.  Returns the kept steps."""
        ctx = self.ctx
        keep = [True] * len(steps)
        cur = [steps]

        def attempt(idxs):
            for t in idxs:
                keep[t] = False
            trial = [st for st, kp in zip(steps, keep) if kp]
            b = entry[:]
            if apply_steps(b, trial, ctx.L, ctx.U2) >= 0 or closes(b):
                cur[0] = trial
                return True
            for t in idxs:
                keep[t] = True
            return False

        def rec(idxs):
            if attempt(idxs) or len(idxs) == 1:
                return
            mid = len(idxs) // 2
            rec(idxs[mid:])
            rec(idxs[:mid])

        if steps:
            rec(list(range(len(steps))))
        return cur[0]

    def greedy_chain(self, entry, max_len):
        """Steepest-step chain towards a Farkas leaf: solve the LP on the current box, score
        every single step by the exact dual bound of the current weights on the stepped box,
        take the best one, repeat.  Returns (steps, kind, terms) with kind "F" or "I"
        (a step emptied the box), or None."""
        ctx = self.ctx
        lp = self.lp
        n, L, U2 = ctx.n, ctx.L, ctx.U2
        b = entry[:]
        chain = []
        while True:
            self.stat["lp"] += 1
            t, y, _x = lp.solve(b)
            if y is None:
                return None
            if t > self.o.min_margin:
                terms = lp.certificate(b, y)
                if terms is not None:
                    return chain, "F", terms
            if len(chain) >= max_len:
                return None
            terms = lp.weights(y)
            if not terms:
                return None
            pts = set()
            for code, _w in terms:
                i, j = divmod(code >> 1, n)
                pts.add(i)
                pts.add(j)
            base = farkas_gap(b, n, terms, L, U2)
            best = None
            for i in pts:
                if i < 2:
                    continue
                for j in range(n):
                    if j == i:
                        continue
                    c0 = (i << 7) | (j << 3)
                    for kind in range(8):
                        eff = step_effect(b, c0 | kind, L, U2)
                        if eff is None:
                            continue
                        off, v, emptied = eff
                        if emptied:
                            return chain + [c0 | kind], "I", None
                        old = b[off]
                        b[off] = v
                        g = farkas_gap(b, n, terms, L, U2)
                        b[off] = old
                        if best is None or g > best[0]:
                            best = (g, c0 | kind, off, v)
            if best is None or best[0] <= base:
                return None
            b[best[2]] = best[3]
            chain.append(best[1])

    def greedy_leaf(self, entry, limit):
        """Leaf from a steepest-step chain costing fewer than `limit` words, or None."""
        if self.lp is None or not self.o.greedy:
            return None
        ctx = self.ctx
        r = self.greedy_chain(entry, min(self.o.greedy, max(0, limit - 2)))
        if r is None:
            return None
        self.stat["greedy"] = self.stat.get("greedy", 0) + 1
        steps, kind, terms = r
        if kind == "I":
            steps = self.reduce_steps(entry, steps, lambda b: scan_empty(b, ctx.n, ctx.L, ctx.U2) is not None)
            return Node(steps, "I", None) if len(steps) + 1 < limit else None
        steps = self.reduce_steps(entry, steps, lambda bb: self.lp_terms(bb) is not None)
        b = entry[:]
        if apply_steps(b, steps, ctx.L, ctx.U2) >= 0:
            return Node(steps, "I", None) if len(steps) + 1 < limit else None
        terms = self.lp_terms(b)
        if terms is None or len(steps) + len(terms) + 1 >= limit:
            return None
        self.stat["greedy_win"] = self.stat.get("greedy_win", 0) + 1
        return Node(steps, "F", terms)

    def leaf(self, pr):
        nd = self.leaf0(pr)
        if nd.kind in ("I", "F") and self.o.greedy:
            cost = len(nd.steps) + 1 + (len(nd.data) if nd.kind == "F" else 0)
            if cost > self.o.i_max:
                g = self.greedy_leaf(pr.entry, cost)
                if g is not None:
                    return g
        return nd

    def leaf0(self, pr):
        """Build the cheapest leaf for a closed probe (words = kept steps + terminal words)."""
        ctx = self.ctx
        entry = pr.entry
        L, U2, n = ctx.L, ctx.U2, ctx.n
        if pr.kind == "I":
            steps = self.reduce_steps(entry, pr.trace, lambda b: scan_empty(b, n, L, U2) is not None)
            best = Node(steps, "I", None)
            cost = len(steps) + 1
            if self.lp is not None and cost > self.o.i_max:
                # Farkas after a prefix of the minimal chain: find the shortest prefix that closes
                lo, hi = 0, len(steps)          # invariant: prefix `hi` closes (I or F)
                found = None
                while lo < hi:
                    mid = (lo + hi) // 2
                    b = entry[:]
                    apply_steps(b, steps[:mid], L, U2)
                    terms = self.lp_terms(b)
                    if terms is not None:
                        found = (mid, terms, b)
                        hi = mid
                    else:
                        lo = mid + 1
                if found is not None:
                    k, terms, b = found
                    fsteps = self.reduce_steps(entry, steps[:k], lambda bb: self.lp_terms(bb) is not None)
                    b = entry[:]
                    if apply_steps(b, fsteps, L, U2) < 0:
                        terms = self.lp_terms(b)
                        if terms is not None:
                            sp = self.sparsify(b, terms)
                            if len(fsteps) + len(sp) + 1 < cost:
                                self.stat["i_to_f"] = self.stat.get("i_to_f", 0) + 1
                                return Node(fsteps, "F", terms)
            return best
        if pr.kind == "F":
            fsteps = self.reduce_steps(entry, pr.trace, lambda bb: self.lp_terms(bb) is not None)
            b = entry[:]
            if apply_steps(b, fsteps, L, U2) >= 0:
                return Node(fsteps, "I", None)
            terms = self.lp_terms(b)
            if terms is None:
                return Node(pr.trace, "F", pr.data)
            return Node(fsteps, "F", terms)
        if pr.kind == "C":
            csteps = self.reduce_steps(entry, pr.trace, lambda bb: cone_search(bb, n, ctx.U, U2) is not None)
            b = entry[:]
            if apply_steps(b, csteps, L, U2) >= 0:
                return Node(csteps, "I", None)
            c = cone_search(b, n, ctx.U, U2)
            if c is None:
                return Node(pr.trace, "C", pr.data)
            return Node(csteps, "C", c)
        return Node(pr.trace, pr.kind, pr.data)

    # -----------------------------------------------------------------------------------
    # Hooks used by the lazy-narrowing pass
    # -----------------------------------------------------------------------------------

    def repair(self, node, b):
        """Re-optimise a failing Farkas or cone terminal on box `b` (exact-checked)."""
        self.stat["repair"] = self.stat.get("repair", 0) + 1
        if node.kind == "F":
            return self.lp_terms(b)
        if node.kind == "C":
            return cone_search(b, self.ctx.n, self.ctx.U, self.ctx.U2)
        return None

    def polish(self, root, box):
        """Final pass: sparsify every Farkas leaf on its final (lazy) box."""
        ctx = self.ctx
        stack = [(root, box)]
        saved = 0
        while stack:
            node, b_in = stack.pop()
            b = b_in[:]
            if apply_steps(b, node.steps, ctx.L, ctx.U2) >= 0:
                continue
            if node.kind == "S":
                p, ax, cut = node.data
                off = (p << 2) + (ax << 1)
                rb = b[:]
                rb[off] = cut
                b[off + 1] = cut
                stack.append((node.right, rb))
                stack.append((node.left, b))
            elif node.kind == "F":
                terms = self.lp_terms(b) or node.data
                sp = self.sparsify(b, terms)
                if len(sp) < len(node.data) and farkas_ok(b, ctx.n, sp, ctx.L, ctx.U2):
                    saved += len(node.data) - len(sp)
                    node.data = sp
        return saved
