#!/usr/bin/env python3
"""
Zero-Dependency Independent Exact Integer/Rational Verifier for:
    Theorem: D(11) = sqrt(z_11*) and h(11) = infinity
where z_11* is the unique root in (8.22, 8.23) of
    P_11(z) = 9 z^4 - 90 z^3 + 132 z^2 - 6 z + 19.

Uses ONLY the Python standard library (fractions, gzip, hashlib, itertools, json, math, pathlib, sys).
ZERO floating-point arithmetic enters any proof-critical decision.

Run with:
    python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as R
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import time

CERT_PATH = Path(__file__).resolve().parent / "n11_certificate.json.gz"
RECEIPT_PATH = Path(__file__).resolve().parent / "n11_verification_receipt.json"
EXPECTED_P11 = [19, -6, 132, -90, 9]  # lo-to-hi: 19 - 6z + 132z^2 - 90z^3 + 9z^4


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact Closed Rational Interval Arithmetic (Zero Floats!)
# ---------------------------------------------------------------------------

class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = R(lo)
        hi = lo if hi is None else R(hi)
        check(lo <= hi, "invalid interval")
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        o = o if isinstance(o, Box) else Box(o)
        return Box(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o):
        return Box(o) + self

    def __sub__(self, o):
        o = o if isinstance(o, Box) else Box(o)
        return Box(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return Box(o) - self

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __mul__(self, o):
        o = o if isinstance(o, Box) else Box(o)
        vals = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Box(min(vals), max(vals))

    def __rmul__(self, o):
        return Box(o) * self

    def __truediv__(self, o):
        o = o if isinstance(o, Box) else Box(o)
        check(o.lo > 0 or o.hi < 0, "interval division by zero")
        return self * Box(R(1, 1) / o.hi, R(1, 1) / o.lo)

    def square(self):
        if self.lo <= 0 <= self.hi:
            return Box(0, max(self.lo * self.lo, self.hi * self.hi))
        a, b = self.lo * self.lo, self.hi * self.hi
        return Box(min(a, b), max(a, b))

    def sqrt(self):
        check(self.lo >= 0, "sqrt of negative interval")
        scale = 1 << 245
        s2 = scale * scale
        lo_int = math.isqrt((self.lo.numerator * s2) // self.lo.denominator)
        hi_num = self.hi.numerator * s2
        hi_q = hi_num // self.hi.denominator
        hi_int = math.isqrt(hi_q)
        if hi_int * hi_int * self.hi.denominator < hi_num:
            hi_int += 1
        return Box(R(lo_int, scale), R(hi_int, scale))

    def inside(self, a, b) -> bool:
        return a <= self.lo and self.hi <= b


# ---------------------------------------------------------------------------
# Exact Polynomial Arithmetic & Sturm / F_5 Irreducibility Verification
# ---------------------------------------------------------------------------

def p_trim(p: list[R]) -> list[R]:
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def p_add(a: list[R], b: list[R], s: R = R(1)) -> list[R]:
    m = max(len(a), len(b))
    out = [R(0)] * m
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += s * b[i]
    return p_trim(out)


def p_mul(a: list[R], b: list[R]) -> list[R]:
    if not a or not b:
        return []
    out = [R(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return p_trim(out)


def p_rem(a: list[R], b: list[R]) -> list[R]:
    a = p_trim(a)
    b = p_trim(b)
    check(bool(b), "polynomial division by zero")
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db:
        q = a[-1] / lb
        shift = len(a) - 1 - db
        for i in range(db + 1):
            a[shift + i] -= q * b[i]
        a = p_trim(a)
    return a


def p_eval(p: list[R], x):
    acc = Box(0) if isinstance(x, Box) else R(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def sturm_variations(p_int: list[int], x: R) -> int:
    p = [R(c) for c in p_int]
    dp = [R(i * c) for i, c in enumerate(p_int)][1:]
    seq = [p_trim(p), p_trim(dp)]
    while len(seq[-1]) > 1:
        r = p_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    check(len(seq[-1]) == 1, "polynomial must be square-free for Sturm sequence")
    signs = []
    for poly in seq:
        v = p_eval(poly, x)
        if v != 0:
            signs.append(1 if v > 0 else -1)
    return sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)


def check_quartic_irreducible_mod5(p_int: list[int]) -> None:
    """Exact proof that degree-4 P_11 is irreducible over F_5 (hence over Q)."""
    check(len(p_int) == 5 and p_int[4] % 5 != 0, "quartic leading coeff mod 5")
    # 1. No linear roots in F_5
    for x in range(5):
        val = sum(c * pow(x, i, 5) for i, c in enumerate(p_int)) % 5
        check(val != 0, f"quartic has root {x} mod 5")
    # 2. No monic quadratic factor x^2 + ax + b divides P_11 mod 5
    inv_lc = pow(p_int[4] % 5, -1, 5)
    monic = [(c * inv_lc) % 5 for c in p_int]
    for a in range(5):
        for b in range(5):
            # Divide monic (deg 4) by [b, a, 1] in F_5[x]
            rem = list(monic)
            for shift in (2, 1, 0):
                q = rem[shift + 2]
                rem[shift + 2] = 0
                rem[shift + 1] = (rem[shift + 1] - q * a) % 5
                rem[shift] = (rem[shift] - q * b) % 5
            check(rem[0] != 0 or rem[1] != 0, f"quartic divisible by x^2+{a}x+{b} mod 5")


# ---------------------------------------------------------------------------
# Section 1 & 2 Verification: Core B_10*, Rattler Disk, 6 Integer Lemma 3.1 Frames
# ---------------------------------------------------------------------------

def verify_core_and_rattler(core: dict, U: int):
    p_int = core["polynomial_lo_to_hi"]
    check(p_int == EXPECTED_P11, "P_11 polynomial mismatch")
    check_quartic_irreducible_mod5(p_int)

    z_lo = R(core["z_bracket"][0])
    z_hi = R(core["z_bracket"][1])
    check(z_lo < z_hi and z_hi - z_lo <= R(1, 10**60), "z bracket precision")
    check(R(822, 100) < z_lo and z_hi < R(823, 100), "z bracket outer window")
    p_r = [R(c) for c in p_int]
    check(p_eval(p_r, z_lo) * p_eval(p_r, z_hi) < 0, "P_11 sign change on z bracket")
    check(sturm_variations(p_int, z_lo) - sturm_variations(p_int, z_hi) == 1, "unique Sturm root in z bracket")
    check(sturm_variations(p_int, R(822, 100)) - sturm_variations(p_int, R(823, 100)) == 1, "unique Sturm root in (8.22, 8.23)")

    z_box = Box(z_lo, z_hi)
    D_box = z_box.sqrt()
    d_lo_30, d_hi_30 = core["D_digits_30"]
    check(D_box.inside(R(d_lo_30, 10**30), R(d_hi_30, 10**30)), "30-digit D_11* enclosure")

    L11 = core["L_11"]
    check(type(L11) is int and L11 * z_hi <= U * U and (L11 + 1) * z_lo > U * U, "exact L_11 = floor(U^2 / z_11*)")

    # Exact Q(z_11*) verification of all 45 core pairs
    eisen = core["core_eisenstein_polys"]
    check(len(eisen) == 10, "10 core points")
    eisen_r = [([R(c) for c in pt[0]], [R(c) for c in pt[1]]) for pt in eisen]
    unit_set = {tuple(e) for e in core["unit_edges"]}
    diam_set = {tuple(e) for e in core["diam_edges"]}
    check(len(unit_set) == 12 and len(diam_set) == 6 and unit_set.isdisjoint(diam_set), "edge counts")

    unit_found = []
    diam_found = []
    min_inactive_unit_gap = None
    min_inactive_diam_gap = None
    for i, j in itertools.combinations(range(10), 2):
        du = p_add(eisen_r[i][0], eisen_r[j][0], R(-1))
        dv = p_add(eisen_r[i][1], eisen_r[j][1], R(-1))
        dsq_poly = p_add(p_add(p_mul(du, du), p_mul(du, dv)), p_mul(dv, dv))
        if (i, j) in unit_set:
            check(not p_rem(p_add(dsq_poly, [R(1)], R(-1)), p_r), f"unit edge {(i, j)} not exact mod P_11")
            unit_found.append([i, j])
        elif (i, j) in diam_set:
            check(not p_rem(p_add(dsq_poly, [R(0), R(1)], R(-1)), p_r), f"diam edge {(i, j)} not exact mod P_11")
            diam_found.append([i, j])
        else:
            val_iv = p_eval(dsq_poly, z_box)
            check(val_iv.lo > 1 and val_iv.hi < z_lo, f"inactive pair {(i, j)} not strictly inside (1, z_11*)")
            ug = val_iv.lo - 1
            dg = z_lo - val_iv.hi
            min_inactive_unit_gap = ug if min_inactive_unit_gap is None else min(min_inactive_unit_gap, ug)
            min_inactive_diam_gap = dg if min_inactive_diam_gap is None else min(min_inactive_diam_gap, dg)

    check(unit_found == core["unit_edges"] and diam_found == core["diam_edges"], "exact core contact graph")

    # Convert B_10* to exact outward Cartesian Box coordinates: (u + v/2, v * sqrt(3)/2)
    sqrt3_box = Box(3).sqrt()
    cart_boxes = []
    for u_p, v_p in eisen_r:
        u_iv = p_eval(u_p, z_box)
        v_iv = p_eval(v_p, z_box)
        cart_boxes.append((u_iv + v_iv * R(1, 2), v_iv * sqrt3_box * R(1, 2)))

    # Verify certified open rattler disk B_{eps}(p_11^cert) strictly inside F_1(B_10*, D_11*)
    rd = core["rattler_disk"]
    rx = Box(R(rd["center_cartesian"][0]))
    ry = Box(R(rd["center_cartesian"][1]))
    eps = R(rd["radius"])
    check(eps > 0, "positive rattler radius")
    min_rat_unit_clear = None
    min_rat_diam_clear = None
    for idx, (qx, qy) in enumerate(cart_boxes):
        dist_iv = ((rx - qx).square() + (ry - qy).square()).sqrt()
        check(dist_iv.lo > 1 + eps, f"rattler disk violates unit sep at core {idx}")
        check(dist_iv.hi < D_box.lo - eps, f"rattler disk violates diam bound at core {idx}")
        uc = dist_iv.lo - 1
        dc = D_box.lo - dist_iv.hi
        min_rat_unit_clear = uc if min_rat_unit_clear is None else min(min_rat_unit_clear, uc)
        min_rat_diam_clear = dc if min_rat_diam_clear is None else min(min_rat_diam_clear, dc)

    return z_box, D_box, cart_boxes, L11, float(min_rat_unit_clear), float(min_rat_diam_clear)


def verify_frames_exact(frames: list[dict], z_box: Box, cart_boxes, unit_edges, diam_edges, U: int):
    check(len(frames) == 6 and [f["anchor"] for f in frames] == diam_edges, "6 diameter frames match diam_edges")
    radii = []
    for f in frames:
        a, b = f["anchor"]
        vx = cart_boxes[b][0] - cart_boxes[a][0]
        vy = cart_boxes[b][1] - cart_boxes[a][1]
        centers = f["centers"]
        check(len(centers) == 10, "10 frame centers")
        for i, (px, py) in enumerate(cart_boxes):
            dx = px - cart_boxes[a][0]
            dy = py - cart_boxes[a][1]
            # Exact similarity division by z = ||v||^2
            nx = (dx * vx + dy * vy) / z_box
            ny = (dy * vx - dx * vy) / z_box
            c_i = centers[i]
            check(len(c_i) == 2 and type(c_i[0]) is int and type(c_i[1]) is int, "integer frame centers")
            check((nx * U).inside(c_i[0] - 1, c_i[0] + 1), f"frame x center out of +-1 enclosure at {i}")
            check((ny * U).inside(c_i[1] - 1, c_i[1] + 1), f"frame y center out of +-1 enclosure at {i}")
        check(centers[a] == [0, 0] and centers[b] == [U, 0], "frame anchor endpoints")

        moving = [j for j in range(10) if j not in (a, b)]
        edges = [(i, j, -1) for i, j in unit_edges] + [(i, j, 1) for i, j in diam_edges if [i, j] != [a, b]]
        check(len(edges) == 17 and len(f["weights"]) == 32, "17 active edges, 32 positive-span LPs")
        radius = f["radius"]
        unit = f["weight_scale"]
        check(type(radius) is int and radius > 1 and type(unit) is int and unit > 0, "radius & weight_scale")

        for k, w in enumerate(f["weights"]):
            check(len(w) == 17 and all(type(x) is int and x >= 0 for x in w), "nonnegative integer weights")
            residual = 0
            for col in range(16):
                pt = moving[col // 2]
                d_ax = col % 2
                total = 0
                for coeff, (ei, ej, sgn) in zip(w, edges):
                    if pt == ei or pt == ej:
                        delta = centers[pt][d_ax] - centers[ei + ej - pt][d_ax]
                        total += coeff * sgn * 2 * delta
                target = (1 if k % 2 == 0 else -1) if col == k // 2 else 0
                residual += abs(total - U * unit * target)
            # Exact Huang Lemma 3.1 integer error budget: +-1 center -> <= 4 per entry, 4 entries/edge -> 16*sum(w)
            check(residual + (16 + 8 * radius) * sum(w) < U * unit, f"Lemma 3.1 pure-integer radius check failed at dir {k}")
        radii.append(radius)
    return radii


# ---------------------------------------------------------------------------
# Section 3 Verification: Grid B Soundness & Full 75,790-Root Tree Replay
# ---------------------------------------------------------------------------

def gap(a, b) -> int:
    return max(0, a[0] - b[1], b[0] - a[1])


def reach(a, b) -> int:
    return max(a[1] - b[0], b[1] - a[0])


def possible(p, q, lo: int, hi: int) -> bool:
    return gap(p[0], q[0]) ** 2 + gap(p[1], q[1]) ** 2 <= hi and reach(p[0], q[0]) ** 2 + reach(p[1], q[1]) ** 2 >= lo


def ceil_isqrt(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1


def narrow_axis(interval, other, min_o: int, max_o: int, lo: int, hi: int):
    a, b = interval
    c, d = other
    rem_hi = hi - min_o * min_o
    if rem_hi < 0:
        return 1, 0
    upper = ceil_isqrt(rem_hi)
    u = a if a >= c - upper else c - upper
    v = b if b <= d + upper else d + upper
    z = lo - max_o * max_o
    if z > 0:
        lower = math.isqrt(z)
        if b - c < lower and d - lower < v:
            v = d - lower
        if d - a < lower and c + lower > u:
            u = c + lower
    return u, v


def propagate(boxes, lo: int, hi: int):
    pts = list(boxes)
    n = len(pts)
    for _ in range(5):
        changed = False
        for i in range(1, n):
            for j in range(i):
                px, py = pts[i]
                qx, qy = pts[j]
                nx = max(0, px[0] - qx[1], qx[0] - px[1])
                ny = max(0, py[0] - qy[1], qy[0] - py[1])
                if nx * nx + ny * ny > hi:
                    return None
                fx = max(px[1] - qx[0], qx[1] - px[0])
                fy = max(py[1] - qy[0], qy[1] - py[0])
                if fx * fx + fy * fy < lo:
                    return None
                npx = narrow_axis(px, qx, ny, fy, lo, hi)
                if npx[0] > npx[1]:
                    return None
                npy = narrow_axis(py, qy, nx, fx, lo, hi)
                if npy[0] > npy[1]:
                    return None
                nqx = narrow_axis(qx, px, ny, fy, lo, hi)
                if nqx[0] > nqx[1]:
                    return None
                nqy = narrow_axis(qy, py, nx, fx, lo, hi)
                if nqy[0] > nqy[1]:
                    return None
                newp = (npx, npy)
                newq = (nqx, nqy)
                if newp != pts[i]:
                    pts[i] = newp
                    changed = True
                if newq != pts[j]:
                    pts[j] = newq
                    changed = True
        if not changed:
            break
    return pts


def verify_cone(pts, a: int, hx: int, hy: int, U: int, U2: int) -> None:
    check(pts[0] == ((0, 0), (0, 0)) and pts[1] == ((U, U), (0, 0)), "fixed diameter anchors")
    check(type(a) is int and a in (0, 1), "cone anchor index")
    check(type(hx) is int and type(hy) is int and (hx != 0 or hy != 0), "nonzero integer cone vector")
    n = len(pts)
    # Exact upper bound S_max >= s* = (U / D*)^2 for any global minimizer in pts
    s_max = None
    for i in range(n):
        ix0, ix1 = pts[i][0]
        iy0, iy1 = pts[i][1]
        for j in range(i + 1, n):
            jx0, jx1 = pts[j][0]
            jy0, jy1 = pts[j][1]
            dx_max = max(ix1 - jx0, jx1 - ix0)
            dy_max = max(iy1 - jy0, jy1 - iy0)
            d2 = dx_max * dx_max + dy_max * dy_max
            if s_max is None or d2 < s_max:
                s_max = d2

    ax = 0 if a == 0 else U
    ay = 0
    for j in range(n):
        if j == a:
            continue
        bx0, bx1 = pts[j][0]
        by0, by1 = pts[j][1]
        dx_min = max(0, ax - bx1, bx0 - ax)
        dy_min = max(0, ay - by1, by0 - ay)
        if dx_min * dx_min + dy_min * dy_min <= s_max:
            min_dot = min((ax - bx0) * hx, (ax - bx1) * hx) + min((ay - by0) * hy, (ay - by1) * hy)
            check(min_dot > 0, f"cone unit separation failed at j={j}")
        dx_max = max(ax - bx0, bx1 - ax)
        dy_max = max(ay - by0, by1 - ay)
        if dx_max * dx_max + dy_max * dy_max >= U2:
            max_dot = max((ax - bx0) * hx, (ax - bx1) * hx) + max((ay - by0) * hy, (ay - by1) * hy)
            check(max_dot < 0, f"cone diameter separation failed at j={j}")


def verify_farkas(pts, data, lo: int, U2: int) -> None:
    check(isinstance(data, list) and len(data) > 0, "nonempty Farkas data")
    coef = [[0, 0] for _ in pts]
    rhs = 0
    for entry in data:
        check(isinstance(entry, list) and len(entry) == 2, "Farkas entry pair")
        code, w = entry
        check(type(code) is int and type(w) is int and w > 0, "Farkas multiplier types")
        i, j = divmod(code // 2, 11)
        check(0 <= i < j < 11, "Farkas edge indices")
        if code % 2:
            rhs += 4 * w * U2
        else:
            rhs -= w * lo
        for d in (0, 1):
            a = pts[i][d][0] - pts[j][d][1]
            b = pts[i][d][1] - pts[j][d][0]
            s = a + b
            if code % 2:
                factor = 4 * w * s
                rhs += w * s * s
            else:
                factor = -w * s
                rhs -= w * a * b
            coef[i][d] += factor
            coef[j][d] -= factor
    minimum = sum(
        (c0 * p[0][0] if c0 >= 0 else c0 * p[0][1]) + (c1 * p[1][0] if c1 >= 0 else c1 * p[1][1])
        for p, (c0, c1) in zip(pts, coef)
    )
    check(minimum > rhs, "nonseparating Farkas certificate")


def enumerate_grid_b_roots(U: int, lo: int):
    U2 = U * U
    check(U % 32 == 0, "U divisible by 32 for exact Grid B")
    dx = U // 4
    dy = (7 * U) // 32
    ymax_U = (7 * U) // 8
    # Exact Grid B soundness checks:
    check(4 * ymax_U * ymax_U > 3 * U2, "Grid B covers [-sqrt(3)/2, sqrt(3)/2]")
    check(dx * dx + dy * dy < lo, "Grid B cell diag^2 < L_11 (at most 1 point per cell)")

    ends = (((0, 0), (0, 0)), ((U, U), (0, 0)))
    cells = [
        ((ix * dx, (ix + 1) * dx), (-ymax_U + iy * dy, -ymax_U + (iy + 1) * dy))
        for ix in range(4)
        for iy in range(8)
    ]
    pool = [i for i, c in enumerate(cells) if all(possible(c, e, lo, U2) for e in ends)]
    m = len(pool)
    compat = [0] * m
    for a in range(m):
        for b in range(a + 1, m):
            if possible(cells[pool[a]], cells[pool[b]], lo, U2):
                compat[a] |= 1 << b
                compat[b] |= 1 << a
    is_upper = [1 if (pool[a] % 8) >= 4 else 0 for a in range(m)]
    idx_to_pos = {pool[a]: a for a in range(m)}
    mirror_pos = [idx_to_pos[8 * (3 - pool[a] // 8) + (pool[a] % 8)] for a in range(m)]

    roots = []
    chosen = [0] * 9
    pop8 = [bin(i).count("1") for i in range(256)]

    def popcnt(x: int) -> int:
        c = 0
        while x:
            c += pop8[x & 255]
            x >>= 8
        return c

    def dfs(depth: int, avail: int, ucnt: int):
        need = 9 - depth
        if depth == 9:
            if ucnt >= 5:
                mir = sorted(mirror_pos[x] for x in chosen)
                if mir >= chosen:
                    roots.append(list(ends) + [cells[pool[v]] for v in chosen])
            return
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if popcnt(nxt) >= need - 1:
                chosen[depth] = v
                dfs(depth + 1, nxt, ucnt + is_upper[v])

    dfs(0, (1 << m) - 1, 0)
    return roots


def verify_global_tree(tree: dict, frames: list[dict], L11: int):
    U = tree["grid_U"]
    U2 = U * U
    check(tree["n"] == 11 and tree["nx"] == 4 and tree["ny"] == 8 and tree["ymax_num"] == 7 and tree["ymax_den"] == 8, "Grid B metadata")
    check(tree["lower_squared_grid"] == L11, "tree L_11 matches core L_11")

    roots = enumerate_grid_b_roots(U, L11)
    n_roots = len(roots)
    check(n_roots == tree["roots"] == 75790, f"expected 75,790 Grid B roots, got {n_roots}")

    nontrivial = tree["nontrivial"]
    check(
        all(k.isascii() and k.isdigit() and str(int(k)) == k and 0 <= int(k) < n_roots for k in nontrivial),
        "extraneous or non-canonical nontrivial keys",
    )

    counts = Counter()
    local_by_frame = Counter()
    max_depth = 0

    for r_idx, root_boxes in enumerate(roots):
        node = nontrivial.get(str(r_idx), 0)
        # Iterative verification stack to avoid recursion depth limits
        stack = [(root_boxes, node, 0)]
        while stack:
            bs, nd, depth = stack.pop()
            if depth > max_depth:
                max_depth = depth
            pts = propagate(bs, L11, U2)
            if nd == 0:
                check(pts is None, f"unexcluded interval leaf at root {r_idx}, depth {depth}")
                counts["interval"] += 1
                continue
            check(pts is not None and isinstance(nd, list) and len(nd) >= 2, f"malformed nonempty node at root {r_idx}")
            tag = nd[0]
            if tag == "C":
                check(len(nd) == 4, "malformed cone leaf")
                verify_cone(pts, nd[1], nd[2], nd[3], U, U2)
                counts["cone"] += 1
            elif tag == "F":
                check(len(nd) == 2, "malformed Farkas leaf")
                verify_farkas(pts, nd[1], L11, U2)
                counts["dual"] += 1
            elif tag == "L":
                check(len(nd) == 3, "malformed local rigidity leaf")
                meta, labels_10 = nd[1], nd[2]
                check(isinstance(meta, list) and len(meta) == 3, "local tag tuple")
                f_idx, sx, sy = meta
                check(type(f_idx) is int and 0 <= f_idx < 6 and sx in (0, 1) and sy in (0, 1), "local tag values")
                check(
                    isinstance(labels_10, list)
                    and len(labels_10) == 10
                    and all(type(x) is int and 0 <= x < 11 for x in labels_10)
                    and len(set(labels_10)) == 10,
                    "labels_10 injection into 0..10",
                )
                frame = frames[f_idx]
                fa, fb = frame["anchor"]
                expected_anchors = (1, 0) if sx else (0, 1)
                check((labels_10[fa], labels_10[fb]) == expected_anchors, "rigidity frame anchor mapping")
                rad = frame["radius"]
                centers = frame["centers"]
                for core_k in range(10):
                    slot = labels_10[core_k]
                    cx, cy = centers[core_k]
                    tx = U - cx if sx else cx
                    ty = -cy if sy else cy
                    (bx0, bx1), (by0, by1) = pts[slot]
                    # +1 accounts for |U*B_10* - c| <= 1, giving |X - B_10*| <= rad
                    check(
                        max(abs(bx0 - tx), abs(bx1 - tx), abs(by0 - ty), abs(by1 - ty)) + 1 <= rad,
                        f"local leaf outside certified Lemma 3.1 neighborhood at root {r_idx}, core {core_k}",
                    )
                counts["local"] += 1
                local_by_frame[str(f_idx)] += 1
            else:
                check(len(nd) == 5, f"malformed split node at root {r_idx}")
                idx, axis, cut, left_nd, right_nd = nd
                check(type(idx) is int and 2 <= idx < 11 and axis in (0, 1) and type(cut) is int, "split header")
                lo_c, hi_c = pts[idx][axis]
                check(lo_c < cut < hi_c, f"split cut outside box at root {r_idx}")
                left_bs = list(pts)
                right_bs = list(pts)
                if axis == 0:
                    left_bs[idx] = ((lo_c, cut), pts[idx][1])
                    right_bs[idx] = ((cut, hi_c), pts[idx][1])
                else:
                    left_bs[idx] = (pts[idx][0], (lo_c, cut))
                    right_bs[idx] = (pts[idx][0], (cut, hi_c))
                counts["split"] += 1
                stack.append((right_bs, right_nd, depth + 1))
                stack.append((left_bs, left_nd, depth + 1))

    total_leaves = counts["interval"] + counts["cone"] + counts["dual"] + counts["local"]
    check(total_leaves == n_roots + counts["split"], "tree partition identity leaves == roots + splits")
    check(dict(counts) == tree["counts"], f"count mismatch: {dict(counts)} != {tree['counts']}")
    check(total_leaves == tree["total_leaves"], "total_leaves mismatch")
    check(max_depth == tree["depth"], f"depth mismatch: {max_depth} != {tree['depth']}")
    return dict(counts), total_leaves, max_depth, dict(sorted(local_by_frame.items()))


def main() -> None:
    t0 = time.time()
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else CERT_PATH
    receipt_path = Path(sys.argv[2]) if len(sys.argv) > 2 else RECEIPT_PATH
    gz_bytes = cert_path.read_bytes()
    gz_sha = hashlib.sha256(gz_bytes).hexdigest()
    raw_bytes = gzip.decompress(gz_bytes)
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))

    check(cert.get("schema") == "erdos103_n11_exact_certificate_v1", "certificate schema")
    U = cert["global_tree"]["grid_U"]
    check(type(U) is int and U == (1 << 25), "grid_U == 2^25")

    z_box, D_box, cart_boxes, L11, rat_uc, rat_dc = verify_core_and_rattler(cert["core_algebra"], U)
    radii = verify_frames_exact(
        cert["local_frames"],
        z_box,
        cart_boxes,
        cert["core_algebra"]["unit_edges"],
        cert["core_algebra"]["diam_edges"],
        U,
    )
    counts, total_leaves, max_depth, local_by_frame = verify_global_tree(cert["global_tree"], cert["local_frames"], L11)

    receipt = {
        "status": "PASS",
        "theorem": "D(11) = sqrt(z_11*) and h(11) = infinity (computer-assisted exact integer/rational verification)",
        "certificate_gz_sha256": gz_sha,
        "certificate_raw_sha256": raw_sha,
        "L_11": L11,
        "frame_radii_grid": radii,
        "rattler_disk_radius": cert["core_algebra"]["rattler_disk"]["radius"],
        "rattler_min_unit_clearance_gt": round(rat_uc, 9),
        "rattler_min_diam_clearance_gt": round(rat_dc, 9),
        "global_proof": {
            "roots": 75790,
            "total_leaves": total_leaves,
            "depth": max_depth,
            "counts": counts,
            "local_leaves_by_frame": local_by_frame,
        },
        "elapsed_sec": round(time.time() - t0, 3),
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS")


if __name__ == "__main__":
    main()
