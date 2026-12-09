#!/usr/bin/env python3
"""
Independent Zero-Dependency Pure-Python (`stdlib`-only) Layer-1 Exact Verifier
for Spec 008 Certificates (`n = 12`, `n = 10`, `n = 13` — Erdős Problem #103).

Spec: `research/specs/008-cpu-direct-n12-n10-n13-exact-certification.spec.md`

Strictly enforces:
  - ZERO third-party dependencies (runnable cleanly with `python3 -B -I -S`).
  - ZERO floating-point arithmetic in ANY proof-critical decision (`int` & `Fraction` only).
  - Strict JSON cleanliness (rejects JSON floats, NaN/Infinity, booleans, nulls,
    duplicate object keys, non-canonical rational strings, and extraneous keys).
  - All 4 Spec 008 Soundness & Completeness Locks:
      * Lock 1: Normalization-by-diam(A) reduction, grid height, cell exclusivity,
                and exact integer cutoff L_n = floor(U_n^2 / z_n*).
      * Lock 2: Exact full-orbit V_4 `min_lex` canonical root regeneration from scratch
                (including independent exact-integer 2-sweep FBBT on all 1,133,982
                4x9 canonical 11-cliques for n = 13 -> 132,528 surviving roots).
      * Lock 3: Single-root square-root-free frame congruence (`h(n) = 1`) via exact
                Q(sqrt(3)) algebra (`n = 12`) or exact rational Krawczyk contraction +
                square-root-free quadratic frame propagation + Rabin modular irreducibility +
                exact Sturm isolation + Kronecker RUR algebraic proof in Q[z]/(P_n(z))
                (`n = 10`, `n = 13`), plus min_active_degree(S_n*) >= 3 (z_0 = 0).
      * Lock 4: Exact interval-tolerant Lemma 3.1 (`qf in {8, 2, 0}`) over Q_f* +
                outward transformed Q_f* endpoint containment on every local leaf `"L"`
                with explicit `(frame_id, v4_op, perm pi)` bijection on `{0..k-1}`,
                plus exact integer verification of all `"interval"`, `"C"`, `"F"`, and
                binary `"split"` nodes (`leaves == roots + splits`).

Usage:
    python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py <cert.json.gz> [--receipt <receipt.json>]
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as R
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import sys
import time


class VerifyError(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def req_int(val: object, msg: str = "expected strict integer") -> int:
    check(type(val) is int, msg)
    return val  # type: ignore[return-value]


_CANON_RAT_RE = re.compile(r"^-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?\Z")


def parse_strict_rat(val: object, msg: str = "expected canonical rational string") -> R:
    check(type(val) is str, msg)
    s: str = val  # type: ignore[assignment]
    check(s != "-0" and not s.startswith("-0/") and _CANON_RAT_RE.match(s) is not None, f"{msg}: {s!r}")
    if "/" not in s:
        return R(int(s), 1)
    num_s, den_s = s.split("/")
    return R(int(num_s), int(den_s))


def strict_json_loads(raw_bytes: bytes) -> dict:
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifyError(f"Invalid UTF-8 in certificate JSON: {exc}") from exc

    def _reject_float(tok: str):
        raise VerifyError(f"JSON float forbidden in exact certificate: {tok}")

    def _reject_const(tok: str):
        raise VerifyError(f"JSON constant {tok} forbidden in exact certificate")

    def _no_dup_object_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
        out: dict[str, object] = {}
        for k, v in pairs:
            if v is None or type(v) is bool:
                raise VerifyError(f"JSON null/boolean forbidden in exact certificate at key {k!r}")
            if k in out:
                raise VerifyError(f"Duplicate JSON key: {k!r}")
            out[k] = v
        return out

    try:
        obj = json.loads(
            text,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_object_pairs,
        )
    except VerifyError:
        raise
    except Exception as exc:
        raise VerifyError(f"Malformed JSON: {exc}") from exc

    def _scan_no_bool_null_in_lists(node: object) -> None:
        if node is None or type(node) is bool or type(node) is float:
            raise VerifyError("JSON null/boolean/float forbidden in exact certificate array")
        if type(node) is list:
            for item in node:
                _scan_no_bool_null_in_lists(item)
        elif type(node) is dict:
            for item in node.values():
                if type(item) is list or type(item) is dict:
                    _scan_no_bool_null_in_lists(item)

    check(type(obj) is dict, "Certificate root must be JSON object")
    _scan_no_bool_null_in_lists(obj)
    return obj  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# 1. Exact Closed Rational Interval Box & Field Q(sqrt(3)) (Zero Floats!)
# ---------------------------------------------------------------------------

class RatBox:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: R | int, hi: R | int | None = None) -> None:
        lo_r = lo if type(lo) is R else R(lo)
        hi_r = lo_r if hi is None else (hi if type(hi) is R else R(hi))
        check(lo_r <= hi_r, "Reversed RatBox interval")
        self.lo: R = lo_r
        self.hi: R = hi_r

    def inside(self, a: R, b: R) -> bool:
        return a <= self.lo and self.hi <= b

    def max_abs(self) -> R:
        a = -self.lo if self.lo < 0 else self.lo
        b = -self.hi if self.hi < 0 else self.hi
        return b if a < b else a

    def __add__(self, o: RatBox) -> RatBox:
        return RatBox(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: RatBox) -> RatBox:
        return RatBox(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> RatBox:
        return RatBox(-self.hi, -self.lo)

    def __mul__(self, o: RatBox) -> RatBox:
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return RatBox(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    def __truediv__(self, o: RatBox) -> RatBox:
        check(o.lo > 0 or o.hi < 0, "RatBox division across zero")
        return self * RatBox(R(1, 1) / o.hi, R(1, 1) / o.lo)

    def square(self) -> RatBox:
        a = self.lo * self.lo
        b = self.hi * self.hi
        if self.lo <= 0 <= self.hi:
            return RatBox(R(0), b if a < b else a)
        return RatBox(a, b) if a <= b else RatBox(b, a)

    def sqrt_outward(self) -> RatBox:
        check(self.lo >= 0, "RatBox.sqrt_outward on negative interval")
        scale = 1 << 245
        s2 = scale * scale
        lo_int = math.isqrt((self.lo.numerator * s2) // self.lo.denominator)
        hi_num = self.hi.numerator * s2
        hi_int = math.isqrt(hi_num // self.hi.denominator)
        if hi_int * hi_int * self.hi.denominator < hi_num:
            hi_int += 1
        return RatBox(R(lo_int, scale), R(hi_int, scale))


class Q3:
    __slots__ = ("a", "b")

    def __init__(self, a: R | int, b: R | int = 0) -> None:
        self.a: R = a if type(a) is R else R(a)
        self.b: R = b if type(b) is R else R(b)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Q3) and self.a == o.a and self.b == o.b

    def __add__(self, o: Q3) -> Q3:
        return Q3(self.a + o.a, self.b + o.b)

    def __sub__(self, o: Q3) -> Q3:
        return Q3(self.a - o.a, self.b - o.b)

    def __mul__(self, o: Q3) -> Q3:
        return Q3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self) -> Q3:
        norm = self.a * self.a - 3 * self.b * self.b
        check(norm != 0, "Q(sqrt(3)) division by zero")
        return Q3(self.a / norm, -self.b / norm)

    def __truediv__(self, o: Q3) -> Q3:
        return self * o.inv()

    def to_ratbox(self, s3_box: RatBox) -> RatBox:
        return RatBox(self.a) + RatBox(self.b) * s3_box


# ---------------------------------------------------------------------------
# 2. Exact Polynomials, Sturm Root Isolation, & Rabin Modular Irreducibility
# ---------------------------------------------------------------------------

def p_trim(p: list[R]) -> list[R]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def p_add(a: list[R], b: list[R], sign: int = 1) -> list[R]:
    m = max(len(a), len(b))
    out = [R(0)] * m
    for i, x in enumerate(a):
        out[i] += x
    if sign >= 0:
        for i, y in enumerate(b):
            out[i] += y
    else:
        for i, y in enumerate(b):
            out[i] -= y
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
    a_c = p_trim(a)
    b_c = p_trim(b)
    check(len(b_c) > 0, "Polynomial division by zero")
    db = len(b_c) - 1
    lb = b_c[-1]
    while len(a_c) - 1 >= db:
        q = a_c[-1] / lb
        sh = len(a_c) - 1 - db
        for i in range(db + 1):
            a_c[sh + i] -= q * b_c[i]
        a_c = p_trim(a_c)
    return a_c


def p_eval_rat(p: list[R], x: R) -> R:
    acc = R(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def p_eval_box(p: list[R], x: RatBox) -> RatBox:
    acc = RatBox(R(0))
    for c in reversed(p):
        acc = acc * x + RatBox(c)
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
    check(len(seq[-1]) == 1, "Polynomial not square-free in Sturm sequence")
    signs: list[int] = []
    for poly in seq:
        v = p_eval_rat(poly, x)
        if v != 0:
            signs.append(1 if v > 0 else -1)
    return sum(1 for a, b in zip(signs, signs[1:]) if a != b)


def is_small_prime(p: int) -> bool:
    if p < 2 or p > 10000:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def verify_rabin_irreducible_mod_p(poly_int: list[int], p: int) -> None:
    check(len(poly_int) >= 2 and poly_int[-1] == 1 and poly_int[0] != 0, "Minimal polynomial must be monic with c_0 != 0")
    check(is_small_prime(p), f"Invalid Rabin prime {p}")
    deg = len(poly_int) - 1

    f_mod = [c % p for c in poly_int]
    while f_mod and f_mod[-1] == 0:
        f_mod.pop()
    check(len(f_mod) - 1 == deg and f_mod[-1] == 1, "Leading term vanished mod p")

    def mul_fp(a: list[int], b: list[int]) -> list[int]:
        if not a or not b:
            return []
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[i + j] = (out[i + j] + x * y) % p
        while out and out[-1] == 0:
            out.pop()
        return out

    def rem_fp(a: list[int], b: list[int]) -> list[int]:
        ac = list(a)
        while ac and ac[-1] == 0:
            ac.pop()
        bc = list(b)
        while bc and bc[-1] == 0:
            bc.pop()
        check(bool(bc), "F_p polynomial division by zero")
        inv_lb = pow(bc[-1], -1, p)
        db = len(bc) - 1
        while len(ac) - 1 >= db:
            q = (ac[-1] * inv_lb) % p
            sh = len(ac) - 1 - db
            for i in range(db + 1):
                ac[sh + i] = (ac[sh + i] - q * bc[i]) % p
            while ac and ac[-1] == 0:
                ac.pop()
        return ac

    def gcd_monic_fp(a: list[int], b: list[int]) -> list[int]:
        while b:
            a, b = b, rem_fp(a, b)
        check(bool(a), "Unexpected zero gcd in Rabin test")
        inv_lc = pow(a[-1], -1, p)
        return [(c * inv_lc) % p for c in a]

    def frob_step(g: list[int]) -> list[int]:
        res = [1]
        cur = g
        e = p
        while e > 0:
            if e & 1:
                res = rem_fp(mul_fp(res, cur), f_mod)
            e >>= 1
            if e > 0:
                cur = rem_fp(mul_fp(cur, cur), f_mod)
        return res

    prime_divs: list[int] = []
    tmp = deg
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            prime_divs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        prime_divs.append(tmp)

    check_steps = {deg // q for q in prime_divs}
    x_poly = [0, 1]
    cur = rem_fp(x_poly, f_mod)
    for step in range(1, deg + 1):
        cur = frob_step(cur)
        if step in check_steps:
            diff = list(cur)
            while len(diff) < 2:
                diff.append(0)
            diff[1] = (diff[1] - 1) % p
            while diff and diff[-1] == 0:
                diff.pop()
            check(bool(diff), f"Rabin Frobenius x^(p^{step}) == x mod f")
            g = gcd_monic_fp(f_mod, diff)
            check(g == [1], f"Rabin gcd(f, x^(p^{step}) - x) != 1 mod {p}")
    check(cur == x_poly, f"Rabin Frobenius x^(p^{deg}) != x mod f mod {p}")


# ---------------------------------------------------------------------------
# 3. Lock 3 Exact Krawczyk, Eisenstein Polynomial Span, & Kronecker RUR Verifiers
# ---------------------------------------------------------------------------

def build_eisenstein_quad(
    forms: list[list[R]], i: int, j: int, kind: int, d: int
) -> dict[tuple[int, int], R]:
    du = [a - b for a, b in zip(forms[2 * i], forms[2 * j])]
    dv = [a - b for a, b in zip(forms[2 * i + 1], forms[2 * j + 1])]
    poly: dict[tuple[int, int], R] = {}
    for s in range(d):
        diag = du[s] * du[s] + du[s] * dv[s] + dv[s] * dv[s]
        if diag != 0:
            poly[(s, s)] = diag
        for t in range(s):
            cross = 2 * du[t] * du[s] + du[t] * dv[s] + du[s] * dv[t] + 2 * dv[t] * dv[s]
            if cross != 0:
                poly[(t, s)] = cross
    if kind == 1:
        nv = poly.get((0, 0), R(0)) - R(1)
        if nv == 0:
            poly.pop((0, 0), None)
        else:
            poly[(0, 0)] = nv
    else:
        nv = poly.get((0, d), R(0)) - R(1)
        if nv == 0:
            poly.pop((0, d), None)
        else:
            poly[(0, d)] = nv
    return poly


def verify_all_edges_in_eisenstein_span(
    forms: list[list[R]],
    eqs: list[tuple[int, int, int]],
    all_edges: list[tuple[int, int, int]],
    d: int,
) -> None:
    basis: dict[tuple[int, int], dict[tuple[int, int], R]] = {}

    def reduce_poly(row: dict[tuple[int, int], R]) -> dict[tuple[int, int], R]:
        p = dict(row)
        while p:
            piv = max(p)
            if piv not in basis:
                break
            c = p[piv]
            for term, coeff in basis[piv].items():
                nv = p.get(term, R(0)) - c * coeff
                if nv == 0:
                    p.pop(term, None)
                else:
                    p[term] = nv
        return p

    for ei, ej, ek in eqs:
        red = reduce_poly(build_eisenstein_quad(forms, ei, ej, ek, d))
        check(bool(red), "Redundant equation in 7x7 Eisenstein system")
        piv = max(red)
        lc = red[piv]
        basis[piv] = {k: v / lc for k, v in red.items()}

    for ei, ej, ek in all_edges:
        red = reduce_poly(build_eisenstein_quad(forms, ei, ej, ek, d))
        check(not red, f"Active edge {(ei, ej, ek)} failed exact reduction to 7x7 Eisenstein system")


def verify_krawczyk_linear_step(
    dim: int,
    radius: R,
    Y_scale: int,
    Y_int: list[list[int]],
    F_c: list[R],
    J_Q: list[list[RatBox]],
) -> None:
    check(dim > 0 and radius > 0 and Y_scale > 0, "Invalid Krawczyk dim/radius/Y_scale")
    check(len(Y_int) == dim and len(F_c) == dim and len(J_Q) == dim, "Krawczyk matrix size mismatch")
    inv_scale = R(1, Y_scale)
    inv_scale_box = RatBox(inv_scale)

    for a in range(dim):
        row_y = Y_int[a]
        check(len(row_y) == dim, "Krawczyk Y row len != dim")
        yfc_num = R(0)
        for t in range(dim):
            yat = row_y[t]
            if yat != 0 and F_c[t] != 0:
                yfc_num += yat * F_c[t]
        yfc_abs = abs(yfc_num * inv_scale)

        row_sum = R(0)
        for b in range(dim):
            lo_acc = R(0)
            hi_acc = R(0)
            for t in range(dim):
                yat = row_y[t]
                if yat == 0:
                    continue
                j_tb = J_Q[t][b]
                if j_tb.lo == 0 and j_tb.hi == 0:
                    continue
                if yat > 0:
                    lo_acc += yat * j_tb.lo
                    hi_acc += yat * j_tb.hi
                else:
                    lo_acc += yat * j_tb.hi
                    hi_acc += yat * j_tb.lo
            sum_yj = RatBox(lo_acc, hi_acc) * inv_scale_box
            m_ab = (RatBox(R(1)) - sum_yj) if a == b else (-sum_yj)
            row_sum += m_ab.max_abs()

        check(row_sum < 1, f"Krawczyk ||I - Y J(Q)||_inf >= 1 at row {a}")
        check(yfc_abs + radius * row_sum < radius, f"Krawczyk K(Q) subset int(Q) failed at row {a}")


def verify_frame0_cartesian_krawczyk(
    fk: dict,
    n: int,
    expected_anchor0: tuple[int, int],
    all_active_set: set[tuple[int, int, int]],
    max_allowed_radius: R,
) -> tuple[list[tuple[RatBox, RatBox]], RatBox]:
    anc = fk["anchor"]
    check(type(anc) is list and len(anc) == 2, "frame0_krawczyk anchor len != 2")
    a0, b0 = req_int(anc[0]), req_int(anc[1])
    check((a0, b0) == expected_anchor0, "frame0_krawczyk anchor != diam_edges[0]")

    k_free = n - 2
    dim = 2 * k_free + 1
    mov_raw = fk["moving_vertices"]
    check(type(mov_raw) is list and len(mov_raw) == k_free, "moving_vertices len != n - 2")
    mov = [req_int(v) for v in mov_raw]
    expected_mov = [i for i in range(n) if i not in (a0, b0)]
    check(mov == expected_mov, "moving_vertices mismatch")
    mpos = {v: idx for idx, v in enumerate(mov)}

    eq_raw = fk["equations"]
    check(type(eq_raw) is list and len(eq_raw) == dim, "frame0_krawczyk equations len != 2k + 1")
    eqs: list[tuple[int, int, int]] = []
    seen_pairs: set[tuple[int, int]] = set()
    for item in eq_raw:
        check(type(item) is list and len(item) == 3, "equation triple len != 3")
        ei, ej, ek = req_int(item[0]), req_int(item[1]), req_int(item[2])
        check(0 <= ei < ej < n and (ei, ej) != (a0, b0) and ek in (1, 2), "invalid frame0 equation")
        check((ei, ej, ek) in all_active_set, "frame0 equation not in active edges")
        check((ei, ej) not in seen_pairs, "duplicate pair in frame0 equations")
        seen_pairs.add((ei, ej))
        eqs.append((ei, ej, ek))

    c_raw = fk["center"]
    check(type(c_raw) is list and len(c_raw) == dim, "frame0 center len != 2k + 1")
    center = [parse_strict_rat(v, "frame0 center") for v in c_raw]
    radius = parse_strict_rat(fk["radius"], "frame0 radius")
    check(R(0) < radius <= max_allowed_radius, "frame0 radius out of certified range")

    Y_scale = req_int(fk["Y_scale"], "frame0 Y_scale")
    check(Y_scale > 0, "frame0 Y_scale <= 0")
    y_raw = fk["Y_int"]
    check(type(y_raw) is list and len(y_raw) == dim, "Y_int rows != dim")
    Y_int: list[list[int]] = []
    for row in y_raw:
        check(type(row) is list and len(row) == dim, "Y_int cols != dim")
        Y_int.append([req_int(v, "Y_int entry") for v in row])

    c_pts = [(R(0), R(0))] * n
    c_pts[a0] = (R(0), R(0))
    c_pts[b0] = (R(1), R(0))

    Q0_pts = [(RatBox(0), RatBox(0))] * n
    Q0_pts[a0] = (RatBox(0), RatBox(0))
    Q0_pts[b0] = (RatBox(1), RatBox(0))
    for t, v in enumerate(mov):
        cx, cy = center[2 * t], center[2 * t + 1]
        c_pts[v] = (cx, cy)
        Q0_pts[v] = (RatBox(cx - radius, cx + radius), RatBox(cy - radius, cy + radius))

    u_c = center[2 * k_free]
    u_box = RatBox(u_c - radius, u_c + radius)
    check(u_box.lo > 0 and u_box.hi < 1, "frame0 u_box must lie strictly in (0, 1)")

    zero_rb = RatBox(0)
    two_rb = RatBox(2)
    neg_two_rb = RatBox(-2)
    F_c: list[R] = []
    J_Q: list[list[RatBox]] = [[zero_rb] * dim for _ in range(dim)]

    for r_idx, (ei, ej, ek) in enumerate(eqs):
        cdx = c_pts[ei][0] - c_pts[ej][0]
        cdy = c_pts[ei][1] - c_pts[ej][1]
        F_c.append((cdx * cdx + cdy * cdy) - (u_c if ek == 1 else R(1)))

        qdx = Q0_pts[ei][0] - Q0_pts[ej][0]
        qdy = Q0_pts[ei][1] - Q0_pts[ej][1]
        if ei in mpos:
            pi = 2 * mpos[ei]
            J_Q[r_idx][pi] = two_rb * qdx
            J_Q[r_idx][pi + 1] = two_rb * qdy
        if ej in mpos:
            pj = 2 * mpos[ej]
            J_Q[r_idx][pj] = neg_two_rb * qdx
            J_Q[r_idx][pj + 1] = neg_two_rb * qdy
        if ek == 1:
            J_Q[r_idx][2 * k_free] = RatBox(-1)

    verify_krawczyk_linear_step(dim, radius, Y_scale, Y_int, F_c, J_Q)

    active_pairs = {(ei, ej) for ei, ej, _ in all_active_set}
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) in active_pairs:
                continue
            d2 = (Q0_pts[i][0] - Q0_pts[j][0]).square() + (Q0_pts[i][1] - Q0_pts[j][1]).square()
            check(d2.lo > u_box.hi and d2.hi < 1, f"Inactive pair {(i, j)} not strictly in (u, 1) on Q_0*")

    return Q0_pts, u_box


def propagate_frame_quadratic_from_frame0(
    Q0_pts: list[tuple[RatBox, RatBox]], f_idx: int, a_f: int, b_f: int
) -> list[tuple[RatBox, RatBox]]:
    n = len(Q0_pts)
    if f_idx == 0:
        check(
            Q0_pts[a_f][0].lo == 0 == Q0_pts[a_f][0].hi
            and Q0_pts[a_f][1].lo == 0 == Q0_pts[a_f][1].hi
            and Q0_pts[b_f][0].lo == 1 == Q0_pts[b_f][0].hi
            and Q0_pts[b_f][1].lo == 0 == Q0_pts[b_f][1].hi,
            "Frame 0 anchors must be exact (0,0) and (1,0)",
        )
        return list(Q0_pts)

    dvx = Q0_pts[b_f][0] - Q0_pts[a_f][0]
    dvy = Q0_pts[b_f][1] - Q0_pts[a_f][1]
    norm2 = dvx.square() + dvy.square()
    check(norm2.lo <= 1 <= norm2.hi, "Quadratic frame propagation unit-vector norm^2 check failed")

    Qf = [(RatBox(0), RatBox(0))] * n
    Qf[a_f] = (RatBox(0), RatBox(0))
    Qf[b_f] = (RatBox(1), RatBox(0))
    for k in range(n):
        if k == a_f or k == b_f:
            continue
        dx = Q0_pts[k][0] - Q0_pts[a_f][0]
        dy = Q0_pts[k][1] - Q0_pts[a_f][1]
        Qf[k] = (dx * dvx + dy * dvy, dy * dvx - dx * dvy)
    return Qf


def verify_kronecker_rur_witness(
    rur: dict,
    n: int,
    p_int: list[int],
    z_outer_box: RatBox,
    all_edges: list[tuple[int, int, int]],
    anchor0: tuple[int, int],
    Q0_target: list[tuple[RatBox, RatBox]],
    u_target: RatBox,
) -> None:
    P_rat = p_trim([R(c) for c in p_int])
    dP_rat = p_trim([R(i * c) for i, c in enumerate(p_int)][1:])
    dP2_rat = p_rem(p_mul(dP_rat, dP_rat), P_rat)
    dP4_rat = p_rem(p_mul(dP2_rat, dP2_rat), P_rat)

    ref_v = req_int(rur["ref_vertex"], "RUR ref_vertex")
    check(0 <= ref_v < n, "RUR ref_vertex out of range")
    re_raw = rur["ref_edge"]
    check(type(re_raw) is list and len(re_raw) == 3, "RUR ref_edge len != 3")
    rei, rej, rek = req_int(re_raw[0]), req_int(re_raw[1]), req_int(re_raw[2])
    y_sign = req_int(rur["y_sign"], "RUR y_sign")
    check(y_sign in (-1, 1), "RUR y_sign must be +/-1")
    check((rei, rej, rek) in all_edges and ref_v in (rei, rej), "Invalid RUR ref_edge")
    base_v = rej if rei == ref_v else rei

    zt_raw = rur["z_tight_bracket"]
    check(type(zt_raw) is list and len(zt_raw) == 2, "z_tight_bracket len != 2")
    zt_lo = parse_strict_rat(zt_raw[0], "z_tight_lo")
    zt_hi = parse_strict_rat(zt_raw[1], "z_tight_hi")
    check(z_outer_box.lo <= zt_lo < zt_hi <= z_outer_box.hi, "z_tight_bracket outside z_bracket")
    check(p_eval_rat(P_rat, zt_lo) * p_eval_rat(P_rat, zt_hi) < 0, "P_n lacks sign change on z_tight_bracket")
    zt_box = RatBox(zt_lo, zt_hi)

    def _parse_polys(arr_obj: object) -> list[list[R]]:
        check(type(arr_obj) is list and len(arr_obj) == n, "RUR poly list len != n")
        out: list[list[R]] = []
        for p_raw in arr_obj:  # type: ignore[union-attr]
            check(type(p_raw) is list and len(p_raw) < len(P_rat), "RUR numerator poly degree >= deg(P_n)")
            out.append(p_trim([parse_strict_rat(c, "RUR poly coeff") for c in p_raw]))
        return out

    NX = _parse_polys(rur["nx_polys"])
    NY = _parse_polys(rur["ny_polys"])
    check(not NY[base_v], "RUR base_v must have NY == 0")
    check(NY[ref_v] == dP_rat, "RUR ref_v must have NY == P'(z)")

    dnx_ref = p_rem(p_add(NX[ref_v], NX[base_v], -1), P_rat)
    tgt_ref = dP2_rat if rek == 1 else p_rem(p_mul([R(0), R(1)], dP2_rat), P_rat)
    S_num = p_rem(p_add(tgt_ref, p_mul(dnx_ref, dnx_ref), -1), P_rat)

    dp_iv = p_eval_box(dP_rat, zt_box)
    check(dp_iv.lo > 0 or dp_iv.hi < 0, "P'(z) straddles 0 on z_tight_bracket")
    snum_iv = p_eval_box(S_num, zt_box)
    check(snum_iv.lo > 0, "RUR S_num(z) not strictly positive on z_tight_bracket")

    poly_z = [R(0), R(1)]
    for ei, ej, ek in all_edges:
        dnx = p_rem(p_add(NX[ei], NX[ej], -1), P_rat)
        dny = p_rem(p_add(NY[ei], NY[ej], -1), P_rat)
        lhs = p_add(p_mul(dP2_rat, p_mul(dnx, dnx)), p_mul(S_num, p_mul(dny, dny)), 1)
        rhs = dP4_rat if ek == 1 else p_mul(poly_z, dP4_rat)
        check(not p_rem(p_add(lhs, rhs, -1), P_rat), f"Kronecker RUR edge {(ei, ej, ek)} remainder nonzero mod P_n")

    abs_dp_iv = dp_iv if dp_iv.lo > 0 else (-dp_iv)
    y_ref_iv = snum_iv.sqrt_outward() / abs_dp_iv
    if y_sign < 0:
        y_ref_iv = -y_ref_iv

    cart_alg = [
        (p_eval_box(NX[i], zt_box) / dp_iv, (p_eval_box(NY[i], zt_box) / dp_iv) * y_ref_iv)
        for i in range(n)
    ]
    a0, b0 = anchor0
    vx = cart_alg[b0][0] - cart_alg[a0][0]
    vy = cart_alg[b0][1] - cart_alg[a0][1]
    for k in range(n):
        if k in (a0, b0):
            continue
        dx = cart_alg[k][0] - cart_alg[a0][0]
        dy = cart_alg[k][1] - cart_alg[a0][1]
        qx = (dx * vx + dy * vy) / zt_box
        qy = (dy * vx - dx * vy) / zt_box
        check(
            qx.inside(Q0_target[k][0].lo, Q0_target[k][0].hi)
            and qy.inside(Q0_target[k][1].lo, Q0_target[k][1].hi),
            f"Kronecker RUR Frame 0 point {k} not contained inside Krawczyk box Q_0*",
        )
    u_alg = RatBox(1) / zt_box
    check(u_alg.inside(u_target.lo, u_target.hi), "Kronecker RUR 1/z* not contained in Krawczyk u_box")


# ---------------------------------------------------------------------------
# 4. Lock 1 + Lock 3 + Lock 4 Verification
# ---------------------------------------------------------------------------

def verify_header_and_frames(cert: dict) -> dict:
    allowed_top = {"schema", "theorem", "n", "k_free", "core_algebra", "local_frames", "global_tree"}
    check(set(cert.keys()) == allowed_top, f"Unexpected or missing top-level keys: {set(cert.keys()) ^ allowed_top}")
    check(cert["schema"] == "erdos103_spec008_exact_certificate_v1", "Invalid certificate schema")
    check(type(cert["theorem"]) is str and len(cert["theorem"]) > 0, "Invalid theorem string")

    n = req_int(cert["n"], "n")
    k_free = req_int(cert["k_free"], "k_free")
    check(n in (12, 10, 13) and k_free == n - 2, "Invalid (n, k_free) for Spec 008")

    exp_nx = 4
    exp_ny = 9 if n == 13 else 8
    exp_U = 9 * (1 << 25) if n == 13 else (1 << 25)
    exp_L = 133020603725856 if n == 12 else (145965703161741 if n == 10 else 9184044689683951)
    exp_pre_sweeps = 2 if n == 13 else 0
    U2 = exp_U * exp_U

    gt = cert["global_tree"]
    check(type(gt) is dict, "global_tree must be dict")
    allowed_gt = {
        "n", "grid_U", "nx", "ny", "ymax_num", "ymax_den", "lower_squared_grid",
        "v4_canonical_mode", "root_pre_sweeps", "total_cliques", "v4_canonical_cliques",
        "roots", "nontrivial_count", "total_leaves", "depth", "counts", "nontrivial",
    }
    check(set(gt.keys()) == allowed_gt, f"Unexpected/missing global_tree keys: {set(gt.keys()) ^ allowed_gt}")
    check(
        req_int(gt["n"]) == n
        and req_int(gt["grid_U"]) == exp_U
        and req_int(gt["nx"]) == exp_nx
        and req_int(gt["ny"]) == exp_ny
        and req_int(gt["ymax_num"]) == 7
        and req_int(gt["ymax_den"]) == 8
        and gt["v4_canonical_mode"] == "full_orbit_min_lex"
        and req_int(gt["root_pre_sweeps"]) == exp_pre_sweeps,
        "global_tree grid/V_4 header mismatch",
    )

    core = cert["core_algebra"]
    check(type(core) is dict, "core_algebra must be dict")
    L_n = req_int(core["L_n"], "L_n")
    check(L_n > 0 and req_int(gt["lower_squared_grid"]) == L_n, "L_n / lower_squared_grid mismatch")

    # Lock 1 exact integer checks: height coverage & cell exclusivity
    check(exp_U % (4 * exp_ny) == 0 and (7 * exp_U) % (4 * exp_ny) == 0 and (7 * exp_U) % 8 == 0, "Grid divisibility")
    dx = exp_U // exp_nx
    dy = (7 * exp_U) // (4 * exp_ny)
    ymax_U = (7 * exp_U) // 8
    check(4 * ymax_U * ymax_U > 3 * U2, "Lock 1 failed: 4 * ymax_U^2 <= 3 * U^2")
    check(dx * dx + dy * dy < L_n, "Lock 1 cell exclusivity failed: dx^2 + dy^2 >= L_n")

    def _parse_edges(key: str) -> list[tuple[int, int]]:
        raw = core[key]
        check(type(raw) is list, f"{key} must be list")
        out_e: list[tuple[int, int]] = []
        prev = (-1, -1)
        for pair in raw:
            check(type(pair) is list and len(pair) == 2, "edge pair len != 2")
            u, v = req_int(pair[0]), req_int(pair[1])
            check(0 <= u < v < n and (u, v) > prev, f"unsorted or invalid edge {(u, v)}")
            prev = (u, v)
            out_e.append((u, v))
        return out_e

    unit_edges = _parse_edges("unit_edges")
    diam_edges = _parse_edges("diam_edges")
    if n == 12:
        check(len(unit_edges) == 21 and len(diam_edges) == 6, "n=12 edge counts")
    elif n == 10:
        check(len(unit_edges) == 13 and len(diam_edges) == 5, "n=10 edge counts")
    else:
        check(len(unit_edges) == 19 and len(diam_edges) == 6, "n=13 edge counts")

    unit_set = set(unit_edges)
    diam_set = set(diam_edges)
    check(unit_set.isdisjoint(diam_set), "unit_edges and diam_edges overlap")

    active_degrees = [0] * n
    all_active_vec: list[tuple[int, int, int]] = []
    for u, v in unit_edges:
        active_degrees[u] += 1
        active_degrees[v] += 1
        all_active_vec.append((u, v, 1))
    for u, v in diam_edges:
        active_degrees[u] += 1
        active_degrees[v] += 1
        all_active_vec.append((u, v, 2))
    all_active_set = set(all_active_vec)

    check(
        type(core["active_degrees"]) is list
        and [req_int(x) for x in core["active_degrees"]] == active_degrees,
        "active_degrees mismatch",
    )
    min_deg = min(active_degrees)
    check(req_int(core["min_active_degree"]) == min_deg and min_deg >= 3, "min_active_degree < 3 (z_0 != 0)")

    k3_cnt = sum(
        1
        for a, b, c in itertools.combinations(range(n), 3)
        if (a, b) in unit_set and (a, c) in unit_set and (b, c) in unit_set
    )
    check(req_int(core["k3_unit_triangles"]) == k3_cnt, "k3_unit_triangles mismatch")

    mp_obj = core["minimal_polynomial"]
    check(type(mp_obj) is dict, "minimal_polynomial must be dict")
    exp_deg = 2 if n == 12 else (22 if n == 10 else 18)
    p_raw = mp_obj["coefficients_lo_to_hi"]
    check(type(p_raw) is list and len(p_raw) == exp_deg + 1, "minimal_polynomial degree mismatch")
    p_int = [req_int(c, "poly coeff") for c in p_raw]
    rabin_p = req_int(mp_obj["rabin_prime"], "rabin_prime")
    verify_rabin_irreducible_mod_p(p_int, rabin_p)

    zb_raw = mp_obj["z_bracket"]
    check(type(zb_raw) is list and len(zb_raw) == 2, "z_bracket len != 2")
    z_lo = parse_strict_rat(zb_raw[0], "z_lo")
    z_hi = parse_strict_rat(zb_raw[1], "z_hi")
    check(R(1) < z_lo < z_hi and (z_hi - z_lo) <= R(1, 10**28), "z_bracket width exceeds 10^-28")

    p_rat = [R(c) for c in p_int]
    check(p_eval_rat(p_rat, z_lo) * p_eval_rat(p_rat, z_hi) < 0, "P_n lacks sign change across z_bracket")
    check(sturm_variations(p_int, z_lo) - sturm_variations(p_int, z_hi) == 1, "Sturm root count != 1 on z_bracket")

    # Lock 1 exact cross-multiplied integer cutoff check
    check(
        L_n * z_hi.numerator <= U2 * z_hi.denominator
        and (L_n + 1) * z_lo.numerator > U2 * z_lo.denominator,
        "Lock 1 exact cutoff L_n = floor(U_n^2 / z_n*) failed",
    )
    check(L_n == exp_L, "L_n does not match Spec 008 locked cutoff")
    z_box = RatBox(z_lo, z_hi)

    def _parse_sqrt3_bracket() -> RatBox:
        sb = core["sqrt3_bracket"]
        check(type(sb) is list and len(sb) == 2, "sqrt3_bracket len != 2")
        s_lo = parse_strict_rat(sb[0], "s_lo")
        s_hi = parse_strict_rat(sb[1], "s_hi")
        check(R(0) < s_lo < s_hi and (s_hi - s_lo) <= R(1, 10**60), "sqrt3_bracket width exceeds 10^-60")
        check(s_lo * s_lo < 3 < s_hi * s_hi, "sqrt3_bracket failed s_lo^2 < 3 < s_hi^2")
        return RatBox(s_lo, s_hi)

    mode = core["mode"]
    Q_frames: list[list[tuple[RatBox, RatBox]]] = []

    if n == 12:
        check(mode == "q_sqrt3_exact", "n=12 requires mode == q_sqrt3_exact")
        check(p_int == [13, -10, 1], "P_12 != z^2 - 10z + 13")
        disc12 = p_int[1] * p_int[1] - 4 * p_int[2] * p_int[0]
        check(disc12 == 48 and math.isqrt(disc12) ** 2 != disc12, "P_12 discriminant square check failed")
        s3_box = _parse_sqrt3_bracket()

        def _parse_q3(pair: object) -> Q3:
            check(type(pair) is list and len(pair) == 2, "Q3 pair len != 2")
            return Q3(parse_strict_rat(pair[0]), parse_strict_rat(pair[1]))  # type: ignore[index]

        z_q3 = _parse_q3(core["z_q_sqrt3"])
        u_q3 = _parse_q3(core["u_q_sqrt3"])
        check(z_q3 == Q3(5, 2), "z_q_sqrt3 != 5 + 2*sqrt(3)")
        check(z_q3 * z_q3 - Q3(10) * z_q3 + Q3(13) == Q3(0), "P_12(5 + 2*sqrt(3)) != 0")
        check(z_q3 * u_q3 == Q3(1), "z_q_sqrt3 * u_q_sqrt3 != 1")
        z_from_s3 = z_q3.to_ratbox(s3_box)
        check(z_from_s3.lo == z_lo and z_from_s3.hi == z_hi, "n=12 z_bracket mismatch vs 5 + 2*sqrt3_bracket")
        u_from_s3 = u_q3.to_ratbox(s3_box)

        def _parse_q3_pts(key: str) -> list[tuple[Q3, Q3]]:
            arr = core[key]
            check(type(arr) is list and len(arr) == 12, f"{key} len != 12")
            pts: list[tuple[Q3, Q3]] = []
            for pt in arr:
                check(type(pt) is list and len(pt) == 2, "Q3 point dim != 2")
                pts.append((_parse_q3(pt[0]), _parse_q3(pt[1])))
            return pts

        unnorm = _parse_q3_pts("unnorm_coords_q_sqrt3")
        q0 = _parse_q3_pts("frame0_coords_q_sqrt3")

        for i in range(12):
            for j in range(i + 1, 12):
                dx_q = unnorm[i][0] - unnorm[j][0]
                dy_q = unnorm[i][1] - unnorm[j][1]
                d2 = dx_q * dx_q + dy_q * dy_q
                if (i, j) in unit_set:
                    check(d2 == Q3(1), f"n=12 unnorm unit edge {(i, j)} != 1")
                elif (i, j) in diam_set:
                    check(d2 == z_q3, f"n=12 unnorm diam edge {(i, j)} != 5 + 2*sqrt(3)")
                else:
                    iv = d2.to_ratbox(s3_box)
                    check(iv.lo > 1 and iv.hi < z_lo, f"n=12 unnorm inactive pair {(i, j)} not in (1, z)")

        a0, b0 = diam_edges[0]
        vx0 = unnorm[b0][0] - unnorm[a0][0]
        vy0 = unnorm[b0][1] - unnorm[a0][1]
        for k in range(12):
            dx_q = unnorm[k][0] - unnorm[a0][0]
            dy_q = unnorm[k][1] - unnorm[a0][1]
            check(
                q0[k][0] == (dx_q * vx0 + dy_q * vy0) / z_q3
                and q0[k][1] == (dy_q * vx0 - dx_q * vy0) / z_q3,
                f"n=12 frame0 point {k} mismatch vs exact similarity normalization",
            )
        check(q0[a0] == (Q3(0), Q3(0)) and q0[b0] == (Q3(1), Q3(0)), "n=12 frame0 anchors != (0,0),(1,0)")

        for i in range(12):
            for j in range(i + 1, 12):
                dx_q = q0[i][0] - q0[j][0]
                dy_q = q0[i][1] - q0[j][1]
                d2 = dx_q * dx_q + dy_q * dy_q
                if (i, j) in unit_set:
                    check(d2 == u_q3, f"n=12 frame0 unit edge {(i, j)} != u")
                elif (i, j) in diam_set:
                    check(d2 == Q3(1), f"n=12 frame0 diam edge {(i, j)} != 1")
                else:
                    iv = d2.to_ratbox(s3_box)
                    check(iv.lo > u_from_s3.hi and iv.hi < 1, f"n=12 frame0 inactive pair {(i, j)} not in (u, 1)")

        for af, bf in diam_edges:
            dvx = q0[bf][0] - q0[af][0]
            dvy = q0[bf][1] - q0[af][1]
            check(dvx * dvx + dvy * dvy == Q3(1), "n=12 frame unit vector norm^2 != 1")
            Qf: list[tuple[RatBox, RatBox]] = []
            for k in range(12):
                dx_q = q0[k][0] - q0[af][0]
                dy_q = q0[k][1] - q0[af][1]
                qfx = dx_q * dvx + dy_q * dvy
                qfy = dy_q * dvx - dx_q * dvy
                if k == af:
                    check(qfx == Q3(0) and qfy == Q3(0), "qf[af] != (0,0)")
                elif k == bf:
                    check(qfx == Q3(1) and qfy == Q3(0), "qf[bf] != (1,0)")
                Qf.append((qfx.to_ratbox(s3_box), qfy.to_ratbox(s3_box)))
            Q_frames.append(Qf)

    elif n == 10:
        check(mode == "krawczyk_frame0_17x17", "n=10 requires mode == krawczyk_frame0_17x17")
        Q0_pts, u_box = verify_frame0_cartesian_krawczyk(
            core["frame0_krawczyk"], 10, diam_edges[0], all_active_set, R(1, 10**35)
        )
        check(R(1) / u_box.hi == z_lo and R(1) / u_box.lo == z_hi, "n=10 z_bracket != [1/u_hi, 1/u_lo]")
        verify_kronecker_rur_witness(
            core["kronecker_rur_witness"], 10, p_int, z_box, all_active_vec, diam_edges[0], Q0_pts, u_box
        )
        for fi, (af, bf) in enumerate(diam_edges):
            Q_frames.append(propagate_frame_quadratic_from_frame0(Q0_pts, fi, af, bf))

    else:
        check(
            mode == "krawczyk_eisenstein_7x7_and_frame0_23x23",
            "n=13 requires mode == krawczyk_eisenstein_7x7_and_frame0_23x23",
        )
        s3_box = _parse_sqrt3_bracket()
        ek = core["eisenstein_7x7_krawczyk"]
        check(type(ek) is dict, "eisenstein_7x7_krawczyk must be dict")
        d_eis = 7
        forms_raw = ek["forms"]
        check(type(forms_raw) is list and len(forms_raw) == 26, "Eisenstein forms rows != 26")
        forms: list[list[R]] = []
        for row in forms_raw:
            check(type(row) is list and len(row) == d_eis, "Eisenstein forms cols != 7")
            forms.append([parse_strict_rat(v, "form entry") for v in row])

        eq7_raw = ek["equations"]
        check(type(eq7_raw) is list and len(eq7_raw) == d_eis, "eq7 len != 7")
        eqs7: list[tuple[int, int, int]] = []
        for e in eq7_raw:
            check(type(e) is list and len(e) == 3, "eq7 item len != 3")
            ei, ej, ek_kind = req_int(e[0]), req_int(e[1]), req_int(e[2])
            check((ei, ej, ek_kind) in all_active_set, "eq7 not in active edges")
            eqs7.append((ei, ej, ek_kind))

        c7_raw = ek["center"]
        check(type(c7_raw) is list and len(c7_raw) == d_eis, "c7 len != 7")
        c7 = [parse_strict_rat(v, "c7") for v in c7_raw]
        r7 = parse_strict_rat(ek["radius"], "r7")
        check(R(0) < r7 <= R(1, 10**35), "n=13 7x7 radius must be <= 10^-35")
        Y7_scale = req_int(ek["Y_scale"], "Y7_scale")
        y7_raw = ek["Y_int"]
        check(type(y7_raw) is list and len(y7_raw) == d_eis, "Y7 rows != 7")
        Y7 = [[req_int(v, "Y7") for v in row] for row in y7_raw]

        X_box = [RatBox(c7[k] - r7, c7[k] + r7) for k in range(d_eis)]
        check(X_box[6].lo == z_lo and X_box[6].hi == z_hi, "n=13 z_bracket != 7x7 z interval")

        eis_c: list[tuple[R, R]] = []
        eis_iv: list[tuple[RatBox, RatBox]] = []
        for i in range(13):
            uc = forms[2 * i][0]
            vc = forms[2 * i + 1][0]
            u_iv = RatBox(uc)
            v_iv = RatBox(vc)
            for k in range(1, d_eis):
                fu = forms[2 * i][k]
                fv = forms[2 * i + 1][k]
                if fu != 0:
                    uc += fu * c7[k - 1]
                    u_iv = u_iv + RatBox(fu) * X_box[k - 1]
                if fv != 0:
                    vc += fv * c7[k - 1]
                    v_iv = v_iv + RatBox(fv) * X_box[k - 1]
            eis_c.append((uc, vc))
            eis_iv.append((u_iv, v_iv))

        F7_c: list[R] = []
        J7_Q = [[RatBox(0)] * d_eis for _ in range(d_eis)]
        for r_i, (ei, ej, ek_kind) in enumerate(eqs7):
            duc = eis_c[ei][0] - eis_c[ej][0]
            dvc = eis_c[ei][1] - eis_c[ej][1]
            F7_c.append((duc * duc + duc * dvc + dvc * dvc) - (R(1) if ek_kind == 1 else c7[6]))
            du_iv = eis_iv[ei][0] - eis_iv[ej][0]
            dv_iv = eis_iv[ei][1] - eis_iv[ej][1]
            gu = RatBox(2) * du_iv + dv_iv
            gv = du_iv + RatBox(2) * dv_iv
            for k in range(1, d_eis):
                ddu = forms[2 * ei][k] - forms[2 * ej][k]
                ddv = forms[2 * ei + 1][k] - forms[2 * ej + 1][k]
                J7_Q[r_i][k - 1] = gu * RatBox(ddu) + gv * RatBox(ddv)
            J7_Q[r_i][6] = RatBox(0) if ek_kind == 1 else RatBox(-1)

        verify_krawczyk_linear_step(d_eis, r7, Y7_scale, Y7, F7_c, J7_Q)
        verify_all_edges_in_eisenstein_span(forms, eqs7, all_active_vec, d_eis)

        half_rb = RatBox(R(1, 2))
        cart13 = [
            (eis_iv[i][0] + eis_iv[i][1] * half_rb, eis_iv[i][1] * s3_box * half_rb)
            for i in range(13)
        ]
        for i in range(13):
            for j in range(i + 1, 13):
                if (i, j) in unit_set or (i, j) in diam_set:
                    continue
                d2 = (cart13[i][0] - cart13[j][0]).square() + (cart13[i][1] - cart13[j][1]).square()
                check(d2.lo > 1 and d2.hi < z_lo, f"n=13 inactive pair {(i, j)} not in (1, z) across X*")

        a0, b0 = diam_edges[0]
        vx0 = cart13[b0][0] - cart13[a0][0]
        vy0 = cart13[b0][1] - cart13[a0][1]
        Q0_sym = [(RatBox(0), RatBox(0))] * 13
        Q0_sym[a0] = (RatBox(0), RatBox(0))
        Q0_sym[b0] = (RatBox(1), RatBox(0))
        max_w_sym = R(2, 10**32)
        for k in range(13):
            if k in (a0, b0):
                continue
            dx_c = cart13[k][0] - cart13[a0][0]
            dy_c = cart13[k][1] - cart13[a0][1]
            qx = (dx_c * vx0 + dy_c * vy0) / z_box
            qy = (dy_c * vx0 - dx_c * vy0) / z_box
            check((qx.hi - qx.lo) <= max_w_sym and (qy.hi - qy.lo) <= max_w_sym, "Q_0^sym radius > 10^-32")
            Q0_sym[k] = (qx, qy)
        U_sym = RatBox(1) / z_box

        Q0_23, u23_box = verify_frame0_cartesian_krawczyk(
            core["frame0_krawczyk"], 13, diam_edges[0], all_active_set, R(1, 10**28)
        )
        for k in range(13):
            check(
                Q0_sym[k][0].inside(Q0_23[k][0].lo, Q0_23[k][0].hi)
                and Q0_sym[k][1].inside(Q0_23[k][1].lo, Q0_23[k][1].hi),
                "n=13 Q_0^sym not contained in 23x23 Krawczyk box Q_0*",
            )
        check(U_sym.inside(u23_box.lo, u23_box.hi), "n=13 U^sym not contained in 23x23 Krawczyk u_box")

        verify_kronecker_rur_witness(
            core["kronecker_rur_witness"], 13, p_int, z_box, all_active_vec, diam_edges[0], Q0_sym, U_sym
        )

        for fi, (af, bf) in enumerate(diam_edges):
            Q_frames.append(propagate_frame_quadratic_from_frame0(Q0_sym, fi, af, bf))

    # Lock 4: Verify interval-tolerant Lemma 3.1 (`qf in {8, 2, 0}`) over Q_frames
    lf_raw = cert["local_frames"]
    check(type(lf_raw) is list and len(lf_raw) == len(diam_edges), "local_frames count != diam_edges count")
    verified_frames: list[dict] = []
    one_rb = RatBox(1)

    for fi, f_obj in enumerate(lf_raw):
        check(type(f_obj) is dict, "frame entry must be dict")
        check(req_int(f_obj["frame_id"]) == fi, "frame_id mismatch")
        anc = f_obj["anchor"]
        check(type(anc) is list and len(anc) == 2, "frame anchor len != 2")
        a, b = req_int(anc[0]), req_int(anc[1])
        check((a, b) == diam_edges[fi], "frame anchor != diam_edges[f]")

        expected_mov = [i for i in range(n) if i not in (a, b)]
        mov_raw = f_obj["moving_vertices"]
        check(type(mov_raw) is list and [req_int(x) for x in mov_raw] == expected_mov, "frame moving_vertices mismatch")
        R_f = parse_strict_rat(f_obj["R_f"], "frame R_f")
        check(R(0) < R_f < R(1), "frame R_f must lie in (0, 1)")
        w_scale = req_int(f_obj["weight_scale"], "weight_scale")
        check(w_scale > 0, "weight_scale <= 0")

        Qf = Q_frames[fi]
        edges: list[tuple[int, int, int, RatBox, RatBox]] = []
        for ei, ej in unit_edges:
            ia = ei in (a, b)
            ja_anc = ej in (a, b)
            check(not (ia and ja_anc), "unit edge == diam anchor")
            qf = 2 if (ia or ja_anc) else 8
            edges.append(
                (ei, ej, qf, RatBox(-2) * (Qf[ei][0] - Qf[ej][0]), RatBox(-2) * (Qf[ei][1] - Qf[ej][1]))
            )
        for ei, ej in diam_edges:
            if (ei, ej) == (a, b):
                continue
            edges.append(
                (ei, ej, 0, RatBox(2) * (Qf[ei][0] - Qf[ej][0]), RatBox(2) * (Qf[ei][1] - Qf[ej][1]))
            )

        dim = 2 * k_free
        w_arr = f_obj["weights"]
        check(type(w_arr) is list and len(w_arr) == 2 * dim, "frame weights row count != 4k")
        inv_ws = R(1, w_scale)
        inv_ws_box = RatBox(inv_ws)

        # Group incident edges per coordinate column for fast exact interval evaluation
        col_inc: list[list[tuple[int, int, RatBox]]] = [[] for _ in range(dim)]
        mpos = {v: idx for idx, v in enumerate(expected_mov)}
        for e_idx, (ei, ej, _qf, ax_iv, ay_iv) in enumerate(edges):
            if ei in mpos:
                pi = 2 * mpos[ei]
                col_inc[pi].append((e_idx, 1, ax_iv))
                col_inc[pi + 1].append((e_idx, 1, ay_iv))
            if ej in mpos:
                pj = 2 * mpos[ej]
                col_inc[pj].append((e_idx, -1, ax_iv))
                col_inc[pj + 1].append((e_idx, -1, ay_iv))

        for dir_k, w_row_raw in enumerate(w_arr):
            check(type(w_row_raw) is list and len(w_row_raw) == len(edges), "weight row len mismatch")
            w_row = [req_int(wv, "Lemma 3.1 weight") for wv in w_row_raw]
            check(all(wv >= 0 for wv in w_row), "negative Lemma 3.1 weight")
            qf_w_sum = sum(wv * edges[e_idx][2] for e_idx, wv in enumerate(w_row) if wv)

            E_v = R(0)
            t_col = dir_k // 2
            t_val = R(1) if (dir_k % 2 == 0) else R(-1)
            for col in range(dim):
                lo_acc = R(0)
                hi_acc = R(0)
                for e_idx, sgn_inc, a_iv in col_inc[col]:
                    wv = w_row[e_idx]
                    if wv == 0:
                        continue
                    sw = wv if sgn_inc > 0 else -wv
                    if sw > 0:
                        lo_acc += sw * a_iv.lo
                        hi_acc += sw * a_iv.hi
                    else:
                        lo_acc += sw * a_iv.hi
                        hi_acc += sw * a_iv.lo
                sum_wA = RatBox(lo_acc, hi_acc) * inv_ws_box
                r_vm = (RatBox(t_val) - sum_wA) if col == t_col else (-sum_wA)
                E_v += r_vm.max_abs()

            check(
                E_v + R_f * R(qf_w_sum, w_scale) < 1,
                f"Lock 4 interval Lemma 3.1 failed at frame {fi}, dir {dir_k}",
            )

        # Precompute transformed outward rational endpoints tilde_Q[sx][sy][t] = (x_lo, x_hi, y_lo, y_hi)
        tilde_q: list[list[list[tuple[R, R, R, R]]]] = [[[], []], [[], []]]
        for sx in (0, 1):
            for sy in (0, 1):
                tq_list: list[tuple[R, R, R, R]] = []
                for v in expected_mov:
                    tqx = (one_rb - Qf[v][0]) if sx else Qf[v][0]
                    tqy = (-Qf[v][1]) if sy else Qf[v][1]
                    tq_list.append((tqx.lo, tqx.hi, tqy.lo, tqy.hi))
                tilde_q[sx][sy] = tq_list

        verified_frames.append(
            {
                "frame_id": fi,
                "anchor": (a, b),
                "k_free": k_free,
                "R_f": R_f,
                "R_f_str": f_obj["R_f"],
                "tilde_q": tilde_q,
            }
        )

    return {
        "n": n,
        "k_free": k_free,
        "U": exp_U,
        "U2": U2,
        "nx": exp_nx,
        "ny": exp_ny,
        "L_n": L_n,
        "root_pre_sweeps": exp_pre_sweeps,
        "z_box": z_box,
        "active_degrees": active_degrees,
        "min_active_degree": min_deg,
        "k3_unit_triangles": k3_cnt,
        "frames": verified_frames,
    }


# ---------------------------------------------------------------------------
# 5. Lock 2 Exact Root Enumeration & Fast Pure-Integer Tree Replay
# ---------------------------------------------------------------------------

def sweep_row_2sweep_flat(b: list[int], i_pt: int, lo: int, hi: int, _isqrt=math.isqrt) -> tuple[bool, bool]:
    """Exact match to C++ `run_2sweep_n13_on_mask` sequential row contraction for `i = i_pt, j = 0..i_pt-1`."""
    ioff = i_pt << 2
    changed = False
    for j_pt in range(i_pt):
        joff = j_pt << 2
        ix0, ix1, iy0, iy1 = b[ioff], b[ioff + 1], b[ioff + 2], b[ioff + 3]
        jx0, jx1, jy0, jy1 = b[joff], b[joff + 1], b[joff + 2], b[joff + 3]

        nx_v = ix0 - jx1
        t = jx0 - ix1
        if t > nx_v:
            nx_v = t
        if nx_v < 0:
            nx_v = 0
        ny_v = iy0 - jy1
        t = jy0 - iy1
        if t > ny_v:
            ny_v = t
        if ny_v < 0:
            ny_v = 0
        if nx_v * nx_v + ny_v * ny_v > hi:
            return False, False

        fx_v = ix1 - jx0
        t = jx1 - ix0
        if t > fx_v:
            fx_v = t
        fy_v = iy1 - jy0
        t = jy1 - iy0
        if t > fy_v:
            fy_v = t
        if fx_v < 0 or fy_v < 0 or fx_v * fx_v + fy_v * fy_v < lo:
            return False, False

        for toff, ooff, ax in ((ioff, joff, 0), (ioff, joff, 2), (joff, ioff, 0), (joff, ioff, 2)):
            oax = 2 - ax
            min_o = b[toff + oax] - b[ooff + oax + 1]
            t = b[ooff + oax] - b[toff + oax + 1]
            if t > min_o:
                min_o = t
            if min_o < 0:
                min_o = 0
            min_o2 = min_o * min_o
            if min_o2 > hi:
                return False, False
            rem_hi = hi - min_o2
            a0, b0 = b[toff + ax], b[toff + ax + 1]
            c0, d0 = b[ooff + ax], b[ooff + ax + 1]
            ca = c0 - a0
            bd = b0 - d0
            if (ca >= 1 and rem_hi <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi <= (bd - 1) * (bd - 1)):
                up = 0 if rem_hi == 0 else (_isqrt(rem_hi - 1) + 1)
                u1 = a0 if a0 >= c0 - up else c0 - up
                v1 = b0 if b0 <= d0 + up else d0 + up
                if u1 != a0 or v1 != b0:
                    if u1 > v1:
                        return False, False
                    b[toff + ax] = u1
                    b[toff + ax + 1] = v1
                    changed = True

            max_o = b[toff + oax + 1] - b[ooff + oax]
            t = b[ooff + oax + 1] - b[toff + oax]
            if t > max_o:
                max_o = t
            if max_o < 0:
                return False, False
            max_o2 = max_o * max_o
            if max_o2 < lo:
                z = lo - max_o2
                a2, b2 = b[toff + ax], b[toff + ax + 1]
                bc = b2 - c0
                da = d0 - a2
                if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= z or (da + 1) * (da + 1) <= z:
                    lo_k = _isqrt(z)
                    u2, v2 = a2, b2
                    if bc < lo_k and d0 - lo_k < v2:
                        v2 = d0 - lo_k
                    if da < lo_k and c0 + lo_k > u2:
                        u2 = c0 + lo_k
                    if u2 != a2 or v2 != b2:
                        if u2 > v2:
                            return False, False
                        b[toff + ax] = u2
                        b[toff + ax + 1] = v2
                        changed = True
    return True, changed


def enumerate_canonical_roots_exact(hdr: dict) -> tuple[int, int, list[list[int]]]:
    n = hdr["n"]
    k = hdr["k_free"]
    nx = hdr["nx"]
    ny = hdr["ny"]
    U = hdr["U"]
    U2 = hdr["U2"]
    lo = hdr["L_n"]
    pre_sweeps = hdr["root_pre_sweeps"]

    dx = U // nx
    dy = (7 * U) // (4 * ny)
    ymax = (7 * U) // 8

    def cell_poss(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> bool:
        gx = max(0, p[0] - q[1], q[0] - p[1])
        gy = max(0, p[2] - q[3], q[2] - p[3])
        if gx * gx + gy * gy > U2:
            return False
        fx = max(p[1] - q[0], q[1] - p[0])
        fy = max(p[3] - q[2], q[3] - p[2])
        return fx >= 0 and fy >= 0 and fx * fx + fy * fy >= lo

    end0 = (0, 0, 0, 0)
    end1 = (U, U, 0, 0)
    pool_boxes: list[tuple[int, int, int, int]] = []
    pool_cids: list[int] = []
    cid_to_pos = [-1] * (nx * ny)

    for ix in range(nx):
        for iy in range(ny):
            cid = ny * ix + iy
            cb = (ix * dx, (ix + 1) * dx, -ymax + iy * dy, -ymax + (iy + 1) * dy)
            if cell_poss(cb, end0) and cell_poss(cb, end1):
                cid_to_pos[cid] = len(pool_boxes)
                pool_boxes.append(cb)
                pool_cids.append(cid)

    m = len(pool_boxes)
    compat = [0] * m
    for a in range(m):
        for b in range(a + 1, m):
            if cell_poss(pool_boxes[a], pool_boxes[b]):
                compat[a] |= 1 << b
                compat[b] |= 1 << a

    rx_bit: list[int] = []
    ry_bit: list[int] = []
    rxy_bit: list[int] = []
    for a in range(m):
        cid = pool_cids[a]
        ix, iy = divmod(cid, ny)
        px = cid_to_pos[ny * ((nx - 1) - ix) + iy]
        py = cid_to_pos[ny * ix + ((ny - 1) - iy)]
        pxy = cid_to_pos[ny * ((nx - 1) - ix) + ((ny - 1) - iy)]
        check(px >= 0 and py >= 0 and pxy >= 0, "V_4 pool symmetry broken")
        rx_bit.append(1 << px)
        ry_bit.append(1 << py)
        rxy_bit.append(1 << pxy)

    tot_cliques = 0
    orb_counts = [0, 0, 0, 0, 0]
    canon_masks: list[int] = []

    def enum_dfs(depth: int, mask: int, mx: int, my: int, mxy: int, avail: int) -> None:
        nonlocal tot_cliques
        need = k - depth
        if need == 0:
            tot_cliques += 1
            if mask != mx:
                d = mask ^ mx
                if not (mask & (d & -d)):
                    return
            if mask != my:
                d = mask ^ my
                if not (mask & (d & -d)):
                    return
            if mask != mxy:
                d = mask ^ mxy
                if not (mask & (d & -d)):
                    return
            stab = 1 + int(mx == mask) + int(my == mask) + int(mxy == mask)
            orb_counts[4 // stab] += 1
            canon_masks.append(mask)
            return
        tmp = avail
        while tmp.bit_count() >= need:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if nxt.bit_count() >= need - 1:
                enum_dfs(depth + 1, mask | lsb, mx | rx_bit[v], my | ry_bit[v], mxy | rxy_bit[v], nxt)

    enum_dfs(0, 0, 0, 0, 0, (1 << m) - 1)
    check(orb_counts[1] + 2 * orb_counts[2] + 4 * orb_counts[4] == tot_cliques, "Burnside V_4 orbit sum failed")
    v4_canon_count = len(canon_masks)

    roots_flat: list[list[int]] = []
    if pre_sweeps == 0:
        for mask in canon_masks:
            flat = [0, 0, 0, 0, U, U, 0, 0]
            rem = mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                cb = pool_boxes[v]
                flat.extend(cb)
            roots_flat.append(flat)
    else:
        check(pre_sweeps == 2 and n == 13 and k == 11, "Expected 2-sweep pre-filter only for n=13")
        pref_v = [-1] * 11
        pref_b: list[list[int]] = [[] for _ in range(12)]
        pref_ch = [False] * 12
        pref_b[0] = [0, 0, 0, 0, U, U, 0, 0] + [0] * 44
        dead_depth = 99
        cur_v = [0] * 11

        for mask in canon_masks:
            rem = mask
            diff_d = 11
            for d in range(11):
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                cur_v[d] = v
                if diff_d == 11 and v != pref_v[d]:
                    diff_d = d
            if diff_d > dead_depth:
                continue
            for d in range(diff_d, 11):
                pref_v[d] = cur_v[d]
            dead_depth = 99
            ok_all = True
            for d in range(diff_d, 11):
                nb = pref_b[d][:]
                cb = pool_boxes[cur_v[d]]
                off = (2 + d) << 2
                nb[off] = cb[0]
                nb[off + 1] = cb[1]
                nb[off + 2] = cb[2]
                nb[off + 3] = cb[3]
                ok_r, ch_r = sweep_row_2sweep_flat(nb, 2 + d, lo, U2)
                if not ok_r:
                    dead_depth = d
                    ok_all = False
                    break
                pref_b[d + 1] = nb
                pref_ch[d + 1] = pref_ch[d] or ch_r
            if not ok_all:
                continue

            b_final = pref_b[11][:]
            if pref_ch[11]:
                ok2 = True
                for i_pt in range(1, 13):
                    ok_r, _ = sweep_row_2sweep_flat(b_final, i_pt, lo, U2)
                    if not ok_r:
                        ok2 = False
                        break
                if not ok2:
                    continue
            roots_flat.append(b_final)

    if n == 12:
        check(tot_cliques == 299728 and v4_canon_count == 75114 and len(roots_flat) == 75114, "n=12 root count != 75,114")
    elif n == 10:
        check(tot_cliques == 246246 and v4_canon_count == 61726 and len(roots_flat) == 61726, "n=10 root count != 61,726")
    else:
        check(
            tot_cliques == 4534920 and v4_canon_count == 1133982 and len(roots_flat) == 132528,
            "n=13 root counts != (4534920, 1133982, 132528)",
        )
    return tot_cliques, v4_canon_count, roots_flat


def propagate_5sweep_flat(in_flat: list[int], n: int, lo: int, hi: int, _isqrt=math.isqrt) -> list[int] | None:
    """Exact 5-sweep pure-integer FBBT matching `propagate_exact_pure_int` in `cert_engine.cpp`."""
    b = in_flat[:]
    for _ in range(5):
        changed = False
        for i in range(1, n):
            ioff = i << 2
            for j in range(i):
                joff = j << 2
                px0, px1, py0, py1 = b[ioff], b[ioff + 1], b[ioff + 2], b[ioff + 3]
                qx0, qx1, qy0, qy1 = b[joff], b[joff + 1], b[joff + 2], b[joff + 3]

                nx = px0 - qx1
                t = qx0 - px1
                if t > nx:
                    nx = t
                if nx < 0:
                    nx = 0
                ny = py0 - qy1
                t = qy0 - py1
                if t > ny:
                    ny = t
                if ny < 0:
                    ny = 0
                if nx * nx + ny * ny > hi:
                    return None

                fx = px1 - qx0
                t = qx1 - px0
                if t > fx:
                    fx = t
                fy = py1 - qy0
                t = qy1 - py0
                if t > fy:
                    fy = t
                if fx * fx + fy * fy < lo:
                    return None

                rem_hi_x = hi - ny * ny
                if rem_hi_x < 0:
                    return None
                rem_hi_y = hi - nx * nx
                if rem_hi_y < 0:
                    return None
                zx = lo - fy * fy
                zy = lo - fx * fx

                # 1) npx = narrow(px, qx, ny, fy)
                npx0, npx1 = px0, px1
                ca = qx0 - px0
                bd = px1 - qx1
                if (ca >= 1 and rem_hi_x <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi_x <= (bd - 1) * (bd - 1)):
                    upx = 0 if rem_hi_x == 0 else _isqrt(rem_hi_x - 1) + 1
                    if qx0 - upx > npx0:
                        npx0 = qx0 - upx
                    if qx1 + upx < npx1:
                        npx1 = qx1 + upx
                if zx > 0:
                    bc = px1 - qx0
                    da = qx1 - px0
                    if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= zx or (da + 1) * (da + 1) <= zx:
                        lkx = _isqrt(zx)
                        if bc < lkx and qx1 - lkx < npx1:
                            npx1 = qx1 - lkx
                        if da < lkx and qx0 + lkx > npx0:
                            npx0 = qx0 + lkx
                if npx0 > npx1:
                    return None

                # 2) npy = narrow(py, qy, nx, fx)
                npy0, npy1 = py0, py1
                ca = qy0 - py0
                bd = py1 - qy1
                if (ca >= 1 and rem_hi_y <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi_y <= (bd - 1) * (bd - 1)):
                    upy = 0 if rem_hi_y == 0 else _isqrt(rem_hi_y - 1) + 1
                    if qy0 - upy > npy0:
                        npy0 = qy0 - upy
                    if qy1 + upy < npy1:
                        npy1 = qy1 + upy
                if zy > 0:
                    bc = py1 - qy0
                    da = qy1 - py0
                    if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= zy or (da + 1) * (da + 1) <= zy:
                        lky = _isqrt(zy)
                        if bc < lky and qy1 - lky < npy1:
                            npy1 = qy1 - lky
                        if da < lky and qy0 + lky > npy0:
                            npy0 = qy0 + lky
                if npy0 > npy1:
                    return None

                # 3) nqx = narrow(qx, px, ny, fy)
                nqx0, nqx1 = qx0, qx1
                ca = px0 - qx0
                bd = qx1 - px1
                if (ca >= 1 and rem_hi_x <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi_x <= (bd - 1) * (bd - 1)):
                    upx = 0 if rem_hi_x == 0 else _isqrt(rem_hi_x - 1) + 1
                    if px0 - upx > nqx0:
                        nqx0 = px0 - upx
                    if px1 + upx < nqx1:
                        nqx1 = px1 + upx
                if zx > 0:
                    bc = qx1 - px0
                    da = px1 - qx0
                    if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= zx or (da + 1) * (da + 1) <= zx:
                        lkx = _isqrt(zx)
                        if bc < lkx and px1 - lkx < nqx1:
                            nqx1 = px1 - lkx
                        if da < lkx and px0 + lkx > nqx0:
                            nqx0 = px0 + lkx
                if nqx0 > nqx1:
                    return None

                # 4) nqy = narrow(qy, py, nx, fx)
                nqy0, nqy1 = qy0, qy1
                ca = py0 - qy0
                bd = qy1 - py1
                if (ca >= 1 and rem_hi_y <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi_y <= (bd - 1) * (bd - 1)):
                    upy = 0 if rem_hi_y == 0 else _isqrt(rem_hi_y - 1) + 1
                    if py0 - upy > nqy0:
                        nqy0 = py0 - upy
                    if py1 + upy < nqy1:
                        nqy1 = py1 + upy
                if zy > 0:
                    bc = qy1 - py0
                    da = py1 - qy0
                    if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= zy or (da + 1) * (da + 1) <= zy:
                        lky = _isqrt(zy)
                        if bc < lky and py1 - lky < nqy1:
                            nqy1 = py1 - lky
                        if da < lky and py0 + lky > nqy0:
                            nqy0 = py0 + lky
                if nqy0 > nqy1:
                    return None

                if npx0 != px0 or npx1 != px1 or npy0 != py0 or npy1 != py1:
                    b[ioff] = npx0
                    b[ioff + 1] = npx1
                    b[ioff + 2] = npy0
                    b[ioff + 3] = npy1
                    changed = True
                if nqx0 != qx0 or nqx1 != qx1 or nqy0 != qy0 or nqy1 != qy1:
                    b[joff] = nqx0
                    b[joff + 1] = nqx1
                    b[joff + 2] = nqy0
                    b[joff + 3] = nqy1
                    changed = True
        if not changed:
            break
    return b


def verify_cone_flat(pts: list[int], n: int, a: int, hx: int, hy: int, U: int, U2: int) -> None:
    check(pts[0] == 0 == pts[1] == pts[2] == pts[3] and pts[4] == U == pts[5] and pts[6] == 0 == pts[7], "fixed anchors")
    check(a in (0, 1) and (hx != 0 or hy != 0), "invalid cone parameters")
    s_max: int | None = None
    for i in range(n):
        ioff = i << 2
        ix0, ix1, iy0, iy1 = pts[ioff], pts[ioff + 1], pts[ioff + 2], pts[ioff + 3]
        for j in range(i + 1, n):
            joff = j << 2
            dx_max = max(ix1 - pts[joff], pts[joff + 1] - ix0)
            dy_max = max(iy1 - pts[joff + 2], pts[joff + 3] - iy0)
            d2 = dx_max * dx_max + dy_max * dy_max
            if s_max is None or d2 < s_max:
                s_max = d2
    check(s_max is not None, "empty cone pair set")

    ax = 0 if a == 0 else U
    for j in range(n):
        if j == a:
            continue
        joff = j << 2
        bx0, bx1, by0, by1 = pts[joff], pts[joff + 1], pts[joff + 2], pts[joff + 3]
        dx_min = max(0, ax - bx1, bx0 - ax)
        dy_min = max(0, -by1, by0)
        if dx_min * dx_min + dy_min * dy_min <= s_max:  # type: ignore[operator]
            min_dot = min((ax - bx0) * hx, (ax - bx1) * hx) + min((-by0) * hy, (-by1) * hy)
            check(min_dot > 0, f"cone unit separation failed at j={j}")
        dx_max = max(ax - bx0, bx1 - ax)
        dy_max = max(-by0, by1)
        if dx_max * dx_max + dy_max * dy_max >= U2:
            max_dot = max((ax - bx0) * hx, (ax - bx1) * hx) + max((-by0) * hy, (-by1) * hy)
            check(max_dot < 0, f"cone diameter separation failed at j={j}")


def verify_farkas_flat(pts: list[int], n: int, data: object, lo: int, U2: int) -> None:
    check(type(data) is list and len(data) > 0, "empty Farkas data")
    coef_x = [0] * n
    coef_y = [0] * n
    rhs = 0
    for entry in data:  # type: ignore[union-attr]
        check(type(entry) is list and len(entry) == 2, "Farkas entry len != 2")
        code = req_int(entry[0], "Farkas code")
        w = req_int(entry[1], "Farkas weight")
        check(code >= 0 and w > 0, "Farkas code/weight out of range")
        i, j = divmod(code >> 1, n)
        check(0 <= i < j < n, "Farkas edge indices out of range")
        ioff = i << 2
        joff = j << 2
        if code & 1:
            rhs += 4 * w * U2
            sx = pts[ioff] - pts[joff + 1] + pts[ioff + 1] - pts[joff]
            sy = pts[ioff + 2] - pts[joff + 3] + pts[ioff + 3] - pts[joff + 2]
            fx = 4 * w * sx
            fy = 4 * w * sy
            rhs += w * (sx * sx + sy * sy)
        else:
            rhs -= w * lo
            ax = pts[ioff] - pts[joff + 1]
            bx = pts[ioff + 1] - pts[joff]
            sx = ax + bx
            ay = pts[ioff + 2] - pts[joff + 3]
            by = pts[ioff + 3] - pts[joff + 2]
            sy = ay + by
            fx = -w * sx
            fy = -w * sy
            rhs -= w * (ax * bx + ay * by)
        coef_x[i] += fx
        coef_x[j] -= fx
        coef_y[i] += fy
        coef_y[j] -= fy

    minimum = 0
    for i in range(n):
        ioff = i << 2
        cx = coef_x[i]
        cy = coef_y[i]
        minimum += cx * (pts[ioff] if cx >= 0 else pts[ioff + 1])
        minimum += cy * (pts[ioff + 2] if cy >= 0 else pts[ioff + 3])
    check(minimum > rhs, "nonseparating Farkas certificate")


def verify_local_flat(pts: list[int], n: int, frames: list[dict], meta: object, pi_raw: object, U: int) -> int:
    check(pts[0] == 0 == pts[1] == pts[2] == pts[3] and pts[4] == U == pts[5] and pts[6] == 0 == pts[7], "local anchors")
    check(type(meta) is list and len(meta) == 3, "local meta len != 3")
    f_idx = req_int(meta[0], "local f_idx")
    sx = req_int(meta[1], "local sx")
    sy = req_int(meta[2], "local sy")
    check(0 <= f_idx < len(frames) and sx in (0, 1) and sy in (0, 1), "local meta out of range")

    k = n - 2
    check(type(pi_raw) is list and len(pi_raw) == k, "local perm pi len != k_free")
    seen = 0
    pi: list[int] = []
    for raw_v in pi_raw:
        v = req_int(raw_v, "local perm pi entry")
        check(0 <= v < k, "local perm pi entry out of range")
        bit = 1 << v
        check((seen & bit) == 0, "local perm pi is not a bijection")
        seen |= bit
        pi.append(v)
    check(seen == ((1 << k) - 1), "local perm pi incomplete bijection")

    sf = frames[f_idx]
    R_f: R = sf["R_f"]
    tq_list = sf["tilde_q"][sx][sy]

    for s in range(k):
        soff = (2 + s) << 2
        lx = R(pts[soff], U)
        hx = R(pts[soff + 1], U)
        ly = R(pts[soff + 2], U)
        hy = R(pts[soff + 3], U)
        qx_lo, qx_hi, qy_lo, qy_hi = tq_list[pi[s]]
        check(hx - qx_lo <= R_f and qx_hi - lx <= R_f, "local leaf x exceeds certified outward Q_f* radius R_f")
        check(hy - qy_lo <= R_f and qy_hi - ly <= R_f, "local leaf y exceeds certified outward Q_f* radius R_f")
    return f_idx


def verify_global_tree_exact(cert: dict, hdr: dict) -> dict:
    gt = cert["global_tree"]
    n = hdr["n"]
    U = hdr["U"]
    U2 = hdr["U2"]
    lo = hdr["L_n"]
    frames = hdr["frames"]

    tot_cliques, v4_canon_cliques, roots_flat = enumerate_canonical_roots_exact(hdr)
    n_roots = len(roots_flat)
    check(req_int(gt["total_cliques"]) == tot_cliques, "total_cliques mismatch")
    check(req_int(gt["v4_canonical_cliques"]) == v4_canon_cliques, "v4_canonical_cliques mismatch")
    check(req_int(gt["roots"]) == n_roots, "roots count mismatch")

    nontrivial = gt["nontrivial"]
    check(type(nontrivial) is dict, "nontrivial must be dict")
    check(req_int(gt["nontrivial_count"]) == len(nontrivial), "nontrivial_count mismatch")

    nt_by_idx: dict[int, object] = {}
    for k_str, val in nontrivial.items():
        check(
            type(k_str) is str and k_str.isascii() and k_str.isdigit() and (len(k_str) == 1 or k_str[0] != "0"),
            f"non-canonical nontrivial key {k_str!r}",
        )
        r_idx = int(k_str)
        check(0 <= r_idx < n_roots and r_idx not in nt_by_idx, f"invalid or duplicate nontrivial root index {r_idx}")
        nt_by_idx[r_idx] = val

    cnt_interval = 0
    cnt_cone = 0
    cnt_dual = 0
    cnt_local = 0
    cnt_split = 0
    local_by_frame = [0] * len(frames)
    max_depth = 0

    def _replay_one_root(r_idx: int, root_flat: list[int], root_node: object) -> None:
        nonlocal cnt_interval, cnt_cone, cnt_dual, cnt_local, cnt_split, max_depth
        stack = [(root_flat, root_node, 0)]
        while stack:
            bs, nd, depth = stack.pop()
            if depth > max_depth:
                max_depth = depth
            pts = propagate_5sweep_flat(bs, n, lo, U2)
            if type(nd) is int:
                check(nd == 0, f"unexpected integer node {nd}")
                check(pts is None, f"unexcluded interval leaf at root {r_idx}, depth {depth}")
                cnt_interval += 1
                continue
            check(pts is not None and type(nd) is list and len(nd) >= 2, f"malformed nonempty node at root {r_idx}")
            head = nd[0]  # type: ignore[index]
            if type(head) is str:
                if head == "C":
                    check(len(nd) == 4, "malformed cone leaf")  # type: ignore[arg-type]
                    verify_cone_flat(
                        pts, n, req_int(nd[1]), req_int(nd[2]), req_int(nd[3]), U, U2  # type: ignore[index]
                    )
                    cnt_cone += 1
                elif head == "F":
                    check(len(nd) == 2, "malformed Farkas leaf")  # type: ignore[arg-type]
                    verify_farkas_flat(pts, n, nd[1], lo, U2)  # type: ignore[index]
                    cnt_dual += 1
                elif head == "L":
                    check(len(nd) == 3, "malformed local leaf")  # type: ignore[arg-type]
                    f_used = verify_local_flat(pts, n, frames, nd[1], nd[2], U)  # type: ignore[index]
                    cnt_local += 1
                    local_by_frame[f_used] += 1
                else:
                    raise VerifyError(f"Unknown leaf tag {head!r}")
            else:
                check(len(nd) == 5, f"malformed split node at root {r_idx}")  # type: ignore[arg-type]
                idx = req_int(head, "split pt_idx")
                axis = req_int(nd[1], "split axis")  # type: ignore[index]
                cut = req_int(nd[2], "split cut")  # type: ignore[index]
                check(2 <= idx < n and axis in (0, 1), "invalid split header")
                off = (idx << 2) + (axis << 1)
                lo_c = pts[off]
                hi_c = pts[off + 1]
                check(lo_c < cut < hi_c, f"split cut outside contracted box at root {r_idx}")
                left_bs = pts[:]
                right_bs = pts[:]
                left_bs[off + 1] = cut
                right_bs[off] = cut
                cnt_split += 1
                stack.append((right_bs, nd[4], depth + 1))  # type: ignore[index]
                stack.append((left_bs, nd[3], depth + 1))  # type: ignore[index]

    # Verify nontrivial roots first (fast tamper detection), then all implicit d0 interval roots
    for r_idx in sorted(nt_by_idx.keys()):
        _replay_one_root(r_idx, roots_flat[r_idx], nt_by_idx[r_idx])

    for r_idx in range(n_roots):
        if r_idx in nt_by_idx:
            continue
        pts = propagate_5sweep_flat(roots_flat[r_idx], n, lo, U2)
        check(pts is None, f"unexcluded implicit interval root {r_idx}")
        cnt_interval += 1

    total_leaves = cnt_interval + cnt_cone + cnt_dual + cnt_local
    check(total_leaves == n_roots + cnt_split, "tree partition identity leaves == roots + splits failed")
    check(cnt_local >= 1, "tree must contain at least 1 local leaf")

    counts_dict = {
        "interval": cnt_interval,
        "cone": cnt_cone,
        "dual": cnt_dual,
        "local": cnt_local,
        "split": cnt_split,
    }
    hdr_counts = gt["counts"]
    check(type(hdr_counts) is dict and set(hdr_counts.keys()) == set(counts_dict.keys()), "counts keys mismatch")
    for k_c, v_c in counts_dict.items():
        check(req_int(hdr_counts[k_c]) == v_c, f"count mismatch on {k_c}: {v_c} != {hdr_counts[k_c]}")
    check(req_int(gt["total_leaves"]) == total_leaves, "total_leaves mismatch")
    check(req_int(gt["depth"]) == max_depth, "max_depth mismatch")

    return {
        "total_cliques": tot_cliques,
        "v4_canonical_cliques": v4_canon_cliques,
        "roots": n_roots,
        "nontrivial_count": len(nt_by_idx),
        "total_leaves": total_leaves,
        "depth": max_depth,
        "counts": counts_dict,
        "local_leaves_by_frame": local_by_frame,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Zero-dependency pure-Python Layer-1 exact verifier for Spec 008 certificates"
    )
    parser.add_argument("certificate", help="Path to n{12,10,13}_certificate.json.gz (or .json)")
    parser.add_argument("--receipt", default="", help="Optional output path for verification receipt JSON")
    args = parser.parse_args()

    t0 = time.perf_counter()
    try:
        cert_path = Path(args.certificate)
        check(cert_path.is_file(), "Certificate file not found")
        file_bytes = cert_path.read_bytes()
        file_sha = hashlib.sha256(file_bytes).hexdigest()

        if len(file_bytes) >= 2 and file_bytes[0] == 0x1F and file_bytes[1] == 0x8B:
            try:
                raw_bytes = gzip.decompress(file_bytes)
            except Exception as exc:
                raise VerifyError(f"Gzip decompression failed: {exc}") from exc
            gz_sha = file_sha
        else:
            raw_bytes = file_bytes
            gz_sha = None
        raw_sha = hashlib.sha256(raw_bytes).hexdigest()

        cert = strict_json_loads(raw_bytes)
        hdr = verify_header_and_frames(cert)
        tree_res = verify_global_tree_exact(cert, hdr)
        elapsed_ms = int((time.perf_counter() - t0) * 1000)

        if args.receipt:
            n = hdr["n"]
            receipt = {
                "status": "PASS",
                "schema": "erdos103_spec008_verification_receipt_v1",
                "verifier": "gpu_certified/phase1/verify_exact_cert.py (python3 -B -I -S, zero third-party deps, zero float proof trust)",
                "theorem": cert["theorem"],
                "n": n,
                "k_free": hdr["k_free"],
                "certificate_filename": cert_path.name,
                "certificate_gz_sha256": gz_sha,
                "certificate_raw_sha256": raw_sha,
                "grid_U": hdr["U"],
                "L_n": hdr["L_n"],
                "active_degrees": hdr["active_degrees"],
                "min_active_degree": hdr["min_active_degree"],
                "z0_active_degree_zero_vertices": 0,
                "k3_unit_triangles": hdr["k3_unit_triangles"],
                "frame_radii_R_f": [f["R_f_str"] for f in hdr["frames"]],
                "global_proof": {
                    "total_cliques": tree_res["total_cliques"],
                    "v4_canonical_cliques": tree_res["v4_canonical_cliques"],
                    "roots": tree_res["roots"],
                    "nontrivial_count": tree_res["nontrivial_count"],
                    "total_leaves": tree_res["total_leaves"],
                    "depth": tree_res["depth"],
                    "counts": tree_res["counts"],
                    "local_leaves_by_frame": {
                        str(fi): cnt for fi, cnt in enumerate(tree_res["local_leaves_by_frame"])
                    },
                },
                "elapsed_ms": elapsed_ms,
            }
            rec_path = Path(args.receipt)
            rec_path.parent.mkdir(parents=True, exist_ok=True)
            rec_path.write_text(json.dumps(receipt, indent=2, allow_nan=False) + "\n", encoding="utf-8")

        print("PASS")
        return 0
    except VerifyError as exc:
        print(f"REJECT: {exc}", file=sys.stderr)
        return 1
    except Exception as exc:
        print(f"REJECT: Unexpected error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
