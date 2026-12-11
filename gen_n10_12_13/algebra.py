#!/usr/bin/env python3
"""algebra.py -- exact algebra checks for Milestone M0 (stdlib, exact ints / Fractions only).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/algebra.py [--timeout 600]

(a) P10, P13 (and P12): for every published z bracket (certificate
    `minimal_polynomial.z_bracket`, certificate `kronecker_rur_witness.z_tight_bracket`, and
    the seal 009 brackets `z_bracket_*`, `z_exact12_*`, `z_exact30_*`, `z_lo/z_hi`):
    sign change of P at the ends, and P' != 0 on the whole bracket by a centred Taylor
    bound  |P'(c+t) - P'(c)| <= sum_{j>=1} |a_j| r^j < |P'(c)|  (subdividing if needed).
(b) For every active edge e of n = 10 (18 edges) and n = 13 (25 edges): an integer
    polynomial Q_e with   LHS_e - RHS_e = Q_e * P_n   exactly in Z[z], where, with
    M = lcm of all RUR denominators, nx_i = M*NX_i, ny_i = M*NY_i in Z[z], A = P_n',
        S_M   = M^2 * A^2 * z^[ref edge is a diameter] - (nx_ref - nx_base)^2
        LHS_e = M^2 * A^2 * (nx_i - nx_j)^2 + S_M * (ny_i - ny_j)^2
        RHS_e = M^4 * A^4 * z^[e is a diameter].
    (Coordinates at the root z*: x_i = NX_i/P', y_i = (NY_i/P') * y_ref with
    y_ref^2 = S_M/(M P')^2; LHS_e = RHS_e at z* says |p_i - p_j|^2 = 1 or z*.)
(c) n = 12: exact Q(sqrt 3) edge identities and inactive-pair bounds; data size.

Writes results/algebra_summary.json and results/rur_quotients_n{10,13}.json.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import signal
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent


def load_cert(n: int) -> dict:
    def no_float(tok):
        raise SystemExit("float in certificate")
    raw = gzip.decompress((REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz").read_bytes())
    return json.loads(raw, parse_float=no_float)


# ---- integer / rational polynomials, low -> high ------------------------------------------

def p_eval(p, x):
    acc = Fr(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def p_deriv(p):
    return [i * c for i, c in enumerate(p)][1:]


def p_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def p_add(a, b, sign=1):
    m = max(len(a), len(b))
    out = [0] * m
    for i, x in enumerate(a):
        out[i] += x
    for i, y in enumerate(b):
        out[i] += sign * y
    while out and out[-1] == 0:
        out.pop()
    return out


def p_scale(a, s):
    return [s * x for x in a]


def p_divmod_monic(a, b):
    """Integer division by a monic integer polynomial."""
    assert b[-1] == 1
    a = list(a)
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    for sh in range(len(a) - 1 - db, -1, -1):
        c = a[sh + db]
        q[sh] = c
        if c:
            for i in range(db + 1):
                a[sh + i] -= c * b[i]
    rem = a[:db]
    while rem and rem[-1] == 0:
        rem.pop()
    return q, rem


def taylor_shift(p, c):
    """Coefficients of p(c + t) in t (exact)."""
    out = [Fr(x) for x in p]
    nn = len(out)
    for i in range(nn - 1):
        for j in range(nn - 2, i - 1, -1):
            out[j] += c * out[j + 1]
    return out


def nonzero_on(p, lo: Fr, hi: Fr, depth=0):
    """Prove p != 0 on [lo, hi] by the centred Taylor bound, bisecting when needed.
    Returns a list of pieces {lo, hi, sign, margin_ratio}."""
    c = (lo + hi) / 2
    r = (hi - lo) / 2
    a = taylor_shift(p, c)
    tail = Fr(0)
    rp = Fr(1)
    for j in range(1, len(a)):
        rp *= r
        tail += abs(a[j]) * rp
    if abs(a[0]) > tail:
        return [{"lo": str(lo), "hi": str(hi), "sign": 1 if a[0] > 0 else -1,
                 "tail_over_center_lt": str(Fr(math.ceil(tail / abs(a[0]) * 10**6), 10**6))}]
    if depth > 40:
        raise SystemExit("P' != 0 could not be proved (possible root of P' in bracket)")
    return nonzero_on(p, lo, c, depth + 1) + nonzero_on(p, c, hi, depth + 1)


def bracket_report(name, P, lo: Fr, hi: Fr):
    dP = p_deriv(P)
    vlo, vhi = p_eval(P, lo), p_eval(P, hi)
    pieces = nonzero_on(dP, lo, hi)
    signs = {pc["sign"] for pc in pieces}
    return {
        "bracket": name,
        "lo": str(lo), "hi": str(hi),
        "width_lt": "1e%d" % (math.floor(math.log10((hi - lo).denominator / (hi - lo).numerator)) * -1)
        if hi > lo else "0",
        "sign_P_lo": 1 if vlo > 0 else (-1 if vlo < 0 else 0),
        "sign_P_hi": 1 if vhi > 0 else (-1 if vhi < 0 else 0),
        "sign_change": vlo * vhi < 0,
        "dP_nonzero_proved": len(signs) == 1,
        "dP_sign": signs.pop() if len(signs) == 1 else 0,
        "taylor_pieces": len(pieces),
        "worst_tail_over_center_lt": max(pc["tail_over_center_lt"] for pc in pieces),
        "pieces": pieces if len(pieces) <= 8 else pieces[:8],
    }


def bits(x: int) -> int:
    return abs(x).bit_length()


# ---- (b) RUR quotient witnesses ------------------------------------------------------------

def rur_quotients(n: int, cert: dict):
    core = cert["core_algebra"]
    P = core["minimal_polynomial"]["coefficients_lo_to_hi"]
    rur = core["kronecker_rur_witness"]
    A = p_deriv(P)
    NX = [[Fr(s) for s in p] for p in rur["nx_polys"]]
    NY = [[Fr(s) for s in p] for p in rur["ny_polys"]]
    M = 1
    for poly in NX + NY:
        for c in poly:
            M = M * c.denominator // math.gcd(M, c.denominator)

    def to_int(poly):
        out = []
        for c in poly:
            v = c * M
            assert v.denominator == 1
            out.append(v.numerator)
        while out and out[-1] == 0:
            out.pop()
        return out

    nx = [to_int(p) for p in NX]
    ny = [to_int(p) for p in NY]
    ref_v = rur["ref_vertex"]
    rei, rej, rek = rur["ref_edge"]
    base_v = rej if rei == ref_v else rei
    assert ny[base_v] == [] and ny[ref_v] == p_scale(A, M), "NY[base] = 0 and NY[ref] = P' required"
    A2 = p_mul(A, A)
    A4 = p_mul(A2, A2)
    M2 = M * M
    zpow = [0, 1] if rek == 2 else [1]
    dref = p_add(nx[ref_v], nx[base_v], -1)
    S_M = p_add(p_scale(p_mul(A2, zpow), M2), p_mul(dref, dref), -1)
    edges = [(u, v, 1) for u, v in core["unit_edges"]] + [(u, v, 2) for u, v in core["diam_edges"]]
    out_edges = []
    max_q_bits = 0
    max_lhs_bits = 0
    max_deg = 0
    for (i, j, kind) in edges:
        dx = p_add(nx[i], nx[j], -1)
        dy = p_add(ny[i], ny[j], -1)
        lhs = p_add(p_scale(p_mul(A2, p_mul(dx, dx)), M2), p_mul(S_M, p_mul(dy, dy)))
        rhs = p_scale(p_mul(A4, [0, 1] if kind == 2 else [1]), M2 * M2)
        diff = p_add(lhs, rhs, -1)
        q, rem = p_divmod_monic(diff, P) if diff else ([], [])
        if rem:
            raise SystemExit(f"n={n}: edge {(i, j, kind)} has nonzero remainder mod P")
        while q and q[-1] == 0:
            q.pop()
        # exact re-check  diff == q * P
        assert p_add(p_mul(q, P), diff, -1) == []
        qb = max((bits(c) for c in q), default=0)
        max_q_bits = max(max_q_bits, qb)
        max_lhs_bits = max(max_lhs_bits, max((bits(c) for c in lhs), default=0))
        max_deg = max(max_deg, len(q) - 1)
        out_edges.append({"i": i, "j": j, "kind": kind, "deg_Q": len(q) - 1, "max_coeff_bits_Q": qb,
                          "Q_lo_to_hi": [str(c) for c in q]})
    # S_M > 0 and P' != 0 on the tight bracket (needed to define y_ref)
    zt_lo, zt_hi = (Fr(s) for s in rur["z_tight_bracket"])
    s_pieces = nonzero_on(S_M, zt_lo, zt_hi)
    witness = {
        "schema": "erdos103_n10_12_13_rur_quotients_v1",
        "n": n,
        "identity": "M^2*A^2*(nx_i-nx_j)^2 + S_M*(ny_i-ny_j)^2 - M^4*A^4*z^[kind==2] == Q_e * P",
        "P_lo_to_hi": P,
        "M": str(M),
        "ref_vertex": ref_v, "base_vertex": base_v, "ref_edge": [rei, rej, rek], "y_sign": rur["y_sign"],
        "nx_int_lo_to_hi": [[str(c) for c in p] for p in nx],
        "ny_int_lo_to_hi": [[str(c) for c in p] for p in ny],
        "S_M_lo_to_hi": [str(c) for c in S_M],
        "edges": out_edges,
    }
    summary = {
        "n": n, "edges": len(out_edges), "unit_edges": len(core["unit_edges"]),
        "diam_edges": len(core["diam_edges"]),
        "all_remainders_zero": True, "all_products_rechecked": True,
        "M": M, "M_bits": bits(M),
        "max_coeff_bits_nx_ny_int": max(bits(c) for p in nx + ny for c in p),
        "deg_S_M": len(S_M) - 1, "max_coeff_bits_S_M": max(bits(c) for c in S_M),
        "max_deg_Q": max_deg, "max_coeff_bits_Q": max_q_bits, "max_coeff_bits_LHS": max_lhs_bits,
        "S_M_positive_on_tight_bracket": all(pc["sign"] == 1 for pc in s_pieces),
        "ny_base_is_zero_and_ny_ref_is_M_times_dP": True,
    }
    return witness, summary


# ---- (c) n = 12, Q(sqrt 3) -----------------------------------------------------------------

class Q3:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fr(a)
        self.b = Fr(b)

    def __add__(self, o):
        return Q3(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Q3(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Q3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def sign(self) -> int:
        """Exact sign of a + b*sqrt(3) (squaring only)."""
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        d = a * a - 3 * b * b       # sign(a + b s) = sign(a) * sign(a^2 - 3 b^2) when signs differ
        s = (d > 0) - (d < 0)
        return s if a > 0 else -s


def n12_report(cert: dict):
    core = cert["core_algebra"]
    pts = [(Q3(*p[0]), Q3(*p[1])) for p in core["unnorm_coords_q_sqrt3"]]
    q0 = [(Q3(*p[0]), Q3(*p[1])) for p in core["frame0_coords_q_sqrt3"]]
    unit = {tuple(e) for e in core["unit_edges"]}
    diam = {tuple(e) for e in core["diam_edges"]}
    z = Q3(5, 2)
    one = Q3(1)
    ok_unit = ok_diam = ok_inact = 0
    min_gap_low = None
    min_gap_high = None
    # coarse rational bracket for sqrt 3 used only to REPORT margins (decisions use Q3.sign)
    s_lo, s_hi = Fr(1732050807, 10**9), Fr(1732050808, 10**9)
    assert s_lo * s_lo < 3 < s_hi * s_hi
    for i in range(12):
        for j in range(i + 1, 12):
            dx = pts[i][0] - pts[j][0]
            dy = pts[i][1] - pts[j][1]
            d2 = dx * dx + dy * dy
            if (i, j) in unit:
                assert d2 == one
                ok_unit += 1
            elif (i, j) in diam:
                assert d2 == z
                ok_diam += 1
            else:
                assert (d2 - one).sign() > 0 and (z - d2).sign() > 0
                ok_inact += 1
                lo_v = (d2 - one).a + min((d2 - one).b * s_lo, (d2 - one).b * s_hi)
                hi_v = (z - d2).a + min((z - d2).b * s_lo, (z - d2).b * s_hi)
                min_gap_low = lo_v if min_gap_low is None else min(min_gap_low, lo_v)
                min_gap_high = hi_v if min_gap_high is None else min(min_gap_high, hi_v)
    dens = set()
    num_bits = 0
    for p in pts + q0:
        for c in p:
            for v in (c.a, c.b):
                dens.add(v.denominator)
                num_bits = max(num_bits, bits(v.numerator))
    # smallest decimal bracket of sqrt 3 that already separates every inactive pair
    need_digits = None
    for digits in range(1, 12):
        lo_s = Fr(math.isqrt(3 * 10 ** (2 * digits)), 10 ** digits)
        hi_s = lo_s + Fr(1, 10 ** digits)
        good = True
        for i in range(12):
            for j in range(i + 1, 12):
                if (i, j) in unit or (i, j) in diam:
                    continue
                dx = pts[i][0] - pts[j][0]
                dy = pts[i][1] - pts[j][1]
                d2 = dx * dx + dy * dy
                lo_d = d2.a + min(d2.b * lo_s, d2.b * hi_s)
                hi_d = d2.a + max(d2.b * lo_s, d2.b * hi_s)
                if not (lo_d > 1 and hi_d < 5 + 2 * lo_s):
                    good = False
        if good:
            need_digits = digits
            break
    return {
        "n": 12, "P12": core["minimal_polynomial"]["coefficients_lo_to_hi"],
        "z": "5 + 2*sqrt(3)", "P12(z)==0": (z * z - Q3(10) * z + Q3(13)) == Q3(0),
        "unit_edges_exact_d2_eq_1": ok_unit, "diam_edges_exact_d2_eq_z": ok_diam,
        "inactive_pairs_strictly_between_1_and_z": ok_inact,
        "points": 12, "coordinates_q_sqrt3": 24,
        "coordinate_denominators": sorted(dens), "max_numerator_bits": num_bits,
        "frame0_denominators_max": max(dens),
        "min_inactive_gap_above_1_ge": str(Fr(math.floor(min_gap_low * 10**6), 10**6)),
        "min_inactive_gap_below_z_ge": str(Fr(math.floor(min_gap_high * 10**6), 10**6)),
        "sqrt3_decimal_digits_sufficient_for_inactive_bounds": need_digits,
        "sqrt3_bracket_in_certificate_decimal_digits": 60,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    t0 = time.time()
    seal = json.loads((REPO / "research" / "seals" / "009-spec008-n10-12-13-paper-constants.seal.json").read_text())
    out = {"schema": "erdos103_n10_12_13_algebra_summary_v1", "brackets": {}, "rur": {}, "n12": None}
    res = HERE / "results"
    res.mkdir(exist_ok=True)
    all_ok = True
    for n in (10, 13, 12):
        cert = load_cert(n)
        core = cert["core_algebra"]
        P = core["minimal_polynomial"]["coefficients_lo_to_hi"]
        sc = seal["constants"][f"n{n}"]
        brs = [("certificate.minimal_polynomial.z_bracket",) + tuple(Fr(s) for s in core["minimal_polynomial"]["z_bracket"])]
        if "kronecker_rur_witness" in core:
            brs.append(("certificate.kronecker_rur_witness.z_tight_bracket",)
                       + tuple(Fr(s) for s in core["kronecker_rur_witness"]["z_tight_bracket"]))
        for lo_k, hi_k in (("z_bracket_lo", "z_bracket_hi"), ("z_exact12_lo", "z_exact12_hi"),
                           ("z_exact30_lo", "z_exact30_hi"), ("z_lo", "z_hi")):
            brs.append((f"seal009.{lo_k}/{hi_k}", Fr(sc[lo_k]), Fr(sc[hi_k])))
        reps = []
        for name, lo, hi in brs:
            rep = bracket_report(name, P, lo, hi)
            reps.append(rep)
            if not (rep["sign_change"] and rep["dP_nonzero_proved"]):
                all_ok = False
        out["brackets"][f"n{n}"] = {"P_lo_to_hi": P, "degree": len(P) - 1, "reports": reps}
        if "kronecker_rur_witness" in core:
            wit, summ = rur_quotients(n, cert)
            text = json.dumps(wit, indent=0) + "\n"
            (res / f"rur_quotients_n{n}.json").write_text(text)
            summ["witness_file"] = f"results/rur_quotients_n{n}.json"
            summ["witness_file_bytes"] = len(text)
            summ["witness_file_sha256"] = hashlib.sha256(text.encode()).hexdigest()
            out["rur"][f"n{n}"] = summ
        if n == 12:
            out["n12"] = n12_report(cert)
    out["all_brackets_sign_change_and_dP_nonzero"] = all_ok
    out["seconds"] = round(time.time() - t0, 1)
    (res / "algebra_summary.json").write_text(json.dumps(out, indent=1) + "\n")
    brief = {
        "all_brackets_ok": all_ok,
        "brackets": {k: [(r["bracket"], r["sign_change"], r["dP_nonzero_proved"], r["taylor_pieces"],
                          r["worst_tail_over_center_lt"]) for r in v["reports"]] for k, v in out["brackets"].items()},
        "rur": out["rur"], "n12": out["n12"], "seconds": out["seconds"],
    }
    print(json.dumps(brief, indent=1, default=str))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
