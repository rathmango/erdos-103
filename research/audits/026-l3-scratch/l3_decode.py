"""L3 independent decoder: compares the generated Lean data of N10Cert with the certificate,
seal 009, and an independent re-derivation of the reference verifier's quantities.

Written by the L3 auditor; uses only the standard library. Run: python3 -I l3_decode.py ROOT
"""
import gzip
import json
import re
import sys
from fractions import Fraction as F

ROOT = sys.argv[1]
cert = json.load(gzip.open(ROOT + "/proofs/n10_exact/n10_certificate.json.gz"))
seal = json.load(open(ROOT + "/research/seals/009-spec008-n10-12-13-paper-constants.seal.json"))
ca = cert["core_algebra"]
fails = []


def ok(cond, msg):
    print(("OK   " if cond else "FAIL ") + msg)
    if not cond:
        fails.append(msg)


# ---------------------------------------------------------------- Lean literal parser
def defs_of(path):
    txt = open(path, encoding="utf-8").read()
    out = {}
    # def NAME : TYPE :=\n BODY   (BODY until a blank line)
    for m in re.finditer(r"^def (\w+)[^\n]*?:=(.*?)(?=\n\n|\Z)", txt, re.S | re.M):
        out[m.group(1)] = m.group(2).strip()
    return out


TOK = re.compile(r"\s*(-?\d+|mkRat|bigZ|true|false|[A-Za-z_][\w]*|[\[\]\(\),⟨⟩])")


def tokenize(s):
    pos, toks = 0, []
    while pos < len(s):
        if s[pos].isspace():
            pos += 1
            continue
        m = TOK.match(s, pos)
        if not m:
            raise ValueError("bad token at %r" % s[pos:pos + 30])
        toks.append(m.group(1))
        pos = m.end()
    return toks


class P:
    def __init__(self, toks, env):
        self.t, self.i, self.env = toks, 0, env

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x=None):
        tok = self.t[self.i]
        if x is not None and tok != x:
            raise ValueError("expected %s got %s" % (x, tok))
        self.i += 1
        return tok

    def atom(self):
        tok = self.peek()
        if tok == "[":
            self.eat("[")
            items = []
            while self.peek() != "]":
                items.append(self.expr())
                if self.peek() == ",":
                    self.eat(",")
            self.eat("]")
            return items
        if tok in ("(", "⟨"):
            close = ")" if tok == "(" else "⟩"
            self.eat(tok)
            items = []
            while self.peek() != close:
                items.append(self.expr())
                if self.peek() == ",":
                    self.eat(",")
            self.eat(close)
            return items[0] if (len(items) == 1 and tok == "(") else tuple(items)
        if tok == "true":
            self.eat()
            return True
        if tok == "false":
            self.eat()
            return False
        if re.fullmatch(r"-?\d+", tok):
            self.eat()
            return int(tok)
        if tok in ("mkRat", "bigZ"):
            self.eat()
            a = self.atom()
            b = self.atom()
            return F(a, b) if tok == "mkRat" else a * 10 ** 77 + b
        self.eat()
        return self.env[tok]

    def expr(self):
        return self.atom()


def parse_defs(path, env):
    for name, body in defs_of(path).items():
        if name in ("bigZ",):
            continue
        try:
            env[name] = P(tokenize(body), env).expr()
        except Exception as e:  # noqa: BLE001
            env[name] = ("UNPARSED", str(e))
    return env


env = {}
parse_defs(ROOT + "/N10Cert/Data.lean", env)
env["B77"] = 10 ** 77
parse_defs(ROOT + "/N10Cert/FrameData.lean", env)
assert defs_of(ROOT + "/N10Cert/FrameData.lean")["D10"] == "D0c10 * D0c10"
env["D10"] = env["D0c10"] ** 2
for f in range(1, 5):  # Z10_f were parsed with the truncated D10; re-parse
    env["Z10_%d" % f] = P(tokenize(defs_of(ROOT + "/N10Cert/FrameData.lean")["Z10_%d" % f]), env).expr()

# ---------------------------------------------------------------- 1. P10 and brackets
mp = ca["minimal_polynomial"]
P = [int(c) for c in mp["coefficients_lo_to_hi"]]
ok(env["P10c"] == P, "P10c == certificate coefficients_lo_to_hi (all 23)")
ok(len(P) == 23 and P[-1] == 1, "P10 monic degree 22")
dP = [i * c for i, c in enumerate(P)][1:]
ok(env["dP10c"] == dP, "dP10c == formal derivative")

# Root.lean explicit expression: parse and compare
root_txt = open(ROOT + "/N10Cert/Root.lean", encoding="utf-8").read()
m = re.search(r"noncomputable def P10 \(z : ℝ\) : ℝ :=(.*?)\n\n", root_txt, re.S)
expr = " ".join(m.group(1).split())
coef = [0] * 23
for sgn, c, e in re.findall(r"([+-]?)\s*(\d*)\s*\*?\s*z\s*\^\s*(\d+)", expr):
    coef[int(e)] += (-1 if sgn == "-" else 1) * (int(c) if c else 1)
lin = re.search(r"([+-])\s*(\d+)\s*\*\s*z\s*([+-])", expr)
coef[1] += (-1 if lin.group(1) == "-" else 1) * int(lin.group(2))
const = re.search(r"([+-])\s*(\d+)\s*$", expr)
coef[0] += (-1 if const.group(1) == "-" else 1) * int(const.group(2))
ok(coef == P, "Root.lean explicit P10 expression == certificate polynomial")


def peval(p, x):
    r = F(0)
    for c in reversed(p):
        r = r * x + c
    return r


zb = [F(s) for s in mp["z_bracket"]]
ok(env["zCertLo"] == zb[0] and env["zCertHi"] == zb[1], "zCertLo/Hi == certificate z_bracket")
rw = ca["kronecker_rur_witness"]
zt = [F(s) for s in rw["z_tight_bracket"]]
ok(env["zTightLo"] == zt[0] and env["zTightHi"] == zt[1], "zTightLo/Hi == certificate z_tight_bracket")
s10 = seal["constants"]["n10"]
for nm, key in [("zSealLo", "z_lo"), ("zSealHi", "z_hi"), ("zSeal30Lo", "z_exact30_lo"),
                ("zSeal30Hi", "z_exact30_hi"), ("zSeal12Lo", "z_exact12_lo"), ("zSeal12Hi", "z_exact12_hi")]:
    ok(env[nm] == F(s10[key]), "%s == seal %s" % (nm, key))
ok(F(s10["z_bracket_lo"]) == F(771, 100) and F(s10["z_bracket_hi"]) == F(772, 100),
   "seal z_bracket_lo/hi == 7.71 / 7.72 (hard-coded in Root.lean)")
for lo, hi, nm in [(zb[0], zb[1], "cert"), (zt[0], zt[1], "tight"), (F(771, 100), F(772, 100), "wide")]:
    ok(peval(P, lo) < 0 < peval(P, hi), "P10 sign change on %s bracket" % nm)

# number of roots of P10 in [7.71, 7.72] by Sturm (independent check of uniqueness claim)
def pdivmod(a, b):
    a = a[:]
    q = [F(0)] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        d = len(a) - len(b)
        q[d] = c
        for i, bc in enumerate(b):
            a[i + d] -= c * bc
        a.pop()
        while a and a[-1] == 0:
            a.pop()
    return q, a


def sturm(p):
    s = [[F(c) for c in p], [F(c) for c in [i * c for i, c in enumerate(p)][1:]]]
    while True:
        _, r = pdivmod(s[-2], s[-1])
        if not r:
            break
        s.append([-c for c in r])
    return s


def var(s, x):
    vals = [peval(q, x) for q in s]
    vals = [v for v in vals if v != 0]
    return sum(1 for a, b in zip(vals, vals[1:]) if (a < 0) != (b < 0))


ST = sturm(P)
ok(var(ST, F(771, 100)) - var(ST, F(772, 100)) == 1, "Sturm: exactly one root of P10 in [7.71, 7.72]")
ok(var(ST, F(-10 ** 6)) - var(ST, F(10 ** 6)) == s10["sturm_real_roots"],
   "Sturm: total real roots == seal sturm_real_roots (%d)" % s10["sturm_real_roots"])
# P' > 0 on [7.71, 7.72]: Sturm of P' has no root there and P'(7.71) > 0
STd = sturm(dP)
ok(var(STd, F(771, 100)) - var(STd, F(772, 100)) == 0 and peval(dP, F(771, 100)) > 0,
   "P10' has no root in [7.71, 7.72] and is positive there (Sturm on P')")

# ---------------------------------------------------------------- 2. L10, U10
ok(env["L10"] == ca["L_n"] == s10["L_n"] == 145965703161741, "L10 == cert L_n == seal L_n")
ok(env["U10"] == 2 ** 25 == s10["grid_U"] == cert["global_tree"]["grid_U"], "U10 == 2^25 == seal grid_U")
U2 = 2 ** 50
ok(env["L10"] * zb[1] <= U2 and (env["L10"] + 1) * zb[0] > U2, "L10 == floor(U^2/z) on cert bracket")

# ---------------------------------------------------------------- 3. RUR numerators
NX = [[F(c) for c in p] for p in rw["nx_polys"]]
NY = [[F(c) for c in p] for p in rw["ny_polys"]]
from math import lcm
dens = [c.denominator for p in NX + NY for c in p]
M = 1
for d in dens:
    M = lcm(M, d)
ok(env["M10"] == M, "M10 == lcm of RUR denominators (%d)" % M)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


ok(all(trim(env["nx10c"][i]) == [int(c * M) for c in trim(NX[i])] for i in range(10))
   and len(env["nx10c"]) == 10, "nx10c[i] == M10 * NX_i for all 10 vertices (every coefficient)")
ok(all(trim(env["ny10c"][i]) == [int(c * M) for c in trim(NY[i])] for i in range(10))
   and len(env["ny10c"]) == 10, "ny10c[i] == M10 * NY_i for all 10 vertices (every coefficient)")
ok(all(c * M == int(c * M) for p in NX + NY for c in p), "M10 clears every RUR denominator")
ok(rw["ref_vertex"] == 2 and rw["ref_edge"] == [0, 2, 2] and rw["y_sign"] == 1,
   "RUR ref_vertex 2, ref_edge (0,2,diam), y_sign +1 (hard-wired in Lean)")
ok(not trim(NY[0]) and trim(NY[2]) == [F(c) for c in dP], "NY_0 == 0, NY_2 == P'")


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def padd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


A2 = [M * M * c for c in pmul(dP, dP)]
ok(trim(env["A2c10"]) == trim(A2), "A2c10 == M^2 P'^2")
ok(trim(env["A4c10"]) == trim(pmul(A2, A2)), "A4c10 == A2^2")
nx = [[int(c * M) for c in trim(p)] for p in NX]
ny = [[int(c * M) for c in trim(p)] for p in NY]
d20 = padd(nx[2], nx[0], -1)
SM = padd([0] + A2, pmul(d20, d20), -1)
ok(trim(env["SM10c"]) == trim(SM), "SM10c == z A2 - (nx2 - nx0)^2")

# ---------------------------------------------------------------- 4. edges and quotients
ue = [tuple(e) for e in ca["unit_edges"]]
de = [tuple(e) for e in ca["diam_edges"]]
ok(env["unitEdges10"] == ue and len(ue) == 13, "unitEdges10 == certificate unit_edges (13)")
ok(env["diamEdges10"] == de and len(de) == 5, "diamEdges10 == certificate diam_edges (5)")
re10 = env["rurEdges10"]
ok([r[0] for r in re10] == [(i, j, False) for i, j in ue] + [(i, j, True) for i, j in de],
   "rurEdges10 edge keys == unit edges then diameter edges")
Pz = P
qfile = json.load(open(ROOT + "/gen_n10_12_13/results/rur_quotients_n10.json"))
allq_ok = True
for (key, Q) in re10:
    i, j, dm = key
    dx = padd(nx[i], nx[j], -1)
    dy = padd(ny[i], ny[j], -1)
    lhs = padd(pmul(A2, pmul(dx, dx)), pmul(SM, pmul(dy, dy)))
    rhs = padd(([0] + pmul(A2, A2)) if dm else pmul(A2, A2), pmul(Q, Pz))
    if trim(padd(lhs, rhs, -1)):
        allq_ok = False
        print("   identity fails for", key)
    # independent exact division
    qq, rr = pdivmod([F(c) for c in padd(lhs, ([0] + pmul(A2, A2)) if dm else pmul(A2, A2), -1)],
                     [F(c) for c in Pz])
    if trim(rr) or trim([int(c) for c in qq]) != trim(Q) or any(c.denominator != 1 for c in qq):
        allq_ok = False
        print("   quotient mismatch for", key)
ok(allq_ok, "all 18 identities A2 dx^2 + SM dy^2 = z^[diam] A4 + Q P hold; Q == exact quotient")
print("   rur_quotients_n10.json keys:", list(qfile.keys())[:6])

# active-degree / every vertex active
deg = [0] * 10
for i, j in ue + de:
    deg[i] += 1
    deg[j] += 1
ok(deg == ca["active_degrees"] and min(deg) >= 3, "active degrees == certificate, min >= 3")

# ---------------------------------------------------------------- 5. Krawczyk box
fk = ca["frame0_krawczyk"]
center = [F(c) for c in fk["center"]]
rad = F(fk["radius"])
mov0 = fk["moving_vertices"]
ok(fk["anchor"] == [0, 2] and tuple(fk["anchor"]) == de[0], "frame0 anchor (0,2) == diam edge 0")
D0 = env["D0c10"]
Q0 = env["Q0z10"]
box_ok = True
for v in range(10):
    (xl, xh), (yl, yh) = Q0[v]
    if v == 0:
        tgt = (0, 0, 0, 0)
    elif v == 2:
        tgt = (1, 1, 0, 0)
    else:
        t = mov0.index(v)
        cx, cy = center[2 * t], center[2 * t + 1]
        tgt = (cx - rad, cx + rad, cy - rad, cy + rad)
    if (F(xl, D0), F(xh, D0), F(yl, D0), F(yh, D0)) != tgt:
        box_ok = False
        print("   box mismatch at", v)
ok(box_ok, "Q0z10/D0c10 == certificate centre +- radius (anchors exact), all 10 vertices")
u_c = center[2 * 8]
ok(env["uHi10"] == u_c + rad, "uHi10 == u centre + radius")
ok(1 / (u_c + rad) == zb[0] and 1 / (u_c - rad) == zb[1], "z_bracket == [1/u_hi, 1/u_lo]")
ok(rad == F(1, 10 ** 36), "radius == 1e-36")

# ---------------------------------------------------------------- 6. sqrt witnesses: independent
# Real S_M(z) at the tight bracket is bracketed by monotone evaluation; compare to witnesses.
slo, shi = env["sqrtLo10"], env["sqrtHi10"]
for zz in zt:
    smv = peval(SM, zz)
    ok(slo * slo <= smv <= shi * shi, "sqrt witnesses bracket sqrt(S_M(z)) at z = tight end")

# ---------------------------------------------------------------- 7. frames
lf = cert["local_frames"]
for f in range(5):
    Z = env["Z10_%d" % f]
    a, b, edges, D, Qz, Rn, Rd, W, wts = Z
    fo = lf[f]
    ok((a, b) == tuple(fo["anchor"]) == de[f], "frame %d anchors == cert anchor == diam edge %d" % (f, f))
    exp_edges = [(i, j, False) for i, j in ue] + [(i, j, True) for i, j in de if (i, j) != (a, b)]
    ok(list(edges) == exp_edges, "frame %d edges == reference order (13 unit + 4 diam)" % f)
    ok(F(Rn, Rd) == F(fo["R_f"]) == F(1, 500), "frame %d R_f == 1/500" % f)
    ok(W == fo["weight_scale"] == 10 ** 12, "frame %d W == 10^12" % f)
    mov = fo["moving_vertices"]
    ok(mov == [v for v in range(10) if v not in (a, b)], "frame %d moving vertices in index order" % f)
    wok = len(wts) == 40
    for v in range(10):
        for d in range(4):
            row = wts[4 * v + d] if 4 * v + d < len(wts) else None
            if v in (a, b):
                wok &= row == []
            else:
                wok &= row == fo["weights"][4 * mov.index(v) + d]
    ok(wok, "frame %d weight rows == certificate rows (4 pos(m) + 2 ax + sg), anchors empty" % f)
    ok(D == (D0 if f == 0 else D0 * D0), "frame %d denominator" % f)


# ---------------------------------------------------------------- 8. propagated boxes (own RatBox)
def isub(I, J):
    return (I[0] - J[1], I[1] - J[0])


def iadd(I, J):
    return (I[0] + J[0], I[1] + J[1])


def imul(I, J):
    p = [I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]]
    return (min(p), max(p))


Q0r = []
for v in range(10):
    (xl, xh), (yl, yh) = Q0[v]
    Q0r.append(((F(xl, D0), F(xh, D0)), (F(yl, D0), F(yh, D0))))
for f in range(1, 5):
    a, b = de[f]
    dvx = isub(Q0r[b][0], Q0r[a][0])
    dvy = isub(Q0r[b][1], Q0r[a][1])
    n2 = iadd(imul(dvx, dvx), imul(dvy, dvy))  # reference squares via square(); only a check
    good = True
    Qz = env["Z10_%d" % f][4]
    DD = env["Z10_%d" % f][3]
    for k in range(10):
        if k == a:
            tgt = ((0, 0), (0, 0))
        elif k == b:
            tgt = ((1, 1), (0, 0))
        else:
            dx = isub(Q0r[k][0], Q0r[a][0])
            dy = isub(Q0r[k][1], Q0r[a][1])
            tgt = (iadd(imul(dx, dvx), imul(dy, dvy)), isub(imul(dy, dvx), imul(dx, dvy)))
        (xl, xh), (yl, yh) = Qz[k]
        got = ((F(xl, DD), F(xh, DD)), (F(yl, DD), F(yh, DD)))
        if got != tuple(tuple(map(F, t)) for t in tgt):
            good = False
            print("   propagated box mismatch frame", f, "vertex", k)
    ok(good, "frame %d Qz == own re-derivation of propagate_frame_quadratic_from_frame0" % f)

print()
print("FAILURES:", len(fails))
for x in fails:
    print("  ", x)

# ---------------------------------------------------------------- 9. M0 quotient file
qe = qfile["edges"]
ok([(e["i"], e["j"], e["kind"] == 2) for e in qe] == [r[0] for r in re10]
   and all(trim([int(c) for c in e["Q_lo_to_hi"]]) == trim(r[1]) for e, r in zip(qe, re10))
   and trim([int(c) for c in qfile["S_M_lo_to_hi"]]) == trim(env["SM10c"])
   and int(qfile["M"]) == env["M10"],
   "Lean quotients / S_M / M == results/rur_quotients_n10.json")
print("FAILURES:", len(fails))
