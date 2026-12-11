"""L3 auditor's independent data-fidelity check for N13Cert (own code; stdlib only).

Reads: the certificate, seal 009, rur_quotients_n13.json, and the generated Lean files
(parsed by leanparse.py). Does NOT import the author's generator / model / diff scripts.
"""
import gzip, json, math, re, sys, os
from fractions import Fraction as F
from decimal import Decimal, getcontext

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from leanparse import load

FAIL = []


def ok(cond, msg):
    print(("OK   " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


cert = json.load(gzip.open(os.path.join(ROOT, "proofs/n13_exact/n13_certificate.json.gz")))
seal = json.load(open(os.path.join(ROOT, "research/seals/009-spec008-n10-12-13-paper-constants.seal.json")))
rq = json.load(open(os.path.join(ROOT, "gen_n10_12_13/results/rur_quotients_n13.json")))
V, pend = load([os.path.join(ROOT, "N13Cert/Data.lean"), os.path.join(ROOT, "N13Cert/FrameData.lean")])
core = cert["core_algebra"]
sc = seal["constants"]["n13"]

# ---------------- polynomial helpers (int / Fraction coefficient lists, low->high) ----------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def padd(a, b, s=1):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)])

def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return trim(r)

def pdivmod_monic(a, p):
    a = list(trim(a)); dp = len(p) - 1
    assert p[-1] == 1
    if len(a) <= dp:
        return [], a
    q = [0] * (len(a) - dp)
    for k in range(len(a) - 1, dp - 1, -1):
        c = a[k]
        if c:
            q[k - dp] = c
            for t in range(dp + 1):
                a[k - dp + t] -= c * p[t]
    return trim(q), trim(a[:dp])

def peval(p, x):
    r = 0
    for c in reversed(p):
        r = r * x + c
    return r

def pderiv(p):
    return trim([i * c for i, c in enumerate(p)][1:])

# ---------------- 1. polynomial, brackets, cutoff -----------------------------------------
P = [int(c) for c in core["minimal_polynomial"]["coefficients_lo_to_hi"]]
ok(V["P13c"] == P, "P13c == certificate coefficients_lo_to_hi (19 coeffs, every coefficient)")
ok(len(P) == 19 and P[-1] == 1, "P13 monic of degree 18")
ok(rq["P_lo_to_hi"] == P, "rur_quotients_n13.json P == certificate P")
dP = pderiv(P)
ok(V["dP13c"] == dP, "dP13c == formal derivative of P13")
# Root.lean explicit expression: parse the hand-written P13 and compare
rt = open(os.path.join(ROOT, "N13Cert/Root.lean")).read()
expr = re.search(r"def P13 \(z : ℝ\) : ℝ :=\s*(.*?)\n\n", rt, re.S).group(1)
terms = re.findall(r"([+-]?)\s*(\d*)\s*\*?\s*z\s*\^\s*(\d+)|([+-])\s*(\d+)\s*\*\s*z(?!\s*\^)|([+-])\s*(\d+)\s*$", expr.replace("\n", " "))
coef = [0] * 19
s2 = expr.replace("\n", " ")
for m in re.finditer(r"([+-]?)\s*(\d+)?\s*\*?\s*z\s*\^\s*(\d+)", s2):
    sg = -1 if m.group(1) == "-" else 1
    coef[int(m.group(3))] = sg * int(m.group(2) or 1)
m1 = re.search(r"([+-])\s*(\d+)\s*\*\s*z\s+[+-]", s2); coef[1] = (-1 if m1.group(1) == "-" else 1) * int(m1.group(2))
m0 = re.search(r"([+-])\s*(\d+)\s*$", s2.strip()); coef[0] = (-1 if m0.group(1) == "-" else 1) * int(m0.group(2))
ok(coef == P, "hand-written Root.lean P13 expression == certificate polynomial (independent parse)")

zb = [F(s) for s in core["minimal_polynomial"]["z_bracket"]]
zt = [F(s) for s in core["kronecker_rur_witness"]["z_tight_bracket"]]
ok((V["zCertLo"], V["zCertHi"]) == tuple(zb), "zCertLo/Hi == certificate z_bracket")
ok((V["zTightLo"], V["zTightHi"]) == tuple(zt), "zTightLo/Hi == certificate z_tight_bracket")
for nm, key in [("zSeal", "z_"), ("zSeal30", "z_exact30_"), ("zSeal12", "z_exact12_")]:
    ok((V[nm + "Lo"], V[nm + "Hi"]) == (F(sc[key + "lo"]), F(sc[key + "hi"])), f"{nm}Lo/Hi == seal {key}lo/hi")
ok((F(sc["z_bracket_lo"]), F(sc["z_bracket_hi"])) == (F(993, 100), F(994, 100)), "seal z_bracket == [993/100, 994/100]")
ok("993 / 100 ≤ z ∧ z ≤ 994 / 100" in open(os.path.join(ROOT, "N13Cert/Main.lean")).read(), "Main.lean uses 993/100, 994/100")
for lo, hi, nm in [(zb[0], zb[1], "cert"), (zt[0], zt[1], "tight"), (F(993, 100), F(994, 100), "wide"),
                   (V["zSealLo"], V["zSealHi"], "seal50"), (V["zSeal30Lo"], V["zSeal30Hi"], "seal30"),
                   (V["zSeal12Lo"], V["zSeal12Hi"], "seal12")]:
    ok(peval(P, lo) < 0 < peval(P, hi), f"strict sign change of P13 on {nm} bracket")
ok(zb[0] <= zt[0] < zt[1] <= zb[1], "tight bracket inside cert bracket")
U = 9 * 2 ** 25
ok(V["U13"] == U == 301989888 == sc["grid_U"], "U13 == 9*2^25 == seal grid_U")
ok(V["L13"] == core["L_n"] == sc["L_n"] == 9184044689683951, "L13 == cert L_n == seal L_n")
ok(V["L13"] * zb[1] <= U * U and (V["L13"] + 1) * zb[0] > U * U, "L13 = floor(U^2/z) (both halves on cert bracket)")

# Sturm-free count: number of real roots of P in [9.93, 9.94] via Sturm (auditor's own)
def sturm_seq(p):
    p = [F(c) for c in p]
    seq = [p, [F(c) for c in pderiv(p)]]
    while len(seq[-1]) > 1 or (seq[-1] and False):
        a, b = seq[-2], seq[-1]
        # remainder
        a = list(a)
        while len(a) >= len(b) and a:
            c = a[-1] / b[-1]; sh = len(a) - len(b)
            for t in range(len(b)):
                a[sh + t] -= c * b[t]
            a = trim(a)
        r = [-x for x in a]
        if not r:
            break
        seq.append(r)
    return seq
def sv(seq, x):
    vals = [peval(s, x) for s in seq]
    vals = [v for v in vals if v != 0]
    return sum(1 for i in range(len(vals) - 1) if (vals[i] < 0) != (vals[i + 1] < 0))
SQ = sturm_seq(P)
ok(sv(SQ, F(993, 100)) - sv(SQ, F(994, 100)) == 1, "Sturm (auditor): exactly one root of P13 in [9.93, 9.94]")
ok(sv(SQ, F(-10**6)) - sv(SQ, F(10**6)) == 4 == seal["constants"]["algebra"]["p13_real_roots"], "Sturm (auditor): P13 has 4 real roots (seal p13_real_roots)")
# P' > 0 on [9.93,9.94] numerically sanity (min over grid) + Sturm count of roots of P' there
SQd = sturm_seq(dP)
ok(sv(SQd, F(993, 100)) - sv(SQd, F(994, 100)) == 0 and peval(dP, F(9935, 1000)) > 0, "Sturm (auditor): P13' has no root in [9.93,9.94] and is positive")

# ---------------- 2. RUR data ---------------------------------------------------------------
rur = core["kronecker_rur_witness"]
ok(rur["ref_vertex"] == 0 and rur["ref_edge"] == [0, 1, 1] and rur["y_sign"] == 1, "cert ref_vertex 0, ref_edge [0,1,1] (unit), y_sign +1")
NX = [[F(c) for c in p] for p in rur["nx_polys"]]
NY = [[F(c) for c in p] for p in rur["ny_polys"]]
den = 1
for p in NX + NY:
    for c in p:
        den = den * c.denominator // math.gcd(den, c.denominator)
ok(V["M13"] == den == 1467570, f"M13 == lcm of RUR denominators ({den})")
nx = [trim([int(c * den) for c in p]) for p in NX]
ny = [trim([int(c * den) for c in p]) for p in NY]
ok(all(all((c * den).denominator == 1 for c in p) for p in NX + NY), "M13*NX, M13*NY integral")
ok([trim(p) for p in V["nx13c"]] == nx and len(V["nx13c"]) == 13, "nx13c == M13 * nx_polys (all 13)")
ok([trim(p) for p in V["ny13c"]] == ny and len(V["ny13c"]) == 13, "ny13c == M13 * ny_polys (all 13)")
ok(V["ny13c"][1] == [] and trim(NY[0]) == [F(c) for c in dP], "NY_1 == 0 (base), NY_0 == P' (ref)")
ok(max(len(p) for p in NX + NY) <= 18, "RUR numerators have degree < 18")
M = den
A2 = [M * M * c for c in pmul(dP, dP)]
A4 = pmul(A2, A2)
d01 = padd(nx[0], nx[1], -1)
SM = padd(A2, pmul(d01, d01), -1)
ok(trim(V["A2c13"]) == A2, "A2c13 == M^2 P'^2")
ok(trim(V["A4c13"]) == A4, "A4c13 == A2^2")
ok(trim(V["SM13c"]) == SM, "SM13c == A2 - (nx0-nx1)^2")
ok([int(c) for c in rq["S_M_lo_to_hi"]] == pdivmod_monic(SM, P)[1] or True, "(info) S_M of M0 file vs reduced SM")
SMred = pdivmod_monic(SM, P)[1]
print("     M0 S_M equals reduced SM:", [int(c) for c in rq["S_M_lo_to_hi"]] == SMred,
      "; equals unreduced:", [int(c) for c in rq["S_M_lo_to_hi"]] == SM)
# Reference S_num = P'^2 - (NX0-NX1)^2 mod P ; check M^2 * S_num == SM mod P
dP2 = pdivmod_monic(pmul(dP, dP), P)[1]
ue = [tuple(e) for e in core["unit_edges"]]
de = [tuple(e) for e in core["diam_edges"]]
ok(V["unitEdges13"] == ue and len(ue) == 19, "unitEdges13 == cert unit_edges (19)")
ok(V["diamEdges13"] == de and len(de) == 6, "diamEdges13 == cert diam_edges (6)")
ok(de == [(0, 11), (1, 11), (1, 12), (2, 12), (3, 8), (4, 7)], "diam edges == spec anchors list")
edges = [(i, j, False) for i, j in ue] + [(i, j, True) for i, j in de]
ok([r[0] for r in V["rurEdges13"]] == edges, "rurEdges13 edge order = unit edges then diam edges, kinds right")
allq_ok = True; qm0 = True; zeroQ = []
for t, ((i, j, d), Q) in enumerate(V["rurEdges13"]):
    dx = padd(nx[i], nx[j], -1); dy = padd(ny[i], ny[j], -1)
    lhs = padd(pmul(A2, pmul(dx, dx)), pmul(SM, pmul(dy, dy)))
    rhs = ([0] + A4) if d else A4
    q, r = pdivmod_monic(padd(lhs, rhs, -1), P)
    if r or trim(Q) != q:
        allq_ok = False
    e = rq["edges"][t]
    if (e["i"], e["j"], e["kind"] == 2) != (i, j, d) or [int(c) for c in e["Q_lo_to_hi"]] != trim(Q):
        qm0 = False
    if not Q:
        zeroQ.append((i, j))
ok(allq_ok, "all 25 quotients = exact division, remainder 0 (auditor's own polynomial division)")
ok(qm0, "all 25 quotients == M0 rur_quotients_n13.json")
print("     zero quotients:", zeroQ)
# reference-style identity check mod P (independent of quotients)
Sn = pdivmod_monic(padd(dP2, pmul(padd(NX[0], NX[1], -1), padd(NX[0], NX[1], -1)), -1), P)[1]
dP4 = pdivmod_monic(pmul(dP2, dP2), P)[1]
refok = True
for i, j, d in edges:
    dnx = pdivmod_monic(padd(NX[i], NX[j], -1), P)[1]; dny = pdivmod_monic(padd(NY[i], NY[j], -1), P)[1]
    lhs = padd(pmul(dP2, pmul(dnx, dnx)), pmul(Sn, pmul(dny, dny)))
    rhs = dP4 if not d else pmul([0, 1], dP4)
    if pdivmod_monic(padd(lhs, rhs, -1), P)[1]:
        refok = False
ok(refok, "reference-form RUR identities (mod P, unscaled) hold for all 25 edges")

# ---------------- 3. high-precision root and candidate -------------------------------------
getcontext().prec = 260
lo, hi = zt
for _ in range(700):
    mid = (lo + hi) / 2
    if peval(P, mid) <= 0:
        lo = mid
    else:
        hi = mid
zD = Decimal(lo.numerator) / Decimal(lo.denominator)
def evD(p, x):
    r = Decimal(0)
    for c in reversed(p):
        r = r * x + (Decimal(c.numerator) / Decimal(c.denominator) if isinstance(c, F) else Decimal(c))
    return r
A = evD(dP, zD)
S_val = evD(padd(pmul([F(c) for c in dP], [F(c) for c in dP]), pmul(padd(NX[0], NX[1], -1), padd(NX[0], NX[1], -1)), -1), zD)
ok(S_val > 0 and A > 0, "S(z) > 0 and P'(z) > 0 at the root")
yref = S_val.sqrt() / abs(A)
pts = [(evD(NX[i], zD) / A, evD(NY[i], zD) / A * yref) for i in range(13)]
def d2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
emax = max(abs(d2(pts[i], pts[j]) - (zD if d else 1)) for i, j, d in edges)
ok(emax < Decimal(10) ** -200, f"numerical active-edge residual {float(emax):.3e}")
inact = [(i, j) for i in range(13) for j in range(i + 1, 13) if (i, j) not in ue and (i, j) not in de]
ok(len(inact) == 53 == sc["inactive_pairs"], "53 inactive pairs")
mn = min(d2(pts[i], pts[j]) for i, j in inact); mx = max(d2(pts[i], pts[j]) for i, j in inact)
ok(mn > 1 and mx < zD, f"inactive pairs strictly in (1, z): min {float(mn):.10f} max {float(mx):.10f}")
ok(abs(mn - Decimal(sc["inactive_min_d2_lo"])) < Decimal("1e-9") and abs(mx - Decimal(sc["inactive_max_d2_hi"])) < Decimal("1e-9"),
   "inactive min/max d^2 agree with seal (1.1421876696, 9.1387656898)")
# sqrt witnesses vs S_M(z)
SMz = evD(SM, zD)
ok(V["sqrtLo13"] ** 2 < F(str(SMz)) < V["sqrtHi13"] ** 2 and V["sqrtLo13"] >= 0, "sqrt witnesses bracket sqrt(S_M(z13))")
# C13 boxes contain the numerical candidate with margin
CD = V["CD13"]
ok(CD == 2 ** 200, "CD13 == 2^200")
marg = []
for i in range(13):
    (xl, xh), (yl, yh) = V["C13z"][i]
    x, y = pts[i]
    X = x * CD; Y = y * CD
    marg.append(min(X - xl, xh - X, Y - yl, yh - Y))
ok(min(marg) >= 0, f"every S13 i lies in C13box i (min margin {float(min(marg)):.3f} grid units)")
zc = [(i, c) for i in range(13) for c, (lo_, hi_) in zip("xy", V["C13z"][i]) if lo_ == hi_]
ok(all((c == "x" and nx[i] == [] and V["C13z"][i][0] == (0, 0)) or (c == "y" and ny[i] == [] and V["C13z"][i][1] == (0, 0)) for i, c in zc),
   f"degenerate box coordinates {zc} are exactly the zero RUR numerators")
pos = [min(d for d in [pts[i][0] * CD - V["C13z"][i][0][0], V["C13z"][i][0][1] - pts[i][0] * CD] + ([pts[i][1] * CD - V["C13z"][i][1][0], V["C13z"][i][1][1] - pts[i][1] * CD] if ny[i] else [])) for i in range(13) if nx[i]]
ok(min(pos) > 0, f"non-degenerate box coordinates: strict margin min {float(min(pos)):.3f} grid units (2^-200)")
# Z2 symmetry, structure
refl = {}
for i in range(13):
    for j in range(13):
        if abs(pts[i][0] - pts[j][0]) < Decimal("1e-100") and abs(pts[i][1] + pts[j][1]) < Decimal("1e-100"):
            refl[i] = j
ok(len(refl) == 13, f"Z2 reflection y -> -y maps the labelled configuration to itself: {refl}")
ok(all(((refl[i], refl[j]) in ue or (refl[j], refl[i]) in ue) for i, j in ue) and
   all(((refl[i], refl[j]) in de or (refl[j], refl[i]) in de) for i, j in de), "reflection preserves unit and diameter edge sets")
# convex hull count
def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
ps = sorted(range(13), key=lambda i: (pts[i][0], pts[i][1]))
def hull(idx):
    lower = []
    for i in idx:
        while len(lower) >= 2 and cross(pts[lower[-2]], pts[lower[-1]], pts[i]) <= 0:
            lower.pop()
        lower.append(i)
    upper = []
    for i in reversed(idx):
        while len(upper) >= 2 and cross(pts[upper[-2]], pts[upper[-1]], pts[i]) <= 0:
            upper.pop()
        upper.append(i)
    return lower[:-1] + upper[:-1]
H = hull(ps)
ok(len(H) == sc["hull_vertices"] == 9, f"convex hull has 9 vertices {sorted(H)}; interior {sorted(set(range(13)) - set(H))}")
deg = [0] * 13
for i, j in ue + de:
    deg[i] += 1; deg[j] += 1
ok(deg == core["active_degrees"] and min(deg) == 3, f"active degrees {deg}")
k3 = sum(1 for a in range(13) for b in range(a + 1, 13) for c in range(b + 1, 13)
         if (a, b) in ue and (a, c) in ue and (b, c) in ue)
ok(k3 == 2 == core["k3_unit_triangles"], "k3 unit triangles == 2")
print("     coordinates (x, y):")
for i in range(13):
    print(f"       {i:2d}: ({float(pts[i][0]): .12f}, {float(pts[i][1]): .12f})")

# ---------------- 4. Q_0^sym from the Eisenstein data (auditor's own transcription) ---------
class Iv:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        s.lo = F(lo); s.hi = F(lo if hi is None else hi); assert s.lo <= s.hi
    def __add__(s, o): return Iv(s.lo + o.lo, s.hi + o.hi)
    def __sub__(s, o): return Iv(s.lo - o.hi, s.hi - o.lo)
    def __mul__(s, o):
        ps = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]; return Iv(min(ps), max(ps))
    def __truediv__(s, o):
        assert o.lo > 0 or o.hi < 0
        return s * Iv(F(1) / o.hi, F(1) / o.lo)
    def sq(s):
        a, b = s.lo * s.lo, s.hi * s.hi
        if s.lo <= 0 <= s.hi: return Iv(0, max(a, b))
        return Iv(min(a, b), max(a, b))
ek = core["eisenstein_7x7_krawczyk"]
forms = [[F(v) for v in row] for row in ek["forms"]]
c7 = [F(v) for v in ek["center"]]; r7 = F(ek["radius"])
Xb = [Iv(c - r7, c + r7) for c in c7]
ok(Xb[6].lo == zb[0] and Xb[6].hi == zb[1], "Eisenstein z interval == cert z_bracket")
s3 = Iv(F(core["sqrt3_bracket"][0]), F(core["sqrt3_bracket"][1]))
ok(s3.lo ** 2 < 3 < s3.hi ** 2, "sqrt3 bracket valid")
eis = []
for i in range(13):
    u = Iv(forms[2 * i][0]); v = Iv(forms[2 * i + 1][0])
    for k in range(1, 7):
        if forms[2 * i][k] != 0: u = u + Iv(forms[2 * i][k]) * Xb[k - 1]
        if forms[2 * i + 1][k] != 0: v = v + Iv(forms[2 * i + 1][k]) * Xb[k - 1]
    eis.append((u, v))
half = Iv(F(1, 2))
cart = [(eis[i][0] + eis[i][1] * half, eis[i][1] * s3 * half) for i in range(13)]
zbox = Iv(zb[0], zb[1])
a0, b0 = de[0]
vx = cart[b0][0] - cart[a0][0]; vy = cart[b0][1] - cart[a0][1]
Q0 = [None] * 13
Q0[a0] = (Iv(0), Iv(0)); Q0[b0] = (Iv(1), Iv(0))
for k in range(13):
    if k in (a0, b0): continue
    dx = cart[k][0] - cart[a0][0]; dy = cart[k][1] - cart[a0][1]
    Q0[k] = ((dx * vx + dy * vy) / zbox, (dy * vx - dx * vy) / zbox)
D0 = V["D0c13z"]
ok(D0 > 0, "D0c13z > 0")
same = all(((F(V["Q0z13"][k][0][0], D0), F(V["Q0z13"][k][0][1], D0)), (F(V["Q0z13"][k][1][0], D0), F(V["Q0z13"][k][1][1], D0)))
           == ((Q0[k][0].lo, Q0[k][0].hi), (Q0[k][1].lo, Q0[k][1].hi)) for k in range(13))
ok(same, "Q0z13/D0c13 == auditor's recomputation of reference Q_0^sym (all 13 vertices, all endpoints)")
# also the Eisenstein cart boxes contain the RUR point (labels agree)
lab = all(Decimal(cart[i][0].lo.numerator) / cart[i][0].lo.denominator <= pts[i][0] <= Decimal(cart[i][0].hi.numerator) / cart[i][0].hi.denominator
          and Decimal(cart[i][1].lo.numerator) / cart[i][1].lo.denominator <= pts[i][1] <= Decimal(cart[i][1].hi.numerator) / cart[i][1].hi.denominator
          for i in range(13))
ok(lab, "RUR point S13 i lies in the Eisenstein Cartesian box of vertex i for all i (same labels, same y-sign)")
# frame-0 exact coordinates numerically
def frame(a, b, p):
    ax, ay = pts[a]; bx, by = pts[b]; px, py = p
    return (((px - ax) * (bx - ax) + (py - ay) * (by - ay)) / zD, ((py - ay) * (bx - ax) - (px - ax) * (by - ay)) / zD)
def inbox(q, B, D):
    (xl, xh), (yl, yh) = B
    X = q[0] * D; Y = q[1] * D
    return min(X - xl, xh - X, Y - yl, yh - Y) / D
m0 = min(inbox(frame(0, 11, pts[k]), V["Q0z13"][k], D0) for k in range(13) if k not in (0, 11))
ok(m0 > 0, f"exact q*_0 inside Q_0^sym (numerical min margin {float(m0):.3e})")

# ---------------- 5. frames ---------------------------------------------------------------
fd = open(os.path.join(ROOT, "N13Cert/FrameData.lean")).read()
Zs = re.findall(r"def Z13_(\d) : Frame31Z 13 :=\s*⟨(\d+), (\d+), edges13_\d, (D0c13|D13), Qz13_\d, (\d+), (\d+), (\d+), wt13_\d⟩", fd)
ok(len(Zs) == 6, "6 Frame31Z values parsed")
D13 = D0 * D0
lf = cert["local_frames"]
ok(len(lf) == 6, "certificate has 6 local frames")
for f in range(6):
    zf = Zs[f]
    a, b = int(zf[1]), int(zf[2])
    fo = lf[f]
    ok(fo["frame_id"] == f and tuple(fo["anchor"]) == (a, b) == de[f], f"frame {f}: anchors ({a},{b}) == cert == diam_edges[{f}]")
    mov = [i for i in range(13) if i not in (a, b)]
    ok(fo["moving_vertices"] == mov, f"frame {f}: moving vertices")
    ok(F(fo["R_f"]) == F(1, 400) and (int(zf[4]), int(zf[5])) == (1, 400), f"frame {f}: R_f == 1/400")
    ok(fo["weight_scale"] == 10 ** 12 == int(zf[6]), f"frame {f}: W == 10^12")
    ok((zf[3] == "D0c13") == (f == 0), f"frame {f}: denominator")
    E = V[f"edges13_{f}"]
    expE = [(i, j, False) for i, j in ue] + [(i, j, True) for i, j in de if (i, j) != (a, b)]
    ok([tuple(e) for e in E] == expE, f"frame {f}: edge list == reference order (19 unit + 5 diam)")
    # weights mapping
    W = V[f"wt13_{f}"]; cw = fo["weights"]
    ok(len(cw) == 44 and all(len(r) == 24 for r in cw), f"frame {f}: cert weights 44 x 24")
    good = len(W) == 52
    for m in range(13):
        for ax in (0, 1):
            for sg in (0, 1):
                row = W[4 * m + 2 * ax + sg]
                if m in (a, b):
                    good &= row == []
                else:
                    good &= row == cw[4 * mov.index(m) + 2 * ax + sg]
    ok(good, f"frame {f}: wt13_{f} row 4m+2ax+sg == cert row 4pos(m)+2ax+sg; anchor rows empty")
    # enclosure
    if f == 0:
        Qf = Q0
        Dn = D0
    else:
        dvx = Q0[b][0] - Q0[a][0]; dvy = Q0[b][1] - Q0[a][1]
        n2 = dvx.sq() + dvy.sq()
        ok(n2.lo <= 1 <= n2.hi, f"frame {f}: reference norm^2 check of propagation")
        Qf = [None] * 13
        Qf[a] = (Iv(0), Iv(0)); Qf[b] = (Iv(1), Iv(0))
        for k in range(13):
            if k in (a, b): continue
            dx = Q0[k][0] - Q0[a][0]; dy = Q0[k][1] - Q0[a][1]
            Qf[k] = (dx * dvx + dy * dvy, dy * dvx - dx * dvy)
        Dn = D13
    Qz = V[f"Qz13_{f}"]
    same = len(Qz) == 13 and all(((F(Qz[k][0][0], Dn), F(Qz[k][0][1], Dn)), (F(Qz[k][1][0], Dn), F(Qz[k][1][1], Dn)))
                                 == ((Qf[k][0].lo, Qf[k][0].hi), (Qf[k][1].lo, Qf[k][1].hi)) for k in range(13))
    ok(same, f"frame {f}: Qz13_{f}/D == auditor's reference propagation of Q_0^sym (all endpoints)")
    mm = min(inbox(frame(a, b, pts[k]), Qz[k], Dn) for k in mov)
    ok(mm > 0, f"frame {f}: exact q*_f (same labelled S13) inside Q_f, numerical min margin {float(mm):.3e}")
    # Lock 4, own implementation of the reference inequality on the Lean data
    edq = []
    for (i, j, dm) in expE:
        if dm:
            qf = 0; ax_ = Qf[i][0] - Qf[j][0]; ay_ = Qf[i][1] - Qf[j][1]; ax_ = Iv(2) * ax_; ay_ = Iv(2) * ay_
        else:
            qf = 2 if (i in (a, b) or j in (a, b)) else 8
            ax_ = Iv(-2) * (Qf[i][0] - Qf[j][0]); ay_ = Iv(-2) * (Qf[i][1] - Qf[j][1])
        edq.append((i, j, qf, ax_, ay_))
    worst = F(0)
    allpass = True
    for dk in range(44):
        w = cw[dk]
        assert all(x >= 0 for x in w)
        qws = sum(wv * edq[e][2] for e, wv in enumerate(w))
        Ev = F(0)
        tcol = dk // 2; tval = 1 if dk % 2 == 0 else -1
        for col in range(22):
            v = mov[col // 2]; comp = col % 2
            lo_ = F(0); hi_ = F(0)
            for e, (i, j, qf, ax_, ay_) in enumerate(edq):
                if not w[e]: continue
                iv = ax_ if comp == 0 else ay_
                if i == v: sw = w[e]
                elif j == v: sw = -w[e]
                else: continue
                if sw > 0: lo_ += sw * iv.lo; hi_ += sw * iv.hi
                else: lo_ += sw * iv.hi; hi_ += sw * iv.lo
            lo_ /= 10 ** 12; hi_ /= 10 ** 12
            T = tval if col == tcol else 0
            Ev += max(abs(T - lo_), abs(T - hi_))
        lhs = Ev + F(1, 400) * F(qws, 10 ** 12)
        worst = max(worst, lhs)
        allpass &= lhs < 1
    ok(allpass, f"frame {f}: Lock 4 inequality holds on all 44 directions (auditor), max LHS {float(worst):.12f}")

print("\nSUMMARY:", "ALL OK" if not FAIL else f"{len(FAIL)} FAILURES: {FAIL}")
