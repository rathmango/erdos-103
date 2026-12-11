import re, sys, os, gzip, json
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 120
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tex = open(os.path.join(ROOT, "paper_n10_12_13/main.tex")).read()
blk = tex.split("$S_{13}^*$ ($n = 13$, Frame-$0$ anchor")[1].split("\\bottomrule")[0]
rows = {}
for line in blk.split("\n"):
    m = re.match(r"\s*(\d+) & (Hull|Int\.) & (.*?) & (.*?) & (.*?) & (.*?) & \$(\d+)\$", line)
    if m:
        rows[int(m.group(1))] = m.groups()[1:]
cert = json.load(gzip.open(os.path.join(ROOT, "proofs/n13_exact/n13_certificate.json.gz")))
core = cert["core_algebra"]; rur = core["kronecker_rur_witness"]
P = core["minimal_polynomial"]["coefficients_lo_to_hi"]
dP = [i * c for i, c in enumerate(P)][1:]
def ev(p, x):
    r = Decimal(0)
    for c in reversed(p):
        c = F(c); r = r * x + Decimal(c.numerator) / Decimal(c.denominator)
    return r
lo, hi = [F(s) for s in rur["z_tight_bracket"]]
for _ in range(400):
    mid = (lo + hi) / 2
    if sum(F(c) * mid ** i for i, c in enumerate(P)) <= 0: lo = mid
    else: hi = mid
z = Decimal(lo.numerator) / Decimal(lo.denominator)
A = ev(dP, z)
NX = rur["nx_polys"]; NY = rur["ny_polys"]
S = A * A - (ev(NX[0], z) - ev(NX[1], z)) ** 2
yref = S.sqrt() / abs(A)
pts = [(ev(NX[i], z) / A, ev(NY[i], z) / A * yref) for i in range(13)]
a, b = pts[0], pts[11]
def fr(p):
    return (((p[0]-a[0])*(b[0]-a[0]) + (p[1]-a[1])*(b[1]-a[1]))/z, ((p[1]-a[1])*(b[0]-a[0]) - (p[0]-a[0])*(b[1]-a[1]))/z)
ue = set(map(tuple, core["unit_edges"])); de = set(map(tuple, core["diam_edges"]))
bad = 0
for i in range(13):
    role, xs, ys, un, dn, deg = rows[i]
    q = fr(pts[i])
    def chk(s, v):
        if "exact" in s:
            return abs(v - Decimal(re.search(r"(-?\d+)", s).group(1))) < Decimal("1e-90")
        l, h = re.findall(r"-?\d+\.\d+", s)
        return Decimal(l) <= v <= Decimal(h)
    unb = sorted(j for j in range(13) if (min(i, j), max(i, j)) in ue)
    dnb = sorted(j for j in range(13) if (min(i, j), max(i, j)) in de)
    pun = [int(x) for x in re.findall(r"\d+", un)]
    pdn = [int(x) for x in re.findall(r"\d+", dn)]
    good = chk(xs, q[0]) and chk(ys, q[1]) and unb == pun and dnb == pdn and int(deg) == len(unb) + len(dnb)
    bad += not good
    print(i, role, f"{float(q[0]):.12f} {float(q[1]):.12f}", unb, dnb, "OK" if good else "MISMATCH")
print("paper table n=13: ", "ALL MATCH" if bad == 0 else f"{bad} mismatches")
