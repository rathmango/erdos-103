"""L3: compare the paper's n = 10 table (frame-0 enclosures, contact graph) with Lean data."""
import re, sys
from fractions import Fraction as F
sys.path.insert(0, sys.argv[1] + "/l3_scratch")
ROOT = sys.argv[1]
tex = open(ROOT + "/paper_n10_12_13/main.tex", encoding="utf-8").read()
blk = tex.split(r"\label{tab:n10-n13-coords}")[1].split(r"\midrule", 2)[1].split(r"\midrule")[0]
rows = [l for l in blk.split("\n") if re.match(r"\s*\d+ &", l)]
import importlib.util
spec = importlib.util.spec_from_file_location("dec", ROOT + "/l3_scratch/l3_decode.py")
# reuse parser only
src = open(ROOT + "/l3_scratch/l3_decode.py").read().split("# ---------------------------------------------------------------- 1.")[0]
g = {"__name__": "x"}
sys.argv = [sys.argv[0], ROOT]
exec(compile(src, "dec", "exec"), g)
env = g["env"]
D0, Q0 = env["D0c10"], env["Q0z10"]
ue, de = env["unitEdges10"], env["diamEdges10"]
bad = 0
for l in rows:
    c = [x.strip() for x in l.strip().rstrip("\\").split("&")]
    i = int(c[0])
    def iv(s):
        if "exact" in s:
            v = F(re.search(r"-?\d+", s).group()); return (v, v)
        a, b = re.findall(r"-?\d+\.\d+", s); return (F(a), F(b))
    px, py = iv(c[2]), iv(c[3])
    (xl, xh), (yl, yh) = Q0[i]
    inx = px[0] <= F(xl, D0) and F(xh, D0) <= px[1]
    iny = py[0] <= F(yl, D0) and F(yh, D0) <= py[1]
    un = sorted([b for a, b in ue if a == i] + [a for a, b in ue if b == i])
    dn = sorted([b for a, b in de if a == i] + [a for a, b in de if b == i])
    pu = [] if "---" in c[4] else [int(x) for x in re.findall(r"\d+", c[4])]
    pd = [] if "---" in c[5] else [int(x) for x in re.findall(r"\d+", c[5])]
    good = inx and iny and pu == un and pd == dn and int(c[6].strip("$")) == len(un) + len(dn)
    bad += not good
    print(i, "box-in-paper-enclosure" if inx and iny else "BOX MISMATCH",
          "graph ok" if (pu == un and pd == dn) else "GRAPH MISMATCH %s %s %s %s" % (pu, un, pd, dn))
print("rows", len(rows), "mismatches", bad)
# chirality certificate of the paper: det(q4 - q7, q5 - q7) < -0.09 on the Lean boxes (interval)
def box(i):
    (xl, xh), (yl, yh) = Q0[i]; return (F(xl, D0), F(xh, D0)), (F(yl, D0), F(yh, D0))
def sub(a, b): return (a[0] - b[1], a[1] - b[0])
def mul(a, b):
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]; return (min(p), max(p))
q4, q5, q7 = box(4), box(5), box(7)
ax, ay = sub(q4[0], q7[0]), sub(q4[1], q7[1])
bx, by = sub(q5[0], q7[0]), sub(q5[1], q7[1])
d = sub(mul(ax, by), mul(ay, bx))
print("det(q4-q7, q5-q7) in [%.6f, %.6f]  (paper: < -0.09)" % (float(d[0]), float(d[1])))
# K3 unit triangles
us = set(ue)
tri = [(a, b, c) for a in range(10) for b in range(a + 1, 10) for c in range(b + 1, 10)
       if (a, b) in us and (a, c) in us and (b, c) in us]
print("unit triangles", tri, "(paper: (2,3,5), (2,5,8))")
