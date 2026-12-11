import random, sys
from fractions import Fraction as F
random.seed(103)
n = 13; a, b = 0, 1
DEN = 10**40
pts = [(F(0), F(0)), (F(1), F(0))] + [(F(random.randint(0, DEN), DEN), F(random.randint(-DEN, DEN), DEN)) for _ in range(n - 2)]
pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if (i, j) != (a, b)]
random.shuffle(pairs)
unit = sorted(pairs[:19]); diam = sorted(pairs[19:24])
edges = [(i, j, False) for i, j in unit] + [(i, j, True) for i, j in diam]
W = 10**12
def q(x):
    return f"({x.numerator} / {x.denominator} : ℚ)"
eps = F(1, 10**30)
lines = ["import N101213Core", "open N101213Core", ""]
lines.append("def Qs : Fin 13 → QIv × QIv := ![")
qs = []
for k, (x, y) in enumerate(pts):
    if k < 2:
        qs.append(f"  (⟨{q(x)}, {q(x)}⟩, ⟨{q(y)}, {q(y)}⟩)")
    else:
        qs.append(f"  (⟨{q(x - eps)}, {q(x + eps)}⟩, ⟨{q(y - eps)}, {q(y + eps)}⟩)")
lines.append(",\n".join(qs) + "]")
lines.append("def Es : List (Edge 13) := [" + ", ".join(f"⟨{i}, {j}, {'true' if d else 'false'}⟩" for i, j, d in edges) + "]")
# one weight row per (m, ax, sg): stored as a 13x2x2 table
rows = {}
for m in range(n):
    for ax in (0, 1):
        for sg in (0, 1):
            rows[(m, ax, sg)] = [random.randint(0, W) if random.random() < 0.5 else 0 for _ in edges]
def lst(r): return "[" + ", ".join(str(v) for v in r) + "]"
lines.append("def Wtab : List (List ℕ) := [")
lines.append(",\n".join("  " + lst(rows[(m, ax, sg)]) for m in range(n) for ax in (0, 1) for sg in (0, 1)) + "]")
lines.append("def wts (m : Fin 13) (ax sg : Bool) : List ℕ :=")
lines.append("  Wtab.getD (4 * m.val + 2 * (if ax then 1 else 0) + (if sg then 1 else 0)) []")
lines.append(f"def Fbig : Frame31 13 := ⟨0, 1, Es, Qs, (1 / 1000 : ℚ), {W}, wts⟩")
lines.append("")
lines.append("/-- forces evaluation of all 4k = 44 values `E_v + R qw / W` (each is ≥ 0). -/")
lines.append("def allDirs : Bool := (List.finRange 13).all fun m => decide (m = Fbig.a) || decide (m = Fbig.b) ||")
lines.append("  [false, true].all fun ax => [false, true].all fun sg =>")
lines.append("    decide (0 ≤ EvQ Fbig.a Fbig.b Fbig.Q (Fbig.edges.zip (Fbig.wt m ax sg)) Fbig.W m ax sg +")
lines.append("      Fbig.R * (((qwSum Fbig.a Fbig.b (Fbig.edges.zip (Fbig.wt m ax sg)) : ℕ) : ℚ) / (Fbig.W : ℚ)))")
mode = sys.argv[1] if len(sys.argv) > 1 else "kernel"
if mode == "kernel":
    lines.append("theorem allDirs_true : allDirs = true := by decide +kernel")
else:
    lines.append("#eval allDirs")
print("\n".join(lines))
