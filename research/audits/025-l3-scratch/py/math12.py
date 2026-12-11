import sys
from fractions import Fraction as Fr
sys.path.insert(0, sys.argv[1])
from leanparse import defs, parse_value
D = defs('N12Cert/Data.lean')
S = [((Fr(a), Fr(b)), (Fr(c), Fr(d))) for (a, b), (c, d) in parse_value(D['S12c'][1])]
UE = parse_value(D['unitEdges12'][1]); DE = parse_value(D['diamEdges12'][1])
def mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sign(x):  # exact sign of a + b sqrt3
    a, b = x
    if a >= 0 and b >= 0: return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0: return -1
    # opposite signs: compare a^2 vs 3 b^2
    if a > 0: return 1 if a*a > 3*b*b else (-1 if a*a < 3*b*b else 0)
    return 1 if 3*b*b > a*a else (-1 if 3*b*b < a*a else 0)
z = (Fr(5), Fr(2)); one = (Fr(1), Fr(0))
unit, diam, inactive = [], [], {}
for i in range(12):
    for j in range(i+1, 12):
        dx, dy = sub(S[i][0], S[j][0]), sub(S[i][1], S[j][1])
        d2 = add(mul(dx, dx), mul(dy, dy))
        assert sign(sub(d2, one)) >= 0 and sign(sub(z, d2)) >= 0, (i, j)
        if d2 == one: unit.append((i, j))
        elif d2 == z: diam.append((i, j))
        else: inactive[(i, j)] = d2
print('unit exact == list:', unit == UE, len(unit)); print('diam exact == list:', diam == DE, len(diam))
allowed = {(Fr(2),Fr(0)), (Fr(3),Fr(0)), (Fr(2),Fr(1)), (Fr(4),Fr(1)), (Fr(4),Fr(2))}
print('inactive count', len(inactive), 'all in paper set {2,3,2+s,4+s,4+2s}:', set(inactive.values()) <= allowed)
deg = [0]*12
for i, j in unit + diam: deg[i] += 1; deg[j] += 1
print('active degrees', deg, 'min', min(deg))
U = 2**25; L = 133020603725856
# floor(U^2/z): L*z <= U^2 < (L+1)*z
f = lambda L: sign(sub((Fr(U*U), Fr(0)), mul((Fr(L), Fr(0)), z)))
print('L*z <= U^2:', f(L) >= 0, ' (L+1)*z > U^2:', f(L+1) < 0)
