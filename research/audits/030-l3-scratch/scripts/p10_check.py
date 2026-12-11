# Independent check of P10 across Lean text, Lean data list, certificate, paper; root/brackets.
import gzip, json, re, sys
from fractions import Fraction as F
root = sys.argv[1]
# 1. Lean explicit expression in N10Cert/Root.lean
txt = open(root + '/N10Cert/Root.lean').read()
m = re.search(r'noncomputable def P10 \(z : ℝ\) : ℝ :=(.*?)\n\n', txt, re.S)
expr = m.group(1).replace('\n', ' ')
expr = re.sub(r'\s+', ' ', expr).strip()
print('Lean expr:', expr)
terms = re.findall(r'([+-]?)\s*(\d*)\s*\*?\s*(z(?: \^ (\d+))?)?', expr)
coef = {}
tok = re.findall(r'([+-])?\s*(?:(\d+)\s*\*\s*)?z(?:\s*\^\s*(\d+))?|([+-])\s*(\d+)(?!\s*\*)', expr)
for sgn, c, e, sgn2, c2 in tok:
    if c2:
        coef[0] = coef.get(0, 0) + (-1 if sgn2 == '-' else 1) * int(c2)
    else:
        s = -1 if sgn == '-' else 1
        coef[int(e) if e else 1] = coef.get(int(e) if e else 1, 0) + s * (int(c) if c else 1)
lean_expr = [coef.get(i, 0) for i in range(max(coef) + 1)]
# 2. Lean P10c data
d = open(root + '/N10Cert/Data.lean').read()
m = re.search(r'def P10c : List ℤ :=\s*\[(.*?)\]', d, re.S)
lean_list = [int(x) for x in m.group(1).replace('\n', ' ').split(',')]
# 3. certificate
cert = json.loads(gzip.decompress(open(root + '/proofs/n10_exact/n10_certificate.json.gz', 'rb').read()))
cert_c = cert['core_algebra']['minimal_polynomial']['coefficients_lo_to_hi']
# 4. paper
tex = open(root + '/paper_n10_12_13/main.tex').read()
m = re.search(r'P_\{10\}\(z\) &=(.*?)\\end\{aligned\}', tex, re.S)
pt = m.group(1).replace('{,}', '').replace('&', '').replace('\\quad', '').replace('\\\\', ' ').replace('\n', ' ')
pt = pt.rstrip(' .')
pc = {}
for sgn, c, e in re.findall(r'([+-]?)\s*(\d*)\s*z\^\{?(\d+)\}?', pt):
    pc[int(e)] = (-1 if sgn == '-' else 1) * (int(c) if c else 1)
m1 = re.search(r'([+-])\s*(\d+)\s*z(?![\^\d])', pt); pc[1] = (-1 if m1.group(1) == '-' else 1) * int(m1.group(2))
m0 = re.search(r'([+-])\s*(\d+)\s*$', pt.strip()); pc[0] = (-1 if m0.group(1) == '-' else 1) * int(m0.group(2))
paper = [pc.get(i, 0) for i in range(23)]
print('deg', len(lean_expr) - 1, len(lean_list) - 1, len(cert_c) - 1, len(paper) - 1)
print('expr==list', lean_expr == lean_list, 'list==cert', lean_list == cert_c, 'cert==paper', cert_c == paper)
print('nonzero terms in expr', sum(1 for c in lean_expr if c), 'monic', lean_expr[-1] == 1)
P = cert_c
def ev(p, x):
    r = F(0)
    for c in reversed(p): r = r * x + c
    return r
def deriv(p): return [i * p[i] for i in range(1, len(p))]
def pmod(a, b):
    a = [F(x) for x in a]
    while len(a) >= len(b) and any(a):
        q = a[-1] / b[-1]; sh = len(a) - len(b)
        for i in range(len(b)): a[sh + i] -= q * b[i]
        a.pop()
        while a and a[-1] == 0: a.pop()
    return a
chain = [[F(x) for x in P], [F(x) for x in deriv(P)]]
while True:
    r = pmod(chain[-2], chain[-1])
    if not r: break
    chain.append([-x for x in r])
def V(x):
    s = [ev(p, x) for p in chain]; s = [v for v in s if v != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))
B = 1 + max(abs(c) for c in P[:-1])
print('sturm chain length', len(chain), 'last const', len(chain[-1]) == 1, 'real roots', V(F(-B)) - V(F(B)))
lo, hi = F(771, 100), F(772, 100)
print('roots in (7.71,7.72]:', V(lo) - V(hi), 'P(7.71)<0', ev(P, lo) < 0, 'P(7.72)>0', ev(P, hi) > 0)
# brackets
seal = json.load(open(root + '/research/seals/009-spec008-n10-12-13-paper-constants.seal.json'))['constants']['n10']
for a, b in [('z_lo', 'z_hi'), ('z_exact30_lo', 'z_exact30_hi'), ('z_exact12_lo', 'z_exact12_hi'), ('z_bracket_lo', 'z_bracket_hi')]:
    x, y = F(seal[a]), F(seal[b])
    print(a, b, 'sign change', ev(P, x) <= 0 <= ev(P, y), 'one root', V(x) - V(y))
zb = [F(s) for s in cert['core_algebra']['minimal_polynomial']['z_bracket']]
print('cert z_bracket width', float(zb[1] - zb[0]), 'sign', ev(P, zb[0]) <= 0 <= ev(P, zb[1]))
# Lean seal constants
def mk(name):
    m = re.search(r'def ' + name + r' : ℚ :=\s*\(mkRat (\d+)\s+(\d+)\)', d, re.S)
    return F(int(m.group(1)), int(m.group(2)))
for nm, key in [('zSealLo', 'z_lo'), ('zSealHi', 'z_hi'), ('zSeal30Lo', 'z_exact30_lo'), ('zSeal30Hi', 'z_exact30_hi'),
                ('zSeal12Lo', 'z_exact12_lo'), ('zSeal12Hi', 'z_exact12_hi')]:
    print(nm, mk(nm) == F(seal[key]))
print('zCertLo/Hi = cert', mk('zCertLo') == zb[0], mk('zCertHi') == zb[1])
# bisection to 40 digits
a, b = lo, hi
for _ in range(140):
    c = (a + b) / 2
    if ev(P, c) <= 0: a = c
    else: b = c
print('root ~', float(a), 'digits', str(a.numerator * 10**45 // a.denominator)[:47])
# cutoff
U = 2**25; L = 145965703161741
print('L == floor(U^2/z): L*zhi <= U^2', L * zb[1] <= U * U, '(L+1)*zlo > U^2', (L + 1) * zb[0] > U * U)
print('seal L_n', seal['L_n'] == L, 'grid_U', seal['grid_U'] == U, 'cert L_n', cert['core_algebra']['L_n'] == L)
