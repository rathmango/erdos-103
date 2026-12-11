import re, gzip, json
from fractions import Fraction as F
# 1. explicit Lean expression
src = open('N13Cert/Root.lean').read()
m = re.search(r'noncomputable def P13 \(z : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S)
expr = m.group(1).replace('\n',' ')
coef = [0]*19
terms = re.findall(r'([+-]?)\s*(\d*)\s*\*?\s*(z(?:\s*\^\s*(\d+))?)?', expr.replace(' ',''))
expr2 = expr.replace(' ','')
for sgn, c, zz, e in re.findall(r'([+-]?)(\d+)?(?:\*)?(z(?:\^(\d+))?)?', expr2):
    if not c and not zz: continue
    v = int(c) if c else 1
    if sgn == '-': v = -v
    d = (int(e) if e else 1) if zz else 0
    coef[d] += v
lean_explicit = coef
# 2. P13c list
d = open('N13Cert/Data.lean').read()
m = re.search(r'def P13c : List ℤ :=\s*\[(.*?)\]', d, re.S)
P13c = [int(x) for x in m.group(1).replace('\n','').split(',')]
# 3. certificate
c = json.load(gzip.open('proofs/n13_exact/n13_certificate.json.gz'))
cert = c['core_algebra']['minimal_polynomial']['coefficients_lo_to_hi']
# 4. paper
t = open('paper_n10_12_13/main.tex').read()
m = re.search(r'P_\{13\}\(z\) &=(.*?)\\end\{aligned\}', t, re.S)
pe = m.group(1).replace('{,}','').replace('\\\\','').replace('&','').replace('\\quad','').replace('.','').replace(' ','').replace('\n','')
pc = [0]*19
for sgn, cc, zz, e in re.findall(r'([+-]?)(\d+)?(z(?:\^\{?(\d+)\}?)?)?', pe):
    if not cc and not zz: continue
    v = int(cc) if cc else 1
    if sgn=='-': v=-v
    dd = (int(e) if e else 1) if zz else 0
    pc[dd]+=v
print("explicit==P13c", lean_explicit==P13c, "P13c==cert", P13c==cert, "paper==cert", pc==cert, "deg", len(cert)-1, "monic", cert[-1]==1)
# derivative
dP = [int(x) for x in re.search(r'def dP13c : List ℤ :=\s*\[(.*?)\]', d, re.S).group(1).replace('\n','').split(',')]
print("dP13c is derivative", dP == [i*cert[i] for i in range(1,19)])
def P(z): return sum(F(a)*z**i for i,a in enumerate(cert))
lo, hi = F(993,100), F(994,100)
print("sign P(9.93), P(9.94):", P(lo)>0, P(hi)>0)
# Sturm count of roots in [9.93,9.94]
def polydiv(a,b):
    a=[F(x) for x in a]; q=[F(0)]*(max(len(a)-len(b)+1,1))
    while len(a)>=len(b) and any(a):
        coefl=a[-1]/b[-1]; dd=len(a)-len(b); q[dd]=coefl
        for i,bb in enumerate(b): a[i+dd]-=coefl*bb
        while a and a[-1]==0: a.pop()
    return q,a
seq=[[F(x) for x in cert],[F(x) for x in dP]]
while True:
    _,r=polydiv(seq[-2],seq[-1])
    if not r: break
    seq.append([-x for x in r])
def ev(p,z): return sum(a*z**i for i,a in enumerate(p))
def V(z):
    s=[ev(p,z) for p in seq]; s=[x for x in s if x!=0]
    return sum(1 for i in range(len(s)-1) if (s[i]>0)!=(s[i+1]>0))
print("sturm len", len(seq), "roots in (9.93,9.94]:", V(lo)-V(hi), "real roots total:", V(F(-10**9))-V(F(10**9)))
# bisection
a,b=lo,hi
for _ in range(200):
    mid=(a+b)/2
    if P(mid)<=0: a=mid
    else: b=mid
print("z13 ~", float(a), "%.40f" % 0 if False else str(a.numerator*10**45//a.denominator))
# Lean zSeal and seal
def mk(name):
    m=re.search(r'def '+name+r' : ℚ :=\s*\(mkRat (\d+)\s+(\d+)\)', d)
    return F(int(m.group(1)), int(m.group(2)))
s=json.load(open('research/seals/009-spec008-n10-12-13-paper-constants.seal.json'))
n13=s['constants']['n13']
for nm,key in [('zSealLo','z_lo'),('zSealHi','z_hi'),('zSeal30Lo','z_exact30_lo'),('zSeal30Hi','z_exact30_hi'),('zSeal12Lo','z_exact12_lo'),('zSeal12Hi','z_exact12_hi')]:
    v=mk(nm); sv=F(str(n13[key]))
    print(nm, v==sv, "contains root:", None)
zl,zh=mk('zSealLo'),mk('zSealHi')
print("seal bracket sign change:", P(zl)<0<P(zh), "inside [9.93,9.94]:", lo<=zl<=zh<=hi, "root in seal:", zl<=a<=zh)
cl,ch=mk('zCertLo'),mk('zCertHi'); tl,th=mk('zTightLo'),mk('zTightHi')
print("cert bracket matches cert json:", [str(cl),str(ch)]==c['core_algebra']['minimal_polynomial']['z_bracket'])
print("tight⊂cert:", cl<=tl<=th<=ch, "P sign tight", P(tl)<0<P(th))
U=301989888; L=9184044689683951
print("U=9*2^25", U==9*2**25, "U^2", U*U, "L*zCertHi<=U^2", L*ch<=U*U, "floor(U^2/z)", (U*U*a.denominator)//a.numerator, "L", L)
print("D13^2 from seal d bracket:", F(str(n13['d_lo']))**2 <= a <= F(str(n13['d_hi']))**2)
