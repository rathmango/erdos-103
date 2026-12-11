import sys
U=2**25; ny=8; L=133020603725856; k=10
DX,DY,YMAX=U//4,7*U//(4*ny),7*U//8
def gap1(a0,a1,b0,b1): return max(0,a0-b1,b0-a1)
def reach1(a0,a1,b0,b1): return max(a1-b0,b1-a0)
def box(c):
    ix,iy=divmod(c,ny); return (ix*DX,(ix+1)*DX,-YMAX+iy*DY,-YMAX+(iy+1)*DY)
def compat(P,Q):
    return gap1(P[0],P[1],Q[0],Q[1])**2+gap1(P[2],P[3],Q[2],Q[3])**2<=U*U and reach1(P[0],P[1],Q[0],Q[1])**2+reach1(P[2],P[3],Q[2],Q[3])**2>=L
pool=[c for c in range(32) if compat(box(c),(0,0,0,0)) and compat(box(c),(U,U,0,0))]
r1=lambda c: ny*(3-c//ny)+c%ny; r2=lambda c: ny*(c//ny)+(ny-1-c%ny); r3=lambda c: r1(r2(c))
def canon(S):
    t=tuple(sorted(S)); return all(tuple(sorted(map(r,S)))>=t for r in (r1,r2,r3))
found={}
def rec(S, cand):
    if len(S)==k:
        imgs={'id':S,'r1':[r1(c) for c in S],'r2':[r2(c) for c in S],'r3':[r3(c) for c in S]}
        can=[nm for nm,T in imgs.items() if canon(T)]
        if can==['r3'] and 'r3only' not in found: found['r3only']=sorted(S)
        if can==['id'] and 'idonly' not in found: found['idonly']=sorted(S)
        return len(found)==2
    for i,c in enumerate(cand):
        if rec(S+[c],[d for d in cand[i+1:] if compat(box(c),box(d))]): return True
    return False
rec([],pool)
print(found)
for nm,S in found.items():
    print(nm, 'r3 image', sorted(r3(c) for c in S), 'r1', sorted(r1(c) for c in S), 'r2', sorted(r2(c) for c in S))
