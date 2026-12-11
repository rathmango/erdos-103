# Literal transcription of the Lean `Visit` rules (set semantics, natural subtraction) vs the ISA 6.1 scan.
import sys
sys.setrecursionlimit(10000)
SIZES = {12: (2**25, 8, 133020603725856, 10), 10: (2**25, 8, 145965703161741, 8), 13: (9*2**25, 9, 9184044689683951, 11)}
def nsub(a, b): return a - b if a > b else 0
def run(n):
    U, ny, L, k = SIZES[n]
    DX, DY, YMAX = U//4, 7*U//(4*ny), 7*U//8
    gap1 = lambda a0,a1,b0,b1: max(0, a0-b1, b0-a1)
    reach1 = lambda a0,a1,b0,b1: max(a1-b0, b1-a0)
    def box(c):
        ix, iy = divmod(c, ny); return (ix*DX, (ix+1)*DX, -YMAX+iy*DY, -YMAX+(iy+1)*DY)
    def compat(P, Q):
        return (gap1(P[0],P[1],Q[0],Q[1])**2 + gap1(P[2],P[3],Q[2],Q[3])**2 <= U*U and
                reach1(P[0],P[1],Q[0],Q[1])**2 + reach1(P[2],P[3],Q[2],Q[3])**2 >= L)
    pool = [c for c in range(4*ny) if compat(box(c),(0,0,0,0)) and compat(box(c),(U,U,0,0))]
    m = len(pool); idx = {c:i for i,c in enumerate(pool)}
    R = lambda v, w: compat(box(pool[v]), box(pool[w]))
    r1 = lambda c: ny*(3-c//ny)+c%ny; r2 = lambda c: ny*(c//ny)+(ny-1-c%ny); r3 = lambda c: r1(r2(c))
    gs = [[idx[r(c)] for c in pool] for r in (r1, r2, r3)]
    def sympruned(M, v):
        for g in gs:
            gM = {g[x] for x in M}
            E = [x for x in gM - M if x < v]
            if E:
                e = min(E)
                if not [x for x in M - gM if x < e]:
                    return True
        return False
    # Lean Visit: literal rules
    lean_states = set()
    def visit(P, avail):
        key = frozenset(P)
        lean_states.add(key)
        if len(P) == k: return   # states beyond depth k are not needed for the comparison
        for v in sorted(avail):
            guard = nsub(k, len(P)) <= len([w for w in avail if v <= w])
            nxt = {w for w in avail if v < w and R(v, w)}
            count_ok = not (len(nxt) < nsub(nsub(k, len(P)), 1))
            if guard and count_ok and not sympruned(P | {v}, v):
                visit(P | {v}, nxt)
    visit(frozenset(), frozenset(range(m)))
    # ISA scan
    isa_states = set()
    def scan(P, avail, d):
        isa_states.add(frozenset(P))
        need = k - d
        if need == 0: return
        tmp = sorted(avail)
        while len(tmp) >= need:
            v = tmp.pop(0)
            nxt = {w for w in tmp if R(v, w)}
            if len(nxt) < need - 1: continue
            if sympruned(P | {v}, v): continue
            scan(P | {v}, nxt, d + 1)
    scan(frozenset(), set(range(m)), 0)
    full = [s for s in lean_states if len(s) == k]
    print(n, "lean_visit_states(|P|<=k):", len(lean_states), "isa_states:", len(isa_states),
          "equal:", lean_states == isa_states, "size-k:", len(full))
for n in [int(a) for a in sys.argv[1:]]: run(n)
