# Independent recount of the n = 10 root layer from ISA section 2/6 (no project imports).
import re, sys, itertools, gzip, json, hashlib, struct
root = sys.argv[1]
U = 2**25; ny = 8; L = 145965703161741; S = 2 * U; k = 8; n = 10
U2 = U * U
DX = U // 4; DY = 7 * U // (4 * ny); YMAX = 7 * U // 8
assert 4 * DX == U and 4 * ny * DY == 7 * U and 8 * YMAX == 7 * U
def gap(a, b, c, d): return max(a - d, c - b, 0)
def reach(a, b, c, d): return max(b - c, d - a)
def compatible(p, q):
    gx = gap(p[0], p[1], q[0], q[1]); gy = gap(p[2], p[3], q[2], q[3])
    rx = reach(p[0], p[1], q[0], q[1]); ry = reach(p[2], p[3], q[2], q[3])
    return gx * gx + gy * gy <= U2 and rx * rx + ry * ry >= L
A0 = (0, 0, 0, 0); A1 = (U, U, 0, 0)
cells = {}
for ix in range(4):
    for iy in range(ny):
        cells[ny * ix + iy] = (ix * DX, (ix + 1) * DX, -YMAX + iy * DY, -YMAX + (iy + 1) * DY)
pool = [c for c in sorted(cells) if compatible(cells[c], A0) and compatible(cells[c], A1)]
m = len(pool)
print('pool', m, pool)
print('DX^2+DY^2 < L', DX * DX + DY * DY < L, DX * DX + DY * DY)
pidx = {c: i for i, c in enumerate(pool)}
compat = [[v != w and compatible(cells[pool[v]], cells[pool[w]]) for w in range(m)] for v in range(m)]
print('incompatible unordered pairs', sum(1 for v in range(m) for w in range(v + 1, m) if not compat[v][w]))
def rho1(c): ix, iy = divmod(c, ny); return ny * (3 - ix) + iy
def rho2(c): ix, iy = divmod(c, ny); return ny * ix + (ny - 1 - iy)
def rho3(c): return rho1(rho2(c))
g = [[pidx[r(pool[v])] for v in range(m)] for r in (rho1, rho2, rho3)]
# all 8-cliques and V4-canonical ones
cl = []
def ext(P, cand):
    if len(P) == k: cl.append(tuple(P)); return
    for i, v in enumerate(cand):
        if len(P) + 1 + (len(cand) - i - 1) < k: break
        ext(P + [v], [w for w in cand[i + 1:] if compat[v][w]])
ext([], list(range(m)))
canon = [C for C in cl if all(C <= tuple(sorted(g[t][v] for v in C)) for t in range(3))]
print('8-cliques', len(cl), 'V4-canonical', len(canon))
# ISA 6.1 search (sets, not bit tricks)
visits = 0; leaves = []
def children(P, avail):
    global visits
    need = k - len(P)
    tmp = sorted(avail)
    while len(tmp) >= need:
        v = tmp.pop(0)
        nxt = [w for w in tmp if compat[v][w]]
        if len(nxt) < need - 1: continue
        M = set(P) | {v}
        skip = False
        for t in range(3):
            Mt = {g[t][x] for x in M}
            E = [e for e in Mt - M if e < v]
            if E:
                e = min(E)
                if not [s for s in M - Mt if s < e]: skip = True
        if skip: continue
        visits += 1
        if need == 1: leaves.append(tuple(P + [v]))
        else: children(P + [v], nxt)
children([], list(range(m)))
print('ISA 6.1 search: visits', visits, 'leaves', len(leaves), 'leaves == canonical cliques (as sets)', set(leaves) == set(canon),
      'lex order', leaves == sorted(leaves))
# root list hash as emit_lean defines it (E.ser of the shifted leaf box); recompute independently
def ser(box):
    # ISA 9: coordinates unshifted, big-endian two's complement, 5 bytes each
    return b''.join((v - S).to_bytes(5, 'big', signed=True) for v in box)
h = hashlib.sha256()
for P in leaves:
    box = [S, S, S, S, S + U, S + U, S, S]
    for v in P:
        c = cells[pool[v]]; box += [c[0] + S, c[1] + S, c[2] + S, c[3] + S]
    h.update(ser(box))
print('root list sha256 (my serialization guess)', h.hexdigest())
# compare with certificate's root list
cert = json.loads(gzip.decompress(open(root + '/proofs/n10_exact/n10_certificate.json.gz', 'rb').read()))
gt = cert['global_tree']
print('cert global_tree keys', [kk for kk in gt.keys()][:20], 'roots', gt.get('roots'))
# env10 tables vs independent computation
txt = open(root + '/N101213VM/Env10.lean').read()
nums = [int(x) for x in re.findall(r'nat_lit (\d+)', txt)]
pos = 0
def take(c):
    global pos
    r = nums[pos:pos + c]; pos += c; return r
geo = take(3); Uv, Sv, SUv, kv = take(4)
print('geo', geo == [10, U2, L], 'U,S,SU,k', [Uv, Sv, SUv, kv] == [U, S, S + U, k])
frames = []
for f in range(5):
    frames.append([[take(4) for _ in range(k)] for _ in range(4)])
mv, bm = take(2)
print('m', mv == m, 'bm', bm == 32 ** (m - 1))
ok = True
for v in range(m):
    rec = take(4 + 9)
    box, idx, bitB, row, rowRev, w, rbit, g1, g2, g3 = rec[:4], *rec[4:]
    c = cells[pool[v]]
    exp_box = [c[0] + S, c[1] + S, c[2] + S, c[3] + S]
    exp = dict(idx=v, bitB=32 ** v, row=sum(32 ** u for u in range(m) if compat[v][u]),
               rowRev=sum(32 ** (m - 1 - u) for u in range(m) if compat[v][u]), w=2 ** (m - v), rbit=2 ** (m - 1 - v),
               g1=2 ** (m - 1 - g[0][v]), g2=2 ** (m - 1 - g[1][v]), g3=2 ** (m - 1 - g[2][v]))
    got = dict(idx=idx, bitB=bitB, row=row, rowRev=rowRev, w=w, rbit=rbit, g1=g1, g2=g2, g3=g3)
    if box != exp_box or got != exp:
        ok = False; print('MISMATCH cell', v, box, exp_box, {kk: (got[kk], exp[kk]) for kk in got if got[kk] != exp[kk]})
print('pool records match independent computation', ok, 'all numbers consumed', pos == len(nums), pos, len(nums))
json.dump({'frames': frames}, open(root + '/l3_scratch/env10_frames_parsed.json', 'w'))
