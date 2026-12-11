"""Auditor's independent data-fidelity check: certificate JSON  <->  generated Lean data."""
import gzip, json, re, sys
from fractions import Fraction as Fr
sys.path.insert(0, sys.argv[1])
from leanparse import defs, parse_value
cert = json.loads(gzip.open('proofs/n12_exact/n12_certificate.json.gz').read())
core = cert['core_algebra']
fails = []
def ok(c, msg):
    if not c: fails.append(msg); print('FAIL', msg)

D = defs('N12Cert/Data.lean'); FD = defs('N12Cert/FrameData.lean'); TD = defs('N12Cert/TamperData.lean')
val = lambda d, k: parse_value(d[k][1])
q = lambda s: Fr(s)
# ---- Part B data
S_cert = [((q(p[0][0]), q(p[0][1])), (q(p[1][0]), q(p[1][1]))) for p in core['unnorm_coords_q_sqrt3']]
S_lean = val(D, 'S12c')
S_lean = [((Fr(a), Fr(b)), (Fr(c), Fr(d))) for (a, b), (c, d) in S_lean]
ok(S_lean == S_cert and len(S_lean) == 12, 'S12c == unnorm_coords_q_sqrt3')
U = [tuple(e) for e in core['unit_edges']]; Dm = [tuple(e) for e in core['diam_edges']]
ok(val(D, 'unitEdges12') == U, 'unitEdges12'); ok(val(D, 'diamEdges12') == Dm, 'diamEdges12')
ok(val(D, 'U12') == 2**25, 'U12 = 2^25'); ok(val(D, 'L12') == core['L_n'] == 133020603725856, 'L12')
s_lo, s_hi = (Fr(x) for x in core['sqrt3_bracket'])
ok(val(D, 'sqrt3Lo') == s_lo and val(D, 'sqrt3Hi') == s_hi, 'sqrt3 bracket')
ok(s_lo * s_lo < 3 < s_hi * s_hi, 'bracket encloses sqrt3')
ok([Fr(x) for x in core['z_q_sqrt3']] == [5, 2], 'z = 5+2sqrt3')
# ---- Q(sqrt3) helpers
def mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def inv(x):
    nrm = x[0]*x[0] - 3*x[1]*x[1]; return (x[0]/nrm, -x[1]/nrm)
def div(x, y): return mul(x, inv(y))
def ratbox(x):  # reference Q3.to_ratbox
    p = [x[1]*s_lo, x[1]*s_hi]; return (x[0] + min(p), x[0] + max(p))
z = (Fr(5), Fr(2))
# ---- frames: independent derivation (two ways)
q0c = [((q(p[0][0]), q(p[0][1])), (q(p[1][0]), q(p[1][1]))) for p in core['frame0_coords_q_sqrt3']]
Dd = val(FD, 'D12')
ok(Dd == 26 * 2**245, 'D12 = 26*2^245')
lf = cert['local_frames']
for f, (af, bf) in enumerate(Dm):
    # (i) direct similarity from S: anchors af->(0,0), bf->(1,0), orientation preserving
    vx, vy = sub(S_cert[bf][0], S_cert[af][0]), sub(S_cert[bf][1], S_cert[af][1])
    ok(add(mul(vx, vx), mul(vy, vy)) == z, f'f{f}: |S_b-S_a|^2 = z')
    qa = []
    for k in range(12):
        dx, dy = sub(S_cert[k][0], S_cert[af][0]), sub(S_cert[k][1], S_cert[af][1])
        qa.append((div(add(mul(dx, vx), mul(dy, vy)), z), div(sub(mul(dy, vx), mul(dx, vy)), z)))
    # (ii) reference chain: frame0 coords -> rotate by unit vector q0[bf]-q0[af]
    dvx, dvy = sub(q0c[bf][0], q0c[af][0]), sub(q0c[bf][1], q0c[af][1])
    qb = []
    for k in range(12):
        dx, dy = sub(q0c[k][0], q0c[af][0]), sub(q0c[k][1], q0c[af][1])
        qb.append((add(mul(dx, dvx), mul(dy, dvy)), sub(mul(dy, dvx), mul(dx, dvy))))
    ok(qa == qb, f'f{f}: direct similarity == reference chain')
    qs_lean = [((Fr(a), Fr(b)), (Fr(c), Fr(d))) for (a, b), (c, d) in val(FD, f'qs12c_{f}')]
    ok(qs_lean == qa, f'f{f}: qs12c == exact frame realization')
    # enclosure
    Qz = val(FD, f'Qz12_{f}')
    ok(len(Qz) == 12, f'f{f}: Qz len')
    for k in range(12):
        bx, by = ratbox(qa[k][0]), ratbox(qa[k][1])
        (xl, xh), (yl, yh) = Qz[k]
        ok((Fr(xl, Dd), Fr(xh, Dd), Fr(yl, Dd), Fr(yh, Dd)) == (bx[0], bx[1], by[0], by[1]),
           f'f{f} m{k}: Qz/D == to_ratbox(q*)')
    # edges
    E = [(i, j, False) for i, j in U] + [(i, j, True) for i, j in Dm if (i, j) != (af, bf)]
    ok(val(FD, f'edges12_{f}') == E, f'f{f}: edges')
    # frame object
    fo = lf[f]
    ok(int(fo['frame_id']) == f and tuple(fo['anchor']) == (af, bf), f'f{f}: anchor')
    mov = [i for i in range(12) if i not in (af, bf)]
    ok(fo['moving_vertices'] == mov, f'f{f}: moving')
    ok(Fr(fo['R_f']) == Fr(1, 100) and fo['weight_scale'] == 10**12, f'f{f}: R_f, W')
    W = val(FD, f'wt12_{f}')
    ok(len(W) == 48, f'f{f}: 48 rows')
    pos = {v: p for p, v in enumerate(mov)}
    for m in range(12):
        for ax in (0, 1):
            for sg in (0, 1):
                row = W[4*m + 2*ax + sg]
                if m in (af, bf): ok(row == [], f'f{f}: anchor row empty')
                else: ok(row == fo['weights'][4*pos[m] + 2*ax + sg], f'f{f} m{m} ax{ax} sg{sg}: weight row')
    body = FD[f'Z12_{f}'][1].strip()
    exp = f'⟨{af}, {bf}, edges12_{f}, D12, Qz12_{f}, 1, 100, 1000000000000, wt12_{f}⟩'
    ok(body == exp, f'f{f}: Z12 record {body!r}')
# ---- tampers
for f in range(6):
    w0 = lf[f]['weights'][0]
    mx = max(w0); idx = w0.index(mx)
    mov = [i for i in range(12) if i not in Dm[f]]
    m0 = mov[0]
    b = TD[f'Z12_{f}_tw'][1].strip()
    ok(b == f'Z12_{f}.setWeight {4*m0} {idx} 0', f'tamper tw f{f}: {b}')
    ok(TD[f'Z12_{f}_tR'][1].strip() == f'{{ Z12_{f} with Rn := 1, Rd := 50 }}', f'tamper tR f{f}')
    ok(TD[f'Z12_{f}_tW'][1].strip() == f'{{ Z12_{f} with W := 500000000000 }}', f'tamper tW f{f}')
print('FAILS:', len(fails))
