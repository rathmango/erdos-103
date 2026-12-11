"""Auditor's adversarial perturbations: reference verdict vs own Lean-transcription verdict."""
import gzip, json, sys, importlib.util, copy
from fractions import Fraction as Fr
sys.path.insert(0, sys.argv[1])
from leanparse import defs, parse_value
exec(open(sys.argv[1] + '/lock4_core.py').read())
spec = importlib.util.spec_from_file_location('refv', 'gpu_certified/phase1/verify_exact_cert.py')
ref = importlib.util.module_from_spec(spec); spec.loader.exec_module(ref)
cert0 = ref.strict_json_loads(gzip.open('proofs/n12_exact/n12_certificate.json.gz').read())
FD = defs('N12Cert/FrameData.lean'); v = lambda k: parse_value(FD[k][1]); D12 = v('D12')
anch = [tuple(e) for e in cert0['core_algebra']['diam_edges']]
def ref_verdict(c):
    try: ref.verify_header_and_frames(c); return 'ACCEPT'
    except ref.VerifyError as e: return 'REJECT: ' + str(e)
def lean_verdict(f, edges=None, Rn=1, Rd=100, W=10**12, wts=None, a=None, b=None):
    a0, b0 = anch[f]
    okc, info = lean_check_z(a if a is not None else a0, b if b is not None else b0,
        edges if edges is not None else v(f'edges12_{f}'), D12, v(f'Qz12_{f}'), Rn, Rd, W,
        wts if wts is not None else v(f'wt12_{f}'))
    return ('ACCEPT' if okc else 'REJECT'), info
res = {}
# P1: frame 3, cert row 5 (pos 1, ax 0, sg 1): double its largest weight
f = 3; c = copy.deepcopy(cert0); row = c['local_frames'][f]['weights'][5]; i = row.index(max(row)); old = row[i]; row[i] = 2 * old
mov = [m for m in range(12) if m not in anch[f]]; w = [list(r) for r in v(f'wt12_{f}')]; w[4*mov[1] + 1][i] = 2 * old
res['P1 f3 row5 w[%d] %d->%d' % (i, old, 2*old)] = (ref_verdict(c), lean_verdict(f, wts=w)[0], (4*mov[1]+1, i, 2*old))
# P2: R_f threshold for frame 4: R* = min over dirs (1 - E_v) W / qw
f = 4; a0, b0 = anch[f]
_, worst = lean_check_z(a0, b0, v(f'edges12_{f}'), D12, v(f'Qz12_{f}'), 1, 100, 10**12, v(f'wt12_{f}'))
Rstar = rstar(a0, b0, v(f'edges12_{f}'), D12, v(f'Qz12_{f}'), 10**12, v(f'wt12_{f}'))
print('frame 4 R* =', float(Rstar))
for name, R in [('P2a R just below R*', Fr(int(Rstar * 10**6) - 1, 10**6)), ('P2b R just above R*', Fr(int(Rstar * 10**6) + 1, 10**6))]:
    c = copy.deepcopy(cert0); c['local_frames'][f]['R_f'] = '%d/%d' % (R.numerator, R.denominator)
    res[name + ' = %s' % R] = (ref_verdict(c), lean_verdict(f, Rn=R.numerator, Rd=R.denominator)[0], (R.numerator, R.denominator))
# P3: frame 1, weight_scale W+1 (tiny change)
f = 1; c = copy.deepcopy(cert0); c['local_frames'][f]['weight_scale'] = 10**12 + 1
res['P3 f1 W = 10^12+1'] = (ref_verdict(c), lean_verdict(f, W=10**12 + 1)[0], None)
# P4: frame 2, swap the sign rows of first moving vertex x-axis (cert rows 0 and 1)
f = 2; c = copy.deepcopy(cert0); W_ = c['local_frames'][f]['weights']; W_[0], W_[1] = W_[1], W_[0]
mov = [m for m in range(12) if m not in anch[f]]; w = [list(r) for r in v(f'wt12_{f}')]; r0 = 4*mov[0]; w[r0], w[r0+1] = w[r0+1], w[r0]
res['P4 f2 swap sg rows of m=%d' % mov[0]] = (ref_verdict(c), lean_verdict(f, wts=w)[0], r0)
# P5: frame 5, one weight + 1 (should be accepted by both)
f = 5; c = copy.deepcopy(cert0); row = c['local_frames'][f]['weights'][7]; j = row.index(max(row)); row[j] += 1
mov = [m for m in range(12) if m not in anch[f]]; w = [list(r) for r in v(f'wt12_{f}')]; w[4*mov[1] + 3][j] += 1
res['P5 f5 row7 w[%d] += 1' % j] = (ref_verdict(c), lean_verdict(f, wts=w)[0], (4*mov[1]+3, j))
# P6: frame 0: drop unit edge (5,9) from the edge list (weights kept: zip misaligned)
f = 0; e = v(f'edges12_{f}'); k = e.index((5, 9, False)); e2 = e[:k] + e[k+1:]
c = copy.deepcopy(cert0); c['core_algebra']['unit_edges'] = [x for x in c['core_algebra']['unit_edges'] if x != [5, 9]]
res['P6 f0 edge (5,9) dropped, weights kept'] = (ref_verdict(c), lean_verdict(f, edges=e2)[0], k)
# P6b: also drop that weight column consistently
w = [r[:k] + r[k+1:] if r else r for r in v(f'wt12_{f}')]
res['P6b f0 edge (5,9) + its weight column dropped'] = ('(ref: same header reject)', lean_verdict(f, edges=e2, wts=w)[0], k)
# P7: frame 0 anchors swapped (a, b) = (11, 0)
res['P7 f0 anchors swapped'] = ('n/a', lean_verdict(0, a=11, b=0)[0], None)
# P8: extra fake unit edge (0,1) with zero weights appended
e3 = v('edges12_0') + [(0, 1, False)]; w = [r + [0] if r else r for r in v('wt12_0')]
res['P8 f0 extra fake unit edge (0,1), weight 0'] = ('n/a', lean_verdict(0, edges=e3, wts=w)[0], None)
for k_, val in res.items(): print(k_, '|', val)
json.dump({k_: [str(x) for x in val] for k_, val in res.items()}, open('l3_scratch/adv_python.json', 'w'), indent=1)
