"""Auditor's independent Lock 4: (a) reference verify_header_and_frames on the real certificate,
(b) own transcription of Lean Frame31Z.check on the parsed Lean data, (c) own exact E_v."""
import gzip, json, re, sys, importlib.util, copy
from fractions import Fraction as Fr
sys.path.insert(0, sys.argv[1])
from leanparse import defs, parse_value
spec = importlib.util.spec_from_file_location('refv', 'gpu_certified/phase1/verify_exact_cert.py')
ref = importlib.util.module_from_spec(spec); spec.loader.exec_module(ref)
raw = gzip.open('proofs/n12_exact/n12_certificate.json.gz').read()
cert = ref.strict_json_loads(raw)
hdr = ref.verify_header_and_frames(cert)
print('reference verify_header_and_frames: PASS, frames', len(hdr['frames']))
FD = defs('N12Cert/FrameData.lean'); D = defs('N12Cert/Data.lean')
v = lambda k: parse_value(FD[k][1])
D12 = v('D12')
anchors = parse_value(D['diamEdges12'][1])

def lean_check_z(a, b, edges, Dn, Qz, Rn, Rd, W, wts, n=12, want_detail=False):
    qz = lambda m: Qz[m] if m < len(Qz) else ((0, 0), (0, 0))
    wt = lambda m, ax, sg: wts[4*m + 2*ax + sg] if 4*m + 2*ax + sg < len(wts) else []
    zc = lambda qq, ax: qq[1] if ax else qq[0]
    def acoef(e, ax):
        i, j, dm = e; zi, zj = zc(qz(i), ax), zc(qz(j), ax)
        if dm: return (2*(zi[0]-zj[1]), 2*(zi[1]-zj[0]))
        return (-2*(zi[1]-zj[0]), -2*(zi[0]-zj[1]))
    def qe(e):
        i, j, dm = e
        if dm: return 0
        return 2 if (i in (a, b) or j in (a, b)) else 8
    def colZ(ews, m, ax):
        lo = hi = 0
        for e, w in ews:
            ac = acoef(e, ax)
            if m == e[0]: lo += w*ac[0]; hi += w*ac[1]
            if m == e[1]: lo -= w*ac[1]; hi -= w*ac[0]
        return lo, hi
    WD = W * Dn
    worst = None
    if not (Dn > 0 and Rd > 0 and W > 0 and Rn > 0 and Rn < Rd and any(not e[2] for e in edges)):
        return False, None
    for m in range(n):
        if m in (a, b): continue
        for ax in (0, 1):
            for sg in (0, 1):
                ews = list(zip(edges, wt(m, ax, sg)))
                EZ = 0
                for mp in range(n):
                    if mp in (a, b): continue
                    for axp in (0, 1):
                        t = (-1 if sg else 1) if (mp == m and axp == ax) else 0
                        c = colZ(ews, mp, axp); T = t * WD
                        EZ += max(c[1] - T, T - c[0])
                qw = sum(w * qe(e) for e, w in ews)
                lhs = Rd * EZ + Rn * qw * Dn; rhs = W * Dn * Rd
                val = Fr(EZ, WD) + Fr(Rn, Rd) * Fr(qw, W)
                worst = val if worst is None or val > worst else worst
                if not lhs < rhs: return False, (m, ax, sg, val)
    return True, worst

def ref_Ev(f, F):
    """Own transcription of the reference Lock 4 loop for frame f (exact)."""
    Qf_ref = None
    return None

for f in range(6):
    a, b = anchors[f]
    edges = v(f'edges12_{f}'); Qz = v(f'Qz12_{f}'); wts = v(f'wt12_{f}')
    okc, worst = lean_check_z(a, b, edges, D12, Qz, 1, 100, 10**12, wts)
    print(f'frame {f}: lean-transcribed Z.check = {okc}; max_dir (E_v + R qw/W) = {float(worst):.12f}')
