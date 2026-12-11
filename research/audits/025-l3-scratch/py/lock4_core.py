from fractions import Fraction as Fr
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


def rstar(a, b, edges, Dn, Qz, W, wts, n=12):
    """min over directions of (1 - E_v) * W / qw  (Lean semantics)."""
    best = None
    qz = lambda m: Qz[m]
    zc = lambda qq, ax: qq[1] if ax else qq[0]
    def acoef(e, ax):
        i, j, dm = e; zi, zj = zc(qz(i), ax), zc(qz(j), ax)
        if dm: return (2*(zi[0]-zj[1]), 2*(zi[1]-zj[0]))
        return (-2*(zi[1]-zj[0]), -2*(zi[0]-zj[1]))
    def qe(e):
        i, j, dm = e
        if dm: return 0
        return 2 if (i in (a, b) or j in (a, b)) else 8
    WD = W * Dn
    for m in range(n):
        if m in (a, b): continue
        for ax in (0, 1):
            for sg in (0, 1):
                ews = list(zip(edges, wts[4*m + 2*ax + sg]))
                EZ = 0
                for mp in range(n):
                    if mp in (a, b): continue
                    for axp in (0, 1):
                        t = (-1 if sg else 1) if (mp == m and axp == ax) else 0
                        lo = hi = 0
                        for e, w in ews:
                            ac = acoef(e, axp)
                            if mp == e[0]: lo += w*ac[0]; hi += w*ac[1]
                            if mp == e[1]: lo -= w*ac[1]; hi -= w*ac[0]
                        T = t * WD; EZ += max(hi - T, T - lo)
                qw = sum(w * qe(e) for e, w in ews)
                r = (1 - Fr(EZ, WD)) * W / qw
                best = r if best is None or r < best else best
    return best
