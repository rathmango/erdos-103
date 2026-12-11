#!/usr/bin/env python3
"""Witness-recording re-implementations of the two FBBT sweeps of the Spec 008 reference
verifier (`gpu_certified/phase1/verify_exact_cert.py`), used by `compile.py`.

Coordinates here are the reference's signed integer grid coordinates (unshifted).  The
functions return the contracted box exactly as the reference computes it, and in addition
append to `ops` one VM word (see ISA.md section 4) for every interval end that actually
moves, carrying the integer square-root witness the reference used.

Exact integers only.  `math.isqrt` is used at COMPILE time to produce witnesses; the VM
(and the emulator) never take a square root.
"""
from __future__ import annotations

from math import isqrt

# --- word encoding (ISA.md section 3) ---------------------------------------------------
OP_NARROW = 0
OP_SPLIT = 1
OP_DELEGATE = 2
OP_EMPTY = 3
OP_FTERM = 4
OP_FFIN = 5
OP_CONE = 6
OP_LOCAL = 7

# NARROW: op(3) | s(1) | e(1) | r(1) | i(4) | j(4) | kind(3) | k(32)
S_BIT = 1 << 3
E_BIT = 1 << 4
I_SH = 6
J_SH = 10
KIND_SH = 14
K_SH = 17
# kind = 4*axis + rule ; rule 0 HI_LO, 1 HI_HI, 2 LO_HI, 3 LO_LO


def w_narrow(s: int, e: int, i: int, j: int, kind: int, k: int) -> int:
    return OP_NARROW | (s << 3) | (e << 4) | (i << I_SH) | (j << J_SH) | (kind << KIND_SH) | (k << K_SH)


def w_empty(sub: int, i: int, j: int) -> int:
    """sub 0: gap^2 > U^2 ; sub 1: reach^2 < L."""
    return OP_EMPTY | (sub << 3) | (i << 4) | (j << 8)


def _emit_axis(ops, first, ti, tj, axis, a, b, c, d, hi_trig, up, lo_trig, lk, bc, da):
    """Emit the NARROW words for one interval [a, b] of point `ti` against [c, d] of `tj`.

    Mirrors one `narrow(...)` block of the reference: HI rule (witness `up`) then LO rule
    (witness `lk`).  `first` says whether the next emitted word must carry the sync bit.
    Returns (new_a, new_b, first, empty).
    """
    na, nb = a, b
    kb = axis << 2
    if hi_trig:
        v = c - up
        if v > na:
            na = v
            e = 1 if na > nb else 0
            ops.append(w_narrow(1 if first else 0, e, ti, tj, kb | 0, up))
            first = False
            if e:
                return na, nb, first, True
        v = d + up
        if v < nb:
            nb = v
            e = 1 if na > nb else 0
            ops.append(w_narrow(1 if first else 0, e, ti, tj, kb | 1, up))
            first = False
            if e:
                return na, nb, first, True
    if lo_trig:
        if bc < lk and d - lk < nb:
            nb = d - lk
            e = 1 if na > nb else 0
            ops.append(w_narrow(1 if first else 0, e, ti, tj, kb | 2, lk))
            first = False
            if e:
                return na, nb, first, True
        if da < lk and c + lk > na:
            na = c + lk
            e = 1 if na > nb else 0
            ops.append(w_narrow(1 if first else 0, e, ti, tj, kb | 3, lk))
            first = False
            if e:
                return na, nb, first, True
    return na, nb, first, False


def _narrow5(ops, first, ti, tj, axis, a, b, c, d, rem_hi, z):
    """One reference `narrow` block of the 5-sweep: target [a,b], partner [c,d]."""
    hi_trig = False
    up = 0
    ca = c - a
    bd = b - d
    if (ca >= 1 and rem_hi <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi <= (bd - 1) * (bd - 1)):
        hi_trig = True
        up = 0 if rem_hi == 0 else isqrt(rem_hi - 1) + 1
    lo_trig = False
    lk = 0
    bc = b - c
    da = d - a
    if z > 0:
        if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= z or (da + 1) * (da + 1) <= z:
            lo_trig = True
            lk = isqrt(z)
    if not hi_trig and not lo_trig:
        return a, b, first, False
    return _emit_axis(ops, first, ti, tj, axis, a, b, c, d, hi_trig, up, lo_trig, lk, bc, da)


def sweep5(in_flat, n, lo, hi, ops):
    """Reference `propagate_5sweep_flat` with witness recording.

    Returns the contracted flat box, or None when the box is proved empty (the last word
    appended to `ops` is then the closing EMPTY / NARROW(e=1) word).
    """
    b = in_flat[:]
    for _ in range(5):
        changed = False
        for i in range(1, n):
            ioff = i << 2
            for j in range(i):
                joff = j << 2
                px0 = b[ioff]; px1 = b[ioff + 1]; py0 = b[ioff + 2]; py1 = b[ioff + 3]
                qx0 = b[joff]; qx1 = b[joff + 1]; qy0 = b[joff + 2]; qy1 = b[joff + 3]
                nx = px0 - qx1
                t = qx0 - px1
                if t > nx:
                    nx = t
                if nx < 0:
                    nx = 0
                ny = py0 - qy1
                t = qy0 - py1
                if t > ny:
                    ny = t
                if ny < 0:
                    ny = 0
                if nx * nx + ny * ny > hi:
                    ops.append(w_empty(0, i, j))
                    return None
                fx = px1 - qx0
                t = qx1 - px0
                if t > fx:
                    fx = t
                fy = py1 - qy0
                t = qy1 - py0
                if t > fy:
                    fy = t
                if fx * fx + fy * fy < lo:
                    ops.append(w_empty(1, i, j))
                    return None
                rem_hi_x = hi - ny * ny
                rem_hi_y = hi - nx * nx
                zx = lo - fy * fy
                zy = lo - fx * fx
                # Exact pre-filter (speed only): a `narrow` block acts only if one of its two
                # triggers fires; the x triggers of p and q are tested together, likewise y.
                ca = qx0 - px0
                bd = px1 - qx1
                bc = px1 - qx0
                da = qx1 - px0
                tx = (
                    (zx > 0 and (bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= zx or (da + 1) * (da + 1) <= zx))
                    or (ca >= 1 and rem_hi_x <= (ca - 1) * (ca - 1))
                    or (bd >= 1 and rem_hi_x <= (bd - 1) * (bd - 1))
                    or (ca <= -1 and rem_hi_x <= (ca + 1) * (ca + 1))
                    or (bd <= -1 and rem_hi_x <= (bd + 1) * (bd + 1))
                )
                ca = qy0 - py0
                bd = py1 - qy1
                bc = py1 - qy0
                da = qy1 - py0
                ty = (
                    (zy > 0 and (bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= zy or (da + 1) * (da + 1) <= zy))
                    or (ca >= 1 and rem_hi_y <= (ca - 1) * (ca - 1))
                    or (bd >= 1 and rem_hi_y <= (bd - 1) * (bd - 1))
                    or (ca <= -1 and rem_hi_y <= (ca + 1) * (ca + 1))
                    or (bd <= -1 and rem_hi_y <= (bd + 1) * (bd + 1))
                )
                if not tx and not ty:
                    continue
                first = True
                npx0 = px0; npx1 = px1; npy0 = py0; npy1 = py1
                nqx0 = qx0; nqx1 = qx1; nqy0 = qy0; nqy1 = qy1
                if tx:
                    npx0, npx1, first, em = _narrow5(ops, first, i, j, 0, px0, px1, qx0, qx1, rem_hi_x, zx)
                    if em:
                        return None
                if ty:
                    npy0, npy1, first, em = _narrow5(ops, first, i, j, 1, py0, py1, qy0, qy1, rem_hi_y, zy)
                    if em:
                        return None
                if tx:
                    nqx0, nqx1, first, em = _narrow5(ops, first, j, i, 0, qx0, qx1, px0, px1, rem_hi_x, zx)
                    if em:
                        return None
                if ty:
                    nqy0, nqy1, first, em = _narrow5(ops, first, j, i, 1, qy0, qy1, py0, py1, rem_hi_y, zy)
                    if em:
                        return None
                if not first:
                    b[ioff] = npx0; b[ioff + 1] = npx1; b[ioff + 2] = npy0; b[ioff + 3] = npy1
                    b[joff] = nqx0; b[joff + 1] = nqx1; b[joff + 2] = nqy0; b[joff + 3] = nqy1
                    changed = True
        if not changed:
            break
    return b


def sweep_row2(b, i_pt, lo, hi, ops):
    """Reference `sweep_row_2sweep_flat` (sequential, in place) with witness recording.

    Every emitted NARROW word carries the sync bit (sequential semantics).
    Returns (ok, changed); when ok is False the last word appended closes the box as empty.
    """
    ioff = i_pt << 2
    changed = False
    for j_pt in range(i_pt):
        joff = j_pt << 2
        ix0 = b[ioff]; ix1 = b[ioff + 1]; iy0 = b[ioff + 2]; iy1 = b[ioff + 3]
        jx0 = b[joff]; jx1 = b[joff + 1]; jy0 = b[joff + 2]; jy1 = b[joff + 3]
        nx_v = ix0 - jx1
        t = jx0 - ix1
        if t > nx_v:
            nx_v = t
        if nx_v < 0:
            nx_v = 0
        ny_v = iy0 - jy1
        t = jy0 - iy1
        if t > ny_v:
            ny_v = t
        if ny_v < 0:
            ny_v = 0
        if nx_v * nx_v + ny_v * ny_v > hi:
            ops.append(w_empty(0, i_pt, j_pt))
            return False, False
        fx_v = ix1 - jx0
        t = jx1 - ix0
        if t > fx_v:
            fx_v = t
        fy_v = iy1 - jy0
        t = jy1 - iy0
        if t > fy_v:
            fy_v = t
        assert fx_v >= 0 and fy_v >= 0
        if fx_v * fx_v + fy_v * fy_v < lo:
            ops.append(w_empty(1, i_pt, j_pt))
            return False, False
        for toff, ooff, ax, ti, tj in (
            (ioff, joff, 0, i_pt, j_pt),
            (ioff, joff, 2, i_pt, j_pt),
            (joff, ioff, 0, j_pt, i_pt),
            (joff, ioff, 2, j_pt, i_pt),
        ):
            oax = 2 - ax
            kb = (ax >> 1) << 2
            min_o = b[toff + oax] - b[ooff + oax + 1]
            t = b[ooff + oax] - b[toff + oax + 1]
            if t > min_o:
                min_o = t
            if min_o < 0:
                min_o = 0
            min_o2 = min_o * min_o
            if min_o2 > hi:
                ops.append(w_empty(0, i_pt, j_pt))
                return False, False
            rem_hi = hi - min_o2
            a0 = b[toff + ax]; b0 = b[toff + ax + 1]
            c0 = b[ooff + ax]; d0 = b[ooff + ax + 1]
            ca = c0 - a0
            bd = b0 - d0
            if (ca >= 1 and rem_hi <= (ca - 1) * (ca - 1)) or (bd >= 1 and rem_hi <= (bd - 1) * (bd - 1)):
                up = 0 if rem_hi == 0 else (isqrt(rem_hi - 1) + 1)
                u1 = a0 if a0 >= c0 - up else c0 - up
                v1 = b0 if b0 <= d0 + up else d0 + up
                if u1 != a0 or v1 != b0:
                    if u1 != a0:
                        e = 1 if u1 > b0 else 0
                        ops.append(w_narrow(1, e, ti, tj, kb | 0, up))
                        if e:
                            return False, False
                    if v1 != b0:
                        e = 1 if u1 > v1 else 0
                        ops.append(w_narrow(1, e, ti, tj, kb | 1, up))
                        if e:
                            return False, False
                    assert u1 <= v1
                    b[toff + ax] = u1
                    b[toff + ax + 1] = v1
                    changed = True
            max_o = b[toff + oax + 1] - b[ooff + oax]
            t = b[ooff + oax + 1] - b[toff + oax]
            if t > max_o:
                max_o = t
            assert max_o >= 0
            max_o2 = max_o * max_o
            if max_o2 < lo:
                z = lo - max_o2
                a2 = b[toff + ax]; b2 = b[toff + ax + 1]
                bc = b2 - c0
                da = d0 - a2
                if bc <= 0 or da <= 0 or (bc + 1) * (bc + 1) <= z or (da + 1) * (da + 1) <= z:
                    lo_k = isqrt(z)
                    u2 = a2
                    v2 = b2
                    if bc < lo_k and d0 - lo_k < v2:
                        v2 = d0 - lo_k
                    if da < lo_k and c0 + lo_k > u2:
                        u2 = c0 + lo_k
                    if u2 != a2 or v2 != b2:
                        if v2 != b2:
                            e = 1 if a2 > v2 else 0
                            ops.append(w_narrow(1, e, ti, tj, kb | 2, lo_k))
                            if e:
                                return False, False
                        if u2 != a2:
                            e = 1 if u2 > v2 else 0
                            ops.append(w_narrow(1, e, ti, tj, kb | 3, lo_k))
                            if e:
                                return False, False
                        assert u2 <= v2
                        b[toff + ax] = u2
                        b[toff + ax + 1] = v2
                        changed = True
    return True, changed
