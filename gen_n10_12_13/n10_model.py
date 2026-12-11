#!/usr/bin/env python3
"""n10_model.py -- exact n = 10 algebra / candidate / local-frame data for the Lean library
`N10Cert` (Milestone M4a), and a Python transcription of the Lean checks.

Library module (stdlib only, exact ints / Fractions only). Imported by `gen_n10_lean.py`
(Lean data emitter) and `n10_lock4_diff.py` (differential check). The frozen certificate
`proofs/n10_exact/n10_certificate.json.gz` is opened read-only.

Data produced by `build_model()` (all from the certificate unless stated):

* `P`, `dP`        -- minimal polynomial `core_algebra.minimal_polynomial` (monic, degree 22) and
                      its derivative, integer coefficient lists, lowest degree first;
* `brackets`       -- rational brackets of the root: `wide` = [7.71, 7.72] (seal 009
                      `z_bracket_lo/hi`, the published bracket), `cert` = certificate `z_bracket`,
                      `tight` = `kronecker_rur_witness.z_tight_bracket`, and the seal 009
                      decimal brackets `seal_lohi`, `seal_exact30`, `seal_exact12`;
* `M`, `nx`, `ny`  -- `M` = lcm of the denominators of the RUR numerators; `nx[i] = M * NX_i`,
                      `ny[i] = M * NY_i` in Z[z];
* `A2`, `A4`, `SM` -- `M^2 P'^2`, `M^4 P'^4`, `S_M = z * M^2 P'^2 - (nx_ref - nx_base)^2`;
* `edges`          -- the 18 active edges `(i, j, is_diam)` in the reference order (13 unit edges,
                      then 5 diameter edges) and `quot[e]`, the integer quotient `Q_e` with
                      `A2 (nx_i - nx_j)^2 + SM (ny_i - ny_j)^2 = z^[diam] A4 + Q_e P` in Z[z]
                      (recomputed here by exact division; compared with M0's
                      `results/rur_quotients_n10.json` by `n10_lock4_diff.py`);
* `enc`            -- the enclosure chain on the tight bracket (transcription of the Lean
                      definitions in `N10Cert/Enclosure.lean`): `dpIv`, `maIv`, `nxIv`, `nyIv`,
                      `smIv`, the square-root witnesses `sqrt_lo/hi` (denominator 2^245),
                      `yrefIv`, `cartIv`, and the frame-0 enclosures `q0Iv[k]`;
* `Q0`, `D0`, `Q0z`-- the certificate's frame-0 Krawczyk box (centre +- radius; anchors exact),
                      used as enclosure data only; common denominator and integer numerators;
* `u_hi`           -- upper end of the Krawczyk `u`-interval (`1 / u_hi` = lower end of the
                      certificate `z_bracket`);
* `frames`         -- the 5 local frames: enclosure `Q` (frame 0: `Q0`; frame f >= 1: the
                      reference's `propagate_frame_quadratic_from_frame0` on `Q0`), integer
                      numerators `Qz` over `D` (`D0` for frame 0, `D0^2` otherwise), active edges,
                      `R_f`, `weight_scale`, weight table.

Lean-side semantics transcribed here: `LPoly.{add, smul, neg, sub, mul, deriv, shift, absEval,
posOnCheck}` (`N101213Core/LPoly.lean`), `QIv.{add, sub, neg, mul, sq, inv, div, subset, ivEval}`,
`propIv`, `frameIv` (`N101213Core/QIvArith.lean`), `Frame31.check`, `Frame31.checkFast`,
`Frame31Z.check` (`N101213Core/Lemma31*.lean`).
"""
from __future__ import annotations

import gzip
import hashlib
import json
import math
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
CERT_PATH = REPO / "proofs" / "n10_exact" / "n10_certificate.json.gz"
SEAL_PATH = REPO / "research" / "seals" / "009-spec008-n10-12-13-paper-constants.seal.json"

N = 10
U10 = 1 << 25
L10 = 145965703161741
SQRT_SCALE = 1 << 245


def load_cert() -> tuple[dict, str]:
    def no_float(tok):
        raise SystemExit("float in certificate")

    blob = CERT_PATH.read_bytes()
    cert = json.loads(gzip.decompress(blob), parse_float=no_float)
    return cert, hashlib.sha256(blob).hexdigest()


def load_seal_n10() -> dict:
    """The n = 10 constants of seal 009 (decimal strings kept as strings)."""
    seal = json.loads(SEAL_PATH.read_bytes(), parse_float=str)
    return seal["constants"]["n10"]


# ---- LPoly: coefficient lists, lowest degree first (transcription of the Lean definitions) ----

def p_add(p, q):
    """`LPoly.add`."""
    out = []
    for k in range(max(len(p), len(q))):
        if k < len(p) and k < len(q):
            out.append(p[k] + q[k])
        elif k < len(p):
            out.append(p[k])
        else:
            out.append(q[k])
    return out


def p_smul(c, p):
    """`LPoly.smul`."""
    return [c * a for a in p]


def p_neg(p):
    """`LPoly.neg`."""
    return [-a for a in p]


def p_sub(p, q):
    """`LPoly.sub`."""
    return p_add(p, p_neg(q))


def p_mul(p, q):
    """`LPoly.mul` (same recursion as the Lean definition)."""
    if not p:
        return []
    return p_add(p_smul(p[0], q), [0] + p_mul(p[1:], q))


def p_deriv(p):
    """`LPoly.deriv`."""
    if not p:
        return []
    return p_add(p[1:], [0] + p_deriv(p[1:]))


def p_shift(c, p):
    """`LPoly.shift`."""
    if not p:
        return []
    return p_add([p[0]], p_mul([c, 1], p_shift(c, p[1:])))


def p_is_zero(p) -> bool:
    """`LPoly.isZero`."""
    return all(a == 0 for a in p)


def p_eq_check(p, q) -> bool:
    """`LPoly.eqCheck`."""
    return p_is_zero(p_sub(p, q))


def p_eval(p, x):
    """`LPoly.eval₂` (Horner)."""
    acc = 0
    for a in reversed(p):
        acc = a + x * acc
    return acc


def abs_eval(p, r):
    """`LPoly.absEval`."""
    acc = Fr(0)
    for a in reversed(p):
        acc = (-a if a < 0 else a) + r * acc
    return acc


def pos_on_check(p, c, r) -> bool:
    """`LPoly.posOnCheck`."""
    e = p_shift(c, p)
    if not e:
        return False
    return r * abs_eval(e[1:], r) < e[0]


def p_divexact(a, b):
    """Exact quotient of integer polynomials (`b` monic); asserts a zero remainder."""
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    db = len(b) - 1
    assert b[-1] == 1
    if len(a) - 1 < db:
        assert not a
        return []
    q = [0] * (len(a) - db)
    for k in range(len(a) - 1, db - 1, -1):
        c = a[k]
        q[k - db] = c
        if c:
            for i in range(db + 1):
                a[k - db + i] -= c * b[i]
    assert all(x == 0 for x in a), "nonzero remainder"
    return q


# ---- QIv: rational intervals as pairs (lo, hi) (transcription of the Lean definitions) --------

def iv_of(q):
    q = Fr(q)
    return (q, q)


def iv_add(I, J):
    return (I[0] + J[0], I[1] + J[1])


def iv_sub(I, J):
    return (I[0] - J[1], I[1] - J[0])


def iv_neg(I):
    return (-I[1], -I[0])


def _qmin(a, b):
    return a if a <= b else b


def _qmax(a, b):
    return b if a <= b else a


def iv_mul(I, J):
    p1, p2, p3, p4 = I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]
    return (_qmin(_qmin(p1, p2), _qmin(p3, p4)), _qmax(_qmax(p1, p2), _qmax(p3, p4)))


def iv_sq(I):
    a, b = I[0] * I[0], I[1] * I[1]
    if I[0] <= 0 and 0 <= I[1]:
        return (Fr(0), _qmax(a, b))
    return (_qmin(a, b), _qmax(a, b))


def iv_inv(I):
    return (1 / I[1], 1 / I[0])


def iv_div(I, J):
    return iv_mul(I, iv_inv(J))


def iv_subset(I, J) -> bool:
    return J[0] <= I[0] and I[1] <= J[1]


def iv_eval(p, I):
    """`QIv.ivEval`."""
    acc = iv_of(0)
    for a in reversed(p):
        acc = iv_add(iv_mul(acc, I), iv_of(a))
    return acc


def prop_iv(A, B, P):
    """`propIv`."""
    dx, dy = iv_sub(P[0], A[0]), iv_sub(P[1], A[1])
    vx, vy = iv_sub(B[0], A[0]), iv_sub(B[1], A[1])
    return (iv_add(iv_mul(dx, vx), iv_mul(dy, vy)), iv_sub(iv_mul(dy, vx), iv_mul(dx, vy)))


def frame_iv(Z, A, B, P):
    """`frameIv`."""
    x, y = prop_iv(A, B, P)
    return (iv_div(x, Z), iv_div(y, Z))


# ---- model ------------------------------------------------------------------------------------

def build_model() -> dict:
    cert, cert_sha = load_cert()
    assert cert["n"] == N and cert["k_free"] == N - 2
    core = cert["core_algebra"]
    assert core["mode"] == "krawczyk_frame0_17x17" and core["L_n"] == L10

    unit_edges = [tuple(e) for e in core["unit_edges"]]
    diam_edges = [tuple(e) for e in core["diam_edges"]]
    assert len(unit_edges) == 13 and len(diam_edges) == 5
    assert all(0 <= u < v < N for u, v in unit_edges + diam_edges)
    edges = [(u, v, False) for u, v in unit_edges] + [(u, v, True) for u, v in diam_edges]

    mp = core["minimal_polynomial"]
    P = list(mp["coefficients_lo_to_hi"])
    assert len(P) == 23 and all(type(c) is int for c in P) and P[-1] == 1
    dP = [k * c for k, c in enumerate(P)][1:]
    assert p_eq_check(p_deriv(P), dP)  # the Lean `LPoly.deriv` leaves one trailing zero

    seal = load_seal_n10()
    zlo, zhi = (Fr(x) for x in mp["z_bracket"])
    rur = core["kronecker_rur_witness"]
    tlo, thi = (Fr(x) for x in rur["z_tight_bracket"])
    brackets = {
        "wide": (Fr(seal["z_bracket_lo"]), Fr(seal["z_bracket_hi"])),
        "cert": (zlo, zhi),
        "tight": (tlo, thi),
        "seal_lohi": (Fr(seal["z_lo"]), Fr(seal["z_hi"])),
        "seal_exact30": (Fr(seal["z_exact30_lo"]), Fr(seal["z_exact30_hi"])),
        "seal_exact12": (Fr(seal["z_exact12_lo"]), Fr(seal["z_exact12_hi"])),
    }
    wlo, whi = brackets["wide"]
    assert (wlo, whi) == (Fr(771, 100), Fr(772, 100))
    for name, (lo, hi) in brackets.items():
        assert wlo <= lo < hi <= whi, name
        assert p_eval(P, lo) < 0 < p_eval(P, hi), name
    assert zlo <= tlo and thi <= zhi
    # P' > 0 on the wide bracket (centred Taylor estimate, the Lean `posOnCheck`)
    wc, wr = (wlo + whi) / 2, (whi - wlo) / 2
    assert pos_on_check([Fr(c) for c in dP], wc, wr)
    # cutoff
    assert L10 * zhi <= U10 * U10 and (L10 + 1) * zlo > U10 * U10

    # RUR numerators over the common denominator M
    ref_v = rur["ref_vertex"]
    rei, rej, rek = rur["ref_edge"]
    assert rur["y_sign"] == 1 and (rei, rej, rek) == (0, 2, 2) and ref_v == 2
    base_v = rej if rei == ref_v else rei
    NX = [[Fr(c) for c in p] for p in rur["nx_polys"]]
    NY = [[Fr(c) for c in p] for p in rur["ny_polys"]]
    assert len(NX) == N and len(NY) == N and all(len(p) < len(P) for p in NX + NY)
    M = 1
    for p in NX + NY:
        for c in p:
            M = M * c.denominator // math.gcd(M, c.denominator)
    nx = [[int(c * M) for c in p] for p in NX]
    ny = [[int(c * M) for c in p] for p in NY]
    assert not ny[base_v] and ny[ref_v] == p_smul(M, dP)

    A2 = p_smul(M * M, p_mul(dP, dP))
    A4 = p_mul(A2, A2)
    SM = p_sub([0] + A2, p_mul(p_sub(nx[ref_v], nx[base_v]), p_sub(nx[ref_v], nx[base_v])))
    quot = []
    for (i, j, diam) in edges:
        dx, dy = p_sub(nx[i], nx[j]), p_sub(ny[i], ny[j])
        lhs = p_add(p_mul(A2, p_mul(dx, dx)), p_mul(SM, p_mul(dy, dy)))
        rhs = ([0] + A4) if diam else A4
        q = p_divexact(p_sub(lhs, rhs), P)
        assert p_eq_check(lhs, p_add(rhs, p_mul(q, P)))  # the Lean `rurEdgeCheck`
        quot.append(q)

    # enclosure chain on the tight bracket (the Lean `N10Cert/Enclosure.lean`)
    zt = (tlo, thi)
    dpIv = iv_eval(dP, zt)
    assert dpIv[0] > 0
    maIv = iv_mul(iv_of(M), dpIv)
    assert maIv[0] > 0
    nxIv = [iv_eval(p, zt) for p in nx]
    nyIv = [iv_eval(p, zt) for p in ny]
    smIv = iv_sub(iv_mul(iv_mul(iv_of(M * M), iv_sq(dpIv)), zt),
                  iv_sq(iv_sub(nxIv[ref_v], nxIv[base_v])))
    assert smIv[0] > 0
    s2 = SQRT_SCALE * SQRT_SCALE
    lo_int = math.isqrt((smIv[0].numerator * s2) // smIv[0].denominator)
    hi_num = smIv[1].numerator * s2
    hi_int = math.isqrt(hi_num // smIv[1].denominator)
    if hi_int * hi_int * smIv[1].denominator < hi_num:
        hi_int += 1
    sqrt_lo, sqrt_hi = Fr(lo_int, SQRT_SCALE), Fr(hi_int, SQRT_SCALE)
    assert 0 <= sqrt_lo and sqrt_lo * sqrt_lo <= smIv[0] and smIv[1] <= sqrt_hi * sqrt_hi
    yrefIv = iv_div((sqrt_lo, sqrt_hi), maIv)
    cartIv = [(iv_div(nxIv[i], maIv), iv_mul(iv_div(nyIv[i], maIv), yrefIv)) for i in range(N)]
    a0, b0 = diam_edges[0]
    assert (a0, b0) == (rei, rej)
    q0Iv = [frame_iv(zt, cartIv[a0], cartIv[b0], cartIv[k]) for k in range(N)]

    # frame-0 Krawczyk box (enclosure data only)
    fk = core["frame0_krawczyk"]
    assert tuple(fk["anchor"]) == (a0, b0)
    mov0 = [i for i in range(N) if i not in (a0, b0)]
    assert fk["moving_vertices"] == mov0
    center = [Fr(c) for c in fk["center"]]
    radius = Fr(fk["radius"])
    assert len(center) == 2 * (N - 2) + 1 and 0 < radius <= Fr(1, 10**35)
    Q0 = [((Fr(0), Fr(0)), (Fr(0), Fr(0)))] * N
    Q0[b0] = ((Fr(1), Fr(1)), (Fr(0), Fr(0)))
    for t, v in enumerate(mov0):
        cx, cy = center[2 * t], center[2 * t + 1]
        Q0[v] = ((cx - radius, cx + radius), (cy - radius, cy + radius))
    u_c = center[2 * (N - 2)]
    u_lo, u_hi = u_c - radius, u_c + radius
    assert 0 < u_lo and u_hi < 1 and 1 / u_hi == zlo and 1 / u_lo == zhi
    for k in mov0:
        assert iv_subset(q0Iv[k][0], Q0[k][0]) and iv_subset(q0Iv[k][1], Q0[k][1]), k
    active = {(u, v) for u, v, _ in edges}
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) in active:
                continue
            d2 = iv_add(iv_sq(iv_sub(Q0[i][0], Q0[j][0])), iv_sq(iv_sub(Q0[i][1], Q0[j][1])))
            assert d2[0] > u_hi and d2[1] < 1, (i, j)

    D0 = 1
    for box in Q0:
        for iv in box:
            for x in iv:
                D0 = D0 * x.denominator // math.gcd(D0, x.denominator)
    Q0z = [tuple(tuple(int(x * D0) for x in iv) for iv in box) for box in Q0]

    lf = cert["local_frames"]
    assert len(lf) == len(diam_edges)
    frames = []
    for fi, (af, bf) in enumerate(diam_edges):
        fobj = lf[fi]
        assert fobj["frame_id"] == fi and tuple(fobj["anchor"]) == (af, bf)
        moving = [i for i in range(N) if i not in (af, bf)]
        assert fobj["moving_vertices"] == moving
        if fi == 0:
            Q = list(Q0)
            D = D0
        else:
            Q = [prop_iv(Q0[af], Q0[bf], Q0[k]) for k in range(N)]
            Q[af] = ((Fr(0), Fr(0)), (Fr(0), Fr(0)))
            Q[bf] = ((Fr(1), Fr(1)), (Fr(0), Fr(0)))
            D = D0 * D0
        Qz = [tuple(tuple(int(x * D) for x in iv) for iv in box) for box in Q]
        for box, zbox in zip(Q, Qz):
            for iv, ziv in zip(box, zbox):
                assert all(Fr(zv, D) == x for x, zv in zip(iv, ziv))
        f_edges = [(u, v, False) for u, v in unit_edges]
        f_edges += [(u, v, True) for u, v in diam_edges if (u, v) != (af, bf)]
        R_f = Fr(fobj["R_f"])
        W = fobj["weight_scale"]
        assert type(W) is int and W > 0 and 0 < R_f < 1
        rows = fobj["weights"]
        assert len(rows) == 4 * len(moving)
        for row in rows:
            assert len(row) == len(f_edges) and all(type(w) is int and w >= 0 for w in row)
        wt = [[] for _ in range(4 * N)]
        for pos, m in enumerate(moving):
            for ax in (0, 1):
                for sg in (0, 1):
                    wt[4 * m + 2 * ax + sg] = list(rows[4 * pos + 2 * ax + sg])
        frames.append({
            "id": fi, "n": N, "a": af, "b": bf, "moving": moving, "Q": Q, "D": D, "Qz": Qz,
            "edges": f_edges, "R": R_f, "W": W, "wt": wt,
        })

    return {
        "cert": cert, "cert_sha256": cert_sha, "P": P, "dP": dP, "brackets": brackets,
        "taylor": (wc, wr), "M": M, "nx": nx, "ny": ny, "ref_v": ref_v, "base_v": base_v,
        "A2": A2, "A4": A4, "SM": SM, "edges": edges, "quot": quot,
        "unit_edges": unit_edges, "diam_edges": diam_edges,
        "enc": {"zt": zt, "dpIv": dpIv, "maIv": maIv, "nxIv": nxIv, "nyIv": nyIv, "smIv": smIv,
                "sqrt_lo": sqrt_lo, "sqrt_hi": sqrt_hi, "yrefIv": yrefIv, "cartIv": cartIv,
                "q0Iv": q0Iv},
        "Q0": Q0, "D0": D0, "Q0z": Q0z, "u_lo": u_lo, "u_hi": u_hi, "frames": frames,
    }


# ---- Python transcription of the Lean Lemma 3.1 checks ----------------------------------------

def _acoef(Q, e, ax):
    """`Edge.acoefIv` / `Edge.acoefZ` (same formula on rationals and on integer numerators)."""
    i, j, diam = e
    qi, qj = Q[i][ax], Q[j][ax]
    if diam:
        return (2 * (qi[0] - qj[1]), 2 * (qi[1] - qj[0]))
    return (-2 * (qi[1] - qj[0]), -2 * (qi[0] - qj[1]))


def _col(Q, ews, m, ax):
    """`colIv` / `colZ`."""
    lo = 0
    hi = 0
    for e, w in ews:
        if w == 0 or (m != e[0] and m != e[1]):
            continue  # zero terms; the Lean sums add exact zeros here
        alo, ahi = _acoef(Q, e, ax)
        if m == e[0]:
            lo += w * alo
            hi += w * ahi
        if m == e[1]:
            lo -= w * ahi
            hi -= w * alo
    return lo, hi


def _qe(a, b, e):
    """`Edge.qe`."""
    i, j, diam = e
    if diam:
        return 0
    return 2 if (i in (a, b) or j in (a, b)) else 8


def _max_abs(lo, hi):
    """`maxAbsQ`."""
    a = -lo if lo < 0 else lo
    b = -hi if hi < 0 else hi
    return b if a < b else a


def lean_dir_values(F, m, ax, sg):
    """Returns `(EvQ, qwSum, EWQ)` of direction `(m, ax, sg)` of frame `F` (Lean semantics)."""
    a, b, W = F["a"], F["b"], F["W"]
    ews = list(zip(F["edges"], F["wt"][4 * m + 2 * ax + sg]))  # `List.zip` truncates
    ev = Fr(0)
    ew = Fr(0)
    for m2 in range(F["n"]):
        if m2 in (a, b):
            continue
        for ax2 in (0, 1):
            lo, hi = _col(F["Q"], ews, m2, ax2)
            t = (Fr(-1) if sg else Fr(1)) if (m2 == m and ax2 == ax) else Fr(0)
            ev += _max_abs(t - Fr(hi) / W, t - Fr(lo) / W)
            x, y = hi - t * W, t * W - lo
            ew += y if x <= y else x
    qw = sum(w * _qe(a, b, e) for e, w in ews)
    return ev, qw, ew


def lean_check(F, fast: bool = False) -> bool:
    """`Frame31.check` (`fast = False`) or `Frame31.checkFast` (`fast = True`)."""
    if not (F["W"] > 0 and 0 < F["R"] < 1 and any(not e[2] for e in F["edges"])):
        return False
    for m in range(F["n"]):
        if m in (F["a"], F["b"]):
            continue
        for ax in (0, 1):
            for sg in (0, 1):
                ev, qw, ew = lean_dir_values(F, m, ax, sg)
                if fast:
                    ok = ew + F["R"] * qw < F["W"]
                else:
                    ok = ev + F["R"] * (Fr(qw) / F["W"]) < 1
                if not ok:
                    return False
    return True


def lean_dir_z(F, m, ax, sg):
    """Returns `(lhs, rhs)` of the integer inequality of `Frame31Z.dirCheck`."""
    a, b, W, D = F["a"], F["b"], F["W"], F["D"]
    Rn, Rd = F["R"].numerator, F["R"].denominator
    ews = list(zip(F["edges"], F["wt"][4 * m + 2 * ax + sg]))
    ez = 0
    for m2 in range(F["n"]):
        if m2 in (a, b):
            continue
        for ax2 in (0, 1):
            lo, hi = _col(F["Qz"], ews, m2, ax2)
            t = (-1 if sg else 1) if (m2 == m and ax2 == ax) else 0
            x, y = hi - t * (W * D), t * (W * D) - lo
            ez += y if x <= y else x
    qw = sum(w * _qe(a, b, e) for e, w in ews)
    return Rd * ez + Rn * qw * D, W * D * Rd


def lean_check_z(F) -> bool:
    """`Frame31Z.check` with `Rn / Rd` the reduced fraction `F["R"]`."""
    Rn, Rd = F["R"].numerator, F["R"].denominator
    if not (F["D"] > 0 and Rd > 0 and F["W"] > 0 and 0 < Rn < Rd
            and any(not e[2] for e in F["edges"])):
        return False
    for m in range(F["n"]):
        if m in (F["a"], F["b"]):
            continue
        for ax in (0, 1):
            for sg in (0, 1):
                lhs, rhs = lean_dir_z(F, m, ax, sg)
                if not lhs < rhs:
                    return False
    return True
