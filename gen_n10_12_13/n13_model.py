#!/usr/bin/env python3
"""n13_model.py -- exact n = 13 algebra / candidate / local-frame data for the Lean library
`N13Cert` (Milestone M5a).

Library module (stdlib only, exact ints / Fractions only). Imported by `gen_n13_lean.py`
(Lean data emitter) and `n13_lock4_diff.py` (differential check). The frozen certificate
`proofs/n13_exact/n13_certificate.json.gz` is opened read-only. The transcriptions of the Lean
definitions (`LPoly`, `QIv`, `propIv`, `frameIv`, the Lemma 3.1 checks) are the size-generic
functions of `n10_model.py`.

Data produced by `build_model()` (all from the certificate unless stated):

* `P`, `dP`        -- minimal polynomial `core_algebra.minimal_polynomial` (monic, degree 18) and
                      its derivative, integer coefficient lists, lowest degree first;
* `brackets`       -- rational brackets of the root: `wide` = [9.93, 9.94] (seal 009
                      `z_bracket_lo/hi`, the published bracket), `cert` = certificate `z_bracket`,
                      `tight` = `kronecker_rur_witness.z_tight_bracket`, and the seal 009
                      decimal brackets `seal_lohi`, `seal_exact30`, `seal_exact12`;
* `M`, `nx`, `ny`  -- `M` = lcm of the denominators of the RUR numerators; `nx[i] = M * NX_i`,
                      `ny[i] = M * NY_i` in Z[z];
* `A2`, `A4`, `SM` -- `M^2 P'^2`, `M^4 P'^4`, `S_M = M^2 P'^2 - (nx_ref - nx_base)^2` (the
                      reference edge `(0, 1)` is a unit edge: reference vertex 0, base vertex 1);
* `edges`          -- the 25 active edges `(i, j, is_diam)` in the reference order (19 unit edges,
                      then 6 diameter edges) and `quot[e]`, the integer quotient `Q_e` with
                      `A2 (nx_i - nx_j)^2 + SM (ny_i - ny_j)^2 = z^[diam] A4 + Q_e P` in Z[z]
                      (recomputed here by exact division; compared with M0's
                      `results/rur_quotients_n13.json` by `n13_lock4_diff.py`);
* `enc`            -- the enclosure chain on the tight bracket (transcription of the Lean
                      definitions in `N13Cert/Defs.lean`): `dpIv`, `maIv`, `nxIv`, `nyIv`,
                      `smIv`, the square-root witnesses `sqrt_lo/hi` (denominator 2^245),
                      `yrefIv`, `cartIv`; `C`, `Cz` -- `cartIv` rounded outward to the dyadic
                      grid `2^-200` (rational boxes and integer numerators); `q0Iv[k]` -- the
                      frame-0 enclosures computed from `C`; `d2Iv` -- squared distances on `C`;
* `Q0`, `D0`, `Q0z`-- the reference's frame-0 enclosure `Q_0^sym` (reference lines 1009-1097:
                      Eisenstein 7x7 Krawczyk box, sqrt(3) bracket, certificate `z_bracket`;
                      anchors exact), used as enclosure data only; common denominator and
                      integer numerators;
* `frames`         -- the 6 local frames: enclosure `Q` (frame 0: `Q0`; frame f >= 1: the
                      reference's `propagate_frame_quadratic_from_frame0` on `Q0`), integer
                      numerators `Qz` over `D` (`D0` for frame 0, `D0^2` otherwise), active edges,
                      `R_f`, `weight_scale`, weight table.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
from n10_model import (  # noqa: E402,F401  (re-exported for the generator and the diff script)
    p_add, p_smul, p_neg, p_sub, p_mul, p_deriv, p_shift, p_is_zero, p_eq_check, p_eval,
    abs_eval, pos_on_check, p_divexact,
    iv_of, iv_add, iv_sub, iv_neg, iv_mul, iv_sq, iv_inv, iv_div, iv_subset, iv_eval,
    prop_iv, frame_iv,
    lean_dir_values, lean_check, lean_dir_z, lean_check_z,
)

CERT_PATH = REPO / "proofs" / "n13_exact" / "n13_certificate.json.gz"
SEAL_PATH = REPO / "research" / "seals" / "009-spec008-n10-12-13-paper-constants.seal.json"

N = 13
U13 = 9 * (1 << 25)
L13 = 9184044689683951
SQRT_SCALE = 1 << 245
CART_SCALE = 1 << 200


def load_cert() -> tuple[dict, str]:
    def no_float(tok):
        raise SystemExit("float in certificate")

    blob = CERT_PATH.read_bytes()
    cert = json.loads(gzip.decompress(blob), parse_float=no_float)
    return cert, hashlib.sha256(blob).hexdigest()


def load_core() -> tuple[dict, str]:
    """The certificate without its covering tree (the tree is not used here)."""
    cert, sha = load_cert()
    return {k: v for k, v in cert.items() if k != "global_tree"}, sha


def load_seal_n13() -> dict:
    """The n = 13 constants of seal 009 (decimal strings kept as strings)."""
    seal = json.loads(SEAL_PATH.read_bytes(), parse_float=str)
    return seal["constants"]["n13"]


def floor_frac(x: Fr) -> int:
    return x.numerator // x.denominator


def ceil_frac(x: Fr) -> int:
    return -((-x.numerator) // x.denominator)


def q0_sym(core: dict, zb, diam0) -> list:
    """Transcription of the reference's `Q_0^sym` (verify_exact_cert.py, n = 13 branch): the
    Eisenstein forms on the 7x7 Krawczyk box, Cartesian coordinates with the sqrt(3) bracket,
    and the frame change to the first diameter edge with division by the certificate
    `z_bracket`. Exact interval arithmetic (same operations as the reference `RatBox`)."""
    slo, shi = (Fr(x) for x in core["sqrt3_bracket"])
    assert 0 < slo < shi and slo * slo < 3 < shi * shi
    ek = core["eisenstein_7x7_krawczyk"]
    forms = [[Fr(v) for v in row] for row in ek["forms"]]
    assert len(forms) == 2 * N and all(len(row) == 7 for row in forms)
    c7 = [Fr(v) for v in ek["center"]]
    r7 = Fr(ek["radius"])
    assert len(c7) == 7 and 0 < r7 <= Fr(1, 10**35)
    X = [(c - r7, c + r7) for c in c7]
    assert X[6] == zb
    eis = []
    for i in range(N):
        u = iv_of(forms[2 * i][0])
        v = iv_of(forms[2 * i + 1][0])
        for k in range(1, 7):
            fu, fv = forms[2 * i][k], forms[2 * i + 1][k]
            if fu != 0:
                u = iv_add(u, iv_mul(iv_of(fu), X[k - 1]))
            if fv != 0:
                v = iv_add(v, iv_mul(iv_of(fv), X[k - 1]))
        eis.append((u, v))
    half = iv_of(Fr(1, 2))
    s3 = (slo, shi)
    cart = [(iv_add(eis[i][0], iv_mul(eis[i][1], half)), iv_mul(iv_mul(eis[i][1], s3), half))
            for i in range(N)]
    a0, b0 = diam0
    vx = iv_sub(cart[b0][0], cart[a0][0])
    vy = iv_sub(cart[b0][1], cart[a0][1])
    Q0 = [((Fr(0), Fr(0)), (Fr(0), Fr(0)))] * N
    Q0[b0] = ((Fr(1), Fr(1)), (Fr(0), Fr(0)))
    for k in range(N):
        if k in (a0, b0):
            continue
        dx = iv_sub(cart[k][0], cart[a0][0])
        dy = iv_sub(cart[k][1], cart[a0][1])
        qx = iv_div(iv_add(iv_mul(dx, vx), iv_mul(dy, vy)), zb)
        qy = iv_div(iv_sub(iv_mul(dy, vx), iv_mul(dx, vy)), zb)
        assert qx[1] - qx[0] <= Fr(2, 10**32) and qy[1] - qy[0] <= Fr(2, 10**32)
        Q0[k] = (qx, qy)
    return Q0


def build_model() -> dict:
    cert, cert_sha = load_core()
    assert cert["n"] == N and cert["k_free"] == N - 2
    core = cert["core_algebra"]
    assert core["mode"] == "krawczyk_eisenstein_7x7_and_frame0_23x23" and core["L_n"] == L13

    unit_edges = [tuple(e) for e in core["unit_edges"]]
    diam_edges = [tuple(e) for e in core["diam_edges"]]
    assert len(unit_edges) == 19 and len(diam_edges) == 6
    assert all(0 <= u < v < N for u, v in unit_edges + diam_edges)
    edges = [(u, v, False) for u, v in unit_edges] + [(u, v, True) for u, v in diam_edges]

    mp = core["minimal_polynomial"]
    P = list(mp["coefficients_lo_to_hi"])
    assert len(P) == 19 and all(type(c) is int for c in P) and P[-1] == 1
    dP = [k * c for k, c in enumerate(P)][1:]
    assert p_eq_check(p_deriv(P), dP)  # the Lean `LPoly.deriv` leaves one trailing zero

    seal = load_seal_n13()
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
    assert (wlo, whi) == (Fr(993, 100), Fr(994, 100))
    for name, (lo, hi) in brackets.items():
        assert wlo <= lo < hi <= whi, name
        assert p_eval(P, lo) < 0 < p_eval(P, hi), name
    assert zlo <= tlo and thi <= zhi
    # P' > 0 on the wide bracket (centred Taylor estimate, the Lean `posOnCheck`)
    wc, wr = (wlo + whi) / 2, (whi - wlo) / 2
    assert pos_on_check([Fr(c) for c in dP], wc, wr)
    # cutoff
    assert L13 * zhi <= U13 * U13 and (L13 + 1) * zlo > U13 * U13

    # RUR numerators over the common denominator M
    ref_v = rur["ref_vertex"]
    rei, rej, rek = rur["ref_edge"]
    assert rur["y_sign"] == 1 and (rei, rej, rek) == (0, 1, 1) and ref_v == 0
    assert (rei, rej) in unit_edges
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
    SM = p_sub(A2, p_mul(p_sub(nx[ref_v], nx[base_v]), p_sub(nx[ref_v], nx[base_v])))
    quot = []
    for (i, j, diam) in edges:
        dx, dy = p_sub(nx[i], nx[j]), p_sub(ny[i], ny[j])
        lhs = p_add(p_mul(A2, p_mul(dx, dx)), p_mul(SM, p_mul(dy, dy)))
        rhs = ([0] + A4) if diam else A4
        q = p_divexact(p_sub(lhs, rhs), P)
        assert p_eq_check(lhs, p_add(rhs, p_mul(q, P)))  # the Lean `rurEdgeCheck`
        quot.append(q)

    # enclosure chain on the tight bracket (the Lean `N13Cert/Defs.lean`)
    zt = (tlo, thi)
    dpIv = iv_eval(dP, zt)
    assert dpIv[0] > 0
    maIv = iv_mul(iv_of(M), dpIv)
    assert maIv[0] > 0
    nxIv = [iv_eval(p, zt) for p in nx]
    nyIv = [iv_eval(p, zt) for p in ny]
    smIv = iv_sub(iv_mul(iv_of(M * M), iv_sq(dpIv)), iv_sq(iv_sub(nxIv[ref_v], nxIv[base_v])))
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

    # dyadic outward rounding of the Cartesian enclosures
    Cz = [tuple((floor_frac(iv[0] * CART_SCALE), ceil_frac(iv[1] * CART_SCALE)) for iv in box)
          for box in cartIv]
    C = [tuple((Fr(lo, CART_SCALE), Fr(hi, CART_SCALE)) for lo, hi in box) for box in Cz]
    for i in range(N):
        assert iv_subset(cartIv[i][0], C[i][0]) and iv_subset(cartIv[i][1], C[i][1]), i

    # inactive pairs on the dyadic Cartesian boxes
    active = {(u, v) for u, v, _ in edges}
    d2Iv = {}
    for i in range(N):
        for j in range(N):
            d2Iv[(i, j)] = iv_add(iv_sq(iv_sub(C[i][0], C[j][0])), iv_sq(iv_sub(C[i][1], C[j][1])))
            if i < j and (i, j) not in active:
                assert d2Iv[(i, j)][0] > 1 and d2Iv[(i, j)][1] < tlo, (i, j)

    # frame-0 enclosure of the reference (enclosure data only) and the frame-0 chain
    a0, b0 = diam_edges[0]
    Q0 = q0_sym(core, (zlo, zhi), (a0, b0))
    mov0 = [i for i in range(N) if i not in (a0, b0)]
    q0Iv = [frame_iv(zt, C[a0], C[b0], C[k]) for k in range(N)]
    for k in mov0:
        assert iv_subset(q0Iv[k][0], Q0[k][0]) and iv_subset(q0Iv[k][1], Q0[k][1]), k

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
                "C": C, "Cz": Cz, "q0Iv": q0Iv, "d2Iv": d2Iv},
        "Q0": Q0, "D0": D0, "Q0z": Q0z, "frames": frames,
    }
