#!/usr/bin/env python3
"""n12_model.py -- exact n = 12 candidate / local-frame data for the Lean library `N12Cert`
(Milestone M3a), and a Python transcription of the Lean Lemma 3.1 checks.

Library module (stdlib only, exact ints / Fractions only). Imported by
`gen_n12_lean.py` (Lean data emitter) and `n12_lock4_diff.py` (differential check).
The frozen certificate `proofs/n12_exact/n12_certificate.json.gz` is opened read-only.

Data produced by `build_model()`:

* `S`       -- the candidate, 12 points with coordinates in Q(sqrt 3), each coordinate a pair
               `(a, b)` of Fractions meaning `a + b * sqrt 3` (certificate field
               `core_algebra.unnorm_coords_q_sqrt3`);
* `z`       -- `(5, 2)`, i.e. `5 + 2 sqrt 3` (`core_algebra.z_q_sqrt3`);
* `frames`  -- for each of the 6 diameter edges `(a_f, b_f)`: the exact frame realization
               `q*_f` (similarity image of `S` with `a_f -> (0, 0)`, `b_f -> (1, 0)`), the rational
               enclosure `Q_f = a + b * [s_lo, s_hi]` (certificate `sqrt3_bracket`), the active
               edge list in the reference order (unit edges, then diameter edges without the
               anchor pair), `R_f`, `weight_scale`, the 40 weight rows, and the integer form of
               the enclosure (`Qz` numerators over the common denominator `D`).

The frame realization is computed both ways and asserted equal: (i) the reference chain
`unnorm -> frame0 -> frame f` of `verify_exact_cert.py`, (ii) the direct similarity
normalization of `S` with respect to `(a_f, b_f)`.

Lean-side semantics transcribed here (see `N101213Core/Lemma31.lean`, `Lemma31Fast.lean`):
`lean_check(F)` = `Frame31.check`, `lean_check(F, fast=True)` = `Frame31.checkFast`,
`lean_check_z(F)` = `Frame31Z.check` (`N101213Core/Lemma31Int.lean`).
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
CERT_PATH = REPO / "proofs" / "n12_exact" / "n12_certificate.json.gz"

N = 12
U12 = 1 << 25
L12 = 133020603725856


def load_cert() -> tuple[dict, str]:
    def no_float(tok):
        raise SystemExit("float in certificate")

    blob = CERT_PATH.read_bytes()
    cert = json.loads(gzip.decompress(blob), parse_float=no_float)
    return cert, hashlib.sha256(blob).hexdigest()


# ---- Q(sqrt 3) arithmetic on pairs (a, b) = a + b sqrt 3 ------------------------------------

def q3(pair) -> tuple[Fr, Fr]:
    assert type(pair) is list and len(pair) == 2
    return (Fr(pair[0]), Fr(pair[1]))


def q3_add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def q3_sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def q3_mul(p, q):
    return (p[0] * q[0] + 3 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def q3_div(p, q):
    norm = q[0] * q[0] - 3 * q[1] * q[1]
    assert norm != 0
    return q3_mul(p, (q[0] / norm, -q[1] / norm))


def q3_nonneg(p) -> bool:
    """Exact sign test of a + b sqrt 3 >= 0 (the Lean `q3nonneg`)."""
    a, b = p
    return (a >= 0 and b >= 0) or (a >= 0 and 3 * b * b <= a * a) or (b >= 0 and a * a <= 3 * b * b)


def dist_sq3(P, Q):
    dx = q3_sub(P[0], Q[0])
    dy = q3_sub(P[1], Q[1])
    return q3_add(q3_mul(dx, dx), q3_mul(dy, dy))


def normalize(S, a, b, z):
    """Similarity image of S with S[a] -> (0, 0), S[b] -> (1, 0) (reference formula)."""
    vx = q3_sub(S[b][0], S[a][0])
    vy = q3_sub(S[b][1], S[a][1])
    out = []
    for k in range(len(S)):
        dx = q3_sub(S[k][0], S[a][0])
        dy = q3_sub(S[k][1], S[a][1])
        x = q3_div(q3_add(q3_mul(dx, vx), q3_mul(dy, vy)), z)
        y = q3_div(q3_sub(q3_mul(dy, vx), q3_mul(dx, vy)), z)
        out.append((x, y))
    return out


def enclose(c, s_lo: Fr, s_hi: Fr) -> tuple[Fr, Fr]:
    """`RatBox(a) + RatBox(b) * [s_lo, s_hi]` of the reference (`Q3.to_ratbox`)."""
    a, b = c
    p, q = b * s_lo, b * s_hi
    return (a + min(p, q), a + max(p, q))


def build_model() -> dict:
    cert, cert_sha = load_cert()
    assert cert["n"] == N and cert["k_free"] == N - 2
    core = cert["core_algebra"]
    assert core["mode"] == "q_sqrt3_exact" and core["L_n"] == L12

    unit_edges = [tuple(e) for e in core["unit_edges"]]
    diam_edges = [tuple(e) for e in core["diam_edges"]]
    assert len(unit_edges) == 21 and len(diam_edges) == 6
    assert all(0 <= u < v < N for u, v in unit_edges + diam_edges)

    z = q3(core["z_q_sqrt3"])
    assert z == (Fr(5), Fr(2))
    s_lo, s_hi = (Fr(x) for x in core["sqrt3_bracket"])
    assert 0 < s_lo < s_hi and s_lo * s_lo < 3 < s_hi * s_hi

    S = [(q3(p[0]), q3(p[1])) for p in core["unnorm_coords_q_sqrt3"]]
    q0_cert = [(q3(p[0]), q3(p[1])) for p in core["frame0_coords_q_sqrt3"]]
    assert len(S) == N and len(q0_cert) == N

    # exact metric facts of the candidate (the reference checks the same)
    unit_set, diam_set = set(unit_edges), set(diam_edges)
    for i in range(N):
        for j in range(i + 1, N):
            d2 = dist_sq3(S[i], S[j])
            if (i, j) in unit_set:
                assert d2 == (Fr(1), Fr(0))
            elif (i, j) in diam_set:
                assert d2 == z
            else:
                assert q3_nonneg(q3_sub(d2, (Fr(1), Fr(0)))) and d2 != (Fr(1), Fr(0))
                assert q3_nonneg(q3_sub(z, d2)) and d2 != z

    a0, b0 = diam_edges[0]
    q0 = normalize(S, a0, b0, z)
    assert q0 == q0_cert, "frame0 coordinates differ from the certificate"

    lf = cert["local_frames"]
    assert len(lf) == len(diam_edges)
    frames = []
    for fi, (af, bf) in enumerate(diam_edges):
        fobj = lf[fi]
        assert fobj["frame_id"] == fi and tuple(fobj["anchor"]) == (af, bf)
        moving = [i for i in range(N) if i not in (af, bf)]
        assert fobj["moving_vertices"] == moving

        # (i) reference chain: frame 0 -> frame f
        dvx = q3_sub(q0[bf][0], q0[af][0])
        dvy = q3_sub(q0[bf][1], q0[af][1])
        assert q3_add(q3_mul(dvx, dvx), q3_mul(dvy, dvy)) == (Fr(1), Fr(0))
        chain = []
        for k in range(N):
            dx = q3_sub(q0[k][0], q0[af][0])
            dy = q3_sub(q0[k][1], q0[af][1])
            chain.append((q3_add(q3_mul(dx, dvx), q3_mul(dy, dvy)),
                          q3_sub(q3_mul(dy, dvx), q3_mul(dx, dvy))))
        # (ii) direct normalization of S
        qs = normalize(S, af, bf, z)
        assert qs == chain, f"frame {fi}: chain and direct normalization differ"
        assert qs[af] == ((Fr(0), Fr(0)), (Fr(0), Fr(0)))
        assert qs[bf] == ((Fr(1), Fr(0)), (Fr(0), Fr(0)))

        Q = [(enclose(p[0], s_lo, s_hi), enclose(p[1], s_lo, s_hi)) for p in qs]

        # active edges in the reference order: (i, j, is_diam)
        edges = [(u, v, False) for u, v in unit_edges]
        edges += [(u, v, True) for u, v in diam_edges if (u, v) != (af, bf)]
        for u, v, _d in edges[:21]:
            assert not (u in (af, bf) and v in (af, bf))

        R_f = Fr(fobj["R_f"])
        W = fobj["weight_scale"]
        assert type(W) is int and W > 0 and 0 < R_f < 1
        rows = fobj["weights"]
        assert len(rows) == 4 * len(moving)
        for row in rows:
            assert len(row) == len(edges) and all(type(w) is int and w >= 0 for w in row)

        # weight table indexed by 4 * m + 2 * ax + sg (anchor rows empty);
        # reference direction dir_k = 4 * pos(m) + 2 * ax + sg, sg = 0 means +e, sg = 1 means -e
        wt = [[] for _ in range(4 * N)]
        for pos, m in enumerate(moving):
            for ax in (0, 1):
                for sg in (0, 1):
                    wt[4 * m + 2 * ax + sg] = list(rows[4 * pos + 2 * ax + sg])

        frames.append({
            "id": fi, "a": af, "b": bf, "moving": moving, "qs": qs, "Q": Q, "edges": edges,
            "R": R_f, "W": W, "wt": wt,
        })

    # common denominator of all enclosure endpoints of all frames, and integer numerators
    D = 1
    for F in frames:
        for box in F["Q"]:
            for iv in box:
                for x in iv:
                    D = D * x.denominator // math.gcd(D, x.denominator)
    for F in frames:
        F["D"] = D
        F["Qz"] = [tuple(tuple(int(x * D) for x in iv) for iv in box) for box in F["Q"]]
        for box, zbox in zip(F["Q"], F["Qz"]):
            for iv, ziv in zip(box, zbox):
                assert all(Fr(zv, D) == x for x, zv in zip(iv, ziv))

    return {
        "cert": cert, "cert_sha256": cert_sha, "S": S, "z": z, "s_lo": s_lo, "s_hi": s_hi,
        "unit_edges": unit_edges, "diam_edges": diam_edges, "frames": frames, "D": D,
    }


# ---- Python transcription of the Lean checks ------------------------------------------------

def _acoef_iv(Q, e, ax):
    """`Edge.acoefIv`."""
    i, j, diam = e
    qi, qj = Q[i][ax], Q[j][ax]
    if diam:
        return (2 * (qi[0] - qj[1]), 2 * (qi[1] - qj[0]))
    return (-2 * (qi[1] - qj[0]), -2 * (qi[0] - qj[1]))


def _col_iv(Q, ews, m, ax):
    """`colIv`."""
    lo = Fr(0)
    hi = Fr(0)
    for e, w in ews:
        if w == 0 or (m != e[0] and m != e[1]):
            continue  # zero terms; the Lean sums add exact zeros here
        alo, ahi = _acoef_iv(Q, e, ax)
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


def _tgt(m, ax, sg, m2, ax2):
    """`tgtQ`."""
    if m2 == m and ax2 == ax:
        return Fr(-1) if sg else Fr(1)
    return Fr(0)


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
    for m2 in range(N):
        if m2 in (a, b):
            continue
        for ax2 in (0, 1):
            lo, hi = _col_iv(F["Q"], ews, m2, ax2)
            t = _tgt(m, ax, sg, m2, ax2)
            ev += _max_abs(t - hi / W, t - lo / W)
            x, y = hi - t * W, t * W - lo
            ew += y if x <= y else x
    qw = sum(w * _qe(a, b, e) for e, w in ews)
    return ev, qw, ew


def lean_check(F, fast: bool = False) -> bool:
    """`Frame31.check` (`fast = False`) or `Frame31.checkFast` (`fast = True`)."""
    if not (F["W"] > 0 and 0 < F["R"] < 1 and any(not e[2] for e in F["edges"])):
        return False
    for m in range(N):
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


# ---- Python transcription of the integer check (`N101213Core/Lemma31Int.lean`) ---------------

def _acoef_z(Qz, e, ax):
    """`Edge.acoefZ`."""
    i, j, diam = e
    qi, qj = Qz[i][ax], Qz[j][ax]
    if diam:
        return (2 * (qi[0] - qj[1]), 2 * (qi[1] - qj[0]))
    return (-2 * (qi[1] - qj[0]), -2 * (qi[0] - qj[1]))


def _col_z(Qz, ews, m, ax):
    """`colZ`."""
    lo = 0
    hi = 0
    for e, w in ews:
        if w == 0 or (m != e[0] and m != e[1]):
            continue
        alo, ahi = _acoef_z(Qz, e, ax)
        if m == e[0]:
            lo += w * alo
            hi += w * ahi
        if m == e[1]:
            lo -= w * ahi
            hi -= w * alo
    return lo, hi


def lean_dir_z(F, m, ax, sg):
    """Returns `(lhs, rhs)` of the integer inequality of `Frame31Z.dirCheck`."""
    a, b, W, D = F["a"], F["b"], F["W"], F["D"]
    Rn, Rd = F["R"].numerator, F["R"].denominator
    ews = list(zip(F["edges"], F["wt"][4 * m + 2 * ax + sg]))
    ez = 0
    for m2 in range(N):
        if m2 in (a, b):
            continue
        for ax2 in (0, 1):
            lo, hi = _col_z(F["Qz"], ews, m2, ax2)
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
    for m in range(N):
        if m in (F["a"], F["b"]):
            continue
        for ax in (0, 1):
            for sg in (0, 1):
                lhs, rhs = lean_dir_z(F, m, ax, sg)
                if not lhs < rhs:
                    return False
    return True
