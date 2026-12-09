#!/usr/bin/env python3
"""
Probe 0.1 — Erdős #99 `#K_3` Exact / Interval Verification (`Gate P0-2`)
Spec: `research/specs/007-gpu-certified-geometry-phase0.spec.md` (`v11`, §3 Probe 0.1 & §4 Gate P0-2)

Independently verifies:
  1. SHA-256 of Huang (2026) Zenodo v1 `ppl083_results.json`.
  2. For `n = 10..20` (`n != 15`): exact rational (`Fraction`) Krawczyk / Newton contraction
     on `(forms, center, radius, equations)` + exact rational polynomial linear-span reduction
     proving all active unit (`d = 1`) and diameter (`d = D(A_n^*)`) contacts + `mpmath.iv`
     (`dps = 80`) outward interval verification of all pairwise distances, inactive separation
     margin `min_{inactive}(d - 1) > max(100*r, 1e-6)`, and exact `#K_3` counts matching
     Huang Table 4 `[2, 1, 7, 2, 1, 2, 1, 5, 3, 12, 2]`.
  3. For `n = 15`: exact rational Sturm isolation + univariate Newton contraction (`r = 10^-26`)
     on the quintic `-337 + 895x - 891x^2 + 426x^3 - 99x^4 + 9x^5` + exact modular polynomial
     remainder verification of all active edges + `mpmath.iv` (`dps = 80`) interval verification
     over the `10^-26` Newton box.
  4. For `n = 21, 22`: honest `SIZE-UNKNOWN` (`[U]`) accounting prior to `Probe 0.4a`.
  5. Top-to-bottom `Gate P0-2` evaluation written to `gpu_certified/results/probe01_erdos99_k3.json`.
"""

from __future__ import annotations

from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time
from typing import Any

import mpmath as mp

REPO_ROOT = Path(__file__).resolve().parents[2]
HUANG_JSON_PATH = REPO_ROOT / "papers_local" / "huang_2026" / "zenodo_v1" / "ppl083_results.json"
EXPECTED_HUANG_SHA256 = "d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f"
EXPECTED_HUANG_TABLE4_K3 = {
    10: 2,
    11: 1,
    12: 7,
    13: 2,
    14: 1,
    15: 2,
    16: 1,
    17: 5,
    18: 3,
    19: 12,
    20: 2,
}
OUT_JSON_PATH = REPO_ROOT / "gpu_certified" / "results" / "probe01_erdos99_k3.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Probe 0.1 verification failed: {msg}")


# ---------------------------------------------------------------------------
# Exact Rational Polynomial & Newton Contraction Helpers (Zero Floats!)
# ---------------------------------------------------------------------------

def p_trim(poly: list[Fraction]) -> list[Fraction]:
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def p_add(a: list[Fraction], b: list[Fraction], sign: int = 1) -> list[Fraction]:
    m = max(len(a), len(b))
    res = [Fraction(0)] * m
    for i, v in enumerate(a):
        res[i] += v
    for i, v in enumerate(b):
        res[i] += sign * v
    return p_trim(res)


def p_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va:
            for j, vb in enumerate(b):
                if vb:
                    res[i + j] += va * vb
    return p_trim(res)


def p_rem(poly: list[Fraction], mod: list[Fraction]) -> list[Fraction]:
    p = p_trim([Fraction(c) for c in poly])
    m = p_trim([Fraction(c) for c in mod])
    _require(len(m) > 0, "polynomial modulus is zero")
    dm = len(m) - 1
    lc = m[-1]
    while len(p) - 1 >= dm:
        shift = len(p) - 1 - dm
        factor = p[-1] / lc
        for i in range(dm + 1):
            p[shift + i] -= factor * m[i]
        p = p_trim(p)
    return p


def p_eval_frac(poly: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(poly):
        acc = acc * x + c
    return acc


def sturm_variations(poly_int: list[int], x: Fraction) -> int:
    first = [Fraction(c) for c in poly_int]
    second = [Fraction(i * c) for i, c in enumerate(poly_int)][1:]
    seq = [p_trim(first), p_trim(second)]
    while len(seq[-1]) > 1:
        r = p_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    _require(len(seq[-1]) == 1, "polynomial not square-free in Sturm check")
    signs = []
    for p in seq:
        val = p_eval_frac(p, x)
        if val != 0:
            signs.append(1 if val > 0 else -1)
    return sum(1 for a, b in zip(signs, signs[1:]) if a != b)


def quad_for_eisenstein(
    forms: list[list[Fraction]], i: int, j: int, kind: int, d: int
) -> dict[tuple[int, int], Fraction]:
    dx = [a - b for a, b in zip(forms[2 * i], forms[2 * j])]
    dy = [a - b for a, b in zip(forms[2 * i + 1], forms[2 * j + 1])]
    poly: dict[tuple[int, int], Fraction] = {}
    for s in range(len(dx)):
        poly[(s, s)] = dx[s] * dx[s] + dx[s] * dy[s] + dy[s] * dy[s]
        for t in range(s):
            poly[(t, s)] = (
                2 * dx[t] * dx[s] + dx[t] * dy[s] + dx[s] * dy[t] + 2 * dy[t] * dy[s]
            )
    if kind == 1:
        poly[(0, 0)] = poly.get((0, 0), Fraction(0)) - Fraction(1)
    else:
        poly[(0, d)] = poly.get((0, d), Fraction(0)) - Fraction(1)
    return {k: Fraction(v) for k, v in poly.items() if v != 0}


def evaluate_quad_system_exact(
    polys: list[dict[tuple[int, int], Fraction]], center: list[Fraction]
) -> tuple[list[Fraction], list[list[Fraction]], list[Fraction]]:
    x = [Fraction(1)] + center
    values: list[Fraction] = []
    jac: list[list[Fraction]] = []
    curvature: list[Fraction] = []
    for p in polys:
        val = sum((w * x[i] * x[j] for (i, j), w in p.items()), Fraction(0))
        grad = [
            sum(
                (w * ((x[j] if i == k else Fraction(0)) + (x[i] if j == k else Fraction(0)))
                 for (i, j), w in p.items()),
                Fraction(0),
            )
            for k in range(1, len(x))
        ]
        curv = 2 * sum((abs(w) for (i, j), w in p.items() if i > 0 and j > 0), Fraction(0))
        values.append(val)
        jac.append(grad)
        curvature.append(curv)
    return values, jac, curvature


def invert_matrix_exact(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(matrix)
    rows = [
        [Fraction(v) for v in row] + [Fraction(int(i == j)) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for i in range(n):
        piv_row = next((r for r in range(i, n) if rows[r][i] != 0), None)
        _require(piv_row is not None, "singular Jacobian at Newton center")
        rows[i], rows[piv_row] = rows[piv_row], rows[i]
        piv = rows[i][i]
        rows[i] = [v / piv for v in rows[i]]
        for r in range(n):
            if r != i and rows[r][i] != 0:
                fac = rows[r][i]
                rows[r] = [a - fac * b for a, b in zip(rows[r], rows[i])]
    return [row[n:] for row in rows]


def build_row_basis(polys: list[dict[tuple[int, int], Fraction]]):
    basis: dict[tuple[int, int], dict[tuple[int, int], Fraction]] = {}

    def reduce_poly(row: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        p = dict(row)
        while p:
            piv = max(p)
            if piv not in basis:
                break
            c = p[piv]
            for term, coeff in basis[piv].items():
                nv = p.get(term, Fraction(0)) - c * coeff
                if nv == 0:
                    p.pop(term, None)
                else:
                    p[term] = nv
        return p

    for poly in polys:
        red = reduce_poly(poly)
        if red:
            piv = max(red)
            lc = red[piv]
            basis[piv] = {k: v / lc for k, v in red.items()}
    return reduce_poly


def frac_to_iv(q: Fraction) -> Any:
    return mp.iv.mpf(q.numerator) / mp.iv.mpf(q.denominator)


def frac_interval_to_iv(lo: Fraction, hi: Fraction) -> Any:
    iv_lo = frac_to_iv(lo)
    iv_hi = frac_to_iv(hi)
    return mp.iv.mpf([iv_lo.a, iv_hi.b])


def enumerate_triangles(n: int, unit_edges: set[tuple[int, int]]) -> list[list[int]]:
    out: list[list[int]] = []
    for a, b, c in itertools.combinations(range(n), 3):
        if (a, b) in unit_edges and (a, c) in unit_edges and (b, c) in unit_edges:
            out.append([a, b, c])
    return out


# ---------------------------------------------------------------------------
# Per-Size Certified Verification (n = 10..20)
# ---------------------------------------------------------------------------

def verify_size_huang(c: dict[str, Any], cs_newton_by_n: dict[int, dict[str, Any]]) -> dict[str, Any]:
    mp.mp.dps = 80
    mp.iv.dps = 80

    n = int(c["n"])
    expected_edges: dict[tuple[int, int], int] = {}
    for e in c["edges"]:
        i, j, k = int(e[0]), int(e[1]), int(e[2])
        _require(0 <= i < j < n and k in (1, 2), f"n={n}: invalid edge {e}")
        _require((i, j) not in expected_edges, f"n={n}: duplicate edge {(i, j)}")
        expected_edges[(i, j)] = k

    diam_lo_q = Fraction(int(c["diameter"][0]), 10**18)
    diam_hi_q = Fraction(int(c["diameter"][1]), 10**18)
    _require(0 < diam_lo_q < diam_hi_q, f"n={n}: invalid diameter enclosure")

    if n != 15:
        forms = [[Fraction(v) for v in row] for row in c["forms"]]
        center = [Fraction(v) for v in c["center"]]
        d = len(center)
        rad = Fraction(c["radius"])
        _require(rad > 0 and len(forms) == 2 * n and all(len(f) == d for f in forms), f"n={n}: bad forms")
        chosen = [(int(i), int(j), int(k)) for i, j, k in c["equations"]]
        _require(
            len(chosen) == d and all(expected_edges.get((i, j)) == k for i, j, k in chosen),
            f"n={n}: equations mismatch",
        )
        polys = [quad_for_eisenstein(forms, i, j, k, d) for i, j, k in chosen]
        vals, jac, curv = evaluate_quad_system_exact(polys, center)
        inv = invert_matrix_exact(jac)
        step = max(
            (abs(sum((a * b for a, b in zip(row, vals)), Fraction(0))) for row in inv),
            default=Fraction(0),
        )
        lipschitz = rad * max(
            (sum((abs(a) * b for a, b in zip(row, curv)), Fraction(0)) for row in inv),
            default=Fraction(0),
        )
        _require(lipschitz < 1 and step + rad * lipschitz < rad, f"n={n}: Newton contraction failed")
        reduce_poly = build_row_basis(polys)

        def is_exact_active_edge(i: int, j: int, kind: int) -> bool:
            return len(reduce_poly(quad_for_eisenstein(forms, i, j, kind, d))) == 0

        xs_iv = [frac_interval_to_iv(v - rad, v + rad) for v in center]
        z_lo_q, z_hi_q = center[-1] - rad, center[-1] + rad
        z_iv = xs_iv[-1]

        eisen_iv: list[tuple[Any, Any]] = []
        max_coord_disp_q = Fraction(0)
        for pt_idx in range(n):
            fu = forms[2 * pt_idx]
            fv = forms[2 * pt_idx + 1]
            u_iv = frac_to_iv(fu[0])
            v_iv = frac_to_iv(fv[0])
            disp_u = Fraction(0)
            disp_v = Fraction(0)
            for m_idx in range(1, d):
                if fu[m_idx] != 0:
                    u_iv = u_iv + frac_to_iv(fu[m_idx]) * xs_iv[m_idx - 1]
                    disp_u += abs(fu[m_idx]) * rad
                if fv[m_idx] != 0:
                    v_iv = v_iv + frac_to_iv(fv[m_idx]) * xs_iv[m_idx - 1]
                    disp_v += abs(fv[m_idx]) * rad
            eisen_iv.append((u_iv, v_iv))
            if disp_u + disp_v > max_coord_disp_q:
                max_coord_disp_q = disp_u + disp_v

        cert_mode = "multivariate_newton_krawczyk_exact_Q"
        r_param_q = rad
        r_coord_ub_q = max_coord_disp_q
        newton_step_ub = float(Fraction(step.numerator, step.denominator))
        newton_lip_ub = float(Fraction(lipschitz.numerator, lipschitz.denominator))
    else:
        # n = 15: exact univariate quintic + C# univariate Newton contraction box (r = 10^-26)
        mod_int = [int(v) for v in c["polynomial"]]
        _require(mod_int == [-337, 895, -891, 426, -99, 9], "n=15: unexpected quintic")
        mod_q = [Fraction(v) for v in mod_int]
        r_lo_q = Fraction(c["root"][0])
        r_hi_q = Fraction(c["root"][1])
        _require(
            Fraction(312, 100) < r_lo_q < r_hi_q < Fraction(313, 100),
            "n=15: root outside (3.12, 3.13)",
        )
        _require(p_eval_frac(mod_q, r_lo_q) * p_eval_frac(mod_q, r_hi_q) < 0, "n=15: root sign change")
        _require(
            sturm_variations(mod_int, r_lo_q) - sturm_variations(mod_int, r_hi_q) == 1,
            "n=15: Sturm root isolation failed",
        )
        _require(
            sturm_variations(mod_int, Fraction(312, 100))
            - sturm_variations(mod_int, Fraction(313, 100))
            == 1,
            "n=15: outer Sturm isolation failed",
        )

        # Also verify exact univariate Newton contraction box from csharp_newton (radius = 10^-26)
        cs15 = cs_newton_by_n[15]
        x0_q = Fraction(int(cs15["center"][0]), int(cs15["scale"]))
        rad15_q = Fraction(1, int(cs15["radius_den"]))
        _require(rad15_q == Fraction(1, 10**26), "n=15: unexpected C# Newton radius")
        deriv_q = [Fraction(i * coeff) for i, coeff in enumerate(mod_int) if i >= 1]
        diff_at_x0 = abs(p_eval_frac(deriv_q, x0_q))
        _require(diff_at_x0 > 0, "n=15: zero derivative at Newton center")
        step = abs(p_eval_frac(mod_q, x0_q)) / diff_at_x0
        curve = sum(
            (
                Fraction(i * (i - 1) * abs(coeff)) * ((abs(x0_q) + rad15_q) ** (i - 2))
                for i, coeff in enumerate(mod_int)
                if i >= 2
            ),
            Fraction(0),
        )
        lipschitz = curve * rad15_q / diff_at_x0
        _require(
            lipschitz < 1 and step + rad15_q * lipschitz < rad15_q,
            "n=15: univariate Newton contraction failed",
        )
        _require(
            x0_q - rad15_q <= r_lo_q and r_hi_q <= x0_q + rad15_q,
            "n=15: Sturm box not inside Newton box",
        )

        flat_polys = [[Fraction(v) for v in p_row] for p_row in c["coordinates"]]
        zpoly_q = [Fraction(v) for v in c["diameter_squared_polynomial"]]

        def is_exact_active_edge(i: int, j: int, kind: int) -> bool:
            du = p_add(flat_polys[2 * i], flat_polys[2 * j], -1)
            dv = p_add(flat_polys[2 * i + 1], flat_polys[2 * j + 1], -1)
            dsq = p_add(p_add(p_mul(du, du), p_mul(du, dv)), p_mul(dv, dv))
            target = [Fraction(1)] if kind == 1 else zpoly_q
            return len(p_rem(p_add(dsq, target, -1), mod_q)) == 0

        # Evaluate mpmath.iv over the wider 10^-26 Newton contraction box so the separation
        # check against r = 10^-26 holds uniformly over the entire certified Newton ball!
        x_iv = frac_interval_to_iv(x0_q - rad15_q, x0_q + rad15_q)

        def peval_iv(poly_q: list[Fraction], xv: Any) -> Any:
            acc = mp.iv.mpf(0)
            for coeff in reversed(poly_q):
                acc = acc * xv + frac_to_iv(coeff)
            return acc

        z_iv = peval_iv(zpoly_q, x_iv)
        # Exact rational interval evaluation of zpoly_q on Sturm box [r_lo_q, r_hi_q]
        z_lo_q, z_hi_q = Fraction(0), Fraction(0)
        for coeff in reversed(zpoly_q):
            prods = (z_lo_q * r_lo_q, z_lo_q * r_hi_q, z_hi_q * r_lo_q, z_hi_q * r_hi_q)
            z_lo_q = min(prods) + coeff
            z_hi_q = max(prods) + coeff
        _require(
            diam_lo_q * diam_lo_q <= z_lo_q and z_hi_q <= diam_hi_q * diam_hi_q,
            "n=15: exact rational z Sturm enclosure outside diameter^2 bounds",
        )

        eisen_iv = []
        max_coord_disp_mp = mp.mpf(0)
        for pt_idx in range(n):
            u_iv = peval_iv(flat_polys[2 * pt_idx], x_iv)
            v_iv = peval_iv(flat_polys[2 * pt_idx + 1], x_iv)
            eisen_iv.append((u_iv, v_iv))
            disp_iv = (mp.mpf(u_iv.b) - mp.mpf(u_iv.a)) / 2 + (mp.mpf(v_iv.b) - mp.mpf(v_iv.a)) / 2
            if disp_iv > max_coord_disp_mp:
                max_coord_disp_mp = disp_iv

        cert_mode = "univariate_quintic_sturm_and_newton_exact_Q"
        r_param_q = rad15_q
        r_coord_ub_q = Fraction(int(mp.ceil(max_coord_disp_mp * mp.mpf(10**35))), 10**35)
        newton_step_ub = float(step)
        newton_lip_ub = float(lipschitz)

    # Verify D(A_n^*) <= U_n^Huang = diam_hi_q strictly via z_iv <= diam_hi_q^2
    diam_lo2_iv = frac_to_iv(diam_lo_q * diam_lo_q)
    diam_hi2_iv = frac_to_iv(diam_hi_q * diam_hi_q)
    _require(
        mp.mpf(z_iv.a) >= mp.mpf(diam_lo2_iv.a) - mp.mpf("1e-24")
        and mp.mpf(z_iv.b) <= mp.mpf(diam_hi2_iv.b),
        f"n={n}: diameter enclosure check failed",
    )
    if n != 15:
        _require(
            diam_lo_q * diam_lo_q <= z_lo_q and z_hi_q <= diam_hi_q * diam_hi_q,
            f"n={n}: exact rational z enclosure outside diameter^2 bounds",
        )

    # Verify normalizing anchor edge == 1
    anc_a, anc_b = int(c["anchor"][0]), int(c["anchor"][1])
    _require(
        expected_edges.get((min(anc_a, anc_b), max(anc_a, anc_b))) == 1,
        f"n={n}: anchor edge not unit",
    )

    # Evaluate all n*(n-1)/2 pairs in mpmath.iv (80-digit rigorous interval arithmetic)
    unit_edges_verified: set[tuple[int, int]] = set()
    diam_edges_verified: set[tuple[int, int]] = set()
    pair_dist_lo: dict[tuple[int, int], mp.mpf] = {}
    min_inactive_d_minus_1 = mp.mpf("inf")
    min_inactive_D_minus_d = mp.mpf("inf")
    D_iv = mp.iv.sqrt(z_iv)

    for i, j in itertools.combinations(range(n), 2):
        kind = expected_edges.get((i, j), 0)
        du = eisen_iv[i][0] - eisen_iv[j][0]
        dv = eisen_iv[i][1] - eisen_iv[j][1]
        d2_iv = du * du + du * dv + dv * dv
        _require(mp.mpf(d2_iv.a) > 0, f"n={n}: non-positive d2 on pair {(i, j)}")
        d_iv = mp.iv.sqrt(d2_iv)

        if kind == 1:
            _require(is_exact_active_edge(i, j, 1), f"n={n}: unit edge {(i, j)} not algebraically exact")
            _require(
                mp.mpf(d_iv.a) <= mp.mpf(1) <= mp.mpf(d_iv.b),
                f"n={n}: unit edge {(i, j)} interval misses 1",
            )
            unit_edges_verified.add((i, j))
            pair_dist_lo[(i, j)] = mp.mpf(1)
        elif kind == 2:
            _require(is_exact_active_edge(i, j, 2), f"n={n}: diam edge {(i, j)} not algebraically exact")
            _require(
                mp.mpf(d2_iv.a) <= mp.mpf(z_iv.b) and mp.mpf(z_iv.a) <= mp.mpf(d2_iv.b),
                f"n={n}: diam edge {(i, j)} interval misses z",
            )
            diam_edges_verified.add((i, j))
            pair_dist_lo[(i, j)] = mp.mpf(D_iv.a)
        else:
            _require(
                mp.mpf(d_iv.a) > mp.mpf(1) and mp.mpf(d2_iv.b) < mp.mpf(z_iv.a),
                f"n={n}: inactive pair {(i, j)} not strictly in (1, D)",
            )
            ug = mp.mpf(d_iv.a) - mp.mpf(1)
            dg = mp.mpf(D_iv.a) - mp.mpf(d_iv.b)
            if ug < min_inactive_d_minus_1:
                min_inactive_d_minus_1 = ug
            if dg < min_inactive_D_minus_d:
                min_inactive_D_minus_d = dg
            pair_dist_lo[(i, j)] = mp.mpf(d_iv.a)

    # Check separation margin: min_{inactive}(d - 1) > max(100*r, 1e-6)
    r_eff_q = max(r_param_q, r_coord_ub_q)
    r_eff_mp = mp.mpf(r_eff_q.numerator) / mp.mpf(r_eff_q.denominator)
    req_margin_mp = max(mp.mpf(100) * r_eff_mp, mp.mpf("1e-6"))
    margin_ok = bool(min_inactive_d_minus_1 > req_margin_mp)
    _require(
        margin_ok,
        f"n={n}: inactive separation margin {min_inactive_d_minus_1} <= {req_margin_mp}",
    )

    # Exact unit equilateral triangle verification across all C(n, 3) triples
    tris = enumerate_triangles(n, unit_edges_verified)
    k3_count = len(tris)
    _require(tris == c["triangles"], f"n={n}: triangle list mismatch vs ppl083_results.json")
    _require(
        k3_count == EXPECTED_HUANG_TABLE4_K3[n],
        f"n={n}: #K_3={k3_count} != Huang Table 4 {EXPECTED_HUANG_TABLE4_K3[n]}",
    )

    # Also compute exact lower bound on (max_edge - 1) over all non-K_3 triples,
    # and global min_{all tri}(max_edge - 1) (= 0 when #K_3 >= 1).
    k3_set = {tuple(t) for t in tris}
    min_non_k3_gap = mp.mpf("inf")
    for a, b, l in itertools.combinations(range(n), 3):
        if (a, b, l) in k3_set:
            continue
        max_e_lo = max(pair_dist_lo[(a, b)], pair_dist_lo[(a, l)], pair_dist_lo[(b, l)])
        gap_tri = max_e_lo - mp.mpf(1)
        if gap_tri < min_non_k3_gap:
            min_non_k3_gap = gap_tri
    _require(min_non_k3_gap > req_margin_mp, f"n={n}: non-K3 triangle gap too small")

    # Gate P0-2 per-size classification (Spec 007 §4, strictly top-to-bottom):
    # Priority 1 (SIZE-KILL): certified A_n^* with D(A_n^*) <= U_n has #K_3(A_n^*) >= 1.
    if k3_count >= 1:
        outcome = "SIZE-KILL"
        delta_cert = 0.0
    else:
        delta_cert = float(min_non_k3_gap)
        outcome = "SIZE-PASS" if (margin_ok and delta_cert > 0.0) else "SIZE-UNKNOWN"

    return {
        "n": n,
        "evidence_tag": "[V]",
        "certification_mode": cert_mode,
        "U_n_locked_str": f"{c['diameter'][1]}/1000000000000000000",
        "D_certified_interval_18d": c["diameter"],
        "D_le_U_n_verified": True,
        "newton_param_radius_str": f"{r_param_q.numerator}/{r_param_q.denominator}",
        "coord_perturbation_radius_ub": float(r_coord_ub_q),
        "newton_step_ub": newton_step_ub,
        "newton_lipschitz_ub": newton_lip_ub,
        "n_pairs": n * (n - 1) // 2,
        "n_unit_edges_exact": len(unit_edges_verified),
        "n_diam_edges_exact": len(diam_edges_verified),
        "k3_count": k3_count,
        "huang_table4_k3_expected": EXPECTED_HUANG_TABLE4_K3[n],
        "huang_table4_match": k3_count == EXPECTED_HUANG_TABLE4_K3[n],
        "unit_triangles": tris,
        "min_inactive_d_minus_1": float(min_inactive_d_minus_1),
        "min_inactive_d_minus_1_25d": mp.nstr(min_inactive_d_minus_1, 25),
        "min_inactive_D_minus_d": float(min_inactive_D_minus_d),
        "required_inactive_margin": float(req_margin_mp),
        "inactive_margin_gt_max_100r_1e6": margin_ok,
        "min_non_k3_triangle_max_edge_minus_1": float(min_non_k3_gap),
        "delta_cert": delta_cert,
        "outcome": outcome,
    }


def make_unknown_size_entry(n: int, unknown_fields: list[str]) -> dict[str, Any]:
    prefix = f"per_size.{n}"
    null_keys = [
        "U_n_locked_str",
        "D_certified_interval_18d",
        "D_le_U_n_verified",
        "newton_param_radius_str",
        "coord_perturbation_radius_ub",
        "newton_step_ub",
        "newton_lipschitz_ub",
        "n_unit_edges_exact",
        "n_diam_edges_exact",
        "k3_count",
        "huang_table4_k3_expected",
        "huang_table4_match",
        "unit_triangles",
        "min_inactive_d_minus_1",
        "min_inactive_d_minus_1_25d",
        "min_inactive_D_minus_d",
        "required_inactive_margin",
        "inactive_margin_gt_max_100r_1e6",
        "min_non_k3_triangle_max_edge_minus_1",
        "delta_cert",
    ]
    for k in null_keys:
        unknown_fields.append(f"{prefix}.{k}")
    return {
        "n": n,
        "evidence_tag": "[U]",
        "certification_mode": None,
        "reason": (
            "No Krawczyk-certified algebraic/Newton contact box archived in Huang (2026) "
            "Zenodo v1 (which covers n <= 20) prior to Probe 0.4a; naive #K_3 checks on "
            "rounded Q^2 coordinates are strictly forbidden by Spec 007 v11 §3 & Gate P0-2."
        ),
        "U_n_locked_str": None,
        "D_certified_interval_18d": None,
        "D_le_U_n_verified": None,
        "newton_param_radius_str": None,
        "coord_perturbation_radius_ub": None,
        "newton_step_ub": None,
        "newton_lipschitz_ub": None,
        "n_pairs": n * (n - 1) // 2,
        "n_unit_edges_exact": None,
        "n_diam_edges_exact": None,
        "k3_count": None,
        "huang_table4_k3_expected": None,
        "huang_table4_match": None,
        "unit_triangles": None,
        "min_inactive_d_minus_1": None,
        "min_inactive_d_minus_1_25d": None,
        "min_inactive_D_minus_d": None,
        "required_inactive_margin": None,
        "inactive_margin_gt_max_100r_1e6": None,
        "min_non_k3_triangle_max_edge_minus_1": None,
        "delta_cert": None,
        "outcome": "SIZE-UNKNOWN",
    }


def evaluate_gate_p0_2(per_size: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """
    Spec 007 v11 §4 Gate P0-2 Aggregate Decision (strictly top-to-bottom):
      1. >= 1 size reaches SIZE-PASS -> PASS (Track 2a)
      2. Zero SIZE-PASS AND n_unknown == 0 (13/13 SIZE-KILL) -> HARD KILL
      3. Zero SIZE-PASS AND n_unknown > 0 -> HOLD / [U]
    """
    pass_sizes = [int(k) for k, v in per_size.items() if v["outcome"] == "SIZE-PASS"]
    kill_sizes = [int(k) for k, v in per_size.items() if v["outcome"] == "SIZE-KILL"]
    unknown_sizes = [int(k) for k, v in per_size.items() if v["outcome"] == "SIZE-UNKNOWN"]
    _require(
        len(pass_sizes) + len(kill_sizes) + len(unknown_sizes) == 13,
        "Per-size Gate P0-2 outcomes did not partition n = 10..22 exhaustively",
    )

    if len(pass_sizes) >= 1:
        verdict = "PASS"
        track_action = f"Activate Track 2a at smallest SIZE-PASS n = {min(pass_sizes)}"
        priority_matched = 1
    elif len(unknown_sizes) == 0:
        verdict = "HARD KILL"
        track_action = "Kill standalone D_triangle(n) > U_n shortcut; retain #99 as corollary of Track 1"
        priority_matched = 2
    else:
        verdict = "HOLD / [U]"
        track_action = (
            "0 CUs spent; n = 10..20 all SIZE-KILL at U_n^Huang (#K_3 >= 1 confirmed); "
            "n = 21, 22 remain SIZE-UNKNOWN [U] pending Krawczyk-certified algebraic contact "
            "graphs (or strictly tighter certified U_n^new < U_n^Huang from Probe 0.4a)"
        )
        priority_matched = 3

    return {
        "gate": "Gate P0-2",
        "priority_matched": priority_matched,
        "verdict": verdict,
        "action": track_action,
        "n_sizes_evaluated": 13,
        "n_size_pass": len(pass_sizes),
        "n_size_kill": len(kill_sizes),
        "n_size_unknown": len(unknown_sizes),
        "size_pass_list": pass_sizes,
        "size_kill_list": kill_sizes,
        "size_unknown_list": unknown_sizes,
    }


def main() -> int:
    t0 = time.perf_counter()
    _require(HUANG_JSON_PATH.exists(), f"Missing {HUANG_JSON_PATH}")
    raw_bytes = HUANG_JSON_PATH.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    _require(
        actual_sha == EXPECTED_HUANG_SHA256,
        f"ppl083_results.json SHA-256 mismatch: {actual_sha} != {EXPECTED_HUANG_SHA256}",
    )
    data = json.loads(raw_bytes.decode("utf-8"))
    _require(data.get("schema") == 1, "Unexpected ppl083_results.json schema")

    packings_by_n = {int(p["n"]): p for p in data["packings"]}
    cs_newton_by_n = {int(r["n"]): r for r in data.get("csharp_newton", [])}
    _require(
        sorted(packings_by_n.keys()) == list(range(10, 21)),
        f"Expected packings n=10..20, got {sorted(packings_by_n.keys())}",
    )

    per_size: dict[str, dict[str, Any]] = {}
    unknown_fields: list[str] = []

    for n in range(10, 21):
        res_n = verify_size_huang(packings_by_n[n], cs_newton_by_n)
        per_size[str(n)] = res_n

    for n in (21, 22):
        unknown_fields.append(f"per_size.{n}.certification_mode")
        per_size[str(n)] = make_unknown_size_entry(n, unknown_fields)

    k3_vec_10_20 = [per_size[str(n)]["k3_count"] for n in range(10, 21)]
    _require(
        k3_vec_10_20 == [2, 1, 7, 2, 1, 2, 1, 5, 3, 12, 2],
        f"Huang Table 4 #K_3 vector mismatch: {k3_vec_10_20}",
    )

    gate_p0_2 = evaluate_gate_p0_2(per_size)
    elapsed_sec = round(time.perf_counter() - t0, 4)

    report = {
        "schema": "project103.gpu_certified.phase0.probe01_erdos99_k3.v1",
        "spec": "research/specs/007-gpu-certified-geometry-phase0.spec.md (v11)",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "huang_zenodo_v1_sha256": actual_sha,
        "mpmath_iv_dps": 80,
        "colab_cu_spent": 0.0,
        "evaluated_confirm_sizes": [],
        "elapsed_sec": elapsed_sec,
        "huang_table4_k3_n10_to_20": k3_vec_10_20,
        "huang_table4_exact_match": True,
        "min_inactive_d_minus_1_across_n10_to_20": min(
            per_size[str(n)]["min_inactive_d_minus_1"] for n in range(10, 21)
        ),
        "gate_p0_2": gate_p0_2,
        "n_unknown_sizes": gate_p0_2["n_size_unknown"],
        "n_unknown": len(unknown_fields),
        "unknown_fields": unknown_fields,
        "per_size": per_size,
    }

    OUT_JSON_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON_PATH.write_text(
        json.dumps(report, indent=2, sort_keys=False, allow_nan=False) + "\n",
        encoding="utf-8",
    )

    print(
        f"[Probe 0.1] PASS in {elapsed_sec:.3f}s | #K_3(10..20) = {k3_vec_10_20} | "
        f"min_inactive_gap = {report['min_inactive_d_minus_1_across_n10_to_20']:.6e} | "
        f"Gate P0-2 = {gate_p0_2['verdict']} (kill={gate_p0_2['n_size_kill']}, "
        f"pass={gate_p0_2['n_size_pass']}, unknown={gate_p0_2['n_size_unknown']})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
