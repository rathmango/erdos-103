#!/usr/bin/env python3
"""n13_lock4_diff.py -- differential check of the n = 13 data of `N13Cert` against the reference
verifier `gpu_certified/phase1/verify_exact_cert.py` (Milestone M5a).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/n13_lock4_diff.py

Stdlib only, exact ints / Fractions only; the frozen certificate, the frozen reference verifier
and M0's `results/rur_quotients_n13.json` are read, never written.

A. ALGEBRA (reference lines 654-742, `verify_kronecker_rur_witness`, and the n = 13 branch,
   lines 992-1114)
(A1) The quotient witnesses emitted into Lean (`rurEdges13`) equal M0's
     `results/rur_quotients_n13.json`, edge by edge.
(A2) The reference's own RUR interval chain on the tight bracket (its `p_eval_box`, `RatBox`,
     `sqrt_outward`, lines 704-740) is re-run; its frame-0 intervals and the Lean chain's
     (`q0Iv13`, transcribed in `n13_model.py`) both lie in the reference's frame-0 enclosure
     `Q_0^sym` and intersect (they are not identical: the Lean chain encloses the unreduced
     `S_M`, rounds the Cartesian boxes outward to the grid 2^-200 and changes frame afterwards;
     both are outward enclosures of the same exact point).
(A3) A perturbed RUR coefficient is rejected by the reference and by the Lean identity test
     (transcribed `rurEdgeCheck`); the 2 Lean-checked algebra tampers (`N13Cert/Tamper.lean`:
     one quotient coefficient, one edge kind) are rejected by the transcribed test.
(A4) Inactive pairs. The reference tests `1 < d^2 < z_lo` on its Eisenstein box (lines
     1068-1078, re-run here with the reference's `RatBox`); Lean tests `1 < d^2 < zTightLo` on
     the dyadic boxes of the exact RUR point. For each of the 53 inactive pairs both tests
     pass and the two squared-distance intervals intersect.

B. LOCK 4 (reference lines 1116-1204), for each of the 6 frames:
(B1) REFERENCE VERDICT of `verify_header_and_frames` on the certificate and on tampered copies.
(B2) ENCLOSURE. The reference's `Q_frames[f]` (`Q_0^sym`, lines 1027-1095 re-run with the
     reference's `RatBox`; `propagate_frame_quadratic_from_frame0` called directly) equals the
     enclosure emitted into Lean (`Qz13_f / D`), endpoint by endpoint, for all 13 vertices; and
     the verifier's own output `tilde_q` equals it for the 11 moving vertices.
(B3) VALUES. A line-by-line re-run of the reference Lock 4 loop (with the reference's own
     `RatBox`) yields `E_v` and `qf_w_sum` for each of the 44 directions; they are compared
     *exactly* with the quantities of the Lean checks transcribed in `n10_model.py`:
     `EvQ = E_v`, `qwSum = qf_w_sum`, `EWQ = W * E_v`, and the integer inequality `lhs < rhs`
     of `Frame31Z.dirCheck` with `lhs / rhs = E_v + R_f * qf_w_sum / W`.
(B4) VERDICTS UNDER PERTURBATION. For the 3 tampers per frame that are also checked in Lean
     (`N13Cert/TamperData.lean`, `N13Cert/Tamper.lean`) and for a deterministic sweep of further
     single-value perturbations (R_f, weight_scale, one weight), the reference verdict equals
     the verdict of each transcribed Lean check (`Frame31.check`, `Frame31.checkFast`,
     `Frame31Z.check`). The sweep contains accepted and rejected cases.

Writes results/n13_lock4_diff.json; exit status 0 iff every comparison agrees.
"""
from __future__ import annotations

import copy
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import n13_model as M  # noqa: E402
import gen_n13_lean as G  # noqa: E402
from n10_lock4_diff import (  # noqa: E402  (size-generic helpers)
    load_reference, ref_lock4_values, pert_label, edge_check,
)

M0_QUOT = HERE / "results" / "rur_quotients_n13.json"
N = M.N


def ref_verdict(ref, cert) -> tuple[bool, str]:
    """Reference verdict of header + Lock 4 on a (possibly tampered) certificate."""
    try:
        ref.verify_header_and_frames(cert)
        return True, "ACCEPT"
    except ref.VerifyError as exc:  # raised by the reference `check`
        return False, str(exc)


def cert_copy(cert: dict) -> dict:
    """A copy whose `core_algebra` and `local_frames` can be modified; the (large, unmodified)
    covering tree is shared."""
    c = dict(cert)
    c["core_algebra"] = copy.deepcopy(cert["core_algebra"])
    c["local_frames"] = copy.deepcopy(cert["local_frames"])
    return c


def ref_eisenstein(ref, mod):
    """Re-run of the reference's n = 13 branch, lines 1027-1095, with the reference's `RatBox`:
    returns `(cart13, Q0_sym)`."""
    R, RatBox = ref.R, ref.RatBox
    core = mod["cert"]["core_algebra"]
    zlo, zhi = mod["brackets"]["cert"]
    z_box = RatBox(zlo, zhi)
    sb = core["sqrt3_bracket"]
    s3_box = RatBox(ref.parse_strict_rat(sb[0], "s_lo"), ref.parse_strict_rat(sb[1], "s_hi"))
    ek = core["eisenstein_7x7_krawczyk"]
    d_eis = 7
    forms = [[ref.parse_strict_rat(v, "form entry") for v in row] for row in ek["forms"]]
    c7 = [ref.parse_strict_rat(v, "c7") for v in ek["center"]]
    r7 = ref.parse_strict_rat(ek["radius"], "r7")
    X_box = [RatBox(c7[k] - r7, c7[k] + r7) for k in range(d_eis)]
    assert X_box[6].lo == zlo and X_box[6].hi == zhi
    eis_iv = []
    for i in range(13):
        u_iv = RatBox(forms[2 * i][0])
        v_iv = RatBox(forms[2 * i + 1][0])
        for k in range(1, d_eis):
            fu = forms[2 * i][k]
            fv = forms[2 * i + 1][k]
            if fu != 0:
                u_iv = u_iv + RatBox(fu) * X_box[k - 1]
            if fv != 0:
                v_iv = v_iv + RatBox(fv) * X_box[k - 1]
        eis_iv.append((u_iv, v_iv))
    half_rb = RatBox(R(1, 2))
    cart13 = [
        (eis_iv[i][0] + eis_iv[i][1] * half_rb, eis_iv[i][1] * s3_box * half_rb)
        for i in range(13)
    ]
    a0, b0 = mod["diam_edges"][0]
    vx0 = cart13[b0][0] - cart13[a0][0]
    vy0 = cart13[b0][1] - cart13[a0][1]
    Q0_sym = [(RatBox(0), RatBox(0))] * 13
    Q0_sym[a0] = (RatBox(0), RatBox(0))
    Q0_sym[b0] = (RatBox(1), RatBox(0))
    for k in range(13):
        if k in (a0, b0):
            continue
        dx_c = cart13[k][0] - cart13[a0][0]
        dy_c = cart13[k][1] - cart13[a0][1]
        qx = (dx_c * vx0 + dy_c * vy0) / z_box
        qy = (dy_c * vx0 - dx_c * vy0) / z_box
        Q0_sym[k] = (qx, qy)
    return cart13, Q0_sym


def ref_rur_chain(ref, mod):
    """Re-run of the reference's RUR interval chain (lines 664-735); returns the frame-0
    intervals `(qx, qy)` of the moving vertices as pairs of pairs."""
    R, RatBox = ref.R, ref.RatBox
    rur = mod["cert"]["core_algebra"]["kronecker_rur_witness"]
    P_rat = ref.p_trim([R(c) for c in mod["P"]])
    dP_rat = ref.p_trim([R(i * c) for i, c in enumerate(mod["P"])][1:])
    dP2_rat = ref.p_rem(ref.p_mul(dP_rat, dP_rat), P_rat)
    ref_v, base_v = mod["ref_v"], mod["base_v"]
    zt_box = RatBox(*mod["brackets"]["tight"])
    NX = [ref.p_trim([R(c) for c in p]) for p in rur["nx_polys"]]
    NY = [ref.p_trim([R(c) for c in p]) for p in rur["ny_polys"]]
    dnx_ref = ref.p_rem(ref.p_add(NX[ref_v], NX[base_v], -1), P_rat)
    assert rur["ref_edge"][2] == 1  # the reference edge is a unit edge
    tgt_ref = dP2_rat
    S_num = ref.p_rem(ref.p_add(tgt_ref, ref.p_mul(dnx_ref, dnx_ref), -1), P_rat)
    dp_iv = ref.p_eval_box(dP_rat, zt_box)
    assert dp_iv.lo > 0
    snum_iv = ref.p_eval_box(S_num, zt_box)
    assert snum_iv.lo > 0
    y_ref_iv = snum_iv.sqrt_outward() / dp_iv
    cart = [(ref.p_eval_box(NX[i], zt_box) / dp_iv, (ref.p_eval_box(NY[i], zt_box) / dp_iv) * y_ref_iv)
            for i in range(N)]
    a0, b0 = mod["diam_edges"][0]
    vx = cart[b0][0] - cart[a0][0]
    vy = cart[b0][1] - cart[a0][1]
    out = {}
    for k in range(N):
        if k in (a0, b0):
            continue
        dx = cart[k][0] - cart[a0][0]
        dy = cart[k][1] - cart[a0][1]
        qx = (dx * vx + dy * vy) / zt_box
        qy = (dy * vx - dx * vy) / zt_box
        out[k] = ((qx.lo, qx.hi), (qy.lo, qy.hi))
    return out


def apply_cert(cert, fi, pert):
    c = cert_copy(cert)
    fobj = c["local_frames"][fi]
    if pert["kind"] == "weight":
        fobj["weights"][pert["cert_row"]][pert["idx"]] = pert["new"]
    elif pert["kind"] == "R":
        fobj["R_f"] = f"{pert['new'].numerator}/{pert['new'].denominator}"
    elif pert["kind"] == "W":
        fobj["weight_scale"] = pert["new"]
    else:
        raise AssertionError(pert["kind"])
    return c


def sweep(F) -> list[dict]:
    """Deterministic single-value perturbations beyond the 3 Lean-checked tampers."""
    tw = G.tampers(F)[0]
    out = []
    for r in (Fr(1, 5000), Fr(1, 1000), Fr(1, 500), Fr(3, 1000), Fr(7, 2000), Fr(1, 250),
              Fr(9, 2000), Fr(1, 200), Fr(1, 100), Fr(1, 10), Fr(1, 2), Fr(99, 100)):
        out.append({"kind": "R", "old": F["R"], "new": r})
    for w in (10**11, 9 * 10**11, 10**12 - 1, 10**12 + 1, 11 * 10**11, 2 * 10**12, 10**13):
        out.append({"kind": "W", "old": F["W"], "new": w})
    for num, den in ((1, 2), (9, 10), (11, 10), (2, 1)):
        out.append(dict(tw, new=tw["old"] * num // den))
    return out


def main() -> int:
    t0 = time.time()
    ref = load_reference()
    mod = M.build_model()
    cert, cert_sha = M.load_cert()  # full certificate: the reference checks the tree header too
    assert cert_sha == mod["cert_sha256"]
    ok = True
    report: dict = {"certificate_sha256": cert_sha, "frames": []}

    base_ok, base_msg = ref_verdict(ref, cert)
    report["reference_verdict_untampered"] = base_msg
    ok = ok and base_ok

    # ---- A. algebra ---------------------------------------------------------------------------
    alg: dict = {}
    m0 = json.loads(M0_QUOT.read_bytes())
    same_q = int(m0["M"]) == mod["M"] and len(m0["edges"]) == len(mod["edges"])
    for ed, (i, j, dm), q in zip(m0["edges"], mod["edges"], mod["quot"]):
        q_trim = list(q)
        while q_trim and q_trim[-1] == 0:
            q_trim.pop()
        same_q = same_q and (ed["i"], ed["j"], ed["kind"] == 2) == (i, j, dm)
        same_q = same_q and q_trim == [int(x) for x in ed["Q_lo_to_hi"]]
    alg["A1_quotients_equal_M0"] = same_q
    alg["A1_edge_identities_hold"] = all(
        edge_check(mod, i, j, dm, q) for (i, j, dm), q in zip(mod["edges"], mod["quot"]))
    ok = ok and same_q and alg["A1_edge_identities_hold"]

    ref_q = ref_rur_chain(ref, mod)
    Q0 = mod["Q0"]
    a2 = True
    wmax_ref = Fr(0)
    wmax_lean = Fr(0)
    for k, (rx, ry) in ref_q.items():
        lx, ly = mod["enc"]["q0Iv"][k]
        for r_iv, l_iv, box in ((rx, lx, Q0[k][0]), (ry, ly, Q0[k][1])):
            a2 = a2 and box[0] <= r_iv[0] and r_iv[1] <= box[1]
            a2 = a2 and box[0] <= l_iv[0] and l_iv[1] <= box[1]
            a2 = a2 and max(r_iv[0], l_iv[0]) <= min(r_iv[1], l_iv[1])
            wmax_ref = max(wmax_ref, r_iv[1] - r_iv[0])
            wmax_lean = max(wmax_lean, l_iv[1] - l_iv[0])
    alg["A2_both_chains_inside_Q0sym_and_intersect"] = a2
    alg["A2_max_width_reference_chain"] = f"{float(wmax_ref):.3e}"
    alg["A2_max_width_lean_chain"] = f"{float(wmax_lean):.3e}"
    ok = ok and a2

    tv = 2  # a vertex with a nonzero NX polynomial (vertex 1 is the base vertex, NX_1 = 0)
    c2 = cert_copy(cert)
    coeffs = c2["core_algebra"]["kronecker_rur_witness"]["nx_polys"][tv]
    c0 = Fr(coeffs[0]) + 1
    coeffs[0] = c0.numerator if c0.denominator == 1 else f"{c0.numerator}/{c0.denominator}"
    r_ok, r_msg = ref_verdict(ref, c2)
    nx2 = [list(p) for p in mod["nx"]]
    nx2[tv][0] += mod["M"]
    lean_rej = [not edge_check(mod, i, j, dm, q, nx=nx2)
                for (i, j, dm), q in zip(mod["edges"], mod["quot"]) if tv in (i, j)]
    alg["A3_rur_coefficient_tamper"] = {
        "perturbation": f"nx_polys[{tv}][0] += 1", "reference": r_msg,
        f"lean_identities_of_edges_at_vertex_{tv}_rejected": f"{sum(lean_rej)}/{len(lean_rej)}"}
    ok = ok and (not r_ok) and all(lean_rej)
    tq, tk = G.algebra_tampers(mod)
    alg["A3_lean_checked_algebra_tampers"] = {
        "quotient": {"edge": list(tq["edge"]), "rejected": not edge_check(mod, *tq["edge"], tq["quot"])},
        "kind": {"edge": list(tk["edge"]), "rejected": not edge_check(mod, *tk["edge"], tk["quot"])},
    }
    ok = ok and all(v["rejected"] for v in alg["A3_lean_checked_algebra_tampers"].values())

    cart13, Q0_sym = ref_eisenstein(ref, mod)
    zlo = mod["brackets"]["cert"][0]
    tlo = mod["brackets"]["tight"][0]
    active = {(u, v) for u, v, _ in mod["edges"]}
    a4 = True
    n_inactive = 0
    lo_min = None
    hi_max = None
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) in active:
                continue
            n_inactive += 1
            d2 = (cart13[i][0] - cart13[j][0]).square() + (cart13[i][1] - cart13[j][1]).square()
            l_lo, l_hi = mod["enc"]["d2Iv"][(i, j)]
            a4 = a4 and d2.lo > 1 and d2.hi < zlo          # the reference's test
            a4 = a4 and l_lo > 1 and l_hi < tlo            # the Lean test (`pairs13`)
            a4 = a4 and max(d2.lo, l_lo) <= min(d2.hi, l_hi)
            lo_min = l_lo if lo_min is None else min(lo_min, l_lo)
            hi_max = l_hi if hi_max is None else max(hi_max, l_hi)
    alg["A4_inactive_pairs"] = n_inactive
    alg["A4_both_tests_pass_and_intervals_intersect"] = a4
    alg["A4_min_d2_lo"] = f"{float(lo_min):.10f}"
    alg["A4_max_d2_hi"] = f"{float(hi_max):.10f}"
    ok = ok and a4 and n_inactive == 53
    report["algebra"] = alg
    print(f"algebra: quotients=M0 {same_q}; chains in Q0sym {a2}; "
          f"widths ref/lean {alg['A2_max_width_reference_chain']}/{alg['A2_max_width_lean_chain']}; "
          f"RUR tamper: reference '{r_msg[:60]}', Lean identities rejected {sum(lean_rej)}/{len(lean_rej)}; "
          f"inactive pairs {n_inactive} ok {a4}")

    # ---- B. Lock 4 ----------------------------------------------------------------------------
    hdr = ref.verify_header_and_frames(cert) if base_ok else None
    Qref = []
    for fi, (af, bf) in enumerate(mod["diam_edges"]):
        Qf = ref.propagate_frame_quadratic_from_frame0(Q0_sym, fi, af, bf)
        Qref.append([((x.lo, x.hi), (y.lo, y.hi)) for x, y in Qf])

    for F in mod["frames"]:
        fi = F["id"]
        entry: dict = {"frame": fi, "anchor": [F["a"], F["b"]]}

        # (B2) enclosure identity, all vertices, and the verifier's own tilde_q (moving vertices)
        enc_same = [tuple(map(tuple, box)) for box in F["Q"]] == [tuple(map(tuple, box)) for box in Qref[fi]]
        tq0 = hdr["frames"][fi]["tilde_q"][0][0]
        tq_same = len(tq0) == len(F["moving"]) and all(
            (F["Q"][v][0][0], F["Q"][v][0][1], F["Q"][v][1][0], F["Q"][v][1][1]) == tuple(tq0[k])
            for k, v in enumerate(F["moving"]))
        entry["enclosure_equals_reference_rerun_all_vertices"] = enc_same
        entry["enclosure_equals_verifier_tilde_q_moving_vertices"] = tq_same
        ok = ok and enc_same and tq_same

        # (B3) exact values, all 44 directions
        rows = cert["local_frames"][fi]["weights"]
        ref_vals = ref_lock4_values(ref, F, rows)
        vals_same = True
        worst = Fr(0)
        for pos, m in enumerate(F["moving"]):
            for ax in (0, 1):
                for sg in (0, 1):
                    E_v, qf_w_sum = ref_vals[4 * pos + 2 * ax + sg]
                    ev, qw, ew = M.lean_dir_values(F, m, ax, sg)
                    lhs, rhs = M.lean_dir_z(F, m, ax, sg)
                    total = E_v + F["R"] * Fr(qf_w_sum, F["W"])
                    worst = max(worst, total)
                    vals_same = vals_same and ev == E_v and qw == qf_w_sum and ew == E_v * F["W"]
                    vals_same = vals_same and Fr(lhs, rhs) == total
        entry["values_equal_reference_all_44_directions"] = vals_same
        entry["max_lhs_over_directions"] = f"{float(worst):.12f}"
        ok = ok and vals_same

        v = (M.lean_check(F), M.lean_check(F, fast=True), M.lean_check_z(F))
        entry["lean_model_verdicts_untampered"] = {"check": v[0], "checkFast": v[1], "Frame31Z.check": v[2]}
        ok = ok and all(v)

        # (B4) the 3 Lean-checked tampers, then the sweep
        def run(perts, expect_reject):
            nonlocal ok
            res = []
            for p in perts:
                r_ok2, r_msg2 = ref_verdict(ref, apply_cert(cert, fi, p))
                F2 = G.apply_model(F, p)
                lv = (M.lean_check(F2), M.lean_check(F2, fast=True), M.lean_check_z(F2))
                agree = all(x == r_ok2 for x in lv)
                if expect_reject:
                    agree = agree and not r_ok2
                ok = ok and agree
                res.append({"perturbation": pert_label(p), "reference": r_msg2,
                            "lean_model_accepts": lv[0] and lv[1] and lv[2], "agree": agree})
            return res

        entry["lean_checked_tampers"] = run(G.tampers(F), True)
        entry["sweep"] = run(sweep(F), False)
        acc = sum(1 for r in entry["sweep"] if r["lean_model_accepts"])
        entry["sweep_accepted"] = acc
        entry["sweep_rejected"] = len(entry["sweep"]) - acc
        report["frames"].append(entry)
        print(f"frame {fi}: enclosure={'same' if enc_same and tq_same else 'DIFF'} "
              f"values={'same' if vals_same else 'DIFF'} "
              f"max={entry['max_lhs_over_directions']} tampers_rejected="
              f"{sum(1 for r in entry['lean_checked_tampers'] if not r['lean_model_accepts'])}/3 "
              f"sweep accept/reject={acc}/{len(entry['sweep']) - acc} "
              f"agree={all(r['agree'] for r in entry['lean_checked_tampers'] + entry['sweep'])}")

    report["all_agree"] = ok
    out = HERE / "results" / "n13_lock4_diff.json"
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{'PASS' if ok else 'FAIL'}: wrote {out.relative_to(REPO)} in {time.time() - t0:.1f}s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
