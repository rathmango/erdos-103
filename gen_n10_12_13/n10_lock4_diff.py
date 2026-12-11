#!/usr/bin/env python3
"""n10_lock4_diff.py -- differential check of the n = 10 data of `N10Cert` against the reference
verifier `gpu_certified/phase1/verify_exact_cert.py` (Milestone M4a).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/n10_lock4_diff.py

Stdlib only, exact ints / Fractions only; the frozen certificate, the frozen reference verifier
and M0's `results/rur_quotients_n10.json` are read, never written.

A. ALGEBRA (reference lines 654-748, `verify_kronecker_rur_witness`)
(A1) The quotient witnesses emitted into Lean (`rurEdges10`) equal M0's
     `results/rur_quotients_n10.json`, edge by edge.
(A2) The reference's own interval chain on the tight bracket (its `p_eval_box`, `RatBox`,
     `sqrt_outward`, lines 704-742) is re-run; its frame-0 intervals and the Lean chain's
     (`q0Iv10`, transcribed in `n10_model.py`) both lie in the Krawczyk box and intersect
     (they are not identical: the Lean chain encloses the unreduced `S_M` instead of the
     reduced `S_num`; both are outward enclosures of the same exact point).
(A3) A perturbed RUR coefficient is rejected by the reference and by the Lean identity test
     (transcribed `rurEdgeCheck`); the 2 Lean-checked algebra tampers (`N10Cert/Tamper.lean`:
     one quotient coefficient, one edge kind) are rejected by the transcribed test.

B. LOCK 4 (reference lines 1116-1204), for each of the 5 frames:
(B1) REFERENCE VERDICT of `verify_header_and_frames` on the certificate and on tampered copies.
(B2) ENCLOSURE. The reference's `Q_frames[f]` (Krawczyk box, `propagate_frame_quadratic_
     from_frame0`) equals the enclosure emitted into Lean (`Qz10_f / D`), endpoint by endpoint,
     for all 10 vertices.
(B3) VALUES. A line-by-line re-run of the reference Lock 4 loop (with the reference's own
     `RatBox`) yields `E_v` and `qf_w_sum` for each of the 32 directions; they are compared
     *exactly* with the quantities of the Lean checks transcribed in `n10_model.py`:
     `EvQ = E_v`, `qwSum = qf_w_sum`, `EWQ = W * E_v`, and the integer inequality `lhs < rhs`
     of `Frame31Z.dirCheck` with `lhs / rhs = E_v + R_f * qf_w_sum / W`.
(B4) VERDICTS UNDER PERTURBATION. For the 3 tampers per frame that are also checked in Lean
     (`N10Cert/TamperData.lean`, `N10Cert/Tamper.lean`) and for a deterministic sweep of further
     single-value perturbations (R_f, weight_scale, one weight), the reference verdict equals
     the verdict of each transcribed Lean check (`Frame31.check`, `Frame31.checkFast`,
     `Frame31Z.check`). The sweep contains accepted and rejected cases.

Writes results/n10_lock4_diff.json; exit status 0 iff every comparison agrees.
"""
from __future__ import annotations

import copy
import importlib.util
import json
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import n10_model as M  # noqa: E402
import gen_n10_lean as G  # noqa: E402

REF_PATH = REPO / "gpu_certified" / "phase1" / "verify_exact_cert.py"
M0_QUOT = HERE / "results" / "rur_quotients_n10.json"


def load_reference():
    spec = importlib.util.spec_from_file_location("verify_exact_cert_ref", REF_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["verify_exact_cert_ref"] = mod
    spec.loader.exec_module(mod)
    return mod


def ref_verdict(ref, cert) -> tuple[bool, str]:
    """Reference verdict of header + Lock 4 on a (possibly tampered) certificate."""
    try:
        ref.verify_header_and_frames(cert)
        return True, "ACCEPT"
    except ref.VerifyError as exc:  # raised by the reference `check`
        return False, str(exc)


def ref_q_frames(ref, mod):
    """The reference's `Q_frames` for n = 10 (lines 980-990), as lists of ((xlo, xhi), (ylo, yhi))."""
    core = mod["cert"]["core_algebra"]
    diam = mod["diam_edges"]
    active = {(u, v, 2 if d else 1) for u, v, d in mod["edges"]}
    Q0_pts, u_box = ref.verify_frame0_cartesian_krawczyk(
        core["frame0_krawczyk"], 10, diam[0], active, ref.R(1, 10**35))
    out = []
    for fi, (af, bf) in enumerate(diam):
        Qf = ref.propagate_frame_quadratic_from_frame0(Q0_pts, fi, af, bf)
        out.append([((x.lo, x.hi), (y.lo, y.hi)) for x, y in Qf])
    return out, Q0_pts, u_box


def ref_rur_chain(ref, mod):
    """Re-run of the reference's RUR interval chain (lines 664-735); returns the frame-0
    intervals `(qx, qy)` of the moving vertices as pairs of pairs."""
    R, RatBox = ref.R, ref.RatBox
    rur = mod["cert"]["core_algebra"]["kronecker_rur_witness"]
    n = M.N
    P_rat = ref.p_trim([R(c) for c in mod["P"]])
    dP_rat = ref.p_trim([R(i * c) for i, c in enumerate(mod["P"])][1:])
    dP2_rat = ref.p_rem(ref.p_mul(dP_rat, dP_rat), P_rat)
    ref_v, base_v = mod["ref_v"], mod["base_v"]
    zt_box = RatBox(*mod["brackets"]["tight"])
    NX = [ref.p_trim([R(c) for c in p]) for p in rur["nx_polys"]]
    NY = [ref.p_trim([R(c) for c in p]) for p in rur["ny_polys"]]
    dnx_ref = ref.p_rem(ref.p_add(NX[ref_v], NX[base_v], -1), P_rat)
    tgt_ref = ref.p_rem(ref.p_mul([R(0), R(1)], dP2_rat), P_rat)  # reference edge is a diameter
    S_num = ref.p_rem(ref.p_add(tgt_ref, ref.p_mul(dnx_ref, dnx_ref), -1), P_rat)
    dp_iv = ref.p_eval_box(dP_rat, zt_box)
    assert dp_iv.lo > 0
    snum_iv = ref.p_eval_box(S_num, zt_box)
    assert snum_iv.lo > 0
    y_ref_iv = snum_iv.sqrt_outward() / dp_iv
    cart = [(ref.p_eval_box(NX[i], zt_box) / dp_iv, (ref.p_eval_box(NY[i], zt_box) / dp_iv) * y_ref_iv)
            for i in range(n)]
    a0, b0 = mod["diam_edges"][0]
    vx = cart[b0][0] - cart[a0][0]
    vy = cart[b0][1] - cart[a0][1]
    out = {}
    for k in range(n):
        if k in (a0, b0):
            continue
        dx = cart[k][0] - cart[a0][0]
        dy = cart[k][1] - cart[a0][1]
        qx = (dx * vx + dy * vy) / zt_box
        qy = (dy * vx - dx * vy) / zt_box
        out[k] = ((qx.lo, qx.hi), (qy.lo, qy.hi))
    return out


def ref_lock4_values(ref, F, w_arr):
    """Line-by-line re-run of the reference Lock 4 loop for one frame.

    `F["Q"]` is the frame enclosure (list over all vertices of ((xlo, xhi), (ylo, yhi)));
    `w_arr` are the certificate weight rows. Returns `[(E_v, qf_w_sum)]` per direction.
    Mirrors verify_exact_cert.py, "Lock 4" block (edge list, col_inc, lo_acc/hi_acc, max_abs).
    """
    R, RatBox = ref.R, ref.RatBox
    a, b = F["a"], F["b"]
    n = F["n"]
    k_free = n - 2
    unit_edges = [(u, v) for u, v, d in F["edges"] if not d]
    diam_edges_wo = [(u, v) for u, v, d in F["edges"] if d]
    Qf = [(RatBox(x[0], x[1]), RatBox(y[0], y[1])) for x, y in F["Q"]]
    expected_mov = [i for i in range(n) if i not in (a, b)]
    w_scale = F["W"]

    edges = []
    for ei, ej in unit_edges:
        ia = ei in (a, b)
        ja_anc = ej in (a, b)
        assert not (ia and ja_anc)
        qf = 2 if (ia or ja_anc) else 8
        edges.append((ei, ej, qf, RatBox(-2) * (Qf[ei][0] - Qf[ej][0]), RatBox(-2) * (Qf[ei][1] - Qf[ej][1])))
    for ei, ej in diam_edges_wo:
        edges.append((ei, ej, 0, RatBox(2) * (Qf[ei][0] - Qf[ej][0]), RatBox(2) * (Qf[ei][1] - Qf[ej][1])))

    dim = 2 * k_free
    assert len(w_arr) == 2 * dim
    inv_ws_box = RatBox(R(1, w_scale))
    col_inc = [[] for _ in range(dim)]
    mpos = {v: idx for idx, v in enumerate(expected_mov)}
    for e_idx, (ei, ej, _qf, ax_iv, ay_iv) in enumerate(edges):
        if ei in mpos:
            pi = 2 * mpos[ei]
            col_inc[pi].append((e_idx, 1, ax_iv))
            col_inc[pi + 1].append((e_idx, 1, ay_iv))
        if ej in mpos:
            pj = 2 * mpos[ej]
            col_inc[pj].append((e_idx, -1, ax_iv))
            col_inc[pj + 1].append((e_idx, -1, ay_iv))

    out = []
    for dir_k, w_row in enumerate(w_arr):
        assert len(w_row) == len(edges) and all(wv >= 0 for wv in w_row)
        qf_w_sum = sum(wv * edges[e_idx][2] for e_idx, wv in enumerate(w_row) if wv)
        E_v = R(0)
        t_col = dir_k // 2
        t_val = R(1) if (dir_k % 2 == 0) else R(-1)
        for col in range(dim):
            lo_acc = R(0)
            hi_acc = R(0)
            for e_idx, sgn_inc, a_iv in col_inc[col]:
                wv = w_row[e_idx]
                if wv == 0:
                    continue
                sw = wv if sgn_inc > 0 else -wv
                if sw > 0:
                    lo_acc += sw * a_iv.lo
                    hi_acc += sw * a_iv.hi
                else:
                    lo_acc += sw * a_iv.hi
                    hi_acc += sw * a_iv.lo
            sum_wA = RatBox(lo_acc, hi_acc) * inv_ws_box
            r_vm = (RatBox(t_val) - sum_wA) if col == t_col else (-sum_wA)
            E_v += r_vm.max_abs()
        out.append((E_v, qf_w_sum))
    return out


def apply_cert(cert, fi, pert):
    c = copy.deepcopy(cert)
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


def apply_model(F, pert):
    G2 = dict(F)
    if pert["kind"] == "weight":
        wt = [list(r) for r in F["wt"]]
        wt[pert["table_row"]][pert["idx"]] = pert["new"]
        G2["wt"] = wt
    elif pert["kind"] == "R":
        G2["R"] = pert["new"]
    elif pert["kind"] == "W":
        G2["W"] = pert["new"]
    return G2


def sweep(F) -> list[dict]:
    """Deterministic single-value perturbations beyond the 3 Lean-checked tampers."""
    tw = G.tampers(F)[0]
    out = []
    for r in (Fr(1, 5000), Fr(1, 1000), Fr(1, 400), Fr(3, 1000), Fr(7, 2000), Fr(1, 250),
              Fr(9, 2000), Fr(1, 200), Fr(1, 100), Fr(1, 10), Fr(1, 2), Fr(99, 100)):
        out.append({"kind": "R", "old": F["R"], "new": r})
    for w in (10**11, 9 * 10**11, 10**12 - 1, 10**12 + 1, 11 * 10**11, 2 * 10**12, 10**13):
        out.append({"kind": "W", "old": F["W"], "new": w})
    for num, den in ((1, 2), (9, 10), (11, 10), (2, 1)):
        out.append(dict(tw, new=tw["old"] * num // den))
    return out


def pert_label(p) -> str:
    if p["kind"] == "weight":
        return f"weights[{p['cert_row']}][{p['idx']}]: {p['old']} -> {p['new']}"
    if p["kind"] == "R":
        return f"R_f: {p['old']} -> {p['new']}"
    return f"weight_scale: {p['old']} -> {p['new']}"


def edge_check(mod, i, j, diam, q, nx=None) -> bool:
    """Transcription of the Lean `edgeCheck10` / `rurEdgeCheck`."""
    nx = mod["nx"] if nx is None else nx
    ny = mod["ny"]
    dx, dy = M.p_sub(nx[i], nx[j]), M.p_sub(ny[i], ny[j])
    lhs = M.p_add(M.p_mul(mod["A2"], M.p_mul(dx, dx)), M.p_mul(mod["SM"], M.p_mul(dy, dy)))
    rhs = M.p_add(([0] + mod["A4"]) if diam else mod["A4"], M.p_mul(q, mod["P"]))
    return M.p_eq_check(lhs, rhs)


def main() -> int:
    t0 = time.time()
    ref = load_reference()
    mod = M.build_model()
    cert = mod["cert"]
    ok = True
    report: dict = {"certificate_sha256": mod["cert_sha256"], "frames": []}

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
    alg["A2_both_chains_inside_krawczyk_box_and_intersect"] = a2
    alg["A2_max_width_reference_chain"] = f"{float(wmax_ref):.3e}"
    alg["A2_max_width_lean_chain"] = f"{float(wmax_lean):.3e}"
    ok = ok and a2

    c2 = copy.deepcopy(cert)
    coeffs = c2["core_algebra"]["kronecker_rur_witness"]["nx_polys"][1]
    c0 = Fr(coeffs[0]) + 1
    coeffs[0] = str(c0.numerator) if c0.denominator == 1 else f"{c0.numerator}/{c0.denominator}"
    r_ok, r_msg = ref_verdict(ref, c2)
    nx2 = [list(p) for p in mod["nx"]]
    nx2[1][0] += mod["M"]
    lean_rej = [not edge_check(mod, i, j, dm, q, nx=nx2)
                for (i, j, dm), q in zip(mod["edges"], mod["quot"]) if 1 in (i, j)]
    alg["A3_rur_coefficient_tamper"] = {
        "perturbation": "nx_polys[1][0] += 1", "reference": r_msg,
        "lean_identities_of_edges_at_vertex_1_rejected": f"{sum(lean_rej)}/{len(lean_rej)}"}
    ok = ok and (not r_ok) and all(lean_rej)
    tq, tk = G.algebra_tampers(mod)
    alg["A3_lean_checked_algebra_tampers"] = {
        "quotient": {"edge": list(tq["edge"]), "rejected": not edge_check(mod, *tq["edge"], tq["quot"])},
        "kind": {"edge": list(tk["edge"]), "rejected": not edge_check(mod, *tk["edge"], tk["quot"])},
    }
    ok = ok and all(v["rejected"] for v in alg["A3_lean_checked_algebra_tampers"].values())
    report["algebra"] = alg
    print(f"algebra: quotients=M0 {same_q}; chains in box {a2}; "
          f"widths ref/lean {alg['A2_max_width_reference_chain']}/{alg['A2_max_width_lean_chain']}; "
          f"RUR tamper: reference '{r_msg[:60]}', Lean identities rejected "
          f"{alg['A3_rur_coefficient_tamper']['lean_identities_of_edges_at_vertex_1_rejected']}")

    # ---- B. Lock 4 ----------------------------------------------------------------------------
    hdr = ref.verify_header_and_frames(cert) if base_ok else None
    Qref, _Q0_pts, u_box = ref_q_frames(ref, mod)
    report["u_hi_equals_reference"] = u_box.hi == mod["u_hi"]
    ok = ok and report["u_hi_equals_reference"]

    for F in mod["frames"]:
        fi = F["id"]
        entry: dict = {"frame": fi, "anchor": [F["a"], F["b"]]}

        # (B2) enclosure identity, all vertices (and the verifier's own tilde_q for the moving ones)
        enc_same = [tuple(map(tuple, box)) for box in F["Q"]] == [tuple(map(tuple, box)) for box in Qref[fi]]
        tq0 = hdr["frames"][fi]["tilde_q"][0][0]
        enc_same = enc_same and all(
            (F["Q"][v][0][0], F["Q"][v][0][1], F["Q"][v][1][0], F["Q"][v][1][1]) == tuple(tq0[k])
            for k, v in enumerate(F["moving"]))
        entry["enclosure_equals_reference"] = enc_same
        ok = ok and enc_same

        # (B3) exact values, all 32 directions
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
        entry["values_equal_reference_all_32_directions"] = vals_same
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
                F2 = apply_model(F, p)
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
        print(f"frame {fi}: enclosure={'same' if enc_same else 'DIFF'} values={'same' if vals_same else 'DIFF'} "
              f"max={entry['max_lhs_over_directions']} tampers_rejected="
              f"{sum(1 for r in entry['lean_checked_tampers'] if not r['lean_model_accepts'])}/3 "
              f"sweep accept/reject={acc}/{len(entry['sweep']) - acc} "
              f"agree={all(r['agree'] for r in entry['lean_checked_tampers'] + entry['sweep'])}")

    report["all_agree"] = ok
    out = HERE / "results" / "n10_lock4_diff.json"
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{'PASS' if ok else 'FAIL'}: wrote {out.relative_to(REPO)} in {time.time() - t0:.1f}s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
