#!/usr/bin/env python3
"""n12_lock4_diff.py -- differential check of the n = 12 Lemma 3.1 (Lock 4) data of `N12Cert`
against the reference verifier `gpu_certified/phase1/verify_exact_cert.py` (Milestone M3a).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/n12_lock4_diff.py

Stdlib only, exact ints / Fractions only; the frozen certificate and the frozen reference
verifier are read, never written.

What is compared, for each of the 6 frames:

(1) REFERENCE VERDICT. `verify_header_and_frames` of the reference module is run on the
    certificate (and on tampered copies); its Lock 4 loop accepts or raises
    "Lock 4 interval Lemma 3.1 failed at frame f, dir k".
(2) ENCLOSURE. The reference's enclosure of the moving vertices (`frames[f]["tilde_q"][0][0]`)
    equals the enclosure emitted into Lean (`Qz12_f / D12`), endpoint by endpoint.
(3) VALUES. A line-by-line re-run of the reference Lock 4 loop (using the reference's own
    `RatBox` class) yields `E_v` and `qf_w_sum` for each of the 40 directions; they are
    compared *exactly* with the quantities of the three Lean checks, transcribed in
    `n12_model.py`:  `EvQ = E_v`, `qwSum = qf_w_sum`, `EWQ = W * E_v`, and the integer
    inequality `lhs < rhs` of `Frame31Z.dirCheck` with `lhs / rhs = E_v + R_f * qf_w_sum / W`.
(4) VERDICTS UNDER PERTURBATION. For the 3 tampers per frame that are also checked in Lean
    (`N12Cert/TamperData.lean`, `N12Cert/Tamper.lean`) and for a deterministic sweep of further
    single-value perturbations (R_f, weight_scale, one weight), the reference verdict equals
    the verdict of each transcribed Lean check (`Frame31.check`, `Frame31.checkFast`,
    `Frame31Z.check`). The sweep contains accepted and rejected cases.

Writes results/n12_lock4_diff.json; exit status 0 iff every comparison agrees.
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
import n12_model as M  # noqa: E402
import gen_n12_lean as G  # noqa: E402

REF_PATH = REPO / "gpu_certified" / "phase1" / "verify_exact_cert.py"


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


def ref_lock4_values(ref, F, w_arr):
    """Line-by-line re-run of the reference Lock 4 loop for one frame.

    `F["Q"]` is the frame enclosure (list over all 12 vertices of ((xlo, xhi), (ylo, yhi)));
    `w_arr` are the 40 certificate weight rows. Returns `[(E_v, qf_w_sum)]` per direction.
    Mirrors verify_exact_cert.py, "Lock 4" block (edge list, col_inc, lo_acc/hi_acc, max_abs).
    """
    R, RatBox = ref.R, ref.RatBox
    a, b = F["a"], F["b"]
    n = M.N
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
    for r in (Fr(1, 1000), Fr(1, 200), Fr(3, 250), Fr(1, 75), Fr(7, 500), Fr(29, 2000),
              Fr(3, 200), Fr(1, 10), Fr(1, 2), Fr(99, 100)):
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


def main() -> int:
    t0 = time.time()
    ref = load_reference()
    mod = M.build_model()
    cert = mod["cert"]
    ok = True
    report: dict = {"certificate_sha256": mod["cert_sha256"], "frames": []}

    base_ok, base_msg = ref_verdict(ref, cert)
    hdr = ref.verify_header_and_frames(cert) if base_ok else None
    report["reference_verdict_untampered"] = base_msg
    ok = ok and base_ok

    for F in mod["frames"]:
        fi = F["id"]
        entry: dict = {"frame": fi, "anchor": [F["a"], F["b"]]}

        # (2) enclosure identity for the moving vertices (reference tilde_q[0][0])
        tq = hdr["frames"][fi]["tilde_q"][0][0]
        enc_same = all(
            (F["Q"][v][0][0], F["Q"][v][0][1], F["Q"][v][1][0], F["Q"][v][1][1]) == tuple(tq[k])
            for k, v in enumerate(F["moving"])
        )
        enc_same = enc_same and F["Q"][F["a"]] == ((0, 0), (0, 0)) and F["Q"][F["b"]] == ((1, 1), (0, 0))
        entry["enclosure_equals_reference"] = enc_same
        ok = ok and enc_same

        # (3) exact values, all 40 directions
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
        entry["values_equal_reference_all_40_directions"] = vals_same
        entry["max_lhs_over_directions"] = f"{float(worst):.12f}"
        ok = ok and vals_same

        # verdicts on the untampered frame
        v = (M.lean_check(F), M.lean_check(F, fast=True), M.lean_check_z(F))
        entry["lean_model_verdicts_untampered"] = {"check": v[0], "checkFast": v[1], "Frame31Z.check": v[2]}
        ok = ok and all(v)

        # (4) the 3 Lean-checked tampers, then the sweep
        def run(perts, expect_reject):
            nonlocal ok
            res = []
            for p in perts:
                r_ok, r_msg = ref_verdict(ref, apply_cert(cert, fi, p))
                F2 = apply_model(F, p)
                lv = (M.lean_check(F2), M.lean_check(F2, fast=True), M.lean_check_z(F2))
                agree = all(x == r_ok for x in lv)
                if expect_reject:
                    agree = agree and not r_ok
                ok = ok and agree
                res.append({"perturbation": pert_label(p), "reference": r_msg,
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
    out = HERE / "results" / "n12_lock4_diff.json"
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{'PASS' if ok else 'FAIL'}: wrote {out.relative_to(REPO)} in {time.time() - t0:.1f}s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
