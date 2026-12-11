#!/usr/bin/env python3
"""widths.py -- operand-width table (ISA.md section 10) derived from the ACTUAL certificates.

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/widths.py [--timeout 600]

Two independent sources per size:
  (a) a direct scan of the certificate JSON (raw signed values, before any compilation);
  (b) the field maxima the independent emulator observed while decoding every word of the
      compiled program (results/n<N>_emulate.json), when present.
Every field is compared with its ISA field width; the gate is "max < 2^width" (for the cone
normal: |h| < 2^21, the offset).  Writes results/operand_widths.json.
"""
from __future__ import annotations

import argparse
import gzip
import json
import signal
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent

# ISA field widths (ISA.md section 3)
W_K, W_CUT, W_FW, W_CODE, W_IDX, W_PT, W_H_OFF, W_F, W_PI, W_WORD = 32, 32, 32, 9, 4, 4, 21, 3, 4, 60


def scan(n: int) -> dict:
    with gzip.open(REPO / "proofs" / f"n{n}_exact" / f"n{n}_certificate.json.gz") as f:
        cert = json.loads(f.read())
    gt = cert["global_tree"]
    U = gt["grid_U"]
    S = 2 * U
    mx = {"abs_cut": 0, "cut_shifted": 0, "cut_shifted_min": None, "split_idx": 0, "farkas_w": 0,
          "farkas_code": 0, "farkas_terms": 0, "cone_abs_h": 0, "local_frame": 0, "local_pi": 0,
          "root_index": 0, "depth": 0}
    cnt = {"I": 0, "C": 0, "F": 0, "L": 0, "S": 0, "farkas_terms_total": 0}
    for key, root in gt["nontrivial"].items():
        mx["root_index"] = max(mx["root_index"], int(key))
        st = [(root, 0)]
        while st:
            nd, d = st.pop()
            if d > mx["depth"]:
                mx["depth"] = d
            if nd == 0:
                cnt["I"] += 1
                continue
            h = nd[0]
            if h == "C":
                cnt["C"] += 1
                mx["cone_abs_h"] = max(mx["cone_abs_h"], abs(nd[2]), abs(nd[3]))
            elif h == "F":
                cnt["F"] += 1
                cnt["farkas_terms_total"] += len(nd[1])
                mx["farkas_terms"] = max(mx["farkas_terms"], len(nd[1]))
                for code, w in nd[1]:
                    mx["farkas_code"] = max(mx["farkas_code"], code)
                    mx["farkas_w"] = max(mx["farkas_w"], w)
            elif h == "L":
                cnt["L"] += 1
                mx["local_frame"] = max(mx["local_frame"], nd[1][0])
                mx["local_pi"] = max(mx["local_pi"], max(nd[2]))
            else:
                cnt["S"] += 1
                mx["split_idx"] = max(mx["split_idx"], h)
                mx["abs_cut"] = max(mx["abs_cut"], abs(nd[2]))
                c = nd[2] + S
                mx["cut_shifted"] = max(mx["cut_shifted"], c)
                if mx["cut_shifted_min"] is None or c < mx["cut_shifted_min"]:
                    mx["cut_shifted_min"] = c
                st.append((nd[4], d + 1))
                st.append((nd[3], d + 1))
    return {"U": U, "S": S, "max": mx, "counts": cnt}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args()
    signal.alarm(args.timeout)
    out = {"schema": "erdos103_n10_12_13_operand_widths_v1", "sizes": {}}
    ok_all = True
    for n in (12, 10, 13):
        sc = scan(n)
        U, S, mx = sc["U"], sc["S"], sc["max"]
        emu_path = HERE / "results" / f"n{n}_emulate.json"
        emu = json.loads(emu_path.read_text()) if emu_path.exists() else None
        fm = emu["field_maxima"] if emu else {}
        k = n - 2
        rows = []

        def row(name, cert_max, emu_max, width, limit=None, note=""):
            nonlocal ok_all
            vals = [v for v in (cert_max, emu_max) if v is not None]
            m = max(vals)
            lim = limit if limit is not None else (1 << width)
            ok = m < lim
            ok_all &= ok
            rows.append({"field": name, "certificate_scan_max": cert_max, "emulator_max": emu_max,
                         "max_bits": m.bit_length(), "field_bits": width,
                         "margin_bits": width - m.bit_length(), "within_field": ok, "note": note})

        row("NARROW.k (witness)", None, fm.get("narrow_k"), W_K, note="k <= U always")
        row("SPLIT.cut (shifted)", mx["cut_shifted"], fm.get("split_cut"), W_CUT,
            note=f"raw |cut| max {mx['abs_cut']} ({mx['abs_cut'].bit_length()} bits)")
        row("SPLIT.idx", mx["split_idx"], None, W_IDX)
        row("point index i, j", n - 1, None, W_PT, note="n - 1")
        row("FTERM.w", mx["farkas_w"], fm.get("farkas_w"), W_FW)
        row("FTERM.code", mx["farkas_code"], fm.get("farkas_code"), W_CODE,
            note=f"structural max 2(n^2-1)+1 = {2 * (n * n - 1) + 1}")
        row("CONE |hx|,|hy|", mx["cone_abs_h"], fm.get("cone_abs_h"), W_H_OFF,
            note="stored as h + 2^21 in 22 bits")
        row("LOCAL.f", mx["local_frame"], None, W_F)
        row("LOCAL.pi entry", mx["local_pi"], None, W_PI, note=f"k = {k} slots, 8 + 4k = {8 + 4 * k} bits")
        row("coordinate (shifted)", 3 * U, fm.get("key_coord_max"), 32, note="state/keys; bound 3U")
        # derived kernel magnitudes (Nat, informational)
        kmax = fm.get("narrow_k", U)
        derived = {
            "U2_bits": (U * U).bit_length(),
            "k2_plus_gap2_bound_bits": (kmax * kmax + (2 * U) * (2 * U)).bit_length(),
            "farkas_accumulator_bound_bits": (mx["farkas_terms"] * mx["farkas_w"] * 4 * 3 * U).bit_length(),
            "cone_dot_bound_bits": (2 * mx["cone_abs_h"] * 2 * U).bit_length(),
            "word_bits": W_WORD,
        }
        out["sizes"][str(n)] = {"U": U, "shift_S": S, "rows": rows, "derived": derived,
                                "certificate_counts": sc["counts"],
                                "certificate_max_depth": mx["depth"],
                                "max_nontrivial_root_index": mx["root_index"],
                                "max_farkas_terms": mx["farkas_terms"],
                                "emulator_summary_present": emu is not None}
    out["all_within_field"] = ok_all
    (HERE / "results" / "operand_widths.json").write_text(json.dumps(out, indent=1) + "\n")
    for n, d in out["sizes"].items():
        print(f"n={n} U={d['U']}")
        for r in d["rows"]:
            print(f"   {r['field']:24s} cert={r['certificate_scan_max']} emu={r['emulator_max']} "
                  f"bits={r['max_bits']}/{r['field_bits']} margin={r['margin_bits']} ok={r['within_field']}")
        print("   derived", d["derived"])
    print("ALL WITHIN FIELD:", ok_all)
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
