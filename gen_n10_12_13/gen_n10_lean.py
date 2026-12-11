#!/usr/bin/env python3
"""gen_n10_lean.py -- emit the generated Lean data files of the library `N10Cert` (M4a).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/gen_n10_lean.py            # (re)write the files
    python3 -B -I gen_n10_12_13/gen_n10_lean.py --check    # fail unless the files on disk are
                                                           # byte-identical to a fresh emission

Inputs (read-only): proofs/n10_exact/n10_certificate.json.gz and, for the published decimal
brackets, research/seals/009-spec008-n10-12-13-paper-constants.seal.json.
Output (deterministic, byte-for-byte reproducible):
    N10Cert/Data.lean        P10, P10', root brackets, RUR numerators, quotient witnesses, edges,
                             U, L, square-root witnesses, frame-0 Krawczyk box
    N10Cert/FrameData.lean   the 5 local frames: enclosure numerators over a common denominator,
                             active edges, weights, `Frame31Z` values
    N10Cert/TamperData.lean  3 single-value tampers per frame (weight, R_f, weight_scale) and
                             2 tampers of a polynomial edge identity

Stdlib only; exact ints / Fractions only. All content is computed by `n10_model.build_model`.
"""
from __future__ import annotations

import argparse
import hashlib
import sys
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
sys.path.insert(0, str(HERE))
import n10_model as M  # noqa: E402

OUT_DIR = REPO / "N10Cert"
WIDTH = 100
SPLIT_DIGITS = 77  # integers with more decimal digits are written `bigZ hi lo`


def pack(tokens: list[str], indent: str) -> list[str]:
    """Greedy line packing of space-separated tokens."""
    lines: list[str] = []
    cur = indent
    for tok in tokens:
        if cur.strip() and len(cur) + 1 + len(tok) > WIDTH:
            lines.append(cur)
            cur = indent + tok
        else:
            cur = cur + (" " if cur.strip() else "") + tok
    if cur.strip():
        lines.append(cur)
    return lines


def lean_list(items: list[list[str]], indent: str) -> list[str]:
    """A Lean list literal; every item is a token list; items are comma separated."""
    toks: list[str] = []
    for k, it in enumerate(items):
        it = list(it)
        if k == 0:
            it[0] = "[" + it[0]
        if k == len(items) - 1:
            it[-1] = it[-1] + "]"
        else:
            it[-1] = it[-1] + ","
        toks.extend(it)
    if not items:
        toks = ["[]"]
    return pack(toks, indent)


def int_list_tokens(p: list[int]) -> list[str]:
    """Tokens of the Lean literal of a `List ℤ`."""
    if not p:
        return ["[]"]
    toks = [str(c) + "," for c in p]
    toks[0] = "[" + toks[0]
    toks[-1] = toks[-1][:-1] + "]"
    return toks


def q_big(x: Fr) -> list[str]:
    """Rational as `mkRat num den`, returned as tokens that may be broken across lines."""
    num = str(x.numerator) if x.numerator >= 0 else f"({x.numerator})"
    return ["(mkRat", num, f"{x.denominator})"]


def z_tok(v: int) -> str:
    return str(v) if v >= 0 else f"({v})"


def z_big(v: int) -> list[str]:
    """Integer token(s); more than `SPLIT_DIGITS` digits are written `(bigZ hi lo)` with
    `v = hi * 10 ^ 77 + lo`, `hi` and `lo` of the sign of `v`."""
    if len(str(abs(v))) <= SPLIT_DIGITS:
        return [z_tok(v)]
    s = -1 if v < 0 else 1
    hi, lo = divmod(abs(v), 10 ** SPLIT_DIGITS)
    assert s * (hi * 10 ** SPLIT_DIGITS + lo) == v
    return ["(bigZ", z_tok(s * hi), z_tok(s * lo) + ")"]


def box_item(box) -> list[str]:
    (xlo, xhi), (ylo, yhi) = box
    t1, t2, t3, t4 = z_big(xlo), z_big(xhi), z_big(ylo), z_big(yhi)
    t1[0] = "((" + t1[0]
    t1[-1] += ","
    t2[-1] += "),"
    t3[0] = "(" + t3[0]
    t3[-1] += ","
    t4[-1] += "))"
    return t1 + t2 + t3 + t4


def header(title: str, cert_sha: str, extra: list[str]) -> list[str]:
    out = ["/-!", f"# {title}", "",
           "GENERATED FILE — do not edit. Regenerate with",
           "`python3 -B -I gen_n10_12_13/gen_n10_lean.py` (stdlib, exact arithmetic).", "",
           "Source: `proofs/n10_exact/n10_certificate.json.gz`,",
           f"sha256 `{cert_sha}`."]
    if extra:
        out.append("")
        out.extend(extra)
    out.append("-/")
    return out


def def_poly(L: list[str], doc: str, name: str, p: list[int]) -> None:
    L.append(f"/-- {doc} -/")
    L.append(f"def {name} : List ℤ :=")
    L.extend(pack(int_list_tokens(p), "  "))
    L.append("")


def def_rat(L: list[str], doc: str, name: str, x: Fr) -> None:
    L.append(f"/-- {doc} -/")
    L.append(f"def {name} : ℚ :=")
    L.extend(pack(q_big(x), "  "))
    L.append("")


def emit_data(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N101213Core.Lemma31Int", ""]
    L += header("`N10Cert`: algebraic data for `n = 10`", mod["cert_sha256"], [
        "Polynomials are integer coefficient lists, lowest degree first.",
        "",
        "* `P10c` — `core_algebra.minimal_polynomial.coefficients_lo_to_hi` (monic, degree 22);",
        "  `dP10c` — its derivative;",
        "* root brackets: `zCertLo/Hi` (`minimal_polynomial.z_bracket`), `zTightLo/Hi`",
        "  (`kronecker_rur_witness.z_tight_bracket`), and the decimal brackets of seal 009",
        "  (`zSealLo/Hi` = `z_lo, z_hi`; `zSeal30Lo/Hi` = `z_exact30_*`; `zSeal12Lo/Hi` =",
        "  `z_exact12_*`); the published bracket `[7.71, 7.72]` is written out in `Root.lean`;",
        "* `M10` — lcm of the denominators of the RUR numerators; `nx10c`, `ny10c` — the integer",
        "  polynomials `M10 · NX_i`, `M10 · NY_i` (`kronecker_rur_witness.nx_polys / ny_polys`);",
        "* `A2c10 = M10² P10'²`, `A4c10 = M10⁴ P10'⁴`, `SM10c = z · A2c10 − (nx_2 − nx_0)²`",
        "  (reference vertex 2, base vertex 0, reference edge `(0, 2)` a diameter edge);",
        "* `unitEdges10`, `diamEdges10` — `core_algebra.unit_edges`, `core_algebra.diam_edges`;",
        "* `rurEdges10` — for each of the 18 active edges `(i, j, diam)` the integer quotient",
        "  witness `Q` of `A2c10 (nx_i − nx_j)² + SM10c (ny_i − ny_j)² = z^[diam] A4c10 + Q · P10c`",
        "  (recomputed by exact division; equal to M0's `results/rur_quotients_n10.json`);",
        "* `U10 = 2 ^ 25`, `L10` — grid scale and integer cutoff (`core_algebra.L_n`);",
        "* `sqrtLo10`, `sqrtHi10` — rational witnesses enclosing `√S_M(z10)` (denominator",
        "  `2 ^ 245`, computed by integer square roots from the interval enclosure of `S_M`);",
        "* `D0c10`, `Q0z10` — the frame-0 Krawczyk box `core_algebra.frame0_krawczyk` (centre ±",
        "  radius `10⁻³⁶`; anchors exact) as integer numerators `((x_lo, x_hi), (y_lo, y_hi))`",
        "  over the common denominator `D0c10`; used as enclosure data only;",
        "* `uHi10` — upper end of the Krawczyk interval of `u = 1 / z` (`1 / uHi10 = zCertLo`).",
    ])
    L += ["", "@[expose] public section", "", "namespace N10Cert", ""]
    def_poly(L, "The minimal polynomial `P10` (monic, degree 22).", "P10c", mod["P"])
    def_poly(L, "The derivative `P10'`.", "dP10c", mod["dP"])
    br = mod["brackets"]
    def_rat(L, "Lower end of the certificate's `z_bracket`.", "zCertLo", br["cert"][0])
    def_rat(L, "Upper end of the certificate's `z_bracket`.", "zCertHi", br["cert"][1])
    def_rat(L, "Lower end of the certificate's `z_tight_bracket`.", "zTightLo", br["tight"][0])
    def_rat(L, "Upper end of the certificate's `z_tight_bracket`.", "zTightHi", br["tight"][1])
    def_rat(L, "Seal 009 `constants.n10.z_lo`.", "zSealLo", br["seal_lohi"][0])
    def_rat(L, "Seal 009 `constants.n10.z_hi`.", "zSealHi", br["seal_lohi"][1])
    def_rat(L, "Seal 009 `constants.n10.z_exact30_lo`.", "zSeal30Lo", br["seal_exact30"][0])
    def_rat(L, "Seal 009 `constants.n10.z_exact30_hi`.", "zSeal30Hi", br["seal_exact30"][1])
    def_rat(L, "Seal 009 `constants.n10.z_exact12_lo`.", "zSeal12Lo", br["seal_exact12"][0])
    def_rat(L, "Seal 009 `constants.n10.z_exact12_hi`.", "zSeal12Hi", br["seal_exact12"][1])
    L.append("/-- Common denominator of the RUR numerators. -/")
    L.append(f"def M10 : ℤ := {mod['M']}")
    L.append("")
    L.append("/-- `M10 · NX_i`, `i = 0, …, 9`. -/")
    L.append("def nx10c : List (List ℤ) :=")
    L += lean_list([int_list_tokens(p) for p in mod["nx"]], "  ")
    L.append("")
    L.append("/-- `M10 · NY_i`, `i = 0, …, 9`. -/")
    L.append("def ny10c : List (List ℤ) :=")
    L += lean_list([int_list_tokens(p) for p in mod["ny"]], "  ")
    L.append("")
    def_poly(L, "`M10² · P10'²`.", "A2c10", mod["A2"])
    def_poly(L, "`M10⁴ · P10'⁴`.", "A4c10", mod["A4"])
    def_poly(L, "`S_M = z · M10² P10'² − (nx_2 − nx_0)²`.", "SM10c", mod["SM"])
    L.append("/-- The 13 unit edges. -/")
    L.append("def unitEdges10 : List (Fin 10 × Fin 10) :=")
    L += lean_list([[f"({u},", f"{v})"] for u, v in mod["unit_edges"]], "  ")
    L.append("")
    L.append("/-- The 5 diameter edges; diameter edge `f` is the anchor pair of local frame `f`. -/")
    L.append("def diamEdges10 : List (Fin 10 × Fin 10) :=")
    L += lean_list([[f"({u},", f"{v})"] for u, v in mod["diam_edges"]], "  ")
    L.append("")
    L.append("/-- Active edges `(i, j, diam)` with their quotient witnesses. -/")
    L.append("def rurEdges10 : List ((Fin 10 × Fin 10 × Bool) × List ℤ) :=")
    items = []
    for (i, j, diam), q in zip(mod["edges"], mod["quot"]):
        toks = int_list_tokens(q)
        toks[-1] += ")"
        items.append([f"(({i},", f"{j},", f"{'true' if diam else 'false'}),"] + toks)
    L += lean_list(items, "  ")
    L.append("")
    L.append("/-- Grid scale `U = 2 ^ 25`. -/")
    L.append(f"def U10 : Int := {M.U10}")
    L.append("")
    L.append("/-- Integer cutoff `L = ⌊U² / z⌋`. -/")
    L.append(f"def L10 : Int := {M.L10}")
    L.append("")
    enc = mod["enc"]
    def_rat(L, "Lower rational witness for `√S_M(z10)`.", "sqrtLo10", enc["sqrt_lo"])
    def_rat(L, "Upper rational witness for `√S_M(z10)`.", "sqrtHi10", enc["sqrt_hi"])
    L.append("/-- Common denominator of the frame-0 Krawczyk box. -/")
    L.append("def D0c10 : ℕ :=")
    L += pack([str(mod["D0"])], "  ")
    L.append("")
    L.append("/-- Numerators of the frame-0 Krawczyk box over `D0c10`. -/")
    L.append("def Q0z10 : List ((Int × Int) × (Int × Int)) :=")
    L += lean_list([box_item(b) for b in mod["Q0z"]], "  ")
    L.append("")
    def_rat(L, "Upper end of the Krawczyk interval of `u = 1 / z`.", "uHi10", mod["u_hi"])
    L += ["end N10Cert", ""]
    return "\n".join(L)


def emit_frames(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N10Cert.Data", ""]
    L += header("`N10Cert`: the 5 local frames for `n = 10`", mod["cert_sha256"], [
        "For frame `f` (anchor pair = diameter edge `f`):",
        "",
        "* `Qz10_f` — integer numerators `((x_lo, x_hi), (y_lo, y_hi))` of the rational enclosure",
        "  `Q_f` of every vertex: frame 0 is the Krawczyk box `Q0z10` over `D0c10`; frame `f ≥ 1`",
        "  is the reference's `propagate_frame_quadratic_from_frame0` applied to that box (exact",
        "  interval arithmetic, anchors exact), over `D10 = D0c10²`; numerators of more than 77",
        "  digits are written `bigZ hi lo = hi · 10⁷⁷ + lo`;",
        "* `edges10_f` — the active edges in the reference order: the 13 unit edges, then the 4",
        "  diameter edges other than the anchor pair;",
        "* `wt10_f` — weight table: row `4 * m + 2 * ax + sg` holds the certificate row",
        "  `4 * pos(m) + 2 * ax + sg` of `local_frames[f].weights` (rows of the anchors are empty);",
        "* `Z10_f` — the `Frame31Z` value (`R_f = 1/500`, `W = 10 ^ 12`).",
    ])
    L += ["", "@[expose] public section", "", "namespace N10Cert", "", "open N101213Core", ""]
    L.append("/-- `10 ^ 77`. -/")
    L.append(f"def B77 : Int := {10 ** SPLIT_DIGITS}")
    L.append("")
    L.append("/-- `hi · 10⁷⁷ + lo`: a long integer written in two parts. -/")
    L.append("def bigZ (hi lo : Int) : Int := hi * B77 + lo")
    L.append("")
    L.append("/-- Common denominator of the enclosures of frames 1 to 4. -/")
    L.append("def D10 : ℕ := D0c10 * D0c10")
    L.append("")
    for F in mod["frames"]:
        f = F["id"]
        L.append(f"/-! ### Frame {f}: anchors `({F['a']}, {F['b']})` -/")
        L.append("")
        if f == 0:
            L.append("/-- Enclosure numerators of `Q_0` over `D0c10` (the Krawczyk box). -/")
            L.append("def Qz10_0 : List ((Int × Int) × (Int × Int)) := Q0z10")
            assert F["Qz"] == mod["Q0z"] and F["D"] == mod["D0"]
        else:
            L.append(f"/-- Enclosure numerators of `Q_{f}` over `D10`. -/")
            L.append(f"def Qz10_{f} : List ((Int × Int) × (Int × Int)) :=")
            L += lean_list([box_item(b) for b in F["Qz"]], "  ")
            assert F["D"] == mod["D0"] ** 2
        L.append("")
        L.append(f"/-- Active edges of frame {f} (`⟨i, j, diam⟩`). -/")
        L.append(f"def edges10_{f} : List (Edge 10) :=")
        L += lean_list([[f"⟨{u},", f"{v},", f"{'true' if d else 'false'}⟩"] for u, v, d in F["edges"]],
                       "  ")
        L.append("")
        L.append(f"/-- Weight table of frame {f}: row `4 * m + 2 * ax + sg`. -/")
        L.append(f"def wt10_{f} : List (List ℕ) :=")
        rows = []
        for row in F["wt"]:
            if not row:
                rows.append(["[]"])
            else:
                toks = [str(w) + "," for w in row]
                toks[0] = "[" + toks[0]
                toks[-1] = toks[-1][:-1] + "]"
                rows.append(toks)
        L += lean_list(rows, "  ")
        L.append("")
        L.append(f"/-- The Lemma 3.1 frame certificate of frame {f} (integer form). -/")
        L.append(f"def Z10_{f} : Frame31Z 10 :=")
        R = F["R"]
        dname = "D0c10" if f == 0 else "D10"
        L.append(f"  ⟨{F['a']}, {F['b']}, edges10_{f}, {dname}, Qz10_{f}, {R.numerator}, "
                 f"{R.denominator}, {F['W']}, wt10_{f}⟩")
        L.append("")
    L += ["end N10Cert", ""]
    return "\n".join(L)


def tampers(F: dict) -> list[dict]:
    """The 3 deterministic single-value tampers of frame `F` (also used by the diff script)."""
    m0 = F["moving"][0]
    row = F["wt"][4 * m0]  # direction (m0, x, +) = certificate row 0
    idx = max(range(len(row)), key=lambda k: (row[k], -k))  # first position of the largest weight
    return [
        {"kind": "weight", "m": m0, "ax": 0, "sg": 0, "cert_row": 0, "table_row": 4 * m0,
         "idx": idx, "old": row[idx], "new": 0},
        {"kind": "R", "old": F["R"], "new": Fr(1, 50)},
        {"kind": "W", "old": F["W"], "new": F["W"] // 2},
    ]


def algebra_tampers(mod: dict) -> list[dict]:
    """The 2 deterministic tampers of the polynomial edge identity (also used by the diff
    script): edge number 1 with the constant coefficient of its quotient increased by 1, and
    edge number 1 with its kind flipped. Each is `{"edge": (i, j, diam), "quot": Q}`."""
    (i, j, diam), q = mod["edges"][1], mod["quot"][1]
    assert q, "edge 1 must have a nonzero quotient"
    return [
        {"edge": (i, j, diam), "quot": [q[0] + 1] + list(q[1:])},
        {"edge": (i, j, not diam), "quot": list(q)},
    ]


def emit_tamper(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N10Cert.FrameData", ""]
    L += header("`N10Cert`: single-value tampers of the 5 local frames", mod["cert_sha256"], [
        "Three tampered copies of every frame certificate, each differing from `Z10_f` in one value:",
        "",
        "* `Z10_f_tw` — the largest weight of the first direction row (`local_frames[f].weights[0]`)",
        "  is replaced by `0`;",
        "* `Z10_f_tR` — `R_f = 1/500` is replaced by `1/50`;",
        "* `Z10_f_tW` — `weight_scale = 10 ^ 12` is replaced by `5 * 10 ^ 11`.",
        "",
        "The reference verifier rejects each of them (`gen_n10_12_13/n10_lock4_diff.py`); the Lean",
        "checks evaluate to `false` (`N10Cert/Tamper.lean`).",
        "",
        "Two tampered copies of a polynomial edge identity (`rurEdge10_tQ`, `rurEdge10_tK`): one",
        "quotient coefficient changed, and the edge kind flipped; `edgeCheck10` is `false` on both.",
    ])
    L += ["", "@[expose] public section", "", "namespace N10Cert", "", "open N101213Core", ""]
    L.append("/-- Replace the weight at position `idx` of table row `row` by `v` (tamper tests only). -/")
    L.append("def tamperWeight (Z : Frame31Z 10) (row idx v : ℕ) : Frame31Z 10 :=")
    L.append("  { Z with wts := Z.wts.set row ((Z.wts.getD row []).set idx v) }")
    L.append("")
    for F in mod["frames"]:
        f = F["id"]
        tw, tR, tW = tampers(F)
        L.append(f"/-- Frame {f}: weight `{tw['old']}` (certificate row 0, position {tw['idx']}; table row")
        L.append(f"{tw['table_row']}) replaced by `0`. -/")
        L.append(f"def Z10_{f}_tw : Frame31Z 10 := tamperWeight Z10_{f} {tw['table_row']} {tw['idx']} {tw['new']}")
        L.append("")
        L.append(f"/-- Frame {f}: `R_f` replaced by `1/50`. -/")
        L.append(f"def Z10_{f}_tR : Frame31Z 10 := "
                 f"{{ Z10_{f} with Rn := {tR['new'].numerator}, Rd := {tR['new'].denominator} }}")
        L.append("")
        L.append(f"/-- Frame {f}: `weight_scale` replaced by `{tW['new']}`. -/")
        L.append(f"def Z10_{f}_tW : Frame31Z 10 := {{ Z10_{f} with W := {tW['new']} }}")
        L.append("")
    tq, tk = algebra_tampers(mod)
    for name, t, doc in (
            ("rurEdge10_tQ", tq, "Active edge number 1 with the constant coefficient of its quotient "
                                 "increased by 1."),
            ("rurEdge10_tK", tk, "Active edge number 1 with its kind flipped (unit ↔ diameter).")):
        i, j, diam = t["edge"]
        L.append(f"/-- {doc} -/")
        L.append(f"def {name} : (Fin 10 × Fin 10 × Bool) × List ℤ :=")
        toks = int_list_tokens(t["quot"])
        toks[-1] += ")"
        L += pack([f"(({i},", f"{j},", f"{'true' if diam else 'false'}),"] + toks, "  ")
        L.append("")
    L += ["end N10Cert", ""]
    return "\n".join(L)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="compare with the files on disk")
    ap.add_argument("--out-dir", default=str(OUT_DIR))
    args = ap.parse_args()

    mod = M.build_model()
    files = {
        "Data.lean": emit_data(mod),
        "FrameData.lean": emit_frames(mod),
        "TamperData.lean": emit_tamper(mod),
    }
    out_dir = Path(args.out_dir)
    ok = True
    for name, text in files.items():
        data = text.encode("utf-8")
        assert all(len(line) <= 120 for line in text.split("\n")), f"{name}: line too long"
        digest = hashlib.sha256(data).hexdigest()
        path = out_dir / name
        if args.check:
            same = path.exists() and path.read_bytes() == data
            ok = ok and same
            print(f"{'OK  ' if same else 'DIFF'} {name} sha256={digest}")
        else:
            out_dir.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            print(f"wrote {name} ({len(data)} bytes, {text.count(chr(10))} lines) sha256={digest}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
