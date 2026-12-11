#!/usr/bin/env python3
"""gen_n13_lean.py -- emit the generated Lean data files of the library `N13Cert` (M5a).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/gen_n13_lean.py            # (re)write the files
    python3 -B -I gen_n10_12_13/gen_n13_lean.py --check    # fail unless the files on disk are
                                                           # byte-identical to a fresh emission

Inputs (read-only): proofs/n13_exact/n13_certificate.json.gz and, for the published decimal
brackets, research/seals/009-spec008-n10-12-13-paper-constants.seal.json.
Output (deterministic, byte-for-byte reproducible):
    N13Cert/Data.lean        P13, P13', root brackets, RUR numerators, quotient witnesses, edges,
                             U, L, square-root witnesses, dyadic Cartesian boxes, the
                             reference's frame-0 enclosure `Q_0^sym`
    N13Cert/FrameData.lean   the 6 local frames: enclosure numerators over a common denominator,
                             active edges, weights, `Frame31Z` values
    N13Cert/TamperData.lean  3 single-value tampers per frame (weight, R_f, weight_scale) and
                             2 tampers of a polynomial edge identity

Stdlib only; exact ints / Fractions only. All content is computed by `n13_model.build_model`.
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
import n13_model as M  # noqa: E402
from gen_n10_lean import (  # noqa: E402  (size-generic text helpers)
    pack, lean_list, int_list_tokens, z_tok, def_poly, def_rat,
)

OUT_DIR = REPO / "N13Cert"
SPLIT_DIGITS = 77  # integers with more decimal digits are written `bigL [limbs]`


def z_big(v: int) -> list[str]:
    """Integer token(s); more than `SPLIT_DIGITS` digits are written `(bigL [l_0, …, l_r])`
    with `v = (…(l_0 · 10⁷⁷ + l_1) · 10⁷⁷ + …) + l_r`, every limb of the sign of `v`."""
    if len(str(abs(v))) <= SPLIT_DIGITS:
        return [z_tok(v)]
    s = -1 if v < 0 else 1
    limbs = []
    rest = abs(v)
    while rest:
        rest, lo = divmod(rest, 10 ** SPLIT_DIGITS)
        limbs.append(s * lo)
    limbs.reverse()
    acc = 0
    for x in limbs:
        acc = acc * 10 ** SPLIT_DIGITS + x
    assert acc == v
    toks = [z_tok(x) + "," for x in limbs]
    toks[0] = "(bigL [" + toks[0]
    toks[-1] = toks[-1][:-1] + "])"
    return toks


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
           "`python3 -B -I gen_n10_12_13/gen_n13_lean.py` (stdlib, exact arithmetic).", "",
           "Source: `proofs/n13_exact/n13_certificate.json.gz`,",
           f"sha256 `{cert_sha}`."]
    if extra:
        out.append("")
        out.extend(extra)
    out.append("-/")
    return out


def emit_data(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N101213Core.Lemma31Int", ""]
    L += header("`N13Cert`: algebraic data for `n = 13`", mod["cert_sha256"], [
        "Polynomials are integer coefficient lists, lowest degree first.",
        "",
        "* `P13c` — `core_algebra.minimal_polynomial.coefficients_lo_to_hi` (monic, degree 18);",
        "  `dP13c` — its derivative;",
        "* root brackets: `zCertLo/Hi` (`minimal_polynomial.z_bracket`), `zTightLo/Hi`",
        "  (`kronecker_rur_witness.z_tight_bracket`), and the decimal brackets of seal 009",
        "  (`zSealLo/Hi` = `z_lo, z_hi`; `zSeal30Lo/Hi` = `z_exact30_*`; `zSeal12Lo/Hi` =",
        "  `z_exact12_*`); the published bracket `[9.93, 9.94]` is written out in `Root.lean`;",
        "* `M13` — lcm of the denominators of the RUR numerators; `nx13c`, `ny13c` — the integer",
        "  polynomials `M13 · NX_i`, `M13 · NY_i` (`kronecker_rur_witness.nx_polys / ny_polys`);",
        "* `A2c13 = M13² P13'²`, `A4c13 = M13⁴ P13'⁴`, `SM13c = A2c13 − (nx_0 − nx_1)²`",
        "  (reference vertex 0, base vertex 1, reference edge `(0, 1)` a unit edge);",
        "* `unitEdges13`, `diamEdges13` — `core_algebra.unit_edges`, `core_algebra.diam_edges`;",
        "* `rurEdges13` — for each of the 25 active edges `(i, j, diam)` the integer quotient",
        "  witness `Q` of `A2c13 (nx_i − nx_j)² + SM13c (ny_i − ny_j)² = z^[diam] A4c13 + Q · P13c`",
        "  (recomputed by exact division; equal to M0's `results/rur_quotients_n13.json`);",
        "* `U13 = 9 · 2 ^ 25`, `L13` — grid scale and integer cutoff (`core_algebra.L_n`);",
        "* `sqrtLo13`, `sqrtHi13` — rational witnesses enclosing `√S_M(z13)` (denominator",
        "  `2 ^ 245`, computed by integer square roots from the interval enclosure of `S_M`);",
        "* `CD13 = 2 ^ 200`, `C13z` — for every vertex a dyadic box `((x_lo, x_hi), (y_lo, y_hi))`",
        "  (integer numerators over `CD13`): the interval enclosure of the candidate point on the",
        "  tight bracket, rounded outward to the grid `2⁻²⁰⁰`;",
        "* `B77`, `bigL` — long integers are written as base-`10⁷⁷` limbs;",
        "* `D0c13`, `Q0z13` — the reference's frame-0 enclosure `Q_0^sym` (computed by the reference",
        "  from the Eisenstein 7×7 Krawczyk box, the `√3` bracket and the certificate `z_bracket`;",
        "  anchors exact) as integer numerators over the common denominator `D0c13`; used as",
        "  enclosure data only.",
    ])
    L += ["", "@[expose] public section", "", "namespace N13Cert", ""]
    def_poly(L, "The minimal polynomial `P13` (monic, degree 18).", "P13c", mod["P"])
    def_poly(L, "The derivative `P13'`.", "dP13c", mod["dP"])
    br = mod["brackets"]
    def_rat(L, "Lower end of the certificate's `z_bracket`.", "zCertLo", br["cert"][0])
    def_rat(L, "Upper end of the certificate's `z_bracket`.", "zCertHi", br["cert"][1])
    def_rat(L, "Lower end of the certificate's `z_tight_bracket`.", "zTightLo", br["tight"][0])
    def_rat(L, "Upper end of the certificate's `z_tight_bracket`.", "zTightHi", br["tight"][1])
    def_rat(L, "Seal 009 `constants.n13.z_lo`.", "zSealLo", br["seal_lohi"][0])
    def_rat(L, "Seal 009 `constants.n13.z_hi`.", "zSealHi", br["seal_lohi"][1])
    def_rat(L, "Seal 009 `constants.n13.z_exact30_lo`.", "zSeal30Lo", br["seal_exact30"][0])
    def_rat(L, "Seal 009 `constants.n13.z_exact30_hi`.", "zSeal30Hi", br["seal_exact30"][1])
    def_rat(L, "Seal 009 `constants.n13.z_exact12_lo`.", "zSeal12Lo", br["seal_exact12"][0])
    def_rat(L, "Seal 009 `constants.n13.z_exact12_hi`.", "zSeal12Hi", br["seal_exact12"][1])
    L.append("/-- Common denominator of the RUR numerators. -/")
    L.append(f"def M13 : ℤ := {mod['M']}")
    L.append("")
    L.append("/-- `M13 · NX_i`, `i = 0, …, 12`. -/")
    L.append("def nx13c : List (List ℤ) :=")
    L += lean_list([int_list_tokens(p) for p in mod["nx"]], "  ")
    L.append("")
    L.append("/-- `M13 · NY_i`, `i = 0, …, 12`. -/")
    L.append("def ny13c : List (List ℤ) :=")
    L += lean_list([int_list_tokens(p) for p in mod["ny"]], "  ")
    L.append("")
    def_poly(L, "`M13² · P13'²`.", "A2c13", mod["A2"])
    def_poly(L, "`M13⁴ · P13'⁴`.", "A4c13", mod["A4"])
    def_poly(L, "`S_M = M13² P13'² − (nx_0 − nx_1)²`.", "SM13c", mod["SM"])
    L.append("/-- The 19 unit edges. -/")
    L.append("def unitEdges13 : List (Fin 13 × Fin 13) :=")
    L += lean_list([[f"({u},", f"{v})"] for u, v in mod["unit_edges"]], "  ")
    L.append("")
    L.append("/-- The 6 diameter edges; diameter edge `f` is the anchor pair of local frame `f`. -/")
    L.append("def diamEdges13 : List (Fin 13 × Fin 13) :=")
    L += lean_list([[f"({u},", f"{v})"] for u, v in mod["diam_edges"]], "  ")
    L.append("")
    L.append("/-- Active edges `(i, j, diam)` with their quotient witnesses. -/")
    L.append("def rurEdges13 : List ((Fin 13 × Fin 13 × Bool) × List ℤ) :=")
    items = []
    for (i, j, diam), q in zip(mod["edges"], mod["quot"]):
        toks = int_list_tokens(q)
        toks[-1] += ")"
        items.append([f"(({i},", f"{j},", f"{'true' if diam else 'false'}),"] + toks)
    L += lean_list(items, "  ")
    L.append("")
    L.append("/-- Grid scale `U = 9 · 2 ^ 25`. -/")
    L.append(f"def U13 : Int := {M.U13}")
    L.append("")
    L.append("/-- Integer cutoff `L = ⌊U² / z⌋`. -/")
    L.append(f"def L13 : Int := {M.L13}")
    L.append("")
    enc = mod["enc"]
    def_rat(L, "Lower rational witness for `√S_M(z13)`.", "sqrtLo13", enc["sqrt_lo"])
    def_rat(L, "Upper rational witness for `√S_M(z13)`.", "sqrtHi13", enc["sqrt_hi"])
    L.append("/-- Denominator `2 ^ 200` of the dyadic Cartesian boxes. -/")
    L.append(f"def CD13 : ℕ := {M.CART_SCALE}")
    L.append("")
    L.append("/-- Numerators of the dyadic Cartesian boxes over `CD13`. -/")
    L.append("def C13z : List ((Int × Int) × (Int × Int)) :=")
    L += lean_list([box_item(b) for b in enc["Cz"]], "  ")
    L.append("")
    L.append("/-- `10 ^ 77`. -/")
    L.append(f"def B77 : Int := {10 ** SPLIT_DIGITS}")
    L.append("")
    L.append("/-- A long integer written as its base-`10⁷⁷` limbs, most significant first. -/")
    L.append("def bigL (l : List Int) : Int := l.foldl (fun acc x => acc * B77 + x) 0")
    L.append("")
    L.append("/-- Common denominator of the frame-0 enclosure `Q_0^sym`, as an integer. -/")
    L.append("def D0c13z : Int :=")
    L += pack(z_big(mod["D0"]), "  ")
    L.append("")
    L.append("/-- Common denominator of the frame-0 enclosure `Q_0^sym`. -/")
    L.append("def D0c13 : ℕ := D0c13z.toNat")
    L.append("")
    L.append("/-- Numerators of the frame-0 enclosure `Q_0^sym` over `D0c13`. -/")
    L.append("def Q0z13 : List ((Int × Int) × (Int × Int)) :=")
    L += lean_list([box_item(b) for b in mod["Q0z"]], "  ")
    L.append("")
    L += ["end N13Cert", ""]
    return "\n".join(L)


def emit_frames(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N13Cert.Data", ""]
    L += header("`N13Cert`: the 6 local frames for `n = 13`", mod["cert_sha256"], [
        "For frame `f` (anchor pair = diameter edge `f`):",
        "",
        "* `Qz13_f` — integer numerators `((x_lo, x_hi), (y_lo, y_hi))` of the rational enclosure",
        "  `Q_f` of every vertex: frame 0 is the reference's `Q_0^sym` (`Q0z13` over `D0c13`);",
        "  frame `f ≥ 1` is the reference's `propagate_frame_quadratic_from_frame0` applied to that",
        "  box (exact interval arithmetic, anchors exact), over `D13 = D0c13²`; long numerators",
        "  are written `bigL [limbs]` (base `10⁷⁷`);",
        "* `edges13_f` — the active edges in the reference order: the 19 unit edges, then the 5",
        "  diameter edges other than the anchor pair;",
        "* `wt13_f` — weight table: row `4 * m + 2 * ax + sg` holds the certificate row",
        "  `4 * pos(m) + 2 * ax + sg` of `local_frames[f].weights` (rows of the anchors are empty);",
        "* `Z13_f` — the `Frame31Z` value (`R_f = 1/400`, `W = 10 ^ 12`).",
    ])
    L += ["", "@[expose] public section", "", "namespace N13Cert", "", "open N101213Core", ""]
    L.append("/-- Common denominator of the enclosures of frames 1 to 5. -/")
    L.append("def D13 : ℕ := D0c13 * D0c13")
    L.append("")
    for F in mod["frames"]:
        f = F["id"]
        L.append(f"/-! ### Frame {f}: anchors `({F['a']}, {F['b']})` -/")
        L.append("")
        if f == 0:
            L.append("/-- Enclosure numerators of `Q_0` over `D0c13` (the reference's `Q_0^sym`). -/")
            L.append("def Qz13_0 : List ((Int × Int) × (Int × Int)) := Q0z13")
            assert F["Qz"] == mod["Q0z"] and F["D"] == mod["D0"]
        else:
            L.append(f"/-- Enclosure numerators of `Q_{f}` over `D13`. -/")
            L.append(f"def Qz13_{f} : List ((Int × Int) × (Int × Int)) :=")
            L += lean_list([box_item(b) for b in F["Qz"]], "  ")
            assert F["D"] == mod["D0"] ** 2
        L.append("")
        L.append(f"/-- Active edges of frame {f} (`⟨i, j, diam⟩`). -/")
        L.append(f"def edges13_{f} : List (Edge 13) :=")
        L += lean_list([[f"⟨{u},", f"{v},", f"{'true' if d else 'false'}⟩"] for u, v, d in F["edges"]],
                       "  ")
        L.append("")
        L.append(f"/-- Weight table of frame {f}: row `4 * m + 2 * ax + sg`. -/")
        L.append(f"def wt13_{f} : List (List ℕ) :=")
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
        L.append(f"def Z13_{f} : Frame31Z 13 :=")
        R = F["R"]
        dname = "D0c13" if f == 0 else "D13"
        L.append(f"  ⟨{F['a']}, {F['b']}, edges13_{f}, {dname}, Qz13_{f}, {R.numerator}, "
                 f"{R.denominator}, {F['W']}, wt13_{f}⟩")
        L.append("")
    L += ["end N13Cert", ""]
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


def apply_model(F: dict, pert: dict) -> dict:
    """A copy of frame `F` with one value changed (model side of a tamper)."""
    G2 = dict(F)
    if pert["kind"] == "weight":
        wt = [list(r) for r in F["wt"]]
        wt[pert["table_row"]][pert["idx"]] = pert["new"]
        G2["wt"] = wt
    elif pert["kind"] == "R":
        G2["R"] = pert["new"]
    elif pert["kind"] == "W":
        G2["W"] = pert["new"]
    else:
        raise AssertionError(pert["kind"])
    return G2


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
    L: list[str] = ["module", "", "public import N13Cert.FrameData", ""]
    L += header("`N13Cert`: single-value tampers of the 6 local frames", mod["cert_sha256"], [
        "Three tampered copies of every frame certificate, each differing from `Z13_f` in one value:",
        "",
        "* `Z13_f_tw` — the largest weight of the first direction row (`local_frames[f].weights[0]`)",
        "  is replaced by `0`;",
        "* `Z13_f_tR` — `R_f = 1/400` is replaced by `1/50`;",
        "* `Z13_f_tW` — `weight_scale = 10 ^ 12` is replaced by `5 * 10 ^ 11`.",
        "",
        "The reference verifier rejects each of them (`gen_n10_12_13/n13_lock4_diff.py`); the Lean",
        "checks evaluate to `false` (`N13Cert/Tamper.lean`).",
        "",
        "Two tampered copies of a polynomial edge identity (`rurEdge13_tQ`, `rurEdge13_tK`): one",
        "quotient coefficient changed, and the edge kind flipped; `edgeCheck13` is `false` on both.",
    ])
    L += ["", "@[expose] public section", "", "namespace N13Cert", "", "open N101213Core", ""]
    L.append("/-- Replace the weight at position `idx` of table row `row` by `v` (tamper tests only). -/")
    L.append("def tamperWeight (Z : Frame31Z 13) (row idx v : ℕ) : Frame31Z 13 :=")
    L.append("  { Z with wts := Z.wts.set row ((Z.wts.getD row []).set idx v) }")
    L.append("")
    for F in mod["frames"]:
        f = F["id"]
        tw, tR, tW = tampers(F)
        for t in (tw, tR, tW):
            assert not M.lean_check_z(apply_model(F, t)), (f, t["kind"])
        assert (tR["old"], tW["old"], tW["new"]) == (Fr(1, 400), 10 ** 12, 5 * 10 ** 11)
        L.append(f"/-- Frame {f}: weight `{tw['old']}` (certificate row 0, position {tw['idx']}; table row")
        L.append(f"{tw['table_row']}) replaced by `0`. -/")
        L.append(f"def Z13_{f}_tw : Frame31Z 13 := tamperWeight Z13_{f} {tw['table_row']} {tw['idx']} {tw['new']}")
        L.append("")
        L.append(f"/-- Frame {f}: `R_f` replaced by `1/50`. -/")
        L.append(f"def Z13_{f}_tR : Frame31Z 13 := "
                 f"{{ Z13_{f} with Rn := {tR['new'].numerator}, Rd := {tR['new'].denominator} }}")
        L.append("")
        L.append(f"/-- Frame {f}: `weight_scale` replaced by `{tW['new']}`. -/")
        L.append(f"def Z13_{f}_tW : Frame31Z 13 := {{ Z13_{f} with W := {tW['new']} }}")
        L.append("")
    tq, tk = algebra_tampers(mod)
    for name, t, doc in (
            ("rurEdge13_tQ", tq, "Active edge number 1 with the constant coefficient of its quotient "
                                 "increased by 1."),
            ("rurEdge13_tK", tk, "Active edge number 1 with its kind flipped (unit ↔ diameter).")):
        i, j, diam = t["edge"]
        L.append(f"/-- {doc} -/")
        L.append(f"def {name} : (Fin 13 × Fin 13 × Bool) × List ℤ :=")
        toks = int_list_tokens(t["quot"])
        toks[-1] += ")"
        L += pack([f"(({i},", f"{j},", f"{'true' if diam else 'false'}),"] + toks, "  ")
        L.append("")
    L += ["end N13Cert", ""]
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
