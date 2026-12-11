#!/usr/bin/env python3
"""gen_n12_lean.py -- emit the generated Lean data files of the library `N12Cert` (M3a).

Usage (from the repository root):
    python3 -B -I gen_n10_12_13/gen_n12_lean.py            # (re)write the files
    python3 -B -I gen_n10_12_13/gen_n12_lean.py --check    # fail unless the files on disk are
                                                           # byte-identical to a fresh emission

Input (read-only): proofs/n12_exact/n12_certificate.json.gz.
Output (deterministic, byte-for-byte reproducible):
    N12Cert/Data.lean        candidate coordinates in Q(sqrt 3), edges, U, L, sqrt 3 bracket
    N12Cert/FrameData.lean   the 6 local frames: exact frame coordinates, enclosure numerators
                             over a common denominator, active edges, weights, `Frame31Z` values
    N12Cert/TamperData.lean  3 single-value tampers per frame (weight, R_f, weight_scale)

Stdlib only; exact ints / Fractions only. All content is computed by `n12_model.build_model`.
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
import n12_model as M  # noqa: E402

OUT_DIR = REPO / "N12Cert"
WIDTH = 100


def q_small(x: Fr) -> str:
    """Small rational as a Lean term of type ℚ (inside a tuple or list)."""
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def q_big(x: Fr) -> list[str]:
    """Rational as `mkRat num den`, returned as tokens that may be broken across lines."""
    num = str(x.numerator) if x.numerator >= 0 else f"({x.numerator})"
    return ["(mkRat", num, f"{x.denominator})"]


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


def coord_item(p) -> list[str]:
    (xa, xb), (ya, yb) = p
    return [f"(({q_small(xa)},", f"{q_small(xb)}),", f"({q_small(ya)},", f"{q_small(yb)}))"]


def header(title: str, cert_sha: str, extra: list[str]) -> list[str]:
    out = ["/-!", f"# {title}", "",
           "GENERATED FILE — do not edit. Regenerate with",
           "`python3 -B -I gen_n10_12_13/gen_n12_lean.py` (stdlib, exact arithmetic).", "",
           "Source: `proofs/n12_exact/n12_certificate.json.gz`,",
           f"sha256 `{cert_sha}`."]
    if extra:
        out.append("")
        out.extend(extra)
    out.append("-/")
    return out


def emit_data(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N101213Core.Lemma31Int", ""]
    L += header("`N12Cert`: candidate data for `n = 12`", mod["cert_sha256"], [
        "* `S12c` — `core_algebra.unnorm_coords_q_sqrt3`: point `i` is",
        "  `((a, b), (c, d))`, meaning `(a + b √3, c + d √3)`;",
        "* `unitEdges12`, `diamEdges12` — `core_algebra.unit_edges`, `core_algebra.diam_edges`;",
        "* `U12 = 2 ^ 25`, `L12` — grid scale and integer cutoff (`core_algebra.L_n`);",
        "* `sqrt3Lo`, `sqrt3Hi` — `core_algebra.sqrt3_bracket`.",
    ])
    L += ["", "@[expose] public section", "", "namespace N12Cert", ""]
    L.append("/-- Candidate coordinates in `ℚ(√3)`: `((a, b), (c, d))` is `(a + b √3, c + d √3)`. -/")
    L.append("def S12c : List ((ℚ × ℚ) × (ℚ × ℚ)) :=")
    L += lean_list([coord_item(p) for p in mod["S"]], "  ")
    L.append("")
    L.append("/-- The 21 unit edges. -/")
    L.append("def unitEdges12 : List (Fin 12 × Fin 12) :=")
    L += lean_list([[f"({u},", f"{v})"] for u, v in mod["unit_edges"]], "  ")
    L.append("")
    L.append("/-- The 6 diameter edges; diameter edge `f` is the anchor pair of local frame `f`. -/")
    L.append("def diamEdges12 : List (Fin 12 × Fin 12) :=")
    L += lean_list([[f"({u},", f"{v})"] for u, v in mod["diam_edges"]], "  ")
    L.append("")
    L.append("/-- Grid scale `U = 2 ^ 25`. -/")
    L.append(f"def U12 : Int := {M.U12}")
    L.append("")
    L.append("/-- Integer cutoff `L = ⌊U² / z⌋`. -/")
    L.append(f"def L12 : Int := {M.L12}")
    L.append("")
    L.append("/-- Lower end of the certificate's `√3` bracket. -/")
    L.append("def sqrt3Lo : ℚ :=")
    L += pack(q_big(mod["s_lo"]), "  ")
    L.append("")
    L.append("/-- Upper end of the certificate's `√3` bracket. -/")
    L.append("def sqrt3Hi : ℚ :=")
    L += pack(q_big(mod["s_hi"]), "  ")
    L += ["", "end N12Cert", ""]
    return "\n".join(L)


def z_tok(v: int) -> str:
    return str(v) if v >= 0 else f"({v})"


def emit_frames(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N101213Core.Lemma31Int", ""]
    L += header("`N12Cert`: the 6 local frames for `n = 12`", mod["cert_sha256"], [
        "For frame `f` (anchor pair = diameter edge `f`):",
        "",
        "* `qs12c_f` — exact frame realization `q*_f` in `ℚ(√3)` (similarity image of the candidate",
        "  with the anchors at `(0, 0)` and `(1, 0)`), same coordinate convention as `S12c`;",
        "* `Qz12_f` — integer numerators, over the common denominator `D12 = 26 · 2 ^ 245`, of the",
        "  rational enclosure `a + b · [sqrt3Lo, sqrt3Hi]` of every coordinate (the reference",
        "  `Q3.to_ratbox`), as `((x_lo, x_hi), (y_lo, y_hi))`;",
        "* `edges12_f` — the active edges in the reference order: the 21 unit edges, then the 5",
        "  diameter edges other than the anchor pair;",
        "* `wt12_f` — weight table: row `4 * m + 2 * ax + sg` holds the certificate row",
        "  `4 * pos(m) + 2 * ax + sg` of `local_frames[f].weights` (rows of the anchors are empty);",
        "* `Z12_f` — the `Frame31Z` value (`R_f = 1/100`, `W = 10 ^ 12`).",
    ])
    L += ["", "@[expose] public section", "", "namespace N12Cert", "", "open N101213Core", ""]
    L.append("/-- Common denominator of all enclosure endpoints of all frames. -/")
    L.append("def D12 : ℕ :=")
    L += pack([str(mod["D"])], "  ")
    L.append("")
    for F in mod["frames"]:
        f = F["id"]
        L.append(f"/-! ### Frame {f}: anchors `({F['a']}, {F['b']})` -/")
        L.append("")
        L.append(f"/-- Exact frame realization `q*_{f}` in `ℚ(√3)`. -/")
        L.append(f"def qs12c_{f} : List ((ℚ × ℚ) × (ℚ × ℚ)) :=")
        L += lean_list([coord_item(p) for p in F["qs"]], "  ")
        L.append("")
        L.append(f"/-- Enclosure numerators of `Q_{f}` over `D12`. -/")
        L.append(f"def Qz12_{f} : List ((Int × Int) × (Int × Int)) :=")
        items = []
        for (xlo, xhi), (ylo, yhi) in F["Qz"]:
            items.append([f"(({z_tok(xlo)},", f"{z_tok(xhi)}),", f"({z_tok(ylo)},", f"{z_tok(yhi)}))"])
        L += lean_list(items, "  ")
        L.append("")
        L.append(f"/-- Active edges of frame {f} (`⟨i, j, diam⟩`). -/")
        L.append(f"def edges12_{f} : List (Edge 12) :=")
        L += lean_list([[f"⟨{u},", f"{v},", f"{'true' if d else 'false'}⟩"] for u, v, d in F["edges"]],
                       "  ")
        L.append("")
        L.append(f"/-- Weight table of frame {f}: row `4 * m + 2 * ax + sg`. -/")
        L.append(f"def wt12_{f} : List (List ℕ) :=")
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
        L.append(f"def Z12_{f} : Frame31Z 12 :=")
        R = F["R"]
        L.append(f"  ⟨{F['a']}, {F['b']}, edges12_{f}, D12, Qz12_{f}, {R.numerator}, {R.denominator}, "
                 f"{F['W']}, wt12_{f}⟩")
        L.append("")
    L += ["end N12Cert", ""]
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


def emit_tamper(mod: dict) -> str:
    L: list[str] = ["module", "", "public import N12Cert.FrameData", ""]
    L += header("`N12Cert`: single-value tampers of the 6 local frames", mod["cert_sha256"], [
        "Three tampered copies of every frame certificate, each differing from `Z12_f` in one value:",
        "",
        "* `Z12_f_tw` — the largest weight of the first direction row (`local_frames[f].weights[0]`)",
        "  is replaced by `0`;",
        "* `Z12_f_tR` — `R_f = 1/100` is replaced by `1/50`;",
        "* `Z12_f_tW` — `weight_scale = 10 ^ 12` is replaced by `5 * 10 ^ 11`.",
        "",
        "The reference verifier rejects each of them (`gen_n10_12_13/n12_lock4_diff.py`); the Lean",
        "checks evaluate to `false` (`N12Cert/Tamper.lean`).",
    ])
    L += ["", "@[expose] public section", "", "namespace N12Cert", "", "open N101213Core", ""]
    for F in mod["frames"]:
        f = F["id"]
        tw, tR, tW = tampers(F)
        L.append(f"/-- Frame {f}: weight `{tw['old']}` (certificate row 0, position {tw['idx']}; table row")
        L.append(f"{tw['table_row']}) replaced by `0`. -/")
        L.append(f"def Z12_{f}_tw : Frame31Z 12 := Z12_{f}.setWeight {tw['table_row']} {tw['idx']} {tw['new']}")
        L.append("")
        L.append(f"/-- Frame {f}: `R_f` replaced by `1/50`. -/")
        L.append(f"def Z12_{f}_tR : Frame31Z 12 := "
                 f"{{ Z12_{f} with Rn := {tR['new'].numerator}, Rd := {tR['new'].denominator} }}")
        L.append("")
        L.append(f"/-- Frame {f}: `weight_scale` replaced by `{tW['new']}`. -/")
        L.append(f"def Z12_{f}_tW : Frame31Z 12 := {{ Z12_{f} with W := {tW['new']} }}")
        L.append("")
    L += ["end N12Cert", ""]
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
