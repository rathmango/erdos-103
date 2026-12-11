module

public import N101213Core.Lemma31Int

/-!
# `N12Cert`: candidate data for `n = 12`

GENERATED FILE — do not edit. Regenerate with
`python3 -B -I gen_n10_12_13/gen_n12_lean.py` (stdlib, exact arithmetic).

Source: `proofs/n12_exact/n12_certificate.json.gz`,
sha256 `175e88672382823f2184c9def4302f167331235c6bd74c4f8fc2f59b29324002`.

* `S12c` — `core_algebra.unnorm_coords_q_sqrt3`: point `i` is
  `((a, b), (c, d))`, meaning `(a + b √3, c + d √3)`;
* `unitEdges12`, `diamEdges12` — `core_algebra.unit_edges`, `core_algebra.diam_edges`;
* `U12 = 2 ^ 25`, `L12` — grid scale and integer cutoff (`core_algebra.L_n`);
* `sqrt3Lo`, `sqrt3Hi` — `core_algebra.sqrt3_bracket`.
-/

@[expose] public section

namespace N12Cert

/-- Candidate coordinates in `ℚ(√3)`: `((a, b), (c, d))` is `(a + b √3, c + d √3)`. -/
def S12c : List ((ℚ × ℚ) × (ℚ × ℚ)) :=
  [((0, 0), (0, 0)), ((0, -1/2), (-3/2, 0)), ((1/2, -1/2), (-3/2, -1/2)), ((1, 1/2), (-3/2, 0)),
  ((1, 1/2), (-1/2, 0)), ((1, 0), (-1, 0)), ((1, 0), (0, 0)), ((1/2, 1/2), (-3/2, -1/2)), ((0,
  -1/2), (-1/2, 0)), ((0, 0), (-1, 0)), ((1/2, 0), (-1, -1/2)), ((1/2, 0), (-2, -1/2))]

/-- The 21 unit edges. -/
def unitEdges12 : List (Fin 12 × Fin 12) :=
  [(0, 6), (0, 8), (0, 9), (1, 2), (1, 8), (1, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 7), (4, 5),
  (4, 6), (5, 6), (5, 9), (5, 10), (7, 10), (7, 11), (8, 9), (9, 10), (10, 11)]

/-- The 6 diameter edges; diameter edge `f` is the anchor pair of local frame `f`. -/
def diamEdges12 : List (Fin 12 × Fin 12) :=
  [(0, 11), (1, 4), (2, 4), (3, 8), (6, 11), (7, 8)]

/-- Grid scale `U = 2 ^ 25`. -/
def U12 : Int := 33554432

/-- Integer cutoff `L = ⌊U² / z⌋`. -/
def L12 : Int := 133020603725856

/-- Lower end of the certificate's `√3` bracket. -/
def sqrt3Lo : ℚ :=
  (mkRat 24482151083200808243991554820220552898610962350910972829835734144841380397
  14134776518227074636666380005943348126619871175004951664972849610340958208)

/-- Upper end of the certificate's `√3` bracket. -/
def sqrt3Hi : ℚ :=
  (mkRat 97928604332803232975966219280882211594443849403643891319342936579365521589
  56539106072908298546665520023773392506479484700019806659891398441363832832)

end N12Cert
