module

public import N13Cert.Data
public import N101213Core.QIvArith
public import N101213Core.RUR

/-!
# `N13Cert`: computable definitions evaluated by the kernel

Everything here is a closed rational or integer computation on the generated data of
`Data.lean`; the facts about them are proved by kernel evaluation in `CheckEdges.lean` and
`CheckEnclosure.lean`, and given their real-number meaning in `Root.lean` and `Candidate.lean`.

* `nx13 i`, `ny13 i` — the RUR numerators `M13 · NX_i`, `M13 · NY_i`;
* `P13q` — `P13` at a rational point;
* `edgeCheck13` — the polynomial identity test of one active edge (`rurEdgeCheck`);
* the enclosure chain on the tight bracket `ztIv13 = [zTightLo, zTightHi]`, following
  `verify_kronecker_rur_witness` of the reference verifier:
  `dpIv13 ∋ P13'(z13)`, `maIv13 ∋ M13 · P13'(z13)`, `nxIv13 i`, `nyIv13 i`,
  `smIv13 ∋ S_M(z13)`, `sqrtIv13 ∋ √S_M(z13)`, `yrefIv13 ∋ y_ref`, `cartIv13 i ∋ S13 i`;
* `C13box i` — the dyadic box of vertex `i` (generated data: `cartIv13 i` rounded outward to
  the grid `2⁻²⁰⁰`); `enclosureCheck13` — all sign conditions of the chain, the square-root
  witness inequalities and `cartIv13 i ⊆ C13box i` for all 13 vertices;
* `q0Iv13 k` — enclosure of the frame-0 coordinates of vertex `k` (anchors `0`, `11`), computed
  from the dyadic boxes; `Q0box13 k` — the reference's frame-0 enclosure `Q_0^sym` of vertex `k`
  (enclosure data); `frame0Check13` — `q0Iv13 k ⊆ Q0box13 k` for the 11 moving vertices;
* `d2Iv13 i j` — interval of the squared distance of the dyadic boxes of `i` and `j`.
-/

@[expose] public section

namespace N13Cert

open N101213Core

/-- `M13 · NX_i`. -/
def nx13 (i : Fin 13) : List ℤ := nx13c.getD i.val []

/-- `M13 · NY_i`. -/
def ny13 (i : Fin 13) : List ℤ := ny13c.getD i.val []

/-- `P13` at a rational point. -/
def P13q (q : ℚ) : ℚ := LPoly.eval₂ (Int.castRingHom ℚ) P13c q

/-- The integer polynomial identity of one active edge `((i, j, diam), Q)`. -/
def edgeCheck13 (r : (Fin 13 × Fin 13 × Bool) × List ℤ) : Bool :=
  rurEdgeCheck P13c A2c13 SM13c A4c13 (LPoly.sub (nx13 r.1.1) (nx13 r.1.2.1))
    (LPoly.sub (ny13 r.1.1) (ny13 r.1.2.1)) r.2 r.1.2.2

/-! ### The enclosure chain on the tight bracket -/

/-- The tight bracket of the root. -/
def ztIv13 : QIv := ⟨zTightLo, zTightHi⟩

/-- Enclosure of `P13'(z13)`. -/
def dpIv13 : QIv := QIv.ivEval dP13c ztIv13

/-- Enclosure of `M13 · P13'(z13)`. -/
def maIv13 : QIv := (QIv.ofRat (M13 : ℚ)).mul dpIv13

/-- Enclosure of `nx_i(z13)`. -/
def nxIv13 (i : Fin 13) : QIv := QIv.ivEval (nx13 i) ztIv13

/-- Enclosure of `ny_i(z13)`. -/
def nyIv13 (i : Fin 13) : QIv := QIv.ivEval (ny13 i) ztIv13

/-- Enclosure of `S_M(z13) = M13² P13'(z13)² − (nx_0(z13) − nx_1(z13))²`. -/
def smIv13 : QIv :=
  ((QIv.ofRat ((M13 : ℚ) * (M13 : ℚ))).mul dpIv13.sq).sub ((nxIv13 0).sub (nxIv13 1)).sq

/-- Enclosure of `√S_M(z13)` (rational witnesses). -/
def sqrtIv13 : QIv := ⟨sqrtLo13, sqrtHi13⟩

/-- Enclosure of `y_ref = √S_M(z13) / |M13 · P13'(z13)|`. -/
def yrefIv13 : QIv := sqrtIv13.div maIv13

/-- Enclosure of the candidate point `S13 i`. -/
def cartIv13 (i : Fin 13) : QIv × QIv :=
  ((nxIv13 i).div maIv13, ((nyIv13 i).div maIv13).mul yrefIv13)

/-- The dyadic box of vertex `i` (denominator `2 ^ 200`). -/
def C13box (i : Fin 13) : QIv × QIv := castBox CD13 (C13z.getD i.val ((0, 0), (0, 0)))

/-- Componentwise inclusion of rational boxes. -/
def boxSubset (I J : QIv × QIv) : Bool := I.1.subset J.1 && I.2.subset J.2

/-- All side conditions of the enclosure chain, and `cartIv13 i ⊆ C13box i` for all vertices. -/
def enclosureCheck13 : Bool :=
  decide (0 < ztIv13.lo) && decide (0 < dpIv13.lo) && decide (0 < maIv13.lo) &&
  decide (0 < smIv13.lo) && decide (0 ≤ sqrtLo13) && decide (0 ≤ sqrtHi13) &&
  decide (sqrtLo13 * sqrtLo13 ≤ smIv13.lo) && decide (smIv13.hi ≤ sqrtHi13 * sqrtHi13) &&
  (List.finRange 13).all fun i => boxSubset (cartIv13 i) (C13box i)

/-! ### Frame 0 and squared distances, on the dyadic boxes -/

/-- Enclosure of the frame-0 coordinates of vertex `k` (anchors `0 ↦ (0, 0)`, `11 ↦ (1, 0)`). -/
def q0Iv13 (k : Fin 13) : QIv × QIv := frameIv ztIv13 (C13box 0) (C13box 11) (C13box k)

/-- The reference's frame-0 enclosure `Q_0^sym` of vertex `k`. -/
def Q0box13 (k : Fin 13) : QIv × QIv := castBox D0c13 (Q0z13.getD k.val ((0, 0), (0, 0)))

/-- `q0Iv13 k ⊆ Q0box13 k` for the moving vertices of frame 0. -/
def frame0Check13 : Bool :=
  (List.finRange 13).all fun k =>
    decide (k = 0) || decide (k = 11) || boxSubset (q0Iv13 k) (Q0box13 k)

/-- Interval of the squared distance of the dyadic boxes of `i` and `j`. -/
def d2Iv13 (i j : Fin 13) : QIv :=
  (((C13box i).1.sub (C13box j).1).sq).add (((C13box i).2.sub (C13box j).2).sq)

end N13Cert
