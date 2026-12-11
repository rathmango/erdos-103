module

public import N10Cert.Data
public import N101213Core.QIvArith
public import N101213Core.RUR

/-!
# `N10Cert`: computable definitions evaluated by the kernel

Everything here is a closed rational or integer computation on the generated data of
`Data.lean`; the facts about them are proved by kernel evaluation in `CheckEdges.lean` and
`CheckEnclosure.lean`, and given their real-number meaning in `Root.lean` and `Candidate.lean`.

* `nx10 i`, `ny10 i` — the RUR numerators `M10 · NX_i`, `M10 · NY_i`;
* `P10q` — `P10` at a rational point;
* `edgeCheck10` — the polynomial identity test of one active edge (`rurEdgeCheck`);
* the enclosure chain on the tight bracket `ztIv10 = [zTightLo, zTightHi]`, following
  `verify_kronecker_rur_witness` of the reference verifier:
  `dpIv10 ∋ P10'(z10)`, `maIv10 ∋ M10 · P10'(z10)`, `nxIv10 i`, `nyIv10 i`,
  `smIv10 ∋ S_M(z10)`, `sqrtIv10 ∋ √S_M(z10)`, `yrefIv10 ∋ y_ref`, `cartIv10 i ∋ S10 i`,
  `q0Iv10 k ∋` frame-0 coordinates of vertex `k`;
* `Q0box10 k` — the certificate's frame-0 Krawczyk box of vertex `k` (enclosure data);
* `enclosureCheck10` — all sign conditions of the chain, the square-root witness inequalities
  and `q0Iv10 k ⊆ Q0box10 k` for the 8 moving vertices;
* `d2Iv10 i j` — interval of the squared distance of two frame-0 boxes.
-/

@[expose] public section

namespace N10Cert

open N101213Core

/-- `M10 · NX_i`. -/
def nx10 (i : Fin 10) : List ℤ := nx10c.getD i.val []

/-- `M10 · NY_i`. -/
def ny10 (i : Fin 10) : List ℤ := ny10c.getD i.val []

/-- `P10` at a rational point. -/
def P10q (q : ℚ) : ℚ := LPoly.eval₂ (Int.castRingHom ℚ) P10c q

/-- The integer polynomial identity of one active edge `((i, j, diam), Q)`. -/
def edgeCheck10 (r : (Fin 10 × Fin 10 × Bool) × List ℤ) : Bool :=
  rurEdgeCheck P10c A2c10 SM10c A4c10 (LPoly.sub (nx10 r.1.1) (nx10 r.1.2.1))
    (LPoly.sub (ny10 r.1.1) (ny10 r.1.2.1)) r.2 r.1.2.2

/-! ### The enclosure chain on the tight bracket -/

/-- The tight bracket of the root. -/
def ztIv10 : QIv := ⟨zTightLo, zTightHi⟩

/-- Enclosure of `P10'(z10)`. -/
def dpIv10 : QIv := QIv.ivEval dP10c ztIv10

/-- Enclosure of `M10 · P10'(z10)`. -/
def maIv10 : QIv := (QIv.ofRat (M10 : ℚ)).mul dpIv10

/-- Enclosure of `nx_i(z10)`. -/
def nxIv10 (i : Fin 10) : QIv := QIv.ivEval (nx10 i) ztIv10

/-- Enclosure of `ny_i(z10)`. -/
def nyIv10 (i : Fin 10) : QIv := QIv.ivEval (ny10 i) ztIv10

/-- Enclosure of `S_M(z10) = M10² P10'(z10)² z10 − (nx_2(z10) − nx_0(z10))²`. -/
def smIv10 : QIv :=
  (((QIv.ofRat ((M10 : ℚ) * (M10 : ℚ))).mul dpIv10.sq).mul ztIv10).sub
    ((nxIv10 2).sub (nxIv10 0)).sq

/-- Enclosure of `√S_M(z10)` (rational witnesses). -/
def sqrtIv10 : QIv := ⟨sqrtLo10, sqrtHi10⟩

/-- Enclosure of `y_ref = √S_M(z10) / |M10 · P10'(z10)|`. -/
def yrefIv10 : QIv := sqrtIv10.div maIv10

/-- Enclosure of the candidate point `S10 i`. -/
def cartIv10 (i : Fin 10) : QIv × QIv :=
  ((nxIv10 i).div maIv10, ((nyIv10 i).div maIv10).mul yrefIv10)

/-- Enclosure of the frame-0 coordinates of vertex `k` (anchors `0 ↦ (0, 0)`, `2 ↦ (1, 0)`). -/
def q0Iv10 (k : Fin 10) : QIv × QIv := frameIv ztIv10 (cartIv10 0) (cartIv10 2) (cartIv10 k)

/-- The certificate's frame-0 Krawczyk box of vertex `k`. -/
def Q0box10 (k : Fin 10) : QIv × QIv := castBox D0c10 (Q0z10.getD k.val ((0, 0), (0, 0)))

/-- Componentwise inclusion of rational boxes. -/
def boxSubset (I J : QIv × QIv) : Bool := I.1.subset J.1 && I.2.subset J.2

/-- All side conditions of the enclosure chain, and `q0Iv10 k ⊆ Q0box10 k` for the moving
vertices. -/
def enclosureCheck10 : Bool :=
  decide (0 < ztIv10.lo) && decide (0 < dpIv10.lo) && decide (0 < maIv10.lo) &&
  decide (0 < smIv10.lo) && decide (0 ≤ sqrtLo10) && decide (0 ≤ sqrtHi10) &&
  decide (sqrtLo10 * sqrtLo10 ≤ smIv10.lo) && decide (smIv10.hi ≤ sqrtHi10 * sqrtHi10) &&
  (List.finRange 10).all fun k =>
    decide (k = 0) || decide (k = 2) || boxSubset (q0Iv10 k) (Q0box10 k)

/-- Interval of the squared distance of the frame-0 boxes of `i` and `j`. -/
def d2Iv10 (i j : Fin 10) : QIv :=
  (((Q0box10 i).1.sub (Q0box10 j).1).sq).add (((Q0box10 i).2.sub (Q0box10 j).2).sq)

end N10Cert
