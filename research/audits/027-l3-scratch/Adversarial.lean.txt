import N13Cert

/-!
L3 auditor's adversarial tests for `N13Cert` (scratch; not part of the packet).
Each `theorem adv_*` states that a tampered object is REJECTED (the kernel evaluates the
corresponding check to `false`, or a bracket/inclusion predicate is refuted). If a tamper
were accepted, the corresponding `decide +kernel` would fail and this file would not compile.
The `ctl_*` theorems are positive controls showing the untampered objects pass.
-/

namespace L3Adv

open N101213Core N13Cert

/-! ### T1. Perturbed polynomial coefficient -/

/-- `P13` with the coefficient of `z^7` changed by `+1`. -/
def P13c_t : List ℤ := P13c.set 7 (P13c.getD 7 0 + 1)

def P13q_t (q : ℚ) : ℚ := LPoly.eval₂ (Int.castRingHom ℚ) P13c_t q

/-- The perturbed polynomial has no sign change on the certificate's tight bracket. -/
theorem adv_poly_bracket :
    decide (P13q_t zTightLo ≤ 0 ∧ 0 ≤ P13q_t zTightHi) = false := by decide +kernel

/-- An edge identity (active edge 1, `(0, 4)`) fails against the perturbed polynomial. -/
theorem adv_poly_edge :
    rurEdgeCheck P13c_t A2c13 SM13c A4c13 (LPoly.sub (nx13 0) (nx13 4))
      (LPoly.sub (ny13 0) (ny13 4)) ((rurEdges13.getD 1 ((0, 0, false), [])).2) false = false := by
  decide +kernel

/-- The perturbed `P13'` (with the same auxiliary `A2c13`) fails `A2c13_check`. -/
theorem adv_poly_A2 :
    LPoly.eqCheck A2c13 (LPoly.smul (M13 * M13)
      (LPoly.mul (LPoly.deriv P13c_t) (LPoly.deriv P13c_t))) = false := by decide +kernel

/-- Control: the true polynomial passes the same edge test. -/
theorem ctl_poly_edge :
    rurEdgeCheck P13c A2c13 SM13c A4c13 (LPoly.sub (nx13 0) (nx13 4))
      (LPoly.sub (ny13 0) (ny13 4)) ((rurEdges13.getD 1 ((0, 0, false), [])).2) false = true := by
  decide +kernel

/-! ### T2. Wrong `y_ref` sign (`y_sign = -1`, the mirror image) -/

/-- Mirror the dyadic boxes in `y`. -/
def mirror (B : QIv × QIv) : QIv × QIv := (B.1, QIv.neg B.2)

/-- With the negative square root the enclosure of `S13 0` is not inside its dyadic box. -/
theorem adv_ysign_box :
    boxSubset ((nxIv13 0).div maIv13, ((nyIv13 0).div maIv13).mul (QIv.neg yrefIv13))
      (C13box 0) = false := by decide +kernel

/-- With all points mirrored, the frame-0 coordinates of vertex 3 are not inside `Q_0^sym`. -/
theorem adv_ysign_frame0 :
    boxSubset (frameIv ztIv13 (mirror (C13box 0)) (mirror (C13box 11)) (mirror (C13box 3)))
      (Q0box13 3) = false := by decide +kernel

/-- Control: the untampered frame-0 coordinates of vertex 3 are inside `Q_0^sym`. -/
theorem ctl_ysign_frame0 :
    boxSubset (frameIv ztIv13 (C13box 0) (C13box 11) (C13box 3)) (Q0box13 3) = true := by
  decide +kernel

/-! ### T3. Swapped vertex labels in one frame -/

/-- Frame 1 with the enclosure rows of vertices 5 and 6 swapped. -/
def Qz_swap : List ((Int × Int) × (Int × Int)) :=
  (Z13_1.Qz.set 5 (Z13_1.Qz.getD 6 ((0, 0), (0, 0)))).set 6 (Z13_1.Qz.getD 5 ((0, 0), (0, 0)))

def Z13_1_swap : Frame31Z 13 := { Z13_1 with Qz := Qz_swap }

/-- The swapped enclosure is no longer the reference enclosure (`Q13_eq_ref` would fail). -/
theorem adv_swap_Qref :
    decide (Z13_1_swap.toFrame31.Q 5 = Qref13 1 5) = false := by decide +kernel

/-- Frame 4 with its anchors swapped (`(8, 3)` instead of `(3, 8)`). -/
def Z13_4_anch : Frame31Z 13 := { Z13_4 with a := 8, b := 3 }

theorem adv_swap_anchor :
    decide (diamEdges13.getD 4 (0, 0) = (Z13_4_anch.a, Z13_4_anch.b)) = false := by
  decide +kernel

/-- Frame 2 whose edge list relabels the unit edge `(1, 5)` as `(1, 6)`. -/
def Z13_2_edge : Frame31Z 13 :=
  { Z13_2 with edges := Z13_2.edges.set 3 ⟨1, 6, false⟩ }

theorem adv_swap_edge :
    decide (Z13_2_edge.edges = (unitEdges13.map fun e => (⟨e.1, e.2, false⟩ : Edge 13)) ++
      ((diamEdges13.filter fun e => e ≠ (Z13_2_edge.a, Z13_2_edge.b)).map
        fun e => ⟨e.1, e.2, true⟩)) = false := by decide +kernel

/-! ### T4. Brackets that do not contain the root -/

/-- The left part `[9.93, zTightLo]` (strictly left of the root) is not a sign-change bracket. -/
theorem adv_bracket_left : ¬ Bracket13 (993 / 100) (zTightLo - 1 / 10 ^ 70) := by decide +kernel

/-- A bracket of the same width shifted right past the root. -/
theorem adv_bracket_shift :
    ¬ Bracket13 (zCertHi + 1 / 10 ^ 60) (zCertHi + 3 / 10 ^ 38) := by decide +kernel

/-- A bracket outside the published interval `[9.93, 9.94]` is refused even with a sign change. -/
theorem adv_bracket_wide : ¬ Bracket13 (99 / 10) (994 / 100) := by decide +kernel

/-! ### T5. Quotient witness off by one; wrong edge kind; wrong quotient -/

/-- Active edge 5 with the leading coefficient of its quotient increased by 1. -/
def rurEdge5_lead : (Fin 13 × Fin 13 × Bool) × List ℤ :=
  let r := rurEdges13.getD 5 ((0, 0, false), [])
  (r.1, r.2.set (r.2.length - 1) (r.2.getD (r.2.length - 1) 0 + 1))

theorem adv_quot_lead : edgeCheck13 rurEdge5_lead = false := by decide +kernel

/-- Diameter edge `(0, 11)` checked with the quotient of diameter edge `(1, 11)`. -/
def rurEdge_wrongQ : (Fin 13 × Fin 13 × Bool) × List ℤ :=
  ((rurEdges13.getD 19 ((0, 0, false), [])).1, (rurEdges13.getD 20 ((0, 0, false), [])).2)

theorem adv_quot_wrong : edgeCheck13 rurEdge_wrongQ = false := by decide +kernel

/-- An inactive pair `(0, 2)` claimed as a unit edge with zero quotient. -/
theorem adv_fake_edge : edgeCheck13 ((0, 2, false), []) = false := by decide +kernel

/-- Zero-quotient unit edge `(1, 2)` claimed as a diameter edge. -/
theorem adv_kind_zeroQ : edgeCheck13 ((1, 2, true), []) = false := by decide +kernel

/-! ### T6. Enclosure / frame data perturbations -/

/-- The dyadic box of vertex 7 shifted by 3 grid units: the enclosure check fails. -/
theorem adv_C13_shift :
    boxSubset (cartIv13 7)
      (castBox CD13 (let b := C13z.getD 7 ((0, 0), (0, 0)); ((b.1.1 + 3, b.1.2 + 3), b.2))) =
      false := by decide +kernel

/-- `Q_0^sym` of vertex 9 shrunk on the left (lower `x` end raised to the true point's box):
the frame-0 inclusion fails. -/
theorem adv_Q0_shrink :
    boxSubset (q0Iv13 9)
      (let B := Q0box13 9; (⟨(B.1.lo + B.1.hi) / 2, B.1.hi⟩, B.2)) = false := by decide +kernel

/-- Frame 4: `R_f = 1/400` replaced by `1/100` is rejected by the integer Lemma 3.1 check. -/
def Z13_4_R100 : Frame31Z 13 := { Z13_4 with Rn := 1, Rd := 100 }

theorem adv_R100 : Z13_4_R100.check = false := by decide +kernel

/-- Frame 4 with the (positive) enclosure of vertex 0 replaced by a box `0.01` wide. -/
def wideBox (q : (Int × Int) × (Int × Int)) (d : ℕ) : (Int × Int) × (Int × Int) :=
  ((q.1.1 - (d : Int), q.1.2 + (d : Int)), q.2)

def Qz_wide : List ((Int × Int) × (Int × Int)) :=
  Z13_4.Qz.set 0 (wideBox (Z13_4.Qz.getD 0 ((0, 0), (0, 0))) (Z13_4.D / 200))

def Z13_4_wide : Frame31Z 13 := { Z13_4 with Qz := Qz_wide }

/-- INFO (not a rejection): a wider enclosure is still accepted by the Lemma 3.1 check
(a wider box is a weaker, still-sound hypothesis; frame slack ≈ 0.22). -/
theorem info_wideQ_accepted : Z13_4_wide.check = true := by decide +kernel

/-- ...but the widened box is not the reference box, so `Q13_eq_ref` rejects it. -/
theorem adv_wideQ_Qref : decide (Z13_4_wide.toFrame31.Q 0 = Qref13 4 0) = false := by
  decide +kernel

end L3Adv
