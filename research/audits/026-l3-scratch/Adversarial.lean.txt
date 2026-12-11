import N10Cert

/-! L3 adversarial attempts: every `example` states that the kernel REJECTS a tampered datum
(the check evaluates to `false`). If the kernel accepted the tamper, the `example` would fail. -/

namespace L3Adv

open N101213Core N10Cert

/-! ### A1. Perturbed polynomial coefficient (constant term 3241 → 3242, and z^21: -16 → -15) -/

def P10c_t0 : List ℤ := P10c.set 0 3242
def P10c_t21 : List ℤ := P10c.set 21 (-15)

def edgeAt (t : ℕ) : (Fin 10 × Fin 10 × Bool) × List ℤ := rurEdges10.getD t ((0, 0, false), [])

def edgeCheckP (P : List ℤ) (r : (Fin 10 × Fin 10 × Bool) × List ℤ) : Bool :=
  rurEdgeCheck P A2c10 SM10c A4c10 (LPoly.sub (nx10 r.1.1) (nx10 r.1.2.1))
    (LPoly.sub (ny10 r.1.1) (ny10 r.1.2.1)) r.2 r.1.2.2

-- control: the untampered polynomial passes on edge 1 = (0, 7)
example : edgeCheckP P10c (edgeAt 1) = true := by decide +kernel
example : edgeCheckP P10c_t0 (edgeAt 1) = false := by decide +kernel
example : edgeCheckP P10c_t21 (edgeAt 1) = false := by decide +kernel
example : edgeCheckP P10c_t0 (edgeAt 17) = false := by decide +kernel
-- the root-level sign change also detects a gross coefficient change
def Bracket10P (P : List ℤ) (lo hi : ℚ) : Bool :=
  decide (LPoly.eval₂ (Int.castRingHom ℚ) P lo ≤ 0) && decide (0 ≤ LPoly.eval₂ (Int.castRingHom ℚ) P hi)
example : Bracket10P P10c zTightLo zTightHi = true := by decide +kernel
example : Bracket10P P10c_t21 zTightLo zTightHi = false := by decide +kernel
-- the derivative check ties dP10c to P10c
example : LPoly.eqCheck (LPoly.deriv P10c_t21) dP10c = false := by decide +kernel

/-! ### A2. Wrong `y_ref` sign (mirror image): frame-0 inclusion in the Krawczyk box fails -/

def cartNeg (i : Fin 10) : QIv × QIv :=
  ((nxIv10 i).div maIv10, ((nyIv10 i).div maIv10).mul yrefIv10.neg)

def q0Neg (k : Fin 10) : QIv × QIv := frameIv ztIv10 (cartNeg 0) (cartNeg 2) (cartNeg k)

example : boxSubset (q0Iv10 1) (Q0box10 1) = true := by decide +kernel
example : boxSubset (q0Neg 1) (Q0box10 1) = false := by decide +kernel

/-! ### A3. Swapped vertex labels -/

-- (a) in the RUR data: vertices 3 and 5 swapped
def nxSw (i : Fin 10) : List ℤ := if i = 3 then nx10 5 else if i = 5 then nx10 3 else nx10 i
def nySw (i : Fin 10) : List ℤ := if i = 3 then ny10 5 else if i = 5 then ny10 3 else ny10 i
def cartSw (i : Fin 10) : QIv × QIv :=
  ((QIv.ivEval (nxSw i) ztIv10).div maIv10, ((QIv.ivEval (nySw i) ztIv10).div maIv10).mul yrefIv10)
def q0Sw (k : Fin 10) : QIv × QIv := frameIv ztIv10 (cartSw 0) (cartSw 2) (cartSw k)
example : boxSubset (q0Sw 3) (Q0box10 3) = false := by decide +kernel

-- (b) in one frame's enclosure table (frame 1, vertices 3 and 5 swapped)
def Qz1Sw : List ((Int × Int) × (Int × Int)) :=
  (Qz10_1.set 3 (Qz10_1.getD 5 ((0, 0), (0, 0)))).set 5 (Qz10_1.getD 3 ((0, 0), (0, 0)))
def Z10_1Sw : Frame31Z 10 := { Z10_1 with Qz := Qz1Sw }
example : (∀ m : Fin 10, Z10_1Sw.toFrame31.Q m = Qref10 1 m) = False := by
  apply propext; constructor
  · intro h; have := h 3; revert this; decide +kernel
  · intro h; exact h.elim

-- (c) in one frame's edge list (frame 2: unit edge (2,3) relabelled (2,4))
def Z10_2SwE : Frame31Z 10 :=
  { Z10_2 with edges := Z10_2.edges.set 3 ⟨2, 4, false⟩ }
example : decide (Z10_2SwE.edges = (unitEdges10.map fun e => (⟨e.1, e.2, false⟩ : Edge 10)) ++
    ((diamEdges10.filter fun e => e ≠ (Z10_2SwE.a, Z10_2SwE.b)).map fun e => ⟨e.1, e.2, true⟩))
    = false := by decide +kernel

-- (d) in one frame's anchors (frame 3 anchors swapped (3,4) → (4,3))
def Z10_3SwA : Frame31Z 10 := { Z10_3 with a := 4, b := 3 }
example : decide (diamEdges10.getD 3 (0, 0) = (Z10_3SwA.a, Z10_3SwA.b)) = false := by decide +kernel

/-! ### A4. Brackets that do not contain the root -/

example : decide (Bracket10 (7713455164157 / 10 ^ 12) (772 / 100)) = false := by decide +kernel
example : decide (Bracket10 (771 / 100) (7713455164156 / 10 ^ 12)) = false := by decide +kernel
example : decide (Bracket10 (770 / 100) (771 / 100)) = false := by decide +kernel
example : decide (Bracket10 zTightHi zTightHi) = false := by decide +kernel
-- a bracket outside [7.71, 7.72] around another real root is rejected by definition
example : decide (Bracket10 (1 / 2) (772 / 100)) = false := by decide +kernel

/-! ### A5. Quotient witness off by one (several positions and edges) -/

def tamperQ (t pos : ℕ) (d : ℤ) : (Fin 10 × Fin 10 × Bool) × List ℤ :=
  let r := edgeAt t
  (r.1, r.2.set pos (r.2.getD pos 0 + d))

example : edgeCheck10 (tamperQ 1 63 1) = false := by decide +kernel
example : edgeCheck10 (tamperQ 5 30 (-1)) = false := by decide +kernel
example : edgeCheck10 (tamperQ 17 0 1) = false := by decide +kernel
-- zero-quotient edge (0, 1) given a nonzero quotient
example : edgeCheck10 ((edgeAt 0).1, [1]) = false := by decide +kernel
-- an edge relabelled to a non-edge with the same quotient
example : edgeCheck10 (((0, 3, false)), (edgeAt 1).2) = false := by decide +kernel

/-! ### A6. Krawczyk box shifted by 3 radii (vertex 4, x): inclusion fails -/

def shiftBox (k : Fin 10) (d : Int) : QIv × QIv :=
  let q := Q0z10.getD k.val ((0, 0), (0, 0))
  castBox D0c10 ((q.1.1 + d, q.1.2 + d), q.2)

-- radius 10^-36 is `D0c10 / 10^36` numerator units
example : boxSubset (q0Iv10 4) (shiftBox 4 (3 * (D0c10 / 10 ^ 36 : ℕ))) = false := by decide +kernel
example : boxSubset (q0Iv10 4) (shiftBox 4 0) = true := by decide +kernel

/-! ### A7. Square-root witness, `M10` scaling, cutoff -/

example : decide ((sqrtLo10 * (1 + 1 / 10 ^ 40)) * (sqrtLo10 * (1 + 1 / 10 ^ 40)) ≤ smIv10.lo)
    = false := by decide +kernel
example : LPoly.eqCheck A2c10 (LPoly.smul ((M10 + 1) * (M10 + 1)) (LPoly.mul dP10c dP10c))
    = false := by decide +kernel
example : decide (((L10 + 1 : ℤ) : ℚ) * zCertLo ≤ (U10 : ℚ) ^ 2) = false := by decide +kernel

/-! ### A8. Inactive-pair classification is not vacuous: an active pair fails the strict test -/

example : decide (uHi10 < (d2Iv10 0 1).lo ∧ (d2Iv10 0 1).hi < 1) = false := by decide +kernel
example : decide (uHi10 < (d2Iv10 0 2).lo ∧ (d2Iv10 0 2).hi < 1) = false := by decide +kernel

end L3Adv
