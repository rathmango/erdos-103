import N10Cert
set_option pp.fullNames true
set_option pp.numericTypes true
#check @N10Cert.n10_conditional
#print N10Cert.Cover10
#check @N10Cert.n10_conditional_existsUnique
#print N10Cert.P10
#check @Erdos103.minDiam
#check @Erdos103.h
-- Cover10 is exactly the box-cover hypothesis of the closing theorem at k = 8
example : N10Cert.Cover10 ↔ (∀ (s : ℝ) (X : Fin (8 + 2) → ℝ × ℝ), (N10Cert.U10 : ℝ) ^ 2 / N10Cert.z10 ≤ s →
    N101213Core.Admissible N10Cert.U10 s X → ∃ X', N101213Core.GridEquiv X X' ∧
      N101213Core.Admissible N10Cert.U10 s X' ∧ ∃ B : Fin (8 + 2) → N101213Core.IntBox,
        N101213Core.InBoxes B X' ∧ N101213Core.BoxClosed N10Cert.U10 N10Cert.z10 N10Cert.S10 B) :=
  Iff.rfl
-- Cover10's domain is non-empty: the normalized frame-0 copy of S10 is admissible at s = U^2/z10
-- (scaled by U10: X i = U10 • q0 i is not anchored at index 1, so we only record the scale fact)
example : (N10Cert.U10 : ℝ) ^ 2 / N10Cert.z10 > 0 := by
  have := N10Cert.z10_pos; have : (0:ℝ) < N10Cert.U10 := by exact_mod_cast N10Cert.U10_pos
  positivity
