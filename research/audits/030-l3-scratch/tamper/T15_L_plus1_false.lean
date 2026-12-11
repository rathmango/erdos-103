import N10Cert.Root

open N101213Core N10Cert

/-! L3 tamper `T15_L_plus1_false` (expected: PASS). proof that the cutoff L10 + 1 <= U10^2 / z10 is false. -/

theorem t : (U10 : ℝ) ^ 2 / z10 < ((L10 + 1 : ℤ) : ℝ) := by
  have hq : (U10 : ℚ) ^ 2 < ((L10 + 1 : ℤ) : ℚ) * zCertLo := by decide +kernel
  have hr : ((U10 : ℚ) : ℝ) ^ 2 < (((L10 + 1 : ℤ) : ℚ) : ℝ) * ((zCertLo : ℚ) : ℝ) := by exact_mod_cast hq
  have hz := z10_mem_cert.1
  have hpos := z10_pos
  have e1 : ((U10 : ℚ) : ℝ) = (U10 : ℝ) := by norm_cast
  have e2 : (((L10 + 1 : ℤ) : ℚ) : ℝ) = ((L10 + 1 : ℤ) : ℝ) := by norm_cast
  rw [e1, e2] at hr
  have hL : (0 : ℝ) ≤ ((L10 + 1 : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ L10 + 1 := by decide
    exact_mod_cast this
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hz hL]
