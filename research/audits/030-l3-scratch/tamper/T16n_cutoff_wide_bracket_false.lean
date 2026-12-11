import N10Cert.Root

open N101213Core N10Cert

/-! L3 tamper `T16_cutoff_wide_bracket` (expected: PASS, the tampered check is proved false). cutoff from the published bracket end 7.72 instead of zCertHi. -/

theorem t : ¬ ((L10 : ℚ) * (772 / 100) ≤ (U10 : ℚ) ^ 2) := by decide +kernel
