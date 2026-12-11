import N10Cert.Root

open N101213Core N10Cert

/-! L3 tamper `T14_L_plus1_cutoff` (expected: PASS, the tampered check is proved false). cutoff test with L10 + 1. -/

theorem t : ¬ (((L10 + 1 : ℤ) : ℚ) * zCertHi ≤ (U10 : ℚ) ^ 2) := by decide +kernel
