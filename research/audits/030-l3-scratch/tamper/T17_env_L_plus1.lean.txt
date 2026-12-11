import N101213Sound.Tables10

open N101213Core N101213VM N101213Sound N10Cert

/-! L3 tamper `T17_env_L_plus1` (expected: FAIL). env10 with geo.L + 1 against L10. -/

theorem t : ((({ env10 with geo := ⟨10, env10.geo.U2, env10.geo.L + 1⟩ } : Env).geo.L : ℕ) : ℤ) = L10 := by
  decide +kernel
