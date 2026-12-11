import N101213Sound.Tables10

open N101213Core N101213VM N101213Sound N10Cert

/-! L3 tamper `T18_env_S_plus1` (expected: FAIL). env10 with S + 1: scalar check. -/

theorem t : chunkTablesCheck ({ env10 with S := env10.S + 1 } : Env) U10 Fs10 = true := by decide +kernel
