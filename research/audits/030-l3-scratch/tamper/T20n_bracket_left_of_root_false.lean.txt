import N10Cert.Root

open N101213Core N10Cert

/-! L3 tamper `T20_bracket_left_of_root` (expected: PASS, the tampered check is proved false). Bracket10 7.71 .. 7.713455164156 (left of the root: no sign change). -/

theorem t : ¬ (Bracket10 (771 / 100) (7713455164156 / 1000000000000)) := by decide +kernel
