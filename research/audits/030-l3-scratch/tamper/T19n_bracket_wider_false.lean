import N10Cert.Root

open N101213Core N10Cert

/-! L3 tamper `T19_bracket_wider` (expected: PASS, the tampered check is proved false). Bracket10 7.71 .. 7.73 (outside the published bracket). -/

theorem t : ¬ (Bracket10 (771 / 100) (773 / 100)) := by decide +kernel
