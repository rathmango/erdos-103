import N10Replay.S14

open N101213VM N10Replay

/-! L3 tamper `T01_seg_end_shifted` (expected: FAIL). seg865 with the end position of seg866 (boundary moved without chunks). -/

theorem t : segOK env10 (nat_lit 75440175672) (nat_lit 75440175705) s865 = true := by decide +kernel
