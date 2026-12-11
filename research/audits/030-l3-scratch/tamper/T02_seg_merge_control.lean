import N10Replay.S14

open N101213VM N10Replay

/-! L3 tamper `T02_seg_merge_control` (expected: PASS). seg865 and seg866 merged into one segment with consistent positions. -/

theorem t : segOK env10 (nat_lit 75440175672) (nat_lit 75440175705) (.node s865 s866) = true := by decide +kernel
