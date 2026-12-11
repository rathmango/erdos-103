import N10Replay.P0

open N101213VM N10Replay

/-! L3 tamper `T08_delegate_control` (expected: PASS). peeled chunk 3 with its own dependency list [k2]. -/

theorem t : verifyChunk env10 k3 [k2] c3 = true := by decide +kernel
