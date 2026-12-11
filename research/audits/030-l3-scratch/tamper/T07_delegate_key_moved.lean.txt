import N10Replay.P0

open N101213VM N10Replay

/-! L3 tamper `T07_delegate_key_moved` (expected: FAIL). peeled chunk 3 with dependency k1 instead of k2. -/

theorem t : verifyChunk env10 k3 [k1] c3 = true := by decide +kernel
