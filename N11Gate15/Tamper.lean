module

public import N11Gate15.VM

/-!
# Discriminating Kernel Tamper Suite (`D1`–`D9`) for `N11Gate15.VM`

Replaces the initial Gate 1.5-D prototype tests (`T1`–`T6`), of which 5/6 were
found during the independent `L3` mutation audit to be non-discriminating (still
rejected by unrelated checks when their named guards were disabled).

Each theorem `D1`–`D9` below is verified by the Lean 4 kernel (`verifyChunk60 = false`)
and was independently confirmed by mutation testing to become `true` when and only
when its targeted soundness guard in `N11Gate15.VM` is removed.
-/

namespace N11Gate15

public section

@[expose] public def tamperBox0 : Nat :=
  (nat_lit 0x953a73f28cc7fed07e6f597738c7070470c800002f8513a5800000811268100c3cb2a6d342d4b9c039cb3aff38000027c86444f1b5898878bc110745d2539e08ca5318f728b1dae400002633d624c42c365cb5eb8b80477674a0ba4e02870983e8f32e674be15712ac22d46a6a26082d25f542122fcd41ec46c)

/-- D1: Empty stream exercises the `active = false` completion guard in `vmAccepted`. -/
public theorem D1_empty_code :
    verifyChunk60 tamperBox0 .empty = false := rfl

/-- D2: Kind-1 `E_STEP` with `k = 0` exercises the upper A3 witness guard `U² ≤ k² + minO²`. -/
public theorem D2_a3_upper_k0 :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x4053) (nat_lit 0x0) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D3: Kind-3 `E_STEP` with `k = 2^25` exercises the lower A3 witness guard `k² + maxO² ≤ L11`. -/
public theorem D3_a3_lower_bigk :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x2000000c053) (nat_lit 0x0) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D4: Kind-2 `E_STEP` violating `b < c + k` exercises the lower A3 side-selection guard. -/
public theorem D4_a3_side :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x3e8a073) (nat_lit 0x0) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D5: Self-pair (`i = j`) lower Farkas term exercises the soundness-critical `i < j` guard. -/
public theorem D5_farkas_selfpair :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x984) (nat_lit 0x5) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D6: Self-pair (`wi = wj`) Cone-1 witness exercises the soundness-critical `wi < wj` guard. -/
public theorem D6_cone_selfpair :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x20000100001226) (nat_lit 0x0) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D7: `E_GAP` on a diameter-compatible pair exercises the `gap² > U²` guard. -/
public theorem D7_egap_false :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x643) (nat_lit 0x0) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D8: `E_REACH` on a unit-compatible pair exercises the `reach² < L11` guard. -/
public theorem D8_ereach_false :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x64b) (nat_lit 0x0) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

/-- D9: Non-separating Farkas accumulator exercises the strict `rp + mn < mp + rn` finish guard. -/
public theorem D9_farkas_nonsep :
    verifyChunk60 tamperBox0 (.blk4 (nat_lit 0x99c) (nat_lit 0x5) (nat_lit 0x0) (nat_lit 0x0)) = false := rfl

end

end N11Gate15
