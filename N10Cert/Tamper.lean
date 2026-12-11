module

public import N10Cert.TamperData
public import N10Cert.Root

/-!
# `N10Cert`: tamper tests of the Lemma 3.1 check

For each of the 5 frames, three single-value tampers (one weight, `R_f`, `weight_scale`; see
`TamperData.lean`) make the integer check evaluate to `false` in the kernel. The reference
verifier rejects the same tampered certificates (`gen_n10_12_13/n10_lock4_diff.py`).

Also: two tampered polynomial edge identities (a changed quotient coefficient, a flipped edge
kind) fail `edgeCheck10`, and a bracket to the right of the root fails `Bracket10`.
-/

@[expose] public section

namespace N10Cert

open N101213Core

theorem Z10_0_tw_rejected : Z10_0_tw.check = false := by decide +kernel

theorem Z10_0_tR_rejected : Z10_0_tR.check = false := by decide +kernel

theorem Z10_0_tW_rejected : Z10_0_tW.check = false := by decide +kernel

theorem Z10_1_tw_rejected : Z10_1_tw.check = false := by decide +kernel

theorem Z10_1_tR_rejected : Z10_1_tR.check = false := by decide +kernel

theorem Z10_1_tW_rejected : Z10_1_tW.check = false := by decide +kernel

theorem Z10_2_tw_rejected : Z10_2_tw.check = false := by decide +kernel

theorem Z10_2_tR_rejected : Z10_2_tR.check = false := by decide +kernel

theorem Z10_2_tW_rejected : Z10_2_tW.check = false := by decide +kernel

theorem Z10_3_tw_rejected : Z10_3_tw.check = false := by decide +kernel

theorem Z10_3_tR_rejected : Z10_3_tR.check = false := by decide +kernel

theorem Z10_3_tW_rejected : Z10_3_tW.check = false := by decide +kernel

theorem Z10_4_tw_rejected : Z10_4_tw.check = false := by decide +kernel

theorem Z10_4_tR_rejected : Z10_4_tR.check = false := by decide +kernel

theorem Z10_4_tW_rejected : Z10_4_tW.check = false := by decide +kernel

/-! ### Tampered polynomial edge identities -/

theorem rurEdge10_tQ_rejected : edgeCheck10 rurEdge10_tQ = false := by decide +kernel

theorem rurEdge10_tK_rejected : edgeCheck10 rurEdge10_tK = false := by decide +kernel

/-- A bracket to the right of the root is not a sign-change bracket. -/
theorem bracket_right_rejected : ¬ Bracket10 zTightHi (772 / 100) := by decide +kernel

end N10Cert
