module

public import N13Cert.TamperData
public import N13Cert.Root

/-!
# `N13Cert`: tamper tests of the Lemma 3.1 check

For each of the 6 frames, three single-value tampers (one weight, `R_f`, `weight_scale`; see
`TamperData.lean`) make the integer check evaluate to `false` in the kernel. The reference
verifier rejects the same tampered certificates (`gen_n13_12_13/n13_lock4_diff.py`).

Also: two tampered polynomial edge identities (a changed quotient coefficient, a flipped edge
kind) fail `edgeCheck13`, and a bracket to the right of the root fails `Bracket13`.
-/

@[expose] public section

namespace N13Cert

open N101213Core

theorem Z13_0_tw_rejected : Z13_0_tw.check = false := by decide +kernel

theorem Z13_0_tR_rejected : Z13_0_tR.check = false := by decide +kernel

theorem Z13_0_tW_rejected : Z13_0_tW.check = false := by decide +kernel

theorem Z13_1_tw_rejected : Z13_1_tw.check = false := by decide +kernel

theorem Z13_1_tR_rejected : Z13_1_tR.check = false := by decide +kernel

theorem Z13_1_tW_rejected : Z13_1_tW.check = false := by decide +kernel

theorem Z13_2_tw_rejected : Z13_2_tw.check = false := by decide +kernel

theorem Z13_2_tR_rejected : Z13_2_tR.check = false := by decide +kernel

theorem Z13_2_tW_rejected : Z13_2_tW.check = false := by decide +kernel

theorem Z13_3_tw_rejected : Z13_3_tw.check = false := by decide +kernel

theorem Z13_3_tR_rejected : Z13_3_tR.check = false := by decide +kernel

theorem Z13_3_tW_rejected : Z13_3_tW.check = false := by decide +kernel

theorem Z13_4_tw_rejected : Z13_4_tw.check = false := by decide +kernel

theorem Z13_4_tR_rejected : Z13_4_tR.check = false := by decide +kernel

theorem Z13_4_tW_rejected : Z13_4_tW.check = false := by decide +kernel

theorem Z13_5_tw_rejected : Z13_5_tw.check = false := by decide +kernel

theorem Z13_5_tR_rejected : Z13_5_tR.check = false := by decide +kernel

theorem Z13_5_tW_rejected : Z13_5_tW.check = false := by decide +kernel

/-! ### Tampered polynomial edge identities -/

theorem rurEdge13_tQ_rejected : edgeCheck13 rurEdge13_tQ = false := by decide +kernel

theorem rurEdge13_tK_rejected : edgeCheck13 rurEdge13_tK = false := by decide +kernel

/-- A bracket to the right of the root is not a sign-change bracket. -/
theorem bracket_right_rejected : ¬ Bracket13 zTightHi (994 / 100) := by decide +kernel

end N13Cert
