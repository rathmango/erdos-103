module

public import N12Cert.TamperData

/-!
# `N12Cert`: tamper tests of the Lemma 3.1 check

For each of the 6 frames, three single-value tampers (one weight, `R_f`, `weight_scale`; see
`TamperData.lean`) make the integer check evaluate to `false` in the kernel. The reference
verifier rejects the same tampered certificates (`gen_n10_12_13/n12_lock4_diff.py`).
-/

@[expose] public section

namespace N12Cert

open N101213Core

theorem Z12_0_tw_rejected : Z12_0_tw.check = false := by decide +kernel

theorem Z12_0_tR_rejected : Z12_0_tR.check = false := by decide +kernel

theorem Z12_0_tW_rejected : Z12_0_tW.check = false := by decide +kernel

theorem Z12_1_tw_rejected : Z12_1_tw.check = false := by decide +kernel

theorem Z12_1_tR_rejected : Z12_1_tR.check = false := by decide +kernel

theorem Z12_1_tW_rejected : Z12_1_tW.check = false := by decide +kernel

theorem Z12_2_tw_rejected : Z12_2_tw.check = false := by decide +kernel

theorem Z12_2_tR_rejected : Z12_2_tR.check = false := by decide +kernel

theorem Z12_2_tW_rejected : Z12_2_tW.check = false := by decide +kernel

theorem Z12_3_tw_rejected : Z12_3_tw.check = false := by decide +kernel

theorem Z12_3_tR_rejected : Z12_3_tR.check = false := by decide +kernel

theorem Z12_3_tW_rejected : Z12_3_tW.check = false := by decide +kernel

theorem Z12_4_tw_rejected : Z12_4_tw.check = false := by decide +kernel

theorem Z12_4_tR_rejected : Z12_4_tR.check = false := by decide +kernel

theorem Z12_4_tW_rejected : Z12_4_tW.check = false := by decide +kernel

theorem Z12_5_tw_rejected : Z12_5_tw.check = false := by decide +kernel

theorem Z12_5_tR_rejected : Z12_5_tR.check = false := by decide +kernel

theorem Z12_5_tW_rejected : Z12_5_tW.check = false := by decide +kernel

end N12Cert
