module

public import N12Cert.FrameData

/-!
# `N12Cert`: kernel evaluation of the Lemma 3.1 check, frame 1

`Z12_1.check = true` by kernel reduction (`decide +kernel`). One file per frame, so that the
kernel cost of each frame can be measured separately.
-/

@[expose] public section

namespace N12Cert

open N101213Core

/-- The integer Lemma 3.1 check of frame 1 passes (all 40 signed directions). -/
theorem Z12_1_check : Z12_1.check = true := by decide +kernel

end N12Cert
