module

public import N10Cert.FrameData

/-!
# `N10Cert`: kernel evaluation of the Lemma 3.1 check, frame 4

`Z10_4_check` — the integer Lemma 3.1 check of frame 4 (32 directions, 17 active edges),
by kernel evaluation. One file per frame, so that the kernel time and memory of each check
can be measured separately.
-/

@[expose] public section

namespace N10Cert

open N101213Core

theorem Z10_4_check : Z10_4.check = true := by decide +kernel

end N10Cert
