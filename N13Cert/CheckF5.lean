module

public import N13Cert.FrameData

/-!
# `N13Cert`: kernel evaluation of the Lemma 3.1 check, frame 5

`Z13_5_check` — the integer Lemma 3.1 check of frame 5 (44 directions, 24 active edges),
by kernel evaluation. One file per frame, so that the kernel time and memory of each check
can be measured separately.
-/

@[expose] public section

namespace N13Cert

open N101213Core

theorem Z13_5_check : Z13_5.check = true := by decide +kernel

end N13Cert
