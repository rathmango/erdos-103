module

public import N12Cert.FrameData

/-!
# `N12Cert`: single-value tampers of the 6 local frames

GENERATED FILE — do not edit. Regenerate with
`python3 -B -I gen_n10_12_13/gen_n12_lean.py` (stdlib, exact arithmetic).

Source: `proofs/n12_exact/n12_certificate.json.gz`,
sha256 `175e88672382823f2184c9def4302f167331235c6bd74c4f8fc2f59b29324002`.

Three tampered copies of every frame certificate, each differing from `Z12_f` in one value:

* `Z12_f_tw` — the largest weight of the first direction row (`local_frames[f].weights[0]`)
  is replaced by `0`;
* `Z12_f_tR` — `R_f = 1/100` is replaced by `1/50`;
* `Z12_f_tW` — `weight_scale = 10 ^ 12` is replaced by `5 * 10 ^ 11`.

The reference verifier rejects each of them (`gen_n10_12_13/n12_lock4_diff.py`); the Lean
checks evaluate to `false` (`N12Cert/Tamper.lean`).
-/

@[expose] public section

namespace N12Cert

open N101213Core

/-- Frame 0: weight `1524519052838` (certificate row 0, position 7; table row
4) replaced by `0`. -/
def Z12_0_tw : Frame31Z 12 := Z12_0.setWeight 4 7 0

/-- Frame 0: `R_f` replaced by `1/50`. -/
def Z12_0_tR : Frame31Z 12 := { Z12_0 with Rn := 1, Rd := 50 }

/-- Frame 0: `weight_scale` replaced by `500000000000`. -/
def Z12_0_tW : Frame31Z 12 := { Z12_0 with W := 500000000000 }

/-- Frame 1: weight `1524519052838` (certificate row 0, position 12; table row
0) replaced by `0`. -/
def Z12_1_tw : Frame31Z 12 := Z12_1.setWeight 0 12 0

/-- Frame 1: `R_f` replaced by `1/50`. -/
def Z12_1_tR : Frame31Z 12 := { Z12_1 with Rn := 1, Rd := 50 }

/-- Frame 1: `weight_scale` replaced by `500000000000`. -/
def Z12_1_tW : Frame31Z 12 := { Z12_1 with W := 500000000000 }

/-- Frame 2: weight `1341506350946` (certificate row 0, position 12; table row
0) replaced by `0`. -/
def Z12_2_tw : Frame31Z 12 := Z12_2.setWeight 0 12 0

/-- Frame 2: `R_f` replaced by `1/50`. -/
def Z12_2_tR : Frame31Z 12 := { Z12_2 with Rn := 1, Rd := 50 }

/-- Frame 2: `weight_scale` replaced by `500000000000`. -/
def Z12_2_tW : Frame31Z 12 := { Z12_2 with W := 500000000000 }

/-- Frame 3: weight `1341506350946` (certificate row 0, position 1; table row
0) replaced by `0`. -/
def Z12_3_tw : Frame31Z 12 := Z12_3.setWeight 0 1 0

/-- Frame 3: `R_f` replaced by `1/50`. -/
def Z12_3_tR : Frame31Z 12 := { Z12_3 with Rn := 1, Rd := 50 }

/-- Frame 3: `weight_scale` replaced by `500000000000`. -/
def Z12_3_tW : Frame31Z 12 := { Z12_3 with W := 500000000000 }

/-- Frame 4: weight `1933012701892` (certificate row 0, position 20; table row
0) replaced by `0`. -/
def Z12_4_tw : Frame31Z 12 := Z12_4.setWeight 0 20 0

/-- Frame 4: `R_f` replaced by `1/50`. -/
def Z12_4_tR : Frame31Z 12 := { Z12_4 with Rn := 1, Rd := 50 }

/-- Frame 4: `weight_scale` replaced by `500000000000`. -/
def Z12_4_tW : Frame31Z 12 := { Z12_4 with W := 500000000000 }

/-- Frame 5: weight `1000000000000` (certificate row 0, position 1; table row
0) replaced by `0`. -/
def Z12_5_tw : Frame31Z 12 := Z12_5.setWeight 0 1 0

/-- Frame 5: `R_f` replaced by `1/50`. -/
def Z12_5_tR : Frame31Z 12 := { Z12_5 with Rn := 1, Rd := 50 }

/-- Frame 5: `weight_scale` replaced by `500000000000`. -/
def Z12_5_tW : Frame31Z 12 := { Z12_5 with W := 500000000000 }

end N12Cert
