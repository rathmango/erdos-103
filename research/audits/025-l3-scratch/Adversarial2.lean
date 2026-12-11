import N12Cert

/-! Auditor's adversarial kernel tests (L3, M3a round 1). Each statement records what the Lean
side does on a tampered frame / candidate. -/

open N101213Core N12Cert

namespace L3Adv

/-! P1: frame 3, Lean row 5 (cert row 5), weight #7 doubled. Reference: REJECT (frame 3, dir 5). -/
theorem P1 : (Z12_3.setWeight 5 7 2341506350946).check = false := by decide +kernel

/-! P2: frame 4, `R_f` just below / above the exact threshold `R* ≈ 0.0146899946`. -/
theorem P2a : ({ Z12_4 with Rn := 459, Rd := 31250 } : Frame31Z 12).check = true := by decide +kernel
theorem P2b : ({ Z12_4 with Rn := 1469, Rd := 100000 } : Frame31Z 12).check = false := by
  decide +kernel

/-! P3: frame 1, `W = 10^12 + 1`. Reference: ACCEPT. -/
theorem P3 : ({ Z12_1 with W := 1000000000001 } : Frame31Z 12).check = true := by decide +kernel

/-! P4: frame 2, the `+e`/`-e` rows of vertex 0, x-axis swapped. Reference: REJECT (dir 0). -/
theorem P4 : ({ Z12_2 with wts := (Z12_2.wts.set 0 (Z12_2.wts.getD 1 [])).set 1 (Z12_2.wts.getD 0 []) }
    : Frame31Z 12).check = false := by decide +kernel

/-! P5: frame 5, one weight + 1. Reference: ACCEPT. -/
theorem P5 : (Z12_5.setWeight 7 4 1214609795610).check = true := by decide +kernel

/-! P6: frame 0, active unit edge (5, 9) dropped from the edge list (weights kept / column dropped). -/
theorem P6 : ({ Z12_0 with edges := edges12_0.eraseIdx 14 } : Frame31Z 12).check = false := by
  decide +kernel
theorem P6b : ({ Z12_0 with edges := edges12_0.eraseIdx 14, wts := Z12_0.wts.map (·.eraseIdx 14) }
    : Frame31Z 12).check = false := by decide +kernel

/-! P7: frame 0 with the anchors swapped: the integer check is symmetric in `a, b` and ACCEPTS;
the guard is the anchor hypothesis `qs F.a = (0, 0)` of `boxClosed_local`, which fails. -/
theorem P7_check : ({ Z12_0 with a := 11, b := 0 } : Frame31Z 12).check = true := by decide +kernel
theorem P7_guard : qs12cF 0 11 ≠ ((0, 0), (0, 0)) := by decide +kernel

/-! P8: a fake unit edge (0, 1) with weight 0 appended: the check ACCEPTS; the guard is `hunit`
(`distSq (q* 0) (q* 1) = 1 / z`), which is false: `‖S 0 - S 1‖² = 3`. -/
def fakeE : Edge 12 := ⟨0, 1, false⟩
def Z0fake : Frame31Z 12 :=
  { Z12_0 with
    edges := edges12_0 ++ [fakeE]
    wts := Z12_0.wts.map (fun r => if r = [] then r else r ++ [0]) }
theorem P8_check : Z0fake.check = true := by decide +kernel
theorem P8_guard : distSq (S12 0) (S12 1) = 3 := by
  have h : dsq3 (S12cF 0) (S12cF 1) = (3, 0) := by decide +kernel
  rw [S12_distSq, h, q3_rat]; norm_num

/-! P9: frame 0, vertex 1: x-enclosure collapsed to its upper endpoint (q* is irrational there).
The integer check still ACCEPTS; the guard `q* ∈ Q` (exact `ℚ(√3)` sign test) REJECTS. -/
def qzP : (Int × Int) × (Int × Int) :=
  ((671438315420176534288208945604385938994400686974968120601993006537173336852,
    671438315420176534288208945604385938994400686974968120601993006537173336852),
   (-561331735549937827543861437194849023897213851714634985257045941641553584852,
    -561331735549937827543861437194849023897213851714634985257045941641553584848))
theorem P9_check : ({ Z12_0 with Qz := Qz12_0.set 1 qzP } : Frame31Z 12).check = true := by
  decide +kernel
theorem P9_guard : q3inBox (castBox D12 qzP) (qs12cF 0 1) = false := by decide +kernel

/-! P10: frame 2 relabelled consistently by the transposition (5 6) (vertex 5 interior, 6 hull:
not an automorphism). The relabelled frame passes the integer check; the identity-labelling
frame equation against `S12` (hypothesis `hframe` of `boxClosed_local`) fails. -/
def sw (v : Fin 12) : Fin 12 := if v = 5 then 6 else if v = 6 then 5 else v
def Z2sw : Frame31Z 12 :=
  { Z12_2 with
    Qz := List.ofFn (fun m : Fin 12 => Z12_2.qz (sw m))
    edges := edges12_2.map (fun e => ⟨sw e.i, sw e.j, e.diam⟩)
    wts := List.ofFn (fun r : Fin 48 =>
      Z12_2.wts.getD (4 * (sw ⟨r.val / 4, by omega⟩).val + r.val % 4) []) }
theorem P10_check : Z2sw.check = true := by decide +kernel
theorem P10_guard : ¬ ∀ v w : Fin 12,
    q3mul (dsq3 (qs12cF 2 (sw v)) (qs12cF 2 (sw w))) (5, 2) = dsq3 (S12cF v) (S12cF w) := by
  decide +kernel

/-! P11: cutoff off by one: `L12 + 1 ≤ U12² / z12` is false (so `cutoff12` is tight). -/
theorem P11 : q3le (((L12 + 1 : Int) : ℚ) * 5, ((L12 + 1 : Int) : ℚ) * 2) ((U12 : ℚ) ^ 2, 0) = false := by
  decide +kernel
theorem P11_real : ¬ (((L12 + 1 : Int) : ℝ) ≤ (U12 : ℝ) ^ 2 / z12) := by
  intro h
  rw [le_div_iff₀ z12_pos] at h
  have hs : Real.sqrt 3 < 17320508075688773 / 10000000000000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs' : (17320508075688772 / 10000000000000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold z12 L12 U12 at h
  push_cast at h
  nlinarith

end L3Adv

#print axioms L3Adv.P1
#print axioms L3Adv.P2a
#print axioms L3Adv.P2b
#print axioms L3Adv.P3
#print axioms L3Adv.P4
#print axioms L3Adv.P5
#print axioms L3Adv.P6
#print axioms L3Adv.P6b
#print axioms L3Adv.P7_check
#print axioms L3Adv.P7_guard
#print axioms L3Adv.P8_check
#print axioms L3Adv.P8_guard
#print axioms L3Adv.P9_check
#print axioms L3Adv.P9_guard
#print axioms L3Adv.P10_check
#print axioms L3Adv.P10_guard
#print axioms L3Adv.P11
#print axioms L3Adv.P11_real

-- control: must fail
example : (N12Cert.Z12_0.setWeight 4 7 0).check = true := by decide +kernel

