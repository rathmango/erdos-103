module

public import N11Gate2.VMSoundnessBase
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Positivity

/-!
# Gate 2A M2 (Part 2): Complete Real-Space Soundness of `N11Gate2.VM`

Proves `sorry`-free `ℝ²²` soundness for the entire `N11Gate2.VM` bytecode verifier:
- `checkCone1T_sound` (`OP_CONE1`, purely algebraic, zero trigonometry)
- `checkLocalRigidityT_sound` (`OP_LOCAL`, via `LocalFramesRefuted` interface)
- `vmStep_sound` (all 8 opcodes including `OP_DELEGATE` and `OP_EMPTY`)
- `runCode360S_sound`, `verifyChunk360_sound`, `boxCovered_sound`
- `coneOptimal_of_diamCount_min`: zero-calculus, zero-trigonometry proof that any
  `(diam, diamCount)`-minimizer satisfies `ConeOptimal`
-/

namespace N11Gate2

public section

/-! ### `OP_CONE1` Soundness (Purely Algebraic, Zero Trigonometry) -/

public theorem coneDotSign_sound {a b0 b1 hAbs : Nat} {hNeg isMax : Bool} {x : ℝ}
    (hx0 : (b0 : ℝ) ≤ x) (hx1 : x ≤ (b1 : ℝ)) :
    let h : ℝ := if hNeg = true then -(hAbs : ℝ) else (hAbs : ℝ)
    let res := coneDotSign a b0 b1 hAbs hNeg isMax
    if isMax = true then ((a : ℝ) - x) * h ≤ (res.1 : ℝ) - (res.2 : ℝ)
    else (res.1 : ℝ) - (res.2 : ℝ) ≤ ((a : ℝ) - x) * h := by
  have hh : (0 : ℝ) ≤ (hAbs : ℝ) := Nat.cast_nonneg hAbs
  unfold coneDotSign
  cases hNeg <;> cases isMax
  · dsimp only
    cases hble : Nat.ble b1 a
    · have hlt : a ≤ b1 := Nat.le_of_lt (ble_eq_false hble)
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hlt, Nat.cast_zero]
      nlinarith
    · have hle : b1 ≤ a := ble_eq_true hble
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hle, Nat.cast_zero]
      nlinarith
  · dsimp only
    cases hble : Nat.ble b0 a
    · have hlt : a ≤ b0 := Nat.le_of_lt (ble_eq_false hble)
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hlt, Nat.cast_zero]
      nlinarith
    · have hle : b0 ≤ a := ble_eq_true hble
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hle, Nat.cast_zero]
      nlinarith
  · dsimp only
    cases hble : Nat.ble a b0
    · have hlt : b0 ≤ a := Nat.le_of_lt (ble_eq_false hble)
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hlt, Nat.cast_zero]
      nlinarith
    · have hle : a ≤ b0 := ble_eq_true hble
      simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hle, Nat.cast_zero]
      nlinarith
  · dsimp only
    cases hble : Nat.ble a b1
    · have hlt : b1 ≤ a := Nat.le_of_lt (ble_eq_false hble)
      simp only [↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hlt, Nat.cast_zero]
      nlinarith
    · have hle : a ≤ b1 := ble_eq_true hble
      simp only [↓reduceIte, nat_mul_eq, nat_sub_eq,
        Nat.cast_mul, Nat.cast_sub hle, Nat.cast_zero]
      nlinarith

public theorem coneCheckPoint_sound {ax ay : Nat} {hxNeg : Bool} {hxAbs : Nat}
    {hyNeg : Bool} {hyAbs sMax : Nat} {bj : Box2} {p : ℝ × ℝ} {sStar : ℝ}
    (hp : InBox2 p bj) (hsMax : sStar ≤ (sMax : ℝ))
    (hchk : coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax bj = true) :
    let hx : ℝ := if hxNeg = true then -(hxAbs : ℝ) else (hxAbs : ℝ)
    let hy : ℝ := if hyNeg = true then -(hyAbs : ℝ) else (hyAbs : ℝ)
    (distSq ((ax : ℝ), (ay : ℝ)) p = sStar →
      ((ax : ℝ) - p.1) * hx + ((ay : ℝ) - p.2) * hy > 0) ∧
    (distSq ((ax : ℝ), (ay : ℝ)) p = (U2 : ℝ) →
      ((ax : ℝ) - p.1) * hx + ((ay : ℝ) - p.2) * hy < 0) := by
  rcases bj with ⟨bx0, bx1, by0, by1⟩
  rcases hp with ⟨hbx0, hbx1, hby0, hby1⟩
  dsimp only at hbx0 hbx1 hby0 hby1
  unfold coneCheckPoint at hchk; dsimp only at hchk
  have hgx : (natGap ax ax bx0 bx1 : ℝ) ^ 2 ≤ ((ax : ℝ) - p.1) ^ 2 :=
    natGap_sq_le (le_refl _) (le_refl _) hbx0 hbx1
  have hgy : (natGap ay ay by0 by1 : ℝ) ^ 2 ≤ ((ay : ℝ) - p.2) ^ 2 :=
    natGap_sq_le (le_refl _) (le_refl _) hby0 hby1
  have hrx : ((ax : ℝ) - p.1) ^ 2 ≤ (natReach ax ax bx0 bx1 : ℝ) ^ 2 :=
    sq_le_natReach_sq (le_refl _) (le_refl _) hbx0 hbx1
  have hry : ((ay : ℝ) - p.2) ^ 2 ≤ (natReach ay ay by0 by1 : ℝ) ^ 2 :=
    sq_le_natReach_sq (le_refl _) (le_refl _) hby0 hby1
  constructor
  · intro heq
    have hleR : (natGap ax ax bx0 bx1 : ℝ) ^ 2 + (natGap ay ay by0 by1 : ℝ) ^ 2 ≤ (sMax : ℝ) := by
      unfold distSq at heq; linarith
    have hleN : natGap ax ax bx0 bx1 * natGap ax ax bx0 bx1 +
        natGap ay ay by0 by1 * natGap ay ay by0 by1 ≤ sMax := by
      have : ((natGap ax ax bx0 bx1 * natGap ax ax bx0 bx1 +
          natGap ay ay by0 by1 * natGap ay ay by0 by1 : Nat) : ℝ) ≤ (sMax : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast this
    have hble : Nat.ble (Nat.add (Nat.mul (natGap ax ax bx0 bx1) (natGap ax ax bx0 bx1))
        (Nat.mul (natGap ay ay by0 by1) (natGap ay ay by0 by1))) sMax = true :=
      Nat.ble_eq.mpr hleN
    rw [hble] at hchk; dsimp only at hchk
    rcases hcx : coneDotSign ax bx0 bx1 hxAbs hxNeg false with ⟨px, nx⟩
    rcases hcy : coneDotSign ay by0 by1 hyAbs hyNeg false with ⟨py, ny⟩
    rw [hcx, hcy] at hchk; dsimp only at hchk
    cases hlt : nlt (Nat.add nx ny) (Nat.add px py)
    · rw [hlt] at hchk; dsimp only at hchk; cases hchk
    · have hltR : ((nx + ny : Nat) : ℝ) < ((px + py : Nat) : ℝ) := by
        exact_mod_cast nlt_eq_true hlt
      push_cast at hltR
      have sx := coneDotSign_sound (a := ax) (hAbs := hxAbs) (hNeg := hxNeg)
        (isMax := false) hbx0 hbx1
      have sy := coneDotSign_sound (a := ay) (hAbs := hyAbs) (hNeg := hyNeg)
        (isMax := false) hby0 hby1
      simp only [Bool.false_eq_true, ↓reduceIte, hcx, hcy] at sx sy
      linarith
  · intro heq
    have hgeR : (U2 : ℝ) ≤
        (natReach ax ax bx0 bx1 : ℝ) ^ 2 + (natReach ay ay by0 by1 : ℝ) ^ 2 := by
      unfold distSq at heq; linarith
    have hgeN : U2 ≤ natReach ax ax bx0 bx1 * natReach ax ax bx0 bx1 +
        natReach ay ay by0 by1 * natReach ay ay by0 by1 := by
      have : (U2 : ℝ) ≤ ((natReach ax ax bx0 bx1 * natReach ax ax bx0 bx1 +
          natReach ay ay by0 by1 * natReach ay ay by0 by1 : Nat) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast this
    have hble : Nat.ble U2 (Nat.add (Nat.mul (natReach ax ax bx0 bx1) (natReach ax ax bx0 bx1))
        (Nat.mul (natReach ay ay by0 by1) (natReach ay ay by0 by1))) = true :=
      Nat.ble_eq.mpr hgeN
    -- Split outer unitOk branch directly
    split at hchk
    · cases hchk
    · rw [hble] at hchk; dsimp only at hchk
      rcases hcx : coneDotSign ax bx0 bx1 hxAbs hxNeg true with ⟨px, nx⟩
      rcases hcy : coneDotSign ay by0 by1 hyAbs hyNeg true with ⟨py, ny⟩
      rw [hcx, hcy] at hchk; dsimp only at hchk
      have hltR : ((px + py : Nat) : ℝ) < ((nx + ny : Nat) : ℝ) := by
        exact_mod_cast nlt_eq_true hchk
      push_cast at hltR
      have sx := coneDotSign_sound (a := ax) (hAbs := hxAbs) (hNeg := hxNeg)
        (isMax := true) hbx0 hbx1
      have sy := coneDotSign_sound (a := ay) (hAbs := hyAbs) (hNeg := hyNeg)
        (isMax := true) hby0 hby1
      simp only [↓reduceIte, hcx, hcy] at sx sy
      linarith

public theorem boxReachSq_sound {bi bj : Box2} {p q : ℝ × ℝ}
    (hp : InBox2 p bi) (hq : InBox2 q bj) :
    distSq p q ≤ (boxReachSq bi bj : ℝ) := by
  rcases bi with ⟨ix0, ix1, iy0, iy1⟩
  rcases bj with ⟨jx0, jx1, jy0, jy1⟩
  have hx := sq_le_natReach_sq hp.1 hp.2.1 hq.1 hq.2.1
  have hy := sq_le_natReach_sq hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
  unfold boxReachSq distSq; dsimp only
  simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul]
  nlinarith

public theorem checkCone1T_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {st : State11T} (hP : InState11T P st)
    {a wi wj hxOff hyOff : Nat}
    (hchk : checkCone1T st a wi wj hxOff hyOff = true) : False := by
  unfold checkCone1T at hchk; dsimp only at hchk
  cases hg : band (Nat.ble a 1) (band (nlt wi wj) (nlt wj 11))
  · rw [hg] at hchk; dsimp only at hchk; cases hchk
  · rw [hg] at hchk; dsimp only at hchk
    rcases band_eq_true hg with ⟨ha_b, h2⟩
    rcases band_eq_true h2 with ⟨hwij_b, hwj_b⟩
    have ha : a ≤ 1 := ble_eq_true ha_b
    have hwij : wi < wj := nlt_eq_true hwij_b
    have hwj : wj < 11 := nlt_eq_true hwj_b
    have hwi : wi < 11 := Nat.lt_trans hwij hwj
    let hxNeg := nlt hxOff CONE_OFF
    let hxAbs := match hxNeg with
      | true => Nat.sub CONE_OFF hxOff | false => Nat.sub hxOff CONE_OFF
    let hyNeg := nlt hyOff CONE_OFF
    let hyAbs := match hyNeg with
      | true => Nat.sub CONE_OFF hyOff | false => Nat.sub hyOff CONE_OFF
    cases hzero : band (Nat.beq hxAbs 0) (Nat.beq hyAbs 0)
    · change (match band (Nat.beq hxAbs 0) (Nat.beq hyAbs 0) with
        | true => false | false => _) = true at hchk
      rw [hzero] at hchk; dsimp only at hchk
      let sMax := boxReachSq (State11T.get st wi) (State11T.get st wj)
      have hsMax : sStar ≤ (sMax : ℝ) := by
        have hne : (⟨wi, hwi⟩ : Fin 11) ≠ ⟨wj, hwj⟩ := fun h =>
          Nat.ne_of_lt hwij (congrArg Fin.val h)
        exact le_trans (hAdm.hsep _ _ hne)
          (boxReachSq_sound (hP ⟨wi, hwi⟩) (hP ⟨wj, hwj⟩))
      let ax := match Nat.beq a 0 with | true => OFFSET | false => OFFSET_PLUS_U
      let ay := OFFSET
      have ha11 : a < 11 := by omega
      have ha01 : a = 0 ∨ a = 1 := by omega
      have hPa : P ⟨a, ha11⟩ = ((ax : ℝ), (ay : ℝ)) := by
        rcases ha01 with rfl | rfl
        · dsimp only [ax, ay]; exact hAdm.h0
        · dsimp only [ax, ay]; exact hAdm.h1
      let hx : ℝ := if hxNeg = true then -(hxAbs : ℝ) else (hxAbs : ℝ)
      let hy : ℝ := if hyNeg = true then -(hyAbs : ℝ) else (hyAbs : ℝ)
      have hne0 : hx ≠ 0 ∨ hy ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hx0 : hxAbs = 0 := by
          have : (hxAbs : ℝ) = 0 := by
            dsimp only [hx] at hboth; split_ifs at hboth <;> linarith
          exact_mod_cast this
        have hy0 : hyAbs = 0 := by
          have : (hyAbs : ℝ) = 0 := by
            dsimp only [hy] at hboth; split_ifs at hboth <;> linarith
          exact_mod_cast this
        have : band (Nat.beq hxAbs 0) (Nat.beq hyAbs 0) = true := by
          simp [hx0, hy0, band]
        rw [this] at hzero; exact Bool.noConfusion hzero
      rcases st with ⟨⟨p0, p1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩
      dsimp only at hchk
      rcases band_eq_true hchk with ⟨cok0, hchk⟩
      rcases band_eq_true hchk with ⟨cok1, hchk⟩
      rcases band_eq_true hchk with ⟨cok2, hchk⟩
      rcases band_eq_true hchk with ⟨cok3, hchk⟩
      rcases band_eq_true hchk with ⟨cok4, hchk⟩
      rcases band_eq_true hchk with ⟨cok5, hchk⟩
      rcases band_eq_true hchk with ⟨cok6, hchk⟩
      rcases band_eq_true hchk with ⟨cok7, hchk⟩
      rcases band_eq_true hchk with ⟨cok8, hchk⟩
      rcases band_eq_true hchk with ⟨cok9, cok10⟩
      have hpt : ∀ j : Fin 11, j ≠ ⟨a, ha11⟩ →
          coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax
            (State11T.get ⟨⟨p0, p1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩ j.1) = true := by
        intro j hne
        rcases j with ⟨jv, hjv⟩
        interval_cases jv
        · rcases ha01 with rfl | rfl
          · exact False.elim (hne rfl)
          · exact cok0
        · rcases ha01 with rfl | rfl
          · exact cok1
          · exact False.elim (hne rfl)
        · exact cok2
        · exact cok3
        · exact cok4
        · exact cok5
        · exact cok6
        · exact cok7
        · exact cok8
        · exact cok9
        · exact cok10
      apply hAdm.hcone ⟨a, ha11⟩ ha01 hx hy hne0
      · intro j hne hds
        have hc := coneCheckPoint_sound (hP j) hsMax (hpt j hne)
        rw [hPa] at hds ⊢
        exact hc.1 hds
      · intro j hne hds
        have hc := coneCheckPoint_sound (hP j) hsMax (hpt j hne)
        rw [hPa] at hds ⊢
        exact hc.2 hds
    · change (match band (Nat.beq hxAbs 0) (Nat.beq hyAbs 0) with
        | true => false | false => _) = true at hchk
      rw [hzero] at hchk; dsimp only at hchk; cases hchk

/-! ### `OP_LOCAL` Soundness -/

public theorem natAbsDiff_eq_abs (a b : Nat) :
    (natAbsDiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natAbsDiff
  cases h : Nat.ble a b
  · have hlt : b ≤ a := Nat.le_of_lt (ble_eq_false h)
    have hltR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlt
    simp only [nat_sub_eq, Nat.cast_sub hlt, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ))]
  · have hle : a ≤ b := ble_eq_true h
    have hleR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
    simp only [nat_sub_eq, Nat.cast_sub hle]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]

private theorem beq_zero_ite (s c d : Nat) :
    (match Nat.beq s 0 with | true => c | false => d) = if s = 0 then c else d := by
  cases s <;> rfl

public theorem checkCorePtT_sound {st : State11T} {P : Fin 11 → ℝ × ℝ} (hP : InState11T P st)
    {slot : Nat} (hsl : slot < 11) {c : Pt2} {sx sy rad : Nat}
    (hchk : checkCorePtT st slot c sx sy rad = true) :
    InFrameCorePt (P ⟨slot, hsl⟩) c sx sy rad := by
  rcases c with ⟨cxs, cys⟩
  unfold checkCorePtT at hchk; dsimp only at hchk
  have hPi : InBox2 (P ⟨slot, hsl⟩) (State11T.get st slot) := hP ⟨slot, hsl⟩
  rcases hgb : State11T.get st slot with ⟨bx0, bx1, by0, by1⟩
  rw [hgb] at hPi hchk; dsimp only at hchk
  rcases hPi with ⟨hx0, hx1, hy0, hy1⟩
  dsimp only at hx0 hx1 hy0 hy1
  have hle : nmax (nmax (natAbsDiff bx0 (match Nat.beq sx 0 with | true => cxs | false => FIVE_U.sub cxs))
        (natAbsDiff bx1 (match Nat.beq sx 0 with | true => cxs | false => FIVE_U.sub cxs)))
      (nmax (natAbsDiff by0 (match Nat.beq sy 0 with | true => cys | false => FOUR_U.sub cys))
        (natAbsDiff by1 (match Nat.beq sy 0 with | true => cys | false => FOUR_U.sub cys))) + 1 ≤ rad :=
    ble_eq_true hchk
  rw [beq_zero_ite, beq_zero_ite] at hle
  set tx := if sx = 0 then cxs else FIVE_U.sub cxs
  set ty := if sy = 0 then cys else FOUR_U.sub cys
  rw [nmax_def, nmax_def, nmax_def] at hle
  have hleR : ((max (max (natAbsDiff bx0 tx) (natAbsDiff bx1 tx))
      (max (natAbsDiff by0 ty) (natAbsDiff by1 ty)) + 1 : Nat) : ℝ) ≤ (rad : ℝ) := by
    exact_mod_cast hle
  push_cast [Nat.cast_max] at hleR
  rw [natAbsDiff_eq_abs, natAbsDiff_eq_abs, natAbsDiff_eq_abs, natAbsDiff_eq_abs] at hleR
  unfold InFrameCorePt; dsimp only
  have hx_a : |(bx0 : ℝ) - (tx : ℝ)| ≤ (rad : ℝ) - 1 := by
    have := le_max_left (max |(bx0 : ℝ) - tx| |(bx1 : ℝ) - tx|)
      (max |(by0 : ℝ) - ty| |(by1 : ℝ) - ty|)
    have := le_max_left |(bx0 : ℝ) - tx| |(bx1 : ℝ) - tx|
    linarith
  have hx_b : |(bx1 : ℝ) - (tx : ℝ)| ≤ (rad : ℝ) - 1 := by
    have := le_max_left (max |(bx0 : ℝ) - tx| |(bx1 : ℝ) - tx|)
      (max |(by0 : ℝ) - ty| |(by1 : ℝ) - ty|)
    have := le_max_right |(bx0 : ℝ) - tx| |(bx1 : ℝ) - tx|
    linarith
  have hy_a : |(by0 : ℝ) - (ty : ℝ)| ≤ (rad : ℝ) - 1 := by
    have := le_max_right (max |(bx0 : ℝ) - tx| |(bx1 : ℝ) - tx|)
      (max |(by0 : ℝ) - ty| |(by1 : ℝ) - ty|)
    have := le_max_left |(by0 : ℝ) - ty| |(by1 : ℝ) - ty|
    linarith
  have hy_b : |(by1 : ℝ) - (ty : ℝ)| ≤ (rad : ℝ) - 1 := by
    have := le_max_right (max |(bx0 : ℝ) - tx| |(bx1 : ℝ) - tx|)
      (max |(by0 : ℝ) - ty| |(by1 : ℝ) - ty|)
    have := le_max_right |(by0 : ℝ) - ty| |(by1 : ℝ) - ty|
    linarith
  rw [abs_le] at hx_a hx_b hy_a hy_b
  constructor
  · have hpx : |(P ⟨slot, hsl⟩).1 - (tx : ℝ)| ≤ (rad : ℝ) - 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hpy : |(P ⟨slot, hsl⟩).2 - (ty : ℝ)| ≤ (rad : ℝ) - 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

public theorem distinctFrom_not_mem {x : Nat} {xs : List Nat}
    (h : distinctFrom x xs = true) : ∀ y ∈ xs, x ≠ y := by
  induction xs with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    unfold distinctFrom at h
    rcases band_eq_true h with ⟨hxz, hzs⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ne1_eq_true hxz
    · exact ih hzs y hy'

public theorem allDistinct_nodup {xs : List Nat} (h : allDistinct xs = true) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold allDistinct at h
    rcases band_eq_true h with ⟨hd, hrest⟩
    exact List.nodup_cons.mpr ⟨fun hmem => distinctFrom_not_mem hd x hmem rfl, ih hrest⟩

public theorem checkLocalRigidityT_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {st : State11T} (hP : InState11T P st)
    {fIdx sx sy labels40 : Nat}
    (hchk : checkLocalRigidityT st fIdx sx sy labels40 = true) : False := by
  unfold checkLocalRigidityT at hchk; dsimp only at hchk
  cases hsxy : band (Nat.ble sx 1) (Nat.ble sy 1)
  · rw [hsxy] at hchk; dsimp only at hchk; cases hchk
  · rw [hsxy] at hchk; dsimp only at hchk
    rcases band_eq_true hsxy with ⟨hsx_b, hsy_b⟩
    cases hfr : getFrame fIdx with
    | none => rw [hfr] at hchk; dsimp only at hchk; cases hchk
    | some fr =>
      rcases fr with ⟨fa, fb, rad, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
      rw [hfr] at hchk; dsimp only at hchk
      let l0 := Nat.mod labels40 SHIFT_16; let r0 := Nat.div labels40 SHIFT_16
      let l1 := Nat.mod r0 SHIFT_16;       let r1 := Nat.div r0 SHIFT_16
      let l2 := Nat.mod r1 SHIFT_16;       let r2 := Nat.div r1 SHIFT_16
      let l3 := Nat.mod r2 SHIFT_16;       let r3 := Nat.div r2 SHIFT_16
      let l4 := Nat.mod r3 SHIFT_16;       let r4 := Nat.div r3 SHIFT_16
      let l5 := Nat.mod r4 SHIFT_16;       let r5 := Nat.div r4 SHIFT_16
      let l6 := Nat.mod r5 SHIFT_16;       let r6 := Nat.div r5 SHIFT_16
      let l7 := Nat.mod r6 SHIFT_16;       let r7 := Nat.div r6 SHIFT_16
      let l8 := Nat.mod r7 SHIFT_16;       let r8 := Nat.div r7 SHIFT_16
      let l9 := Nat.mod r8 SHIFT_16
      split at hchk
      · cases hchk
      · rename_i hinB
        cases hdist : allDistinct [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]
        · rw [hdist] at hchk; dsimp only at hchk; cases hchk
        · rw [hdist] at hchk; dsimp only at hchk
          split at hchk
          · cases hchk
          · rename_i hlab
            rcases band_eq_true hinB with ⟨hb0, hinB⟩
            rcases band_eq_true hinB with ⟨hb1, hinB⟩
            rcases band_eq_true hinB with ⟨hb2, hinB⟩
            rcases band_eq_true hinB with ⟨hb3, hinB⟩
            rcases band_eq_true hinB with ⟨hb4, hinB⟩
            rcases band_eq_true hinB with ⟨hb5, hinB⟩
            rcases band_eq_true hinB with ⟨hb6, hinB⟩
            rcases band_eq_true hinB with ⟨hb7, hinB⟩
            rcases band_eq_true hinB with ⟨hb8, hb9⟩
            rcases band_eq_true hchk with ⟨hc0, hchk⟩
            rcases band_eq_true hchk with ⟨hc1, hchk⟩
            rcases band_eq_true hchk with ⟨hc2, hchk⟩
            rcases band_eq_true hchk with ⟨hc3, hchk⟩
            rcases band_eq_true hchk with ⟨hc4, hchk⟩
            rcases band_eq_true hchk with ⟨hc5, hchk⟩
            rcases band_eq_true hchk with ⟨hc6, hchk⟩
            rcases band_eq_true hchk with ⟨hc7, hchk⟩
            rcases band_eq_true hchk with ⟨hc8, hc9⟩
            let lbl : Fin 10 → Fin 11 := fun k =>
              match k with
              | ⟨0, _⟩ => ⟨l0, nlt_eq_true hb0⟩ | ⟨1, _⟩ => ⟨l1, nlt_eq_true hb1⟩
              | ⟨2, _⟩ => ⟨l2, nlt_eq_true hb2⟩ | ⟨3, _⟩ => ⟨l3, nlt_eq_true hb3⟩
              | ⟨4, _⟩ => ⟨l4, nlt_eq_true hb4⟩ | ⟨5, _⟩ => ⟨l5, nlt_eq_true hb5⟩
              | ⟨6, _⟩ => ⟨l6, nlt_eq_true hb6⟩ | ⟨7, _⟩ => ⟨l7, nlt_eq_true hb7⟩
              | ⟨8, _⟩ => ⟨l8, nlt_eq_true hb8⟩ | ⟨9, _⟩ => ⟨l9, nlt_eq_true hb9⟩
            have hnodup := allDistinct_nodup hdist
            have hinj : Function.Injective lbl := by
              intro a b hab
              have hval : (lbl a).1 = (lbl b).1 := congrArg Fin.val hab
              have hnodup' : ∀ i j : Fin 10,
                  [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9][i.1]'(by simp) =
                  [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9][j.1]'(by simp) → i = j := by
                intro i j hij
                exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
              apply hnodup'
              rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
              interval_cases av <;> interval_cases bv <;> first | rfl | exact hval
            have hlabelAt : ∀ (m : Nat) (hm : m < 10),
                labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 m = (lbl ⟨m, hm⟩).1 := by
              intro m hm; interval_cases m <;> rfl
            rcases band_eq_true hlab with ⟨hla_b, hlb_b⟩
            have hla : labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 fa = if sx = 0 then 0 else 1 := by
              have h1 := beq_eq_true hla_b
              cases sx
              · exact h1
              · simpa [Nat.beq] using h1
            have hlb : labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 fb = if sx = 0 then 1 else 0 := by
              have h1 := beq_eq_true hlb_b
              cases sx
              · exact h1
              · simpa [Nat.beq] using h1
            apply hAdm.hlocal fIdx sx sy _ hfr (ble_eq_true hsx_b) (ble_eq_true hsy_b) lbl hinj
              (fun hfa => by rw [← hlabelAt fa hfa, hla])
              (fun hfb => by rw [← hlabelAt fb hfb, hlb])
            intro k
            rcases k with ⟨kv, hkv⟩
            interval_cases kv
            · exact checkCorePtT_sound hP (nlt_eq_true hb0) hc0
            · exact checkCorePtT_sound hP (nlt_eq_true hb1) hc1
            · exact checkCorePtT_sound hP (nlt_eq_true hb2) hc2
            · exact checkCorePtT_sound hP (nlt_eq_true hb3) hc3
            · exact checkCorePtT_sound hP (nlt_eq_true hb4) hc4
            · exact checkCorePtT_sound hP (nlt_eq_true hb5) hc5
            · exact checkCorePtT_sound hP (nlt_eq_true hb6) hc6
            · exact checkCorePtT_sound hP (nlt_eq_true hb7) hc7
            · exact checkCorePtT_sound hP (nlt_eq_true hb8) hc8
            · exact checkCorePtT_sound hP (nlt_eq_true hb9) hc9

/-! ### Complete VM Loop Invariant & `BoxCovered` Soundness -/

/-- Semantic loop invariant preserved by every `vmStep` and bytecode driver. -/
@[expose] public def VMInv (P : Fin 11 → ℝ × ℝ) (vm : VMState) : Prop :=
  vm.ok = true →
  (∀ k ∈ vm.deps, ¬ InState11T P (unpackKey k)) ∧
  ((vm.active = true ∧ InState11T P vm.cur ∧ FarkasValid P vm.fAcc) ∨
   (∃ st ∈ vm.stack, InState11T P st))

public theorem vmFail_inv (P : Fin 11 → ℝ × ℝ) (vm : VMState) :
    VMInv P (vmFail vm) := by
  intro hok
  rcases vm with ⟨_, _, _, _, _, _, _⟩
  exact Bool.noConfusion hok

public theorem vmCloseLeaf_inv {P : Fin 11 → ℝ × ℝ} {cur : State11T}
    {stack : List State11T} {deps : List BoxKey}
    (hdeps : ∀ k ∈ deps, ¬ InState11T P (unpackKey k))
    (hstk : ∃ st ∈ stack, InState11T P st) :
    VMInv P (vmCloseLeaf cur stack deps) := by
  intro _
  cases stack with
  | nil => rcases hstk with ⟨_, hm, _⟩; cases hm
  | cons nxt rest =>
    dsimp only [vmCloseLeaf]
    refine ⟨hdeps, ?_⟩
    rcases hstk with ⟨st, hm, hst⟩
    rcases List.mem_cons.mp hm with rfl | hrest
    · left; exact ⟨rfl, hst, farkasValid_zero P⟩
    · right; exact ⟨st, hrest, hst⟩

public theorem vmStep_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (word : Nat) :
    VMInv P (vmStep vm word) := by
  unfold vmStep
  cases hw0 : Nat.beq word 0
  · dsimp only
    rcases vm with ⟨ok, active, cur, stack, deps, fAcc, fCnt⟩
    cases ok
    · dsimp only; intro hok; exact Bool.noConfusion hok
    · cases active
      · dsimp only; exact vmFail_inv P _
      · dsimp only
        set op := Nat.mod word 8
        set r := Nat.div word 8
        cases hop3 : Nat.ble op 3
        · dsimp only
          cases hop5 : Nat.ble op 5
          · dsimp only
            cases hop6 : Nat.beq op 6
            · -- op = 7: OP_LOCAL
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only; exact vmFail_inv P _
              · dsimp only
                cases hloc : checkLocalRigidityT cur (Nat.mod r 8)
                    (Nat.mod (Nat.div r 8) 2) (Nat.mod (Nat.div (Nat.div r 8) 2) 2)
                    (Nat.div (Nat.div (Nat.div r 8) 2) 2)
                · dsimp only; exact vmFail_inv P _
                · dsimp only
                  rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                  · exact False.elim (checkLocalRigidityT_sound hAdm hcur hloc)
                  · exact vmCloseLeaf_inv hdeps hstk
            · -- op = 6: OP_CONE1
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only; exact vmFail_inv P _
              · dsimp only
                cases hcn : checkCone1T cur (Nat.mod r 2)
                    (Nat.mod (Nat.div r 2) SHIFT_16)
                    (Nat.mod (Nat.div (Nat.div r 2) SHIFT_16) SHIFT_16)
                    (Nat.mod (Nat.div (Nat.div (Nat.div r 2) SHIFT_16) SHIFT_16) SHIFT_21)
                    (Nat.div (Nat.div (Nat.div (Nat.div r 2) SHIFT_16) SHIFT_16) SHIFT_21)
                · dsimp only; exact vmFail_inv P _
                · dsimp only
                  rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                  · exact False.elim (checkCone1T_sound hAdm hcur hcn)
                  · exact vmCloseLeaf_inv hdeps hstk
          · dsimp only
            cases hop4 : Nat.beq op 4
            · -- op = 5: OP_FARKAS_FINISH
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only
                cases hfin : farkasFinishT cur fAcc
                · dsimp only; exact vmFail_inv P _
                · dsimp only
                  rcases hinv rfl with ⟨hdeps, ⟨_, hcur, hfv⟩ | hstk⟩
                  · exact False.elim (farkasFinishT_sound hcur hfv hfin)
                  · exact vmCloseLeaf_inv hdeps hstk
              · dsimp only; exact vmFail_inv P _
            · -- op = 4: OP_FARKAS_TERM
              dsimp only
              cases hft : execFarkasTerm cur fAcc (Nat.mod r 256) (Nat.div r 256) with
              | none => dsimp only; exact vmFail_inv P _
              | some fAcc' =>
                dsimp only
                intro _
                rcases hinv rfl with ⟨hdeps, ⟨_, hcur, hfv⟩ | hstk⟩
                · exact ⟨hdeps, Or.inl ⟨rfl, hcur, execFarkasTerm_sound hAdm hcur hfv hft⟩⟩
                · exact ⟨hdeps, Or.inr hstk⟩
        · dsimp only
          cases hop1 : Nat.ble op 1
          · dsimp only
            cases hop2 : Nat.beq op 2
            · -- op = 3: OP_EMPTY
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only; exact vmFail_inv P _
              · dsimp only
                set subop := Nat.mod r 4; set r1 := Nat.div r 4
                set i := Nat.mod r1 SHIFT_16; set r2 := Nat.div r1 SHIFT_16
                set j := Nat.mod r2 SHIFT_16; set r3 := Nat.div r2 SHIFT_16
                cases hsub2 : Nat.beq subop 2
                · dsimp only
                  cases hgd : band (nlt i 11) (band (nlt j 11) (ne1 i j))
                  · dsimp only; exact vmFail_inv P _
                  · dsimp only
                    rcases band_eq_true hgd with ⟨hi_b, h2⟩
                    rcases band_eq_true h2 with ⟨hj_b, hne_b⟩
                    have hi : i < 11 := nlt_eq_true hi_b
                    have hj : j < 11 := nlt_eq_true hj_b
                    have hne : (⟨i, hi⟩ : Fin 11) ≠ ⟨j, hj⟩ := fun h =>
                      ne1_eq_true hne_b (congrArg Fin.val h)
                    cases hgi : State11T.get cur i with
                    | mk ix0 ix1 iy0 iy1 =>
                      cases hgj : State11T.get cur j with
                      | mk jx0 jx1 jy0 jy1 =>
                        dsimp only
                        cases hsub0 : Nat.beq subop 0
                        · dsimp only
                          cases hemp : nlt (Nat.add (Nat.mul (natReach ix0 ix1 jx0 jx1)
                              (natReach ix0 ix1 jx0 jx1)) (Nat.mul (natReach iy0 iy1 jy0 jy1)
                              (natReach iy0 iy1 jy0 jy1))) L11
                          · exact vmFail_inv P _
                          · rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                            · exfalso
                              have hPi : InBox2 (P ⟨i, hi⟩) ⟨ix0, ix1, iy0, iy1⟩ := by
                                simpa [hgi] using hcur ⟨i, hi⟩
                              have hPj : InBox2 (P ⟨j, hj⟩) ⟨jx0, jx1, jy0, jy1⟩ := by
                                simpa [hgj] using hcur ⟨j, hj⟩
                              have hlt : ((natReach ix0 ix1 jx0 jx1 * natReach ix0 ix1 jx0 jx1 +
                                  natReach iy0 iy1 jy0 jy1 * natReach iy0 iy1 jy0 jy1 : Nat) : ℝ) <
                                  (L11 : ℝ) := by exact_mod_cast nlt_eq_true hemp
                              push_cast at hlt
                              have hrx := sq_le_natReach_sq hPi.1 hPi.2.1 hPj.1 hPj.2.1
                              have hry := sq_le_natReach_sq hPi.2.2.1 hPi.2.2.2 hPj.2.2.1 hPj.2.2.2
                              have hsep := le_trans hAdm.hsStar_ge (hAdm.hsep _ _ hne)
                              unfold distSq at hsep; nlinarith
                            · exact vmCloseLeaf_inv hdeps hstk
                        · dsimp only
                          cases hemp : nlt U2 (Nat.add (Nat.mul (natGap ix0 ix1 jx0 jx1)
                              (natGap ix0 ix1 jx0 jx1)) (Nat.mul (natGap iy0 iy1 jy0 jy1)
                              (natGap iy0 iy1 jy0 jy1)))
                          · exact vmFail_inv P _
                          · rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                            · exfalso
                              have hPi : InBox2 (P ⟨i, hi⟩) ⟨ix0, ix1, iy0, iy1⟩ := by
                                simpa [hgi] using hcur ⟨i, hi⟩
                              have hPj : InBox2 (P ⟨j, hj⟩) ⟨jx0, jx1, jy0, jy1⟩ := by
                                simpa [hgj] using hcur ⟨j, hj⟩
                              have hlt : (U2 : ℝ) <
                                  ((natGap ix0 ix1 jx0 jx1 * natGap ix0 ix1 jx0 jx1 +
                                  natGap iy0 iy1 jy0 jy1 * natGap iy0 iy1 jy0 jy1 : Nat) : ℝ) := by
                                exact_mod_cast nlt_eq_true hemp
                              push_cast at hlt
                              have hgx := natGap_sq_le hPi.1 hPi.2.1 hPj.1 hPj.2.1
                              have hgy := natGap_sq_le hPi.2.2.1 hPi.2.2.2 hPj.2.2.1 hPj.2.2.2
                              have hdiam := hAdm.hdiam _ _ hne
                              unfold distSq at hdiam; nlinarith
                            · exact vmCloseLeaf_inv hdeps hstk
                · -- E_STEP
                  dsimp only
                  cases hea : execA3 cur i j (Nat.mod r3 2)
                      (Nat.mod (Nat.div r3 2) 4) (Nat.div (Nat.div r3 2) 4) true with
                  | none => dsimp only; exact vmFail_inv P _
                  | some _ =>
                    dsimp only
                    rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                    · exact False.elim (execA3_sound hAdm hcur hea)
                    · exact vmCloseLeaf_inv hdeps hstk
            · -- op = 2: OP_DELEGATE!
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only; exact vmFail_inv P _
              · dsimp only
                cases deps with
                | nil => dsimp only; exact vmFail_inv P _
                | cons k ks =>
                  dsimp only
                  cases heq : stateEq cur (unpackKey k)
                  · dsimp only; exact vmFail_inv P _
                  · dsimp only
                    rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                    · have hk : ¬ InState11T P (unpackKey k) := hdeps k (by simp)
                      rw [stateEq_eq heq] at hcur
                      exact False.elim (hk hcur)
                    · have hks : ∀ d ∈ ks, ¬ InState11T P (unpackKey d) :=
                        fun d hd => hdeps d (List.mem_cons_of_mem _ hd)
                      exact vmCloseLeaf_inv hks hstk
          · dsimp only
            cases hop0 : Nat.beq op 0
            · -- op = 1: OP_SPLIT_CUT
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only; exact vmFail_inv P _
              · dsimp only
                intro hok
                rcases hinv rfl with ⟨hdeps, ⟨_, hcur, _⟩ | hstk⟩
                · have hs := execSplitCut_sound hcur hok
                  dsimp only at hs
                  rcases hs with ⟨hact, hdp, hfa, hdisj⟩
                  refine ⟨by rw [hdp]; exact hdeps, ?_⟩
                  rcases hdisj with hL | hR
                  · left; exact ⟨hact, hL, by rw [hfa]; exact farkasValid_zero P⟩
                  · right; exact hR
                · unfold execSplitCut at hok ⊢
                  cases hg : band (Nat.ble 2 (Nat.mod r SHIFT_16))
                      (nlt (Nat.mod r SHIFT_16) 11)
                  · rw [hg] at hok; dsimp only at hok; cases hok
                  · rw [hg] at hok; dsimp only at hok ⊢
                    cases hget : State11T.get cur (Nat.mod r SHIFT_16) with
                    | mk x0 x1 y0 y1 =>
                      rw [hget] at hok; dsimp only at hok ⊢
                      cases hax : Nat.beq (Nat.mod (Nat.div r SHIFT_16) 2) 0
                      · rw [hax] at hok; dsimp only at hok ⊢
                        cases hc : band (nlt y0 (Nat.div (Nat.div r SHIFT_16) 2))
                            (nlt (Nat.div (Nat.div r SHIFT_16) 2) y1)
                        · rw [hc] at hok; dsimp only at hok; cases hok
                        · dsimp only
                          rcases hstk with ⟨st, hm, hst⟩
                          exact ⟨hdeps, Or.inr ⟨st, List.mem_cons_of_mem _ hm, hst⟩⟩
                      · rw [hax] at hok; dsimp only at hok ⊢
                        cases hc : band (nlt x0 (Nat.div (Nat.div r SHIFT_16) 2))
                            (nlt (Nat.div (Nat.div r SHIFT_16) 2) x1)
                        · rw [hc] at hok; dsimp only at hok; cases hok
                        · dsimp only
                          rcases hstk with ⟨st, hm, hst⟩
                          exact ⟨hdeps, Or.inr ⟨st, List.mem_cons_of_mem _ hm, hst⟩⟩
            · -- op = 0: OP_A3
              dsimp only
              cases hfc : Nat.beq fCnt 0
              · dsimp only; exact vmFail_inv P _
              · dsimp only
                cases hea : execA3 cur (Nat.mod r SHIFT_16)
                    (Nat.mod (Nat.div r SHIFT_16) SHIFT_16)
                    (Nat.mod (Nat.div (Nat.div r SHIFT_16) SHIFT_16) 2)
                    (Nat.mod (Nat.div (Nat.div (Nat.div r SHIFT_16) SHIFT_16) 2) 4)
                    (Nat.div (Nat.div (Nat.div (Nat.div r SHIFT_16) SHIFT_16) 2) 4) false with
                | none => dsimp only; exact vmFail_inv P _
                | some cur' =>
                  dsimp only
                  intro _
                  rcases hinv rfl with ⟨hdeps, ⟨_, hcur, hfv⟩ | hstk⟩
                  · exact ⟨hdeps, Or.inl ⟨rfl, execA3_sound hAdm hcur hea, hfv⟩⟩
                  · exact ⟨hdeps, Or.inr hstk⟩
  · dsimp only; exact hinv

/-! ### Bytecode Driver Induction (`run3Words`, `runWord180`, `runWord360`, `runCode360S`) -/

private theorem vmFalse_inv {P : Fin 11 → ℝ × ℝ} {cur : State11T} :
    VMInv P ⟨false, false, cur, [], [], FarkasAccT.zero, 0⟩ := by
  intro hok; exact Bool.noConfusion hok

private theorem seq_step {P : Fin 11 → ℝ × ℝ} (f : VMState → VMState) (v : VMState) :
    (∀ u, VMInv P u → VMInv P (f u)) → VMInv P v →
    VMInv P (match v with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, 0⟩
      | v1 => f v1) := by
  intro hf hv
  cases v with
  | mk ok a c s d fa fc =>
    cases ok
    · exact vmFalse_inv
    · exact hf _ hv

public theorem run3Words_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (w0 w1 w2 : Nat) :
    VMInv P (run3Words vm w0 w1 w2) := by
  unfold run3Words
  refine seq_step _ _ (fun v1 hv1 => ?_) (vmStep_sound hAdm hinv w0)
  exact seq_step _ _ (fun v2 hv2 => vmStep_sound hAdm hv2 w2) (vmStep_sound hAdm hv1 w1)

public theorem runWord180_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (w180 : Nat) :
    VMInv P (runWord180 vm w180) := by
  unfold runWord180
  cases Nat.beq w180 0
  · exact run3Words_sound hAdm hinv _ _ _
  · exact hinv

public theorem runWord360_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (w360 : Nat) :
    VMInv P (runWord360 vm w360) := by
  unfold runWord360
  cases Nat.beq w360 0
  · dsimp only
    exact seq_step _ _
      (fun v1 hv1 => runWord180_sound hAdm hv1 (Nat.div w360 SHIFT_180))
      (runWord180_sound hAdm hinv (Nat.mod w360 SHIFT_180))
  · exact hinv

public theorem runWord720_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (w720 : Nat) :
    VMInv P (runWord720 vm w720) := by
  unfold runWord720
  cases Nat.beq w720 0
  · dsimp only
    exact seq_step _ _
      (fun v1 hv1 => runWord360_sound hAdm hv1 (Nat.div w720 SHIFT_360))
      (runWord360_sound hAdm hinv (Nat.mod w720 SHIFT_360))
  · exact hinv

public theorem runWord1440_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (w1440 : Nat) :
    VMInv P (runWord1440 vm w1440) := by
  unfold runWord1440
  cases Nat.beq w1440 0
  · dsimp only
    exact seq_step _ _
      (fun v1 hv1 => runWord720_sound hAdm hv1 (Nat.div w1440 SHIFT_720))
      (runWord720_sound hAdm hinv (Nat.mod w1440 SHIFT_720))
  · exact hinv

public theorem runWord2880_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {vm : VMState} (hinv : VMInv P vm) (w2880 : Nat) :
    VMInv P (runWord2880 vm w2880) := by
  unfold runWord2880
  cases Nat.beq w2880 0
  · dsimp only
    exact seq_step _ _
      (fun v1 hv1 => runWord1440_sound hAdm hv1 (Nat.div w2880 SHIFT_1440))
      (runWord1440_sound hAdm hinv (Nat.mod w2880 SHIFT_1440))
  · exact hinv

public theorem runCode360S_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) (code : Code360) :
    ∀ {vm : VMState}, VMInv P vm → VMInv P (runCode360S vm code) :=
  @Code360.rec (fun c => ∀ {vm : VMState}, VMInv P vm → VMInv P (runCode360S vm c))
    (fun {_} hinv => hinv)
    (fun w0 {_} hinv => runWord360_sound hAdm hinv w0)
    (fun w0 w1 w2 w3 {_} hinv => by
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hinv w0)
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hv w1)
      exact seq_step _ _ (fun _ hv => runWord360_sound hAdm hv w3) (runWord360_sound hAdm hv w2))
    (fun w0 w1 w2 w3 w4 w5 w6 w7 {_} hinv => by
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hinv w0)
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hv w1)
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hv w2)
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hv w3)
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hv w4)
      refine seq_step _ _ (fun _ hv => ?_) (runWord360_sound hAdm hv w5)
      exact seq_step _ _ (fun _ hv => runWord360_sound hAdm hv w7) (runWord360_sound hAdm hv w6))
    (fun w0 {_} hinv => runWord2880_sound hAdm hinv w0)
    (fun w0 w1 w2 w3 {_} hinv => by
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hinv w0)
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hv w1)
      exact seq_step _ _ (fun _ hv => runWord2880_sound hAdm hv w3) (runWord2880_sound hAdm hv w2))
    (fun w0 w1 w2 w3 w4 w5 w6 w7 {_} hinv => by
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hinv w0)
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hv w1)
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hv w2)
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hv w3)
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hv w4)
      refine seq_step _ _ (fun _ hv => ?_) (runWord2880_sound hAdm hv w5)
      exact seq_step _ _ (fun _ hv => runWord2880_sound hAdm hv w7) (runWord2880_sound hAdm hv w6))
    (fun _ _ iha ihb {_} hinv =>
      seq_step _ _ (fun _ hv => ihb hv) (iha hinv))
    (fun _ _ _ _ iha ihb ihc ihd {_} hinv => by
      refine seq_step _ _ (fun _ hv => ?_) (iha hinv)
      refine seq_step _ _ (fun _ hv => ?_) (ihb hv)
      exact seq_step _ _ (fun _ hv => ihd hv) (ihc hv))
    code

/-! ### Top-Level Soundness Theorems (`verifyChunk360_sound`, `boxCovered_sound`) -/

public theorem verifyChunk360_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {root : BoxKey} {deps : List BoxKey} {code : Code360}
    (hok : verifyChunk360 root deps code = true)
    (hdeps : ∀ k ∈ deps, ¬ InState11T P (unpackKey k)) :
    ¬ InState11T P (unpackKey root) := by
  intro hroot
  have hinit : VMInv P (vmInit root deps) := by
    intro _
    exact ⟨hdeps, Or.inl ⟨rfl, hroot, farkasValid_zero P⟩⟩
  have hfin := runCode360S_sound hAdm code hinit
  unfold verifyChunk360 vmAccepted at hok
  cases hres : runCode360S (vmInit root deps) code with
  | mk ok active cur stack deps' fAcc fCnt =>
    rw [hres] at hok hfin
    cases ok
    · exact Bool.noConfusion hok
    · cases active
      · cases stack
        · rcases hfin rfl with ⟨_, ⟨hact, _, _⟩ | ⟨_, hm, _⟩⟩
          · exact Bool.noConfusion hact
          · cases hm
        · exact Bool.noConfusion hok
      · exact Bool.noConfusion hok

public theorem boxCovered_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {k : BoxKey} (hcov : BoxCovered k) :
    ¬ InState11T P (unpackKey k) :=
  @BoxCovered.rec
    (fun k _ => ¬ InState11T P (unpackKey k))
    (fun ds _ => ∀ d ∈ ds, ¬ InState11T P (unpackKey d))
    (fun _ _ _ hok _ ih => verifyChunk360_sound hAdm hok ih)
    (fun _ hd => by cases hd)
    (fun _ _ ihk ihks d hd => by
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact ihk
      · exact ihks d hmem)
    k hcov

/-! ### Zero-Calculus Proof of `ConeOptimal` for Any `(diam, diamCount)`-Minimizer -/

/-- Number of ordered distinct pairs achieving squared diameter `U2`. -/
@[expose] public noncomputable def diamCount (P : Fin 11 → ℝ × ℝ) : Nat :=
  (Finset.univ.filter fun p : Fin 11 × Fin 11 =>
    p.1 ≠ p.2 ∧ distSq (P p.1) (P p.2) = (U2 : ℝ)).card

/-- Any `(diam, diamCount)`-minimizer anchored at `(2U, 2U)` and `(3U, 2U)` satisfies `ConeOptimal`.
Proved completely algebraically via finite minimum perturbation `t > 0` (zero calculus / trig). -/
public theorem coneOptimal_of_diamCount_min {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (h0 : P ⟨0, by decide⟩ = ((OFFSET : ℝ), (OFFSET : ℝ)))
    (h1 : P ⟨1, by decide⟩ = ((OFFSET_PLUS_U : ℝ), (OFFSET : ℝ)))
    (hsep : ∀ i j : Fin 11, i ≠ j → sStar ≤ distSq (P i) (P j))
    (hdiam : ∀ i j : Fin 11, i ≠ j → distSq (P i) (P j) ≤ (U2 : ℝ))
    (hmin : ∀ Q : Fin 11 → ℝ × ℝ,
      (∀ i j : Fin 11, i ≠ j → sStar ≤ distSq (Q i) (Q j)) →
      (∀ i j : Fin 11, i ≠ j → distSq (Q i) (Q j) ≤ (U2 : ℝ)) →
      diamCount P ≤ diamCount Q) :
    ConeOptimal sStar P := by
  intro a ha hx hy hne hunit hdiam_dot
  set hsq : ℝ := hx ^ 2 + hy ^ 2
  have hhsq : 0 < hsq := by
    rcases hne with hx0 | hy0
    · have := sq_pos_of_ne_zero hx0; have := sq_nonneg hy; linarith
    · have := sq_pos_of_ne_zero hy0; have := sq_nonneg hx; linarith
  have hstep_exists : ∀ j : Fin 11, ∃ t : ℝ, 0 < t ∧ (j ≠ a → ∀ s : ℝ, 0 < s → s ≤ t →
      sStar ≤ distSq ((P a).1 + s * hx, (P a).2 + s * hy) (P j) ∧
      distSq ((P a).1 + s * hx, (P a).2 + s * hy) (P j) < (U2 : ℝ)) := by
    intro j
    by_cases hja : j = a
    · exact ⟨1, one_pos, fun h => False.elim (h hja)⟩
    · set d0 : ℝ := distSq (P a) (P j)
      set dot : ℝ := ((P a).1 - (P j).1) * hx + ((P a).2 - (P j).2) * hy
      have hd_exp : ∀ s : ℝ,
          distSq ((P a).1 + s * hx, (P a).2 + s * hy) (P j) = d0 + 2 * s * dot + s ^ 2 * hsq := by
        intro s; dsimp only [d0, dot, hsq]; unfold distSq; ring
      have hlo_j : sStar ≤ d0 := hsep a j (Ne.symm hja)
      have hhi_j : d0 ≤ (U2 : ℝ) := hdiam a j (Ne.symm hja)
      have ht1 : ∃ t1 : ℝ, 0 < t1 ∧ ∀ s : ℝ, 0 < s → s ≤ t1 →
          sStar ≤ d0 + 2 * s * dot + s ^ 2 * hsq := by
        by_cases heq : d0 = sStar
        · have hpos : 0 < dot := hunit j hja heq
          refine ⟨1, one_pos, fun s hs _ => ?_⟩
          have h1 : 0 < 2 * s * dot := by nlinarith
          have h2 : 0 ≤ s ^ 2 * hsq := by positivity
          linarith
        · have hgap : 0 < d0 - sStar := by
            have := lt_of_le_of_ne hlo_j (Ne.symm heq); linarith
          refine ⟨(d0 - sStar) / (2 * |dot| + 1), by positivity, fun s hs hst => ?_⟩
          have hden : 0 < 2 * |dot| + 1 := by positivity
          have hs1 : s * (2 * |dot| + 1) ≤ d0 - sStar := (le_div_iff₀ hden).mp hst
          have hdot_le : -dot ≤ |dot| := neg_le_abs dot
          have hsq_nn : 0 ≤ s ^ 2 * hsq := by positivity
          nlinarith
      have ht2 : ∃ t2 : ℝ, 0 < t2 ∧ ∀ s : ℝ, 0 < s → s ≤ t2 →
          d0 + 2 * s * dot + s ^ 2 * hsq < (U2 : ℝ) := by
        by_cases heq : d0 = (U2 : ℝ)
        · have hneg : dot < 0 := hdiam_dot j hja heq
          refine ⟨(-dot) / hsq, div_pos (neg_pos.mpr hneg) hhsq, fun s hs hst => ?_⟩
          have hs1 : s * hsq ≤ -dot := (le_div_iff₀ hhsq).mp hst
          nlinarith
        · have hgap : 0 < (U2 : ℝ) - d0 := by
            have := lt_of_le_of_ne hhi_j heq; linarith
          set M : ℝ := 2 * |dot| + hsq + 1
          have hM : 0 < M := by positivity
          refine ⟨min 1 (((U2 : ℝ) - d0) / (2 * M)), by positivity, fun s hs hst => ?_⟩
          have hs_le1 : s ≤ 1 := le_trans hst (min_le_left _ _)
          have hs_le2 : s ≤ ((U2 : ℝ) - d0) / (2 * M) := le_trans hst (min_le_right _ _)
          have hsM : s * (2 * M) ≤ (U2 : ℝ) - d0 := (le_div_iff₀ (by linarith)).mp hs_le2
          have hdot_le : dot ≤ |dot| := le_abs_self dot
          have hss : s ^ 2 ≤ s := by nlinarith
          nlinarith
      rcases ht1 with ⟨t1, ht1_pos, h1_ok⟩
      rcases ht2 with ⟨t2, ht2_pos, h2_ok⟩
      refine ⟨min t1 t2, lt_min ht1_pos ht2_pos, fun _ s hs hst => ?_⟩
      rw [hd_exp s]
      exact ⟨h1_ok s hs (le_trans hst (min_le_left _ _)),
             h2_ok s hs (le_trans hst (min_le_right _ _))⟩
  choose tb htb_pos htb_ok using hstep_exists
  have hne_u : (Finset.univ : Finset (Fin 11)).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  set t : ℝ := Finset.univ.inf' hne_u tb
  have ht_pos : 0 < t := (Finset.lt_inf'_iff hne_u).mpr fun j _ => htb_pos j
  have ht_le : ∀ j : Fin 11, t ≤ tb j := fun j => Finset.inf'_le tb (Finset.mem_univ j)
  let Q : Fin 11 → ℝ × ℝ := fun i =>
    if i = a then ((P a).1 + t * hx, (P a).2 + t * hy) else P i
  have hQ_sep : ∀ i j : Fin 11, i ≠ j → sStar ≤ distSq (Q i) (Q j) := by
    intro i j hij
    by_cases hia : i = a
    · subst hia
      have hja : j ≠ i := Ne.symm hij
      simp only [Q, ↓reduceIte, hja]
      exact (htb_ok j hja t ht_pos (ht_le j)).1
    · by_cases hja : j = a
      · subst hja
        simp only [Q, ↓reduceIte, hia]
        have hsym : distSq (P i) ((P j).1 + t * hx, (P j).2 + t * hy) =
            distSq ((P j).1 + t * hx, (P j).2 + t * hy) (P i) := by unfold distSq; ring
        rw [hsym]
        exact (htb_ok i hia t ht_pos (ht_le i)).1
      · simp only [Q, hia, hja, ↓reduceIte]
        exact hsep i j hij
  have hQ_diam : ∀ i j : Fin 11, i ≠ j → distSq (Q i) (Q j) ≤ (U2 : ℝ) := by
    intro i j hij
    by_cases hia : i = a
    · subst hia
      have hja : j ≠ i := Ne.symm hij
      simp only [Q, ↓reduceIte, hja]
      exact le_of_lt (htb_ok j hja t ht_pos (ht_le j)).2
    · by_cases hja : j = a
      · subst hja
        simp only [Q, ↓reduceIte, hia]
        have hsym : distSq (P i) ((P j).1 + t * hx, (P j).2 + t * hy) =
            distSq ((P j).1 + t * hx, (P j).2 + t * hy) (P i) := by unfold distSq; ring
        rw [hsym]
        exact le_of_lt (htb_ok i hia t ht_pos (ht_le i)).2
      · simp only [Q, hia, hja, ↓reduceIte]
        exact hdiam i j hij
  set SQ := Finset.univ.filter fun p : Fin 11 × Fin 11 =>
    p.1 ≠ p.2 ∧ distSq (Q p.1) (Q p.2) = (U2 : ℝ)
  set SP := Finset.univ.filter fun p : Fin 11 × Fin 11 =>
    p.1 ≠ p.2 ∧ distSq (P p.1) (P p.2) = (U2 : ℝ)
  have hsub : SQ ⊆ SP := by
    intro p hp
    simp only [SQ, SP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hne_p, hdeq⟩
    have hp1 : p.1 ≠ a := by
      intro heq
      have h2a : p.2 ≠ a := by rw [← heq]; exact Ne.symm hne_p
      simp only [Q, heq, h2a, ↓reduceIte] at hdeq
      have hlt := (htb_ok p.2 h2a t ht_pos (ht_le p.2)).2
      linarith
    have hp2 : p.2 ≠ a := by
      intro heq
      simp only [Q, hp1, heq, ↓reduceIte] at hdeq
      have hsym : distSq (P p.1) ((P a).1 + t * hx, (P a).2 + t * hy) =
          distSq ((P a).1 + t * hx, (P a).2 + t * hy) (P p.1) := by unfold distSq; ring
      rw [hsym] at hdeq
      have hlt := (htb_ok p.1 hp1 t ht_pos (ht_le p.1)).2
      linarith
    simp only [Q, hp1, hp2, ↓reduceIte] at hdeq
    exact ⟨hne_p, hdeq⟩
  let b : Fin 11 := if a.1 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hba : b ≠ a := by
    rcases ha with ha0 | ha1
    · intro h; have := congrArg Fin.val h; simp [b, ha0] at this
    · intro h; have := congrArg Fin.val h; simp [b, ha1] at this
  have h_in_SP : (a, b) ∈ SP := by
    simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Ne.symm hba, ?_⟩
    rcases ha with ha0 | ha1
    · have ha_eq : a = ⟨0, by decide⟩ := Fin.ext ha0
      have hb_eq : b = ⟨1, by decide⟩ := by simp [b, ha0]
      rw [ha_eq, hb_eq, h0, h1]
      unfold distSq OFFSET OFFSET_PLUS_U U2; norm_num
    · have ha_eq : a = ⟨1, by decide⟩ := Fin.ext ha1
      have hb_eq : b = ⟨0, by decide⟩ := by simp [b, ha1]
      rw [ha_eq, hb_eq, h0, h1]
      unfold distSq OFFSET OFFSET_PLUS_U U2; norm_num
  have h_not_SQ : (a, b) ∉ SQ := by
    simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ⟨_, hdeq⟩
    simp only [Q, ↓reduceIte, hba] at hdeq
    have hlt := (htb_ok b hba t ht_pos (ht_le b)).2
    linarith
  have hlt_card : SQ.card < SP.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => h_not_SQ (h ▸ h_in_SP)⟩)
  have hge : SP.card ≤ SQ.card := by
    have := hmin Q hQ_sep hQ_diam
    unfold diamCount at this
    convert this using 2
  omega

end

end N11Gate2
