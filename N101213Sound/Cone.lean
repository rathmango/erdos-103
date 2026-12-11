module

public import N101213Sound.Tables

/-!
# `N101213Sound.Cone`: the `CONE` word (ISA 4.7)

* `sval`, `sh`: the signed integer `pos - neg` of an `SProd` and the signed direction component
  `± hAbs`; `signedProd_val`, `spLess_iff`, `spMin_val`, `spMax_val`.
* `coneCheckPoint_sound`: for a shifted point `q` of the box `bj` and the anchor `(ax, ay)`,
  if `‖(ax, ay) - q‖² ≤ sMax` then `((ax, ay) - q) · h > 0`, and if `U2 ≤ ‖(ax, ay) - q‖²` then
  `((ax, ay) - q) · h < 0` (corner evaluation, `N101213Core.corner_bounds`).
* `coneOk_spec`: the content of `coneOk`: `wi < wj < n` and the point test on every slot
  `j < n` other than the anchor `a`.
* `coneOk_sound`: every admissible configuration in the box of `cur` is `ConeImprovable`
  (the threshold `sMax = reach²(wi, wj)` bounds the scale `s` of any admissible configuration).
* `execCone_word`: the word.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### Signed products -/

/-- The signed integer `pos - neg`. -/
def sval (x : SProd) : ℝ := (x.pos : ℝ) - x.neg

/-- The signed direction component: `-hAbs` if `hNeg`, `hAbs` otherwise. -/
def sh (hNeg : Bool) (hAbs : ℕ) : ℝ := if hNeg = true then -(hAbs : ℝ) else (hAbs : ℝ)

theorem ble_eq_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) (Nat.not_le.mpr h)

theorem signedProd_val (a b hAbs : ℕ) (hNeg : Bool) :
    sval (signedProd a b hAbs hNeg) = ((a : ℝ) - b) * sh hNeg hAbs := by
  unfold signedProd sval sh
  rcases Nat.lt_or_ge a b with hlt | hge
  · rw [ble_eq_false hlt]
    cases hNeg <;>
      simp only [Nat.mul_eq, Nat.sub_eq, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hlt)] <;> ring
  · rw [ble_iff.mpr hge]
    cases hNeg <;>
      simp only [Nat.mul_eq, Nat.sub_eq, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        Nat.cast_mul, Nat.cast_sub hge] <;> ring

theorem spLess_iff (x y : SProd) : spLess x y = true ↔ sval x < sval y := by
  unfold spLess sval
  rw [nlt_iff]
  constructor
  · intro h
    have h' : x.pos + y.neg < y.pos + x.neg := h
    have h2 : ((x.pos + y.neg : ℕ) : ℝ) < ((y.pos + x.neg : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at h2
    linarith
  · intro h
    have h2 : ((x.pos + y.neg : ℕ) : ℝ) < ((y.pos + x.neg : ℕ) : ℝ) := by
      push_cast
      linarith
    have h' : x.pos + y.neg < y.pos + x.neg := by exact_mod_cast h2
    exact h'

theorem spMin_val (x y : SProd) : sval (spMin x y) = min (sval x) (sval y) := by
  unfold spMin
  rcases Bool.eq_false_or_eq_true (spLess x y) with h | h
  · rw [h]
    exact (min_eq_left (le_of_lt ((spLess_iff x y).mp h))).symm
  · rw [h]
    have hn : ¬ sval x < sval y := fun hc => by
      rw [(spLess_iff x y).mpr hc] at h
      cases h
    exact (min_eq_right (not_lt.mp hn)).symm

theorem spMax_val (x y : SProd) : sval (spMax x y) = max (sval x) (sval y) := by
  unfold spMax
  rcases Bool.eq_false_or_eq_true (spLess x y) with h | h
  · rw [h]
    exact (max_eq_right (le_of_lt ((spLess_iff x y).mp h))).symm
  · rw [h]
    have hn : ¬ sval x < sval y := fun hc => by
      rw [(spLess_iff x y).mpr hc] at h
      cases h
    exact (max_eq_left (not_lt.mp hn)).symm

theorem sval_pos {x y : SProd} (h : nlt (Nat.add x.neg y.neg) (Nat.add x.pos y.pos) = true) :
    0 < sval x + sval y := by
  have h' : x.neg + y.neg < x.pos + y.pos := nlt_iff.mp h
  have h2 : ((x.neg + y.neg : ℕ) : ℝ) < ((x.pos + y.pos : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h2
  unfold sval
  linarith

theorem sval_neg {x y : SProd} (h : nlt (Nat.add x.pos y.pos) (Nat.add x.neg y.neg) = true) :
    sval x + sval y < 0 := by
  have h' : x.pos + y.pos < x.neg + y.neg := nlt_iff.mp h
  have h2 : ((x.pos + y.pos : ℕ) : ℝ) < ((x.neg + y.neg : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h2
  unfold sval
  linarith

/-! ### The point test -/

/-- **The two tests of ISA 4.7 on one point box.** `q` is a shifted point of `bj`, `(ax, ay)` the
shifted anchor, `h = (sh hxNeg hxAbs, sh hyNeg hyAbs)` the direction. -/
theorem coneCheckPoint_sound {U2 ax ay : ℕ} {hxNeg : Bool} {hxAbs : ℕ} {hyNeg : Bool}
    {hyAbs sMax : ℕ} {bj : Box2}
    (h : coneCheckPoint U2 ax ay hxNeg hxAbs hyNeg hyAbs sMax bj = true) {q : ℝ × ℝ}
    (hq : InB bj q) :
    (((ax : ℝ) - q.1) ^ 2 + ((ay : ℝ) - q.2) ^ 2 ≤ (sMax : ℝ) →
        0 < ((ax : ℝ) - q.1) * sh hxNeg hxAbs + ((ay : ℝ) - q.2) * sh hyNeg hyAbs) ∧
      ((U2 : ℝ) ≤ ((ax : ℝ) - q.1) ^ 2 + ((ay : ℝ) - q.2) ^ 2 →
        ((ax : ℝ) - q.1) * sh hxNeg hxAbs + ((ay : ℝ) - q.2) * sh hyNeg hyAbs < 0) := by
  obtain ⟨bx0, bx1, by0, by1⟩ := bj
  obtain ⟨q1, q2, q3, q4⟩ := hq
  dsimp only at q1 q2 q3 q4
  unfold coneCheckPoint at h
  simp only [Nat.add_eq, Nat.mul_eq, natGap_eq, natReach_eq] at h
  obtain ⟨hu, hd⟩ := band_iff.mp h
  have cx := corner_bounds (A := (ax : ℝ)) (c := sh hxNeg hxAbs) (t := q.1) (lo := (bx0 : ℝ))
    (hi := (bx1 : ℝ)) ⟨q1, q2⟩
  have cy := corner_bounds (A := (ay : ℝ)) (c := sh hyNeg hyAbs) (t := q.2) (lo := (by0 : ℝ))
    (hi := (by1 : ℝ)) ⟨q3, q4⟩
  constructor
  · intro hs
    have gx := sq_le_sq_of_le_abs (Nat.cast_nonneg _)
      (gap_le_abs (a := ax) (b := ax) (c := bx0) (d := bx1) (x := (ax : ℝ)) (y := q.1)
        ⟨le_rfl, le_rfl⟩ ⟨q1, q2⟩)
    have gy := sq_le_sq_of_le_abs (Nat.cast_nonneg _)
      (gap_le_abs (a := ay) (b := ay) (c := by0) (d := by1) (x := (ay : ℝ)) (y := q.2)
        ⟨le_rfl, le_rfl⟩ ⟨q3, q4⟩)
    have hg : Nat.ble (max (ax - bx1) (bx0 - ax) * max (ax - bx1) (bx0 - ax) +
        max (ay - by1) (by0 - ay) * max (ay - by1) (by0 - ay)) sMax = true := by
      rw [ble_iff]
      have : ((max (ax - bx1) (bx0 - ax) * max (ax - bx1) (bx0 - ax) +
          max (ay - by1) (by0 - ay) * max (ay - by1) (by0 - ay) : ℕ) : ℝ) ≤ (sMax : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
        linarith
      exact_mod_cast this
    rw [hg] at hu
    have hp := sval_pos hu
    rw [spMin_val, spMin_val, signedProd_val, signedProd_val, signedProd_val,
      signedProd_val] at hp
    linarith [cx.1, cy.1]
  · intro hs
    have rx := sq_le_sq_of_abs_le
      (abs_le_reach (a := ax) (b := ax) (c := bx0) (d := bx1) (x := (ax : ℝ)) (y := q.1)
        ⟨le_rfl, le_rfl⟩ ⟨q1, q2⟩)
    have ry := sq_le_sq_of_abs_le
      (abs_le_reach (a := ay) (b := ay) (c := by0) (d := by1) (x := (ay : ℝ)) (y := q.2)
        ⟨le_rfl, le_rfl⟩ ⟨q3, q4⟩)
    have hg : Nat.ble U2 (max (ax - bx0) (bx1 - ax) * max (ax - bx0) (bx1 - ax) +
        max (ay - by0) (by1 - ay) * max (ay - by0) (by1 - ay)) = true := by
      rw [ble_iff]
      have : (U2 : ℝ) ≤ ((max (ax - bx0) (bx1 - ax) * max (ax - bx0) (bx1 - ax) +
          max (ay - by0) (by1 - ay) * max (ay - by0) (by1 - ay) : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
        linarith
      exact_mod_cast this
    rw [hg] at hd
    have hp := sval_neg hd
    rw [spMax_val, spMax_val, signedProd_val, signedProd_val, signedProd_val,
      signedProd_val] at hp
    linarith [cx.2, cy.2]

theorem coneAt_spec {n U2 a ax ay : ℕ} {hxNeg : Bool} {hxAbs : ℕ} {hyNeg : Bool}
    {hyAbs sMax : ℕ} {cur : State} {j : ℕ}
    (h : coneAt n U2 a ax ay hxNeg hxAbs hyNeg hyAbs sMax cur j = true) (hja : j ≠ a)
    (hjn : j < n) :
    coneCheckPoint U2 ax ay hxNeg hxAbs hyNeg hyAbs sMax (getFast cur j) = true := by
  unfold coneAt at h
  split at h
  · rename_i hb
    exact absurd (beq_iff.mp hb) hja
  · split at h
    · rename_i hb
      exact absurd (ble_iff.mp hb) (Nat.not_le.mpr hjn)
    · exact h

/-- A statement checked on the sixteen slots holds for every slot index below 16. -/
theorem all16 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12)
    (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ j, j < 16 → P j := by
  intro j hj
  interval_cases j <;> assumption

/-- The content of `coneOk`. -/
theorem coneOk_spec {env : Env} {cur : State} {a wi wj hxf hyf : ℕ}
    (h : coneOk env cur a wi wj hxf hyf = true) :
    wi < wj ∧ wj < env.geo.n ∧ ∃ ax : ℕ, (a = 0 → ax = env.S) ∧ (a ≠ 0 → ax = env.SU) ∧
      ∀ j, j < 16 → j ≠ a → j < env.geo.n →
        coneCheckPoint env.geo.U2 ax env.S (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF)
          (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF)
          (boxReachSq (getFast cur wi) (getFast cur wj)) (getFast cur j) = true := by
  unfold coneOk at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hb
    have hb2 := (band_iff.mp (band_iff.mp hb).2).2
    have hw := nlt_iff.mp (band_iff.mp hb2).1
    have hwn := nlt_iff.mp (band_iff.mp (band_iff.mp hb2).2).1
    simp only [band_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨hw, hwn, env.S, fun _ => rfl, fun hne => absurd rfl hne, fun j hj hja hjn =>
        coneAt_spec (all16 (P := fun j => coneAt env.geo.n env.geo.U2 0 env.S env.S
          (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF) (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF)
          (boxReachSq (getFast cur wi) (getFast cur wj)) cur j = true)
          h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 j hj) hja hjn⟩
    · have hf : Nat.beq a (nat_lit 0) = false := by
        cases hc : Nat.beq a (nat_lit 0)
        · rfl
        · exact absurd (beq_iff.mp hc) ha0
      rw [hf] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      exact ⟨hw, hwn, env.SU, fun h => absurd h ha0, fun _ => rfl, fun j hj hja hjn =>
        coneAt_spec (all16 (P := fun j => coneAt env.geo.n env.geo.U2 a env.SU env.S
          (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF) (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF)
          (boxReachSq (getFast cur wi) (getFast cur wj)) cur j = true)
          h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 j hj) hja hjn⟩

/-! ### The leaf -/

/-- **Cone leaf.** If `coneOk` passes on `cur` for the anchor `a < 2`, every admissible
configuration in the box of `cur` is `ConeImprovable`, whatever its scale. -/
theorem coneOk_sound {env : Env} {U : ℤ} (hS : Scalars env U) {cur : State}
    {a wi wj hxf hyf : ℕ} (ha : a < 2) (h : coneOk env cur a wi wj hxf hyf = true) {s : ℝ}
    {X : Fin (env.k + 2) → ℝ × ℝ} (hX : Admissible U s X)
    (hB : InBoxes (stateBox env cur) X) : ConeImprovable U s X := by
  obtain ⟨hw, hwn, ax, hax0, hax1, hall⟩ := coneOk_spec h
  rw [hS.n_eq] at hwn hall
  have hY := inBoxes_stateBox.mp hB
  have hwj : wj < env.k + 2 := hwn
  have hwi : wi < env.k + 2 := Nat.lt_trans hw hwn
  have hs : s ≤ ((boxReachSq (getFast cur wi) (getFast cur wj) : ℕ) : ℝ) := by
    have h1 := le_boxReachSq (hY wi hwi) (hY wj hwj)
    rw [cfg_of_lt env X hwi, cfg_of_lt env X hwj, distSq_shift] at h1
    exact (hX.lower ⟨wi, hwi⟩ ⟨wj, hwj⟩
      fun he => Nat.ne_of_lt hw (congrArg Fin.val he)).trans h1
  have hak : a < env.k + 2 := by omega
  -- the shifted anchor
  have hanch : shift env.S (X ⟨a, hak⟩) = ((ax : ℝ), (env.S : ℝ)) := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have e : (⟨0, hak⟩ : Fin (env.k + 2)) = 0 := rfl
      rw [e, hX.anchor0, hax0 rfl]
      simp [shift]
    · have e : (⟨1, hak⟩ : Fin (env.k + 2)) = 1 := rfl
      rw [e, hX.anchor1, hax1 (by norm_num), hS.SU_eq, hS.U_real]
      simp only [shift, Nat.cast_add, zero_add]
      rw [add_comm]
  have ha' : (⟨a, hak⟩ : Fin (env.k + 2)) = 0 ∨ (⟨a, hak⟩ : Fin (env.k + 2)) = 1 := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have key : ∀ j : Fin (env.k + 2), j ≠ ⟨a, hak⟩ →
      (distSq (X ⟨a, hak⟩) (X j) ≤ s →
        0 < dotSub (X ⟨a, hak⟩) (X j) (sh (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF),
          sh (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF))) ∧
      ((U : ℝ) ^ 2 ≤ distSq (X ⟨a, hak⟩) (X j) →
        dotSub (X ⟨a, hak⟩) (X j) (sh (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF),
          sh (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF)) < 0) := by
    intro j hj
    have hja : j.val ≠ a := fun he => hj (Fin.ext he)
    have hc := hall j.val (Nat.lt_of_lt_of_le j.isLt hS.n_le) hja j.isLt
    have hq := hY j.val j.isLt
    rw [cfg_val] at hq
    obtain ⟨c1, c2⟩ := coneCheckPoint_sound hc hq
    have hd : ((ax : ℝ) - (shift env.S (X j)).1) ^ 2 + ((env.S : ℝ) - (shift env.S (X j)).2) ^ 2 =
        distSq (X ⟨a, hak⟩) (X j) := by
      rw [← distSq_shift env.S (X ⟨a, hak⟩) (X j), hanch]
      rfl
    have hdot : ((ax : ℝ) - (shift env.S (X j)).1) * sh (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF) +
        ((env.S : ℝ) - (shift env.S (X j)).2) * sh (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF) =
        dotSub (X ⟨a, hak⟩) (X j) (sh (nlt hxf CONE_OFF) (absDiff hxf CONE_OFF),
          sh (nlt hyf CONE_OFF) (absDiff hyf CONE_OFF)) := by
      have e1 : (X ⟨a, hak⟩).1 + (env.S : ℝ) = (ax : ℝ) := congrArg Prod.fst hanch
      have e2 : (X ⟨a, hak⟩).2 + (env.S : ℝ) = (env.S : ℝ) := congrArg Prod.snd hanch
      unfold dotSub shift
      dsimp only
      have e2' : (X ⟨a, hak⟩).2 = 0 := by linarith
      rw [← e1, e2']
      ring
    rw [hd, hdot] at c1 c2
    exact ⟨fun hle => c1 (hle.trans hs), fun hge => c2 (by rw [hS.U2_real]; exact hge)⟩
  exact ⟨⟨a, hak⟩, ha', _, fun j hj hd => (key j hj).1 (le_of_eq hd),
    fun j hj hd => (key j hj).2 (le_of_eq hd.symm)⟩

/-- Outcome of a `CONE` word. -/
def ConeWord (env : Env) (cur : State) (stack : List State) (deps : List Key) (v : VM) : Prop :=
  v = VM.fail ∨ (v = closeLeaf stack deps ∧ ∃ a wi wj hxf hyf : ℕ, a < 2 ∧
    coneOk env cur a wi wj hxf hyf = true)

theorem execCone_word (env : Env) (cur : State) (stack : List State) (deps : List Key)
    (r : ℕ) : ConeWord env cur stack deps (execCone env cur stack deps r) := by
  unfold execCone
  dsimp only
  split
  · rename_i hb
    exact Or.inr ⟨rfl, _, _, _, _, _, Nat.mod_lt r (by norm_num), (band_iff.mp hb).2⟩
  · exact Or.inl rfl

end N101213Sound
