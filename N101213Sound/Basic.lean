module

public import N101213Core.Global
public import N101213VM.VM

/-!
# `N101213Sound.Basic`: primitives of the replay VM, read as mathematics

Milestone M3c-A. The replay VM (`N101213VM`) works on natural numbers with truncated
subtraction and dispatches with recursors. This file states what its primitives mean:

* Boolean tests: `ble_iff`, `beq_iff`, `nlt_iff`, `band_iff`, `bnot_iff`, `boolRec_eq`;
* intervals: `natGap`, `gapFast` are `max (a - d) (c - b)`, `natReach`, `reachFast` are
  `max (b - c) (d - a)` (truncated), with the real bounds `gap_le_abs`, `abs_le_reach`;
* the 16-slot tree: `getFast_setFast_self`, `getFast_setFast_ne`, `getFast_zero`;
* boxes: `toIntBox S b` (the shift `S` subtracted on both axes), `stateBox env st`
  (slot `i` of the tree, for `i < env.k + 2`), the shifted configuration `cfg env X`, the
  membership predicates `InB`, `InSt` and the bridge `inBoxes_stateBox`;
* `VAdm n U2 L Y`: the pair bounds `L ≤ ‖Y_i - Y_j‖² ≤ U2` of a shifted configuration.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### Boolean tests -/

theorem boolRec_eq {α : Type} (a b : α) (c : Bool) :
    @Bool.rec (fun _ => α) a b c = if c = true then b else a := by
  cases c <;> rfl

/-- Case analysis on a recursor dispatch. -/
theorem brec_ind {α : Type} {P : α → Prop} {a b : α} {c : Bool} (ha : c = false → P a)
    (hb : c = true → P b) : P (@Bool.rec (fun _ => α) a b c) := by
  cases c
  · exact ha rfl
  · exact hb rfl

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem band_iff {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [band]

theorem bnot_iff {a : Bool} : bnot a = true ↔ a = false := by
  cases a <;> simp [bnot]

theorem nlt_iff {a b : ℕ} : nlt a b = true ↔ a < b := by
  unfold nlt
  rcases Nat.lt_or_ge a b with h | h
  · have hb : Nat.ble b a = false := by
      cases hc : Nat.ble b a
      · rfl
      · exact absurd (ble_iff.mp hc) (Nat.not_le.mpr h)
    rw [hb]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ble_iff.mpr h]
    exact ⟨fun hc => Bool.noConfusion hc, fun hc => absurd hc (Nat.not_lt.mpr h)⟩

theorem lt_of_ble_false {n i : ℕ} (h : Nat.ble n i = false) : i < n :=
  Nat.lt_of_not_le fun hle => Bool.noConfusion (h.symm.trans (ble_iff.mpr hle))

theorem natDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem natMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

/-! ### Interval gap and reach -/

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  rcases Nat.le_total a b with h | h
  · rw [ble_iff.mpr h, max_eq_right h]
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      rw [ble_iff.mpr (Nat.le_refl _), max_self]
    · have hb : Nat.ble a b = false := by
        cases hc : Nat.ble a b
        · rfl
        · exact absurd (ble_iff.mp hc) (Nat.not_le.mpr h')
      rw [hb, max_eq_left h]

theorem natGap_eq (a b c d : ℕ) : natGap a b c d = max (a - d) (c - b) := nmax_eq _ _

theorem natReach_eq (a b c d : ℕ) : natReach a b c d = max (b - c) (d - a) := nmax_eq _ _

theorem brec_max (a v : ℕ) : @Bool.rec (fun _ => ℕ) a v (Nat.ble a v) = max a v := by
  rw [boolRec_eq]
  split_ifs with h
  · exact (max_eq_right (ble_iff.mp h)).symm
  · exact (max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le fun hle => h (ble_iff.mpr hle)))).symm

theorem brec_min (v b : ℕ) : @Bool.rec (fun _ => ℕ) v b (Nat.ble b v) = min b v := by
  rw [boolRec_eq]
  split_ifs with h
  · exact (min_eq_left (ble_iff.mp h)).symm
  · exact (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun hle => h (ble_iff.mpr hle)))).symm

theorem gapFast_eq (a b c d : ℕ) : gapFast a b c d = max (a - d) (c - b) := brec_max _ _

theorem reachFast_eq (a b c d : ℕ) : reachFast a b c d = max (b - c) (d - a) := brec_max _ _

/-- Truncated subtraction, cast to `ℝ`, is below every nonnegative bound of the difference. -/
theorem cast_natSub_le {a b : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h : (a : ℝ) - b ≤ t) :
    ((a - b : ℕ) : ℝ) ≤ t := by
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab]
    simpa using h0
  · rw [Nat.cast_sub hab]
    exact h

/-- Truncated subtraction, cast to `ℝ`, is above the real difference. -/
theorem le_cast_natSub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.sub_eq_zero_of_le hab]
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [Nat.cast_zero]
    linarith
  · rw [Nat.cast_sub hab]

/-- The gap of `[a, b]` and `[c, d]` is at most `|x - y|` for `x ∈ [a, b]`, `y ∈ [c, d]`. -/
theorem gap_le_abs {a b c d : ℕ} {x y : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ))
    (hy : (c : ℝ) ≤ y ∧ y ≤ (d : ℝ)) : ((max (a - d) (c - b) : ℕ) : ℝ) ≤ |x - y| := by
  rw [Nat.cast_max]
  refine max_le (cast_natSub_le (abs_nonneg _) ?_) (cast_natSub_le (abs_nonneg _) ?_)
  · exact le_trans (by linarith [hx.1, hy.2]) (le_abs_self _)
  · exact le_trans (by linarith [hx.2, hy.1]) (neg_le_abs _)

/-- The reach of `[a, b]` and `[c, d]` is at least `|x - y|` for `x ∈ [a, b]`, `y ∈ [c, d]`. -/
theorem abs_le_reach {a b c d : ℕ} {x y : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ))
    (hy : (c : ℝ) ≤ y ∧ y ≤ (d : ℝ)) : |x - y| ≤ ((max (b - c) (d - a) : ℕ) : ℝ) := by
  rw [Nat.cast_max, abs_le]
  constructor
  · have h := le_cast_natSub d a
    have h2 := le_max_right ((b - c : ℕ) : ℝ) ((d - a : ℕ) : ℝ)
    linarith [hx.1, hy.2]
  · have h := le_cast_natSub b c
    have h2 := le_max_left ((b - c : ℕ) : ℝ) ((d - a : ℕ) : ℝ)
    linarith [hx.2, hy.1]

theorem sq_le_sq_of_abs_le {t r : ℝ} (h : |t| ≤ r) : t ^ 2 ≤ r ^ 2 := by
  rw [← sq_abs t]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sq_le_sq_of_le_abs {g t : ℝ} (h0 : 0 ≤ g) (h : g ≤ |t|) : g ^ 2 ≤ t ^ 2 := by
  rw [← sq_abs t]
  exact pow_le_pow_left₀ h0 h 2

/-! ### The 16-slot tree -/

theorem getFast_setFast_self (s : State) {i : ℕ} (hi : i < 16) (b : Box2) :
    getFast (setFast s i b) i = b := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := s
  interval_cases i <;> rfl

theorem getFast_setFast_ne (s : State) {i j : ℕ} (hi : i < 16) (hj : j < 16) (hij : j ≠ i)
    (b : Box2) : getFast (setFast s i b) j = getFast s j := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := s
  interval_cases i <;> interval_cases j <;> first | rfl | exact absurd rfl hij

theorem getFast_zero (m : ℕ) : getFast State.zero m = Box2.zero := by
  unfold getFast State.zero Group4.zero
  simp only [boolRec_eq]
  split_ifs <;> rfl

/-! ### Boxes -/

/-- The signed integer box of a VM box: the shift `S` is subtracted on both axes. -/
def toIntBox (S : ℕ) (b : Box2) : IntBox :=
  ⟨(b.x0 : ℤ) - S, (b.x1 : ℤ) - S, (b.y0 : ℤ) - S, (b.y1 : ℤ) - S⟩

/-- **The box of a VM state**: point `i < env.k + 2` is slot `i` of the 16-slot tree, with the
shift `env.S` subtracted on both axes. -/
noncomputable def stateBox (env : Env) (st : State) : Fin (env.k + 2) → IntBox :=
  fun i => toIntBox env.S (getFast st i.val)

/-- The shifted point. -/
def shift (S : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + S, p.2 + S)

/-- The shifted configuration, indexed by slots (slots `≥ env.k + 2` carry `(0, 0)`). -/
noncomputable def cfg (env : Env) (X : Fin (env.k + 2) → ℝ × ℝ) (m : ℕ) : ℝ × ℝ :=
  if h : m < env.k + 2 then shift env.S (X ⟨m, h⟩) else (0, 0)

/-- The shifted real point `p` lies in the VM box `b`. -/
def InB (b : Box2) (p : ℝ × ℝ) : Prop :=
  (b.x0 : ℝ) ≤ p.1 ∧ p.1 ≤ (b.x1 : ℝ) ∧ (b.y0 : ℝ) ≤ p.2 ∧ p.2 ≤ (b.y1 : ℝ)

/-- The shifted configuration `Y` lies in the first `n` slots of `st`. -/
def InSt (n : ℕ) (st : State) (Y : ℕ → ℝ × ℝ) : Prop :=
  ∀ m, m < n → InB (getFast st m) (Y m)

theorem inBox_toIntBox {S : ℕ} {b : Box2} {p : ℝ × ℝ} :
    InBox (toIntBox S b) p ↔ InB b (shift S p) := by
  unfold InBox toIntBox InB shift
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cfg_of_lt (env : Env) (X : Fin (env.k + 2) → ℝ × ℝ) {m : ℕ} (h : m < env.k + 2) :
    cfg env X m = shift env.S (X ⟨m, h⟩) := by
  simp only [cfg, h, ↓reduceDIte]

theorem cfg_val (env : Env) (X : Fin (env.k + 2) → ℝ × ℝ) (i : Fin (env.k + 2)) :
    cfg env X i.val = shift env.S (X i) := cfg_of_lt env X i.isLt

theorem distSq_shift (S : ℕ) (p q : ℝ × ℝ) : distSq (shift S p) (shift S q) = distSq p q := by
  unfold distSq shift
  ring

/-- Membership in `stateBox` is slotwise membership of the shifted configuration. -/
theorem inBoxes_stateBox {env : Env} {st : State} {X : Fin (env.k + 2) → ℝ × ℝ} :
    InBoxes (stateBox env st) X ↔ InSt (env.k + 2) st (cfg env X) := by
  constructor
  · intro h m hm
    rw [cfg_of_lt env X hm]
    exact inBox_toIntBox.mp (h ⟨m, hm⟩)
  · intro h i
    have := h i.val i.isLt
    rw [cfg_val] at this
    exact inBox_toIntBox.mpr this

/-- Writing slot `i`: the new box at `i`, the old boxes elsewhere. -/
theorem inSt_setFast {n : ℕ} (hn : n ≤ 16) {st : State} {i : ℕ} (hi : i < n) {b : Box2}
    {Y : ℕ → ℝ × ℝ} (h : InSt n st Y) (hb : InB b (Y i)) : InSt n (setFast st i b) Y := by
  intro m hm
  by_cases hmi : m = i
  · subst hmi
    rw [getFast_setFast_self st (Nat.lt_of_lt_of_le hm hn)]
    exact hb
  · rw [getFast_setFast_ne st (Nat.lt_of_lt_of_le hi hn) (Nat.lt_of_lt_of_le hm hn) hmi]
    exact h m hm

/-! ### Pair bounds of a shifted configuration -/

/-- `L ≤ ‖Y_i - Y_j‖² ≤ U2` on the first `n` slots. -/
structure VAdm (n U2 L : ℕ) (Y : ℕ → ℝ × ℝ) : Prop where
  lower : ∀ i j, i < n → j < n → i ≠ j → (L : ℝ) ≤ distSq (Y i) (Y j)
  upper : ∀ i j, i < n → j < n → distSq (Y i) (Y j) ≤ (U2 : ℝ)

/-- Squared distance is at least the squared box gap. -/
theorem boxGapSq_le {bi bj : Box2} {p q : ℝ × ℝ} (hp : InB bi p) (hq : InB bj q) :
    ((boxGapSq bi bj : ℕ) : ℝ) ≤ distSq p q := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨jx0, jx1, jy0, jy1⟩ := bj
  have hx := gap_le_abs (a := ix0) (b := ix1) (c := jx0) (d := jx1) ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩
  have hy := gap_le_abs (a := iy0) (b := iy1) (c := jy0) (d := jy1) ⟨hp.2.2.1, hp.2.2.2⟩
    ⟨hq.2.2.1, hq.2.2.2⟩
  have e : boxGapSq ⟨ix0, ix1, iy0, iy1⟩ ⟨jx0, jx1, jy0, jy1⟩ =
      max (ix0 - jx1) (jx0 - ix1) * max (ix0 - jx1) (jx0 - ix1) +
        max (iy0 - jy1) (jy0 - iy1) * max (iy0 - jy1) (jy0 - iy1) := by
    show natGap ix0 ix1 jx0 jx1 * natGap ix0 ix1 jx0 jx1 +
      natGap iy0 iy1 jy0 jy1 * natGap iy0 iy1 jy0 jy1 = _
    rw [natGap_eq, natGap_eq]
  rw [e, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
  have h1 := sq_le_sq_of_le_abs (Nat.cast_nonneg _) hx
  have h2 := sq_le_sq_of_le_abs (Nat.cast_nonneg _) hy
  unfold distSq
  linarith

/-- Squared distance is at most the squared box reach. -/
theorem le_boxReachSq {bi bj : Box2} {p q : ℝ × ℝ} (hp : InB bi p) (hq : InB bj q) :
    distSq p q ≤ ((boxReachSq bi bj : ℕ) : ℝ) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨jx0, jx1, jy0, jy1⟩ := bj
  have hx := abs_le_reach (a := ix0) (b := ix1) (c := jx0) (d := jx1) ⟨hp.1, hp.2.1⟩
    ⟨hq.1, hq.2.1⟩
  have hy := abs_le_reach (a := iy0) (b := iy1) (c := jy0) (d := jy1) ⟨hp.2.2.1, hp.2.2.2⟩
    ⟨hq.2.2.1, hq.2.2.2⟩
  have e : boxReachSq ⟨ix0, ix1, iy0, iy1⟩ ⟨jx0, jx1, jy0, jy1⟩ =
      max (ix1 - jx0) (jx1 - ix0) * max (ix1 - jx0) (jx1 - ix0) +
        max (iy1 - jy0) (jy1 - iy0) * max (iy1 - jy0) (jy1 - iy0) := by
    show natReach ix0 ix1 jx0 jx1 * natReach ix0 ix1 jx0 jx1 +
      natReach iy0 iy1 jy0 jy1 * natReach iy0 iy1 jy0 jy1 = _
    rw [natReach_eq, natReach_eq]
  rw [e, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
  have h1 := sq_le_sq_of_abs_le hx
  have h2 := sq_le_sq_of_abs_le hy
  unfold distSq
  linarith

end N101213Sound
