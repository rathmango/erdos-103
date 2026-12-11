module

public import N101213Core.Global

/-!
# `n = 10, 12, 13` core (M3a): additional box rules (L3 audit 024, ADV-2 and ADV-3)

Additions to the certificate-facing interface of `Global.lean`; no earlier statement changes.

* `IntBox` inclusion (`b' ⊆ b`), `InBoxes.mono`, `BoxClosed.mono` — closedness transfers to
  every sub-box (ADV-2 (i)).
* `NarrowWit`, `narrowXY`, `pairStep`, `fbbt_pairStep_sound`, `boxClosed_pairStep` — the
  **pair-simultaneous** FBBT update: one inner step of the reference `propagate_5sweep_flat`
  narrows the `x`- and `y`-intervals of *both* boxes of a pair `(i, j)` from the pre-pair
  snapshot (`npx`, `npy`, `nqx`, `nqy` are all computed from `px, py, qx, qy` before any of them
  is written back). `pairStep B i j wi wj` is exactly that update, with the four witnessed
  one-axis narrowings of each side (ADV-2 (ii)).
* `boxClosed_reach1_x/y` — wrappers for the negative one-axis reach leaves (ADV-3).
-/

@[expose] public section

namespace N101213Core

/-! ### Box inclusion -/

/-- `b' ⊆ b` for integer boxes: all four endpoints of `b'` lie inside `b`. -/
instance : HasSubset IntBox where
  Subset b' b := b.xLo ≤ b'.xLo ∧ b'.xHi ≤ b.xHi ∧ b.yLo ≤ b'.yLo ∧ b'.yHi ≤ b.yHi

theorem IntBox.subset_def {b' b : IntBox} :
    b' ⊆ b ↔ b.xLo ≤ b'.xLo ∧ b'.xHi ≤ b.xHi ∧ b.yLo ≤ b'.yLo ∧ b'.yHi ≤ b.yHi := Iff.rfl

instance (b' b : IntBox) : Decidable (b' ⊆ b) :=
  decidable_of_iff _ IntBox.subset_def.symm

theorem IntBox.subset_refl (b : IntBox) : b ⊆ b :=
  ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩

theorem IntBox.subset_trans {a b c : IntBox} (hab : a ⊆ b) (hbc : b ⊆ c) : a ⊆ c :=
  ⟨hbc.1.trans hab.1, hab.2.1.trans hbc.2.1, hbc.2.2.1.trans hab.2.2.1,
    hab.2.2.2.trans hbc.2.2.2⟩

theorem InBox.mono {b' b : IntBox} {p : ℝ × ℝ} (h : InBox b' p) (hsub : b' ⊆ b) : InBox b p := by
  obtain ⟨h1, h2, h3, h4⟩ := hsub
  have h1R : (b.xLo : ℝ) ≤ (b'.xLo : ℝ) := by exact_mod_cast h1
  have h2R : (b'.xHi : ℝ) ≤ (b.xHi : ℝ) := by exact_mod_cast h2
  have h3R : (b.yLo : ℝ) ≤ (b'.yLo : ℝ) := by exact_mod_cast h3
  have h4R : (b'.yHi : ℝ) ≤ (b.yHi : ℝ) := by exact_mod_cast h4
  exact ⟨h1R.trans h.1, h.2.1.trans h2R, h3R.trans h.2.2.1, h.2.2.2.trans h4R⟩

theorem InBoxes.mono {n : ℕ} {B' B : Fin n → IntBox} {X : Fin n → ℝ × ℝ} (h : InBoxes B' X)
    (hsub : ∀ i, B' i ⊆ B i) : InBoxes B X :=
  fun i => (h i).mono (hsub i)

/-- **Monotonicity of closedness** (ADV-2 (i)): a product box contained in a closed product box
is closed. -/
theorem BoxClosed.mono {k : ℕ} {U : Int} {z : ℝ} {S : Fin (k + 2) → ℝ × ℝ}
    {B B' : Fin (k + 2) → IntBox} (h : BoxClosed U z S B) (hsub : ∀ i, B' i ⊆ B i) :
    BoxClosed U z S B' :=
  fun s X hs hX hB' => h s X hs hX (hB'.mono hsub)

/-! ### Pair-simultaneous FBBT step -/

theorem gap1_comm (a0 a1 b0 b1 : Int) : gap1 a0 a1 b0 b1 = gap1 b0 b1 a0 a1 := by
  unfold gap1; rw [max_comm (a0 - b1)]

theorem reach1_comm (a0 a1 b0 b1 : Int) : reach1 a0 a1 b0 b1 = reach1 b0 b1 a0 a1 := by
  unfold reach1; rw [max_comm]

/-- The four optional witnesses of one side of a pair step: upper witness `upx` and lower
witness `lkx` for the `x`-axis, `upy` and `lky` for the `y`-axis. `none` skips a rule (the
reference skips it when its guard fails). -/
structure NarrowWit where
  upx : Option Int := none
  lkx : Option Int := none
  upy : Option Int := none
  lky : Option Int := none
  deriving DecidableEq, Repr

/-- Validity of the witnesses of `P` against `Q` for the pair bounds `L ≤ ‖p - q‖² ≤ U2`:
`0 ≤ u` and `U2 - gap² ≤ u * u` for upper witnesses, `l * l ≤ L - reach²` for lower witnesses,
where gap and reach are those of the *other* axis. -/
def NarrowWit.Valid (w : NarrowWit) (L U2 : Int) (P Q : IntBox) : Prop :=
  (∀ u, w.upx = some u →
    0 ≤ u ∧ U2 - gap1 P.yLo P.yHi Q.yLo Q.yHi * gap1 P.yLo P.yHi Q.yLo Q.yHi ≤ u * u) ∧
  (∀ l, w.lkx = some l →
    l * l ≤ L - reach1 P.yLo P.yHi Q.yLo Q.yHi * reach1 P.yLo P.yHi Q.yLo Q.yHi) ∧
  (∀ u, w.upy = some u →
    0 ≤ u ∧ U2 - gap1 P.xLo P.xHi Q.xLo Q.xHi * gap1 P.xLo P.xHi Q.xLo Q.xHi ≤ u * u) ∧
  (∀ l, w.lky = some l →
    l * l ≤ L - reach1 P.xLo P.xHi Q.xLo Q.xHi * reach1 P.xLo P.xHi Q.xLo Q.xHi)

/-- Boolean form of `NarrowWit.Valid` (pure integer comparisons). -/
def NarrowWit.check (w : NarrowWit) (L U2 : Int) (P Q : IntBox) : Bool :=
  (w.upx.all fun u => decide (0 ≤ u) &&
    decide (U2 - gap1 P.yLo P.yHi Q.yLo Q.yHi * gap1 P.yLo P.yHi Q.yLo Q.yHi ≤ u * u)) &&
  (w.lkx.all fun l =>
    decide (l * l ≤ L - reach1 P.yLo P.yHi Q.yLo Q.yHi * reach1 P.yLo P.yHi Q.yLo Q.yHi)) &&
  (w.upy.all fun u => decide (0 ≤ u) &&
    decide (U2 - gap1 P.xLo P.xHi Q.xLo Q.xHi * gap1 P.xLo P.xHi Q.xLo Q.xHi ≤ u * u)) &&
  (w.lky.all fun l =>
    decide (l * l ≤ L - reach1 P.xLo P.xHi Q.xLo Q.xHi * reach1 P.xLo P.xHi Q.xLo Q.xHi))

theorem NarrowWit.valid_of_check {w : NarrowWit} {L U2 : Int} {P Q : IntBox}
    (h : w.check L U2 P Q = true) : w.Valid L U2 P Q := by
  unfold NarrowWit.check at h
  simp only [Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun u hu => h1 u hu, fun l hl => h2 l hl, fun u hu => h3 u hu, fun l hl => h4 l hl⟩

/-- Simultaneous witnessed narrowing of both axes of `P` against `Q`: the new `x`-interval is
`narrow(px, qx, ny, fy)`, the new `y`-interval is `narrow(py, qy, nx, fx)`, both computed from
the *same* input boxes (reference: `npx`, `npy` in `propagate_5sweep_flat`). -/
def narrowXY (P Q : IntBox) (w : NarrowWit) : IntBox :=
  ⟨(narrow1 P.xLo P.xHi Q.xLo Q.xHi w.upx w.lkx).1, (narrow1 P.xLo P.xHi Q.xLo Q.xHi w.upx w.lkx).2,
    (narrow1 P.yLo P.yHi Q.yLo Q.yHi w.upy w.lky).1, (narrow1 P.yLo P.yHi Q.yLo Q.yHi w.upy w.lky).2⟩

theorem fbbt_narrowXY_sound {P Q : IntBox} {p q : ℝ × ℝ} {L U2 : Int} {w : NarrowWit}
    (hp : InBox P p) (hq : InBox Q q) (hlo : (L : ℝ) ≤ distSq p q) (hhi : distSq p q ≤ (U2 : ℝ))
    (hw : w.Valid L U2 P Q) : InBox (narrowXY P Q w) p := by
  have hx := fbbt_narrowX_sound hp hq hlo hhi hw.1 hw.2.1
  have hy := fbbt_narrowY_sound hp hq hlo hhi hw.2.2.1 hw.2.2.2
  exact ⟨hx.1, hx.2.1, hy.2.2.1, hy.2.2.2⟩

/-- **One inner step of the reference 5-sweep**: both boxes of the pair `(i, j)` are replaced
by their narrowings against the *pre-pair snapshot* of the other box. -/
def pairStep {n : ℕ} (B : Fin n → IntBox) (i j : Fin n) (wi wj : NarrowWit) : Fin n → IntBox :=
  Function.update (Function.update B i (narrowXY (B i) (B j) wi)) j (narrowXY (B j) (B i) wj)

theorem pairStep_self_right {n : ℕ} (B : Fin n → IntBox) (i j : Fin n) (wi wj : NarrowWit) :
    pairStep B i j wi wj j = narrowXY (B j) (B i) wj := by
  unfold pairStep; rw [Function.update_self]

theorem pairStep_self_left {n : ℕ} (B : Fin n → IntBox) {i j : Fin n} (hij : i ≠ j)
    (wi wj : NarrowWit) : pairStep B i j wi wj i = narrowXY (B i) (B j) wi := by
  unfold pairStep; rw [Function.update_of_ne hij, Function.update_self]

theorem pairStep_of_ne {n : ℕ} (B : Fin n → IntBox) {i j m : Fin n} (hi : m ≠ i) (hj : m ≠ j)
    (wi wj : NarrowWit) : pairStep B i j wi wj m = B m := by
  unfold pairStep; rw [Function.update_of_ne hj, Function.update_of_ne hi]

/-- **Pair-simultaneous FBBT soundness** (ADV-2 (ii)): every admissible configuration of the
product box `B` stays inside `pairStep B i j wi wj`. -/
theorem fbbt_pairStep_sound {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    {i j : Fin (k + 2)} (hij : i ≠ j) {wi wj : NarrowWit}
    (hwi : wi.Valid L (U ^ 2) (B i) (B j)) (hwj : wj.Valid L (U ^ 2) (B j) (B i)) :
    InBoxes (pairStep B i j wi wj) X := by
  intro m
  by_cases hmj : m = j
  · subst hmj
    rw [pairStep_self_right]
    exact fbbt_narrowXY_sound (L := L) (U2 := U ^ 2) (hB m) (hB i)
      (hL.trans (hX.lower m i (Ne.symm hij))) (by push_cast; exact hX.upper m i) hwj
  · by_cases hmi : m = i
    · subst hmi
      rw [pairStep_self_left B hij]
      exact fbbt_narrowXY_sound (L := L) (U2 := U ^ 2) (hB m) (hB j)
        (hL.trans (hX.lower m j hij)) (by push_cast; exact hX.upper m j) hwi
    · rw [pairStep_of_ne B hmi hmj]
      exact hB m

section Leaves

variable {k : ℕ} {U : Int} {z : ℝ} {S : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}

/-- Pair-simultaneous FBBT step as a closedness rule: if the pair-narrowed box is closed, so is
the original. -/
theorem boxClosed_pairStep {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z) {i j : Fin (k + 2)}
    (hij : i ≠ j) {wi wj : NarrowWit}
    (hwi : wi.Valid L (U ^ 2) (B i) (B j)) (hwj : wj.Valid L (U ^ 2) (B j) (B i))
    (h : BoxClosed U z S (pairStep B i j wi wj)) : BoxClosed U z S B :=
  h.of_imp fun _ _ hs hX hB => fbbt_pairStep_sound hX (hL.trans hs) hB hij hwi hwj

/-- Closedness through any box that contains the pair-narrowed box (for a verifier whose stored
box is a superset of the Lean narrowing, e.g. after further sound steps). -/
theorem boxClosed_pairStep_of_subset {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z)
    {i j : Fin (k + 2)} (hij : i ≠ j) {wi wj : NarrowWit}
    (hwi : wi.Valid L (U ^ 2) (B i) (B j)) (hwj : wj.Valid L (U ^ 2) (B j) (B i))
    {B' : Fin (k + 2) → IntBox} (hsub : ∀ m, pairStep B i j wi wj m ⊆ B' m)
    (h : BoxClosed U z S B') : BoxClosed U z S B :=
  boxClosed_pairStep hL hij hwi hwj (h.mono hsub)

/-- Interval leaf `0`, negative one-axis `x`-reach (ADV-3). -/
theorem boxClosed_reach1_x (i j : Fin (k + 2))
    (h : reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi < 0) : BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ _ _ hB => interval_leaf_reach1_x hB i j h

/-- Interval leaf `0`, negative one-axis `y`-reach (ADV-3). -/
theorem boxClosed_reach1_y (i j : Fin (k + 2))
    (h : reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi < 0) : BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ _ _ hB => interval_leaf_reach1_y hB i j h

end Leaves

end N101213Core
