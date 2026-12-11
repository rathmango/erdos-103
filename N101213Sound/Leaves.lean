module

public import N101213Sound.Basic

/-!
# `N101213Sound.Leaves`: the `EMPTY`, `SPLIT` and `DELEGATE` words (ISA 4.3 – 4.5)

Each word is described by an outcome predicate on the resulting VM state:

* `EmptyWord`: failure, or `closeLeaf stack deps` and the `emptyOk` test passed on two distinct
  points `i, j < n` of `cur`; `emptyOk_false` shows that then no shifted configuration with
  the pair bounds lies in `cur` (interval leaf).
* `SplitWord`: failure, or `VM.run stL stL (stR :: stack) deps` where `stL`, `stR` replace the
  box of one point `idx < n` by two boxes that cover it (closed halves).
* `DelegateWord`: failure, or `closeLeaf stack rest` with `deps = key :: rest` and
  `cur = env.rootState key` (`stateEq_eq`: the 64-natural comparison is equality).
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### `EMPTY` -/

/-- A passed `EMPTY` test on two distinct points excludes every shifted configuration with the
pair bounds: `U2 < gap²` contradicts the upper bound, `reach² < L` the lower bound. -/
theorem emptyOk_false {n U2 L : ℕ} {Y : ℕ → ℝ × ℝ} (hY : VAdm n U2 L Y) {i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) {bi bj : Box2} (hpi : InB bi (Y i)) (hpj : InB bj (Y j))
    {sub : ℕ} (h : emptyOk U2 L sub bi bj = true) : False := by
  unfold emptyOk at h
  split at h
  · have h1 : (U2 : ℝ) < (boxGapSq bi bj : ℕ) := by exact_mod_cast nlt_iff.mp h
    have h2 := boxGapSq_le hpi hpj
    have h3 := hY.upper i j hi hj
    linarith
  · have h1 : ((boxReachSq bi bj : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast nlt_iff.mp h
    have h2 := le_boxReachSq hpi hpj
    have h3 := hY.lower i j hi hj hij
    linarith

/-- Outcome of an `EMPTY` word. -/
def EmptyWord (geo : Geo) (cur : State) (stack : List State) (deps : List Key) (v : VM) : Prop :=
  v = VM.fail ∨ (v = closeLeaf stack deps ∧ ∃ sub i j, i < geo.n ∧ j < geo.n ∧ i ≠ j ∧
    emptyOk geo.U2 geo.L sub (getFast cur i) (getFast cur j) = true)

theorem execEmpty_word (geo : Geo) (cur : State) (stack : List State) (deps : List Key)
    (r : ℕ) : EmptyWord geo cur stack deps (execEmpty geo cur stack deps r) := by
  obtain ⟨n, U2, L⟩ := geo
  unfold execEmpty
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hb
    obtain ⟨-, hi, hj, hij⟩ := band_iff.mp hb |>.imp id fun h =>
      (band_iff.mp h).imp id fun h => band_iff.mp h
    split
    · rename_i he
      exact Or.inr ⟨rfl, _, _, _, nlt_iff.mp hi, nlt_iff.mp hj,
        Nat.ne_of_beq_eq_false (bnot_iff.mp hij), he⟩
    · exact Or.inl rfl

/-! ### `SPLIT` -/

/-- Outcome of a `SPLIT` word. -/
def SplitWord (geo : Geo) (cur : State) (stack : List State) (deps : List Key) (v : VM) : Prop :=
  v = VM.fail ∨ ∃ (idx : ℕ) (bL bR : Box2), idx < geo.n ∧
    (∀ p : ℝ × ℝ, InB (getFast cur idx) p → InB bL p ∨ InB bR p) ∧
    v = VM.run (setFast cur idx bL) (setFast cur idx bL) (setFast cur idx bR :: stack) deps

theorem execSplit_word (geo : Geo) (cur : State) (stack : List State) (deps : List Key)
    (r : ℕ) : SplitWord geo cur stack deps (execSplit geo cur stack deps r) := by
  obtain ⟨n, U2, L⟩ := geo
  unfold execSplit
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hb
    have hidx := nlt_iff.mp (band_iff.mp (band_iff.mp hb).2).2
    generalize hbx : getFast cur (Nat.mod r 16) = b at *
    obtain ⟨x0, x1, y0, y1⟩ := b
    dsimp only
    split
    · split
      · exact Or.inl rfl
      · refine Or.inr ⟨_, _, _, hidx, ?_, rfl⟩
        intro p hp
        rw [hbx] at hp
        rcases le_total p.1 ((Nat.div (Nat.div r 16) 2 : ℕ) : ℝ) with hc | hc
        · exact Or.inl ⟨hp.1, hc, hp.2.2.1, hp.2.2.2⟩
        · exact Or.inr ⟨hc, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    · split
      · exact Or.inl rfl
      · refine Or.inr ⟨_, _, _, hidx, ?_, rfl⟩
        intro p hp
        rw [hbx] at hp
        rcases le_total p.2 ((Nat.div (Nat.div r 16) 2 : ℕ) : ℝ) with hc | hc
        · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, hc⟩
        · exact Or.inr ⟨hp.1, hp.2.1, hc, hp.2.2.2⟩

/-! ### `DELEGATE` -/

theorem box2Eq_eq {a b : Box2} (h : box2Eq a b = true) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [box2Eq, band_iff, beq_iff] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem group4Eq_eq {a b : Group4} (h : group4Eq a b = true) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [group4Eq, band_iff] at h
  rw [box2Eq_eq h.1, box2Eq_eq h.2.1, box2Eq_eq h.2.2.1, box2Eq_eq h.2.2.2]

/-- `stateEq` is equality of states. -/
theorem stateEq_eq {a b : State} (h : stateEq a b = true) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [stateEq, band_iff] at h
  rw [group4Eq_eq h.1, group4Eq_eq h.2.1, group4Eq_eq h.2.2.1, group4Eq_eq h.2.2.2]

/-- Outcome of a `DELEGATE` word. -/
def DelegateWord (env : Env) (cur : State) (stack : List State) (deps : List Key) (v : VM) :
    Prop :=
  v = VM.fail ∨ ∃ (key : Key) (rest : List Key), deps = key :: rest ∧
    cur = env.rootState key ∧ v = closeLeaf stack rest

theorem execDelegate_word (env : Env) (cur : State) (stack : List State) (deps : List Key)
    (r : ℕ) : DelegateWord env cur stack deps (execDelegate env cur stack deps r) := by
  unfold execDelegate
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · rename_i he
        exact Or.inr ⟨_, _, rfl, stateEq_eq he, rfl⟩
      · exact Or.inl rfl

end N101213Sound
