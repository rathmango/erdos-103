module

public import N11Gate2.VM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Gate 2A M2 (Part 1): Real-Space Semantics & Soundness of `A3`, `Split`, and `Farkas`

Proves `sorry`-free `ℝ²²` soundness for the core arithmetic primitives of `N11Gate2.VM`:
- Exact structural equality `stateEq_eq : stateEq a b = true → a = b`
- `natGap_sound` and `natReach_sound`
- `checkRelAxis_sound` and `execA3_sound` (`OP_A3` and `E_STEP`)
- `execSplitCut_sound` (`OP_SPLIT_CUT`)
- `execFarkasTerm_sound` and `farkasFinishT_sound` (`OP_FARKAS_TERM` and `OP_FARKAS_FINISH`)

All proofs use purely polynomial inequalities over `ℝ` (`nlinarith` / `linarith` / `ring`).
-/

namespace N11Gate2

public section

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
@[expose] public def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Real point `p` lies in the closed shifted integer box `b`. -/
@[expose] public def InBox2 (p : ℝ × ℝ) (b : Box2) : Prop :=
  (b.x0 : ℝ) ≤ p.1 ∧ p.1 ≤ (b.x1 : ℝ) ∧ (b.y0 : ℝ) ≤ p.2 ∧ p.2 ≤ (b.y1 : ℝ)

/-- An 11-point real configuration lies in `st : State11T`. -/
@[expose] public def InState11T (P : Fin 11 → ℝ × ℝ) (st : State11T) : Prop :=
  ∀ i : Fin 11, InBox2 (P i) (State11T.get st i.1)

/-- First-order anchor-perturbation optimality (soundness interface for `OP_CONE1`). -/
@[expose] public def ConeOptimal (sStar : ℝ) (P : Fin 11 → ℝ × ℝ) : Prop :=
  ∀ (a : Fin 11), (a.1 = 0 ∨ a.1 = 1) → ∀ (hx hy : ℝ), (hx ≠ 0 ∨ hy ≠ 0) →
    (∀ j : Fin 11, j ≠ a → distSq (P a) (P j) = sStar →
      ((P a).1 - (P j).1) * hx + ((P a).2 - (P j).2) * hy > 0) →
    (∀ j : Fin 11, j ≠ a → distSq (P a) (P j) = (U2 : ℝ) →
      ((P a).1 - (P j).1) * hx + ((P a).2 - (P j).2) * hy < 0) →
    False

/-- Exact frame-box center check in shifted coordinates (matching `checkCorePtT`). -/
@[expose] public def InFrameCorePt (p : ℝ × ℝ) (c : Pt2) (sx sy rad : Nat) : Prop :=
  let tx : Nat := if sx = 0 then c.x else Nat.sub FIVE_U c.x
  let ty : Nat := if sy = 0 then c.y else Nat.sub FOUR_U c.y
  |p.1 - (tx : ℝ)| + 1 ≤ (rad : ℝ) ∧ |p.2 - (ty : ℝ)| + 1 ≤ (rad : ℝ)

/-- Local frame rigidity exclusion interface (discharged in M3 by `Lemma 3.1`). -/
@[expose] public def LocalFramesRefuted (P : Fin 11 → ℝ × ℝ) : Prop :=
  ∀ (fIdx sx sy : Nat) (fr : Frame10),
    getFrame fIdx = some fr → sx ≤ 1 → sy ≤ 1 →
    ∀ (lbl : Fin 10 → Fin 11),
      Function.Injective lbl →
      (∀ (hfa : fr.fa < 10), (lbl ⟨fr.fa, hfa⟩).1 = if sx = 0 then 0 else 1) →
      (∀ (hfb : fr.fb < 10), (lbl ⟨fr.fb, hfb⟩).1 = if sx = 0 then 1 else 0) →
      (∀ (k : Fin 10),
        InFrameCorePt (P (lbl k))
          (match k.1 with
           | 0 => fr.c0 | 1 => fr.c1 | 2 => fr.c2 | 3 => fr.c3 | 4 => fr.c4
           | 5 => fr.c5 | 6 => fr.c6 | 7 => fr.c7 | 8 => fr.c8 | _ => fr.c9)
          sx sy fr.rad) →
      False

/-- Admissible shifted 11-point configuration at squared min-distance `sStar >= L11`. -/
public structure Admissible11 (sStar : ℝ) (P : Fin 11 → ℝ × ℝ) : Prop where
  hsStar_ge : (L11 : ℝ) ≤ sStar
  h0 : P ⟨0, by decide⟩ = ((OFFSET : ℝ), (OFFSET : ℝ))
  h1 : P ⟨1, by decide⟩ = ((OFFSET_PLUS_U : ℝ), (OFFSET : ℝ))
  hsep : ∀ i j : Fin 11, i ≠ j → sStar ≤ distSq (P i) (P j)
  hdiam : ∀ i j : Fin 11, i ≠ j → distSq (P i) (P j) ≤ (U2 : ℝ)
  hcone : ConeOptimal sStar P
  hlocal : LocalFramesRefuted P

/-! ### Basic Core-10 `Nat` / `Bool` Bridge Lemmas -/

public theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
public theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
public theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

public theorem band_eq_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp [band] at h ⊢

public theorem ble_eq_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  simpa [Nat.ble_eq] using h

public theorem ble_eq_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  apply Nat.lt_of_not_ge
  intro hle
  have ht : Nat.ble a b = true := Nat.ble_eq.mpr hle
  rw [ht] at h
  exact Bool.noConfusion h

public theorem nlt_eq_true {a b : Nat} (h : nlt a b = true) : a < b := by
  unfold nlt at h
  cases hble : Nat.ble b a
  · exact ble_eq_false hble
  · simp [hble] at h

public theorem beq_eq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

public theorem ne1_eq_true {a b : Nat} (h : ne1 a b = true) : a ≠ b := by
  unfold ne1 at h
  intro heq
  subst heq
  simp at h

public theorem nmin_def (a b : Nat) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · have hlt : b < a := ble_eq_false h
    simp [Nat.min_eq_right (Nat.le_of_lt hlt)]
  · have hle : a ≤ b := ble_eq_true h
    simp [Nat.min_eq_left hle]

public theorem nmax_def (a b : Nat) : nmax a b = max a b := by
  unfold nmax
  cases h : Nat.ble a b
  · have hlt : b < a := ble_eq_false h
    simp [Nat.max_eq_left (Nat.le_of_lt hlt)]
  · have hle : a ≤ b := ble_eq_true h
    simp [Nat.max_eq_right hle]

/-! ### Exact Structural Equality (`stateEq_eq`) & Tree Indexing (`get`/`set`) -/

public theorem box2Eq_eq {a b : Box2} (h : box2Eq a b = true) : a = b := by
  rcases a with ⟨ax0, ax1, ay0, ay1⟩
  rcases b with ⟨bx0, bx1, by0, by1⟩
  simp only [box2Eq] at h
  rcases band_eq_true h with ⟨h1, h2⟩
  rcases band_eq_true h2 with ⟨h2, h3⟩
  rcases band_eq_true h3 with ⟨h3, h4⟩
  rw [beq_eq_true h1, beq_eq_true h2, beq_eq_true h3, beq_eq_true h4]

public theorem group4Eq_eq {a b : Group4} (h : group4Eq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [group4Eq] at h
  rcases band_eq_true h with ⟨h0, h1⟩
  rcases band_eq_true h1 with ⟨h1, h2⟩
  rcases band_eq_true h2 with ⟨h2, h3⟩
  rw [box2Eq_eq h0, box2Eq_eq h1, box2Eq_eq h2, box2Eq_eq h3]

public theorem group3Eq_eq {a b : Group3} (h : group3Eq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  simp only [group3Eq] at h
  rcases band_eq_true h with ⟨h0, h1⟩
  rcases band_eq_true h1 with ⟨h1, h2⟩
  rw [box2Eq_eq h0, box2Eq_eq h1, box2Eq_eq h2]

public theorem stateEq_eq {a b : State11T} (h : stateEq a b = true) : a = b := by
  rcases a with ⟨ag0, ag1, ag2⟩
  rcases b with ⟨bg0, bg1, bg2⟩
  simp only [stateEq] at h
  rcases band_eq_true h with ⟨h0, h1⟩
  rcases band_eq_true h1 with ⟨h1, h2⟩
  rw [group4Eq_eq h0, group4Eq_eq h1, group3Eq_eq h2]

public theorem state11T_get_set_same (s : State11T) (i : Nat) (hi : i < 11) (b : Box2) :
    State11T.get (State11T.set s i b) i = b := by
  rcases s with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10⟩⟩
  interval_cases i <;> rfl

public theorem state11T_get_set_ne (s : State11T) (i j : Nat)
    (hi : i < 11) (hj : j < 11) (hne : j ≠ i) (b : Box2) :
    State11T.get (State11T.set s i b) j = State11T.get s j := by
  rcases s with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10⟩⟩
  interval_cases i <;> interval_cases j <;>
    simp_all [State11T.get, State11T.set, Group4.get, Group4.set, Group3.get, Group3.set]

public theorem inState11T_set {P : Fin 11 → ℝ × ℝ} {st : State11T} (hP : InState11T P st)
    {i : Nat} (hi : i < 11) {b : Box2} (hb : InBox2 (P ⟨i, hi⟩) b) :
    InState11T P (State11T.set st i b) := by
  intro j
  by_cases hji : j.1 = i
  · have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
    subst hjeq
    rw [state11T_get_set_same st i hi b]
    exact hb
  · rw [state11T_get_set_ne st i j.1 hi j.2 hji b]
    exact hP j

/-! ### `natGap` and `natReach` Real-Space Bounds -/

public theorem natGap_le_abs {a b c d : Nat} {x y : ℝ}
    (hx0 : (a : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ))
    (hy0 : (c : ℝ) ≤ y) (hy1 : y ≤ (d : ℝ)) :
    (natGap a b c d : ℝ) ≤ |x - y| := by
  have h1 : ((a - d : Nat) : ℝ) ≤ |x - y| := by
    by_cases hda : d ≤ a
    · rw [Nat.cast_sub hda]
      have : (a : ℝ) - (d : ℝ) ≤ x - y := by linarith
      exact le_trans this (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hda)]; simp
  have h2 : ((c - b : Nat) : ℝ) ≤ |x - y| := by
    by_cases hbc : b ≤ c
    · rw [Nat.cast_sub hbc]
      have : (c : ℝ) - (b : ℝ) ≤ y - x := by linarith
      exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hbc)]; simp
  rw [natGap, nmax_def, nat_sub_eq, nat_sub_eq, Nat.cast_max]
  exact max_le h1 h2

public theorem natGap_sq_le {a b c d : Nat} {x y : ℝ}
    (hx0 : (a : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ))
    (hy0 : (c : ℝ) ≤ y) (hy1 : y ≤ (d : ℝ)) :
    ((natGap a b c d : ℝ)) ^ 2 ≤ (x - y) ^ 2 := by
  have h := natGap_le_abs hx0 hx1 hy0 hy1
  have hnn : (0 : ℝ) ≤ (natGap a b c d : ℝ) := Nat.cast_nonneg _
  have hsq : (natGap a b c d : ℝ) ^ 2 ≤ |x - y| ^ 2 := by nlinarith
  simpa [sq_abs] using hsq

public theorem abs_le_natReach {a b c d : Nat} {x y : ℝ}
    (hx0 : (a : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ))
    (hy0 : (c : ℝ) ≤ y) (hy1 : y ≤ (d : ℝ)) :
    |x - y| ≤ (natReach a b c d : ℝ) := by
  rw [natReach, nmax_def, nat_sub_eq, nat_sub_eq, Nat.cast_max, abs_le]
  constructor
  · have hda : y - x ≤ ((d - a : Nat) : ℝ) := by
      by_cases had : a ≤ d
      · rw [Nat.cast_sub had]; linarith
      · have hlt : (d : ℝ) < (a : ℝ) := by exact_mod_cast Nat.lt_of_not_ge had
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge had)]; simp; linarith
    have hle : ((d - a : Nat) : ℝ) ≤ max ((b - c : Nat) : ℝ) ((d - a : Nat) : ℝ) :=
      le_max_right _ _
    linarith
  · have hbc : x - y ≤ ((b - c : Nat) : ℝ) := by
      by_cases hcb : c ≤ b
      · rw [Nat.cast_sub hcb]; linarith
      · have hlt : (b : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hcb
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hcb)]; simp; linarith
    have hle : ((b - c : Nat) : ℝ) ≤ max ((b - c : Nat) : ℝ) ((d - a : Nat) : ℝ) :=
      le_max_left _ _
    linarith

public theorem sq_le_natReach_sq {a b c d : Nat} {x y : ℝ}
    (hx0 : (a : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ))
    (hy0 : (c : ℝ) ≤ y) (hy1 : y ≤ (d : ℝ)) :
    (x - y) ^ 2 ≤ ((natReach a b c d : ℝ)) ^ 2 := by
  have h := abs_le_natReach hx0 hx1 hy0 hy1
  have hnn : (0 : ℝ) ≤ |x - y| := abs_nonneg _
  have hsq : |x - y| ^ 2 ≤ (natReach a b c d : ℝ) ^ 2 := by nlinarith
  simpa [sq_abs] using hsq

/-! ### `OP_A3` and `E_STEP` Soundness -/

public theorem checkRelAxis_sound {a b c d minO maxO kind k na nb : Nat} {x y o : ℝ}
    (hx0 : (a : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ))
    (hy0 : (c : ℝ) ≤ y) (hy1 : y ≤ (d : ℝ))
    (hminO : (minO : ℝ) ^ 2 ≤ o ^ 2) (hmaxO : o ^ 2 ≤ (maxO : ℝ) ^ 2)
    (hhi : (x - y) ^ 2 + o ^ 2 ≤ (U2 : ℝ))
    (hlo : (L11 : ℝ) ≤ (x - y) ^ 2 + o ^ 2)
    (hchk : checkRelAxis a b c d minO maxO kind k = some (na, nb)) :
    (na : ℝ) ≤ x ∧ x ≤ (nb : ℝ) := by
  unfold checkRelAxis at hchk
  cases hk0 : Nat.beq kind 0
  · rw [hk0] at hchk; dsimp only at hchk
    cases hk1 : Nat.beq kind 1
    · rw [hk1] at hchk; dsimp only at hchk
      cases hk2 : Nat.beq kind 2
      · rw [hk2] at hchk; dsimp only at hchk
        -- kind = 3: lower-dist lo tighten
        cases hble : Nat.ble (Nat.add (Nat.mul k k) (Nat.mul maxO maxO)) L11
        · rw [hble] at hchk; dsimp only at hchk; cases hchk
        · rw [hble] at hchk; dsimp only at hchk
          cases hside : nlt d (Nat.add a k)
          · rw [hside] at hchk; dsimp only at hchk; cases hchk
          · rw [hside] at hchk; dsimp only at hchk
            rcases Option.some.inj hchk with ⟨rfl, rfl⟩
            have hle : k * k + maxO * maxO ≤ L11 := ble_eq_true hble
            have hleR : (k : ℝ) ^ 2 + (maxO : ℝ) ^ 2 ≤ (L11 : ℝ) := by
              have : ((k * k + maxO * maxO : Nat) : ℝ) ≤ (L11 : ℝ) := by exact_mod_cast hle
              push_cast at this; nlinarith
            have hltR : (d : ℝ) < (a : ℝ) + (k : ℝ) := by
              have : d < a + k := nlt_eq_true hside
              have : (d : ℝ) < ((a + k : Nat) : ℝ) := by exact_mod_cast this
              push_cast at this; exact this
            have hksq : (k : ℝ) ^ 2 ≤ (x - y) ^ 2 := by linarith
            have hyx : y - x < (k : ℝ) := by linarith
            have hxy : (k : ℝ) ≤ x - y := by nlinarith
            rw [nmax_def, nat_add_eq, Nat.cast_max, Nat.cast_add]
            exact ⟨max_le hx0 (by linarith), hx1⟩
      · rw [hk2] at hchk; dsimp only at hchk
        -- kind = 2: lower-dist hi tighten
        cases hble : Nat.ble (Nat.add (Nat.mul k k) (Nat.mul maxO maxO)) L11
        · rw [hble] at hchk; dsimp only at hchk; cases hchk
        · rw [hble] at hchk; dsimp only at hchk
          cases hside : nlt b (Nat.add c k)
          · rw [hside] at hchk; dsimp only at hchk; cases hchk
          · rw [hside] at hchk; dsimp only at hchk
            rcases Option.some.inj hchk with ⟨rfl, rfl⟩
            have hle : k * k + maxO * maxO ≤ L11 := ble_eq_true hble
            have hleR : (k : ℝ) ^ 2 + (maxO : ℝ) ^ 2 ≤ (L11 : ℝ) := by
              have : ((k * k + maxO * maxO : Nat) : ℝ) ≤ (L11 : ℝ) := by exact_mod_cast hle
              push_cast at this; nlinarith
            have hltR : (b : ℝ) < (c : ℝ) + (k : ℝ) := by
              have : b < c + k := nlt_eq_true hside
              have : (b : ℝ) < ((c + k : Nat) : ℝ) := by exact_mod_cast this
              push_cast at this; exact this
            have hksq : (k : ℝ) ^ 2 ≤ (x - y) ^ 2 := by linarith
            have hxy : x - y < (k : ℝ) := by linarith
            have hyx : (k : ℝ) ≤ y - x := by nlinarith
            have hdk : k ≤ d := by
              by_contra hlt
              have hltR' : (d : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hlt
              have hxnn : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg a) hx0
              linarith
            rw [nmin_def, nat_sub_eq, Nat.cast_min, Nat.cast_sub hdk]
            exact ⟨hx0, le_min hx1 (by linarith)⟩
    · rw [hk1] at hchk; dsimp only at hchk
      -- kind = 1: upper-dist hi tighten
      cases hble : Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul minO minO))
      · rw [hble] at hchk; dsimp only at hchk; cases hchk
      · rw [hble] at hchk; dsimp only at hchk
        rcases Option.some.inj hchk with ⟨rfl, rfl⟩
        have hle : U2 ≤ k * k + minO * minO := ble_eq_true hble
        have hleR : (U2 : ℝ) ≤ (k : ℝ) ^ 2 + (minO : ℝ) ^ 2 := by
          have : (U2 : ℝ) ≤ ((k * k + minO * minO : Nat) : ℝ) := by exact_mod_cast hle
          push_cast at this; nlinarith
        have hksq : (x - y) ^ 2 ≤ (k : ℝ) ^ 2 := by linarith
        have hxy : x - y ≤ (k : ℝ) := by
          have hk0' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        rw [nmin_def, nat_add_eq, Nat.cast_min, Nat.cast_add]
        exact ⟨hx0, le_min hx1 (by linarith)⟩
  · rw [hk0] at hchk; dsimp only at hchk
    -- kind = 0: upper-dist lo tighten
    cases hble : Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul minO minO))
    · rw [hble] at hchk; dsimp only at hchk; cases hchk
    · rw [hble] at hchk; dsimp only at hchk
      rcases Option.some.inj hchk with ⟨rfl, rfl⟩
      have hle : U2 ≤ k * k + minO * minO := ble_eq_true hble
      have hleR : (U2 : ℝ) ≤ (k : ℝ) ^ 2 + (minO : ℝ) ^ 2 := by
        have : (U2 : ℝ) ≤ ((k * k + minO * minO : Nat) : ℝ) := by exact_mod_cast hle
        push_cast at this; nlinarith
      have hksq : (x - y) ^ 2 ≤ (k : ℝ) ^ 2 := by linarith
      have hyx : y - x ≤ (k : ℝ) := by
        have hk0' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hsub : ((c - k : Nat) : ℝ) ≤ x := by
        by_cases hkc : k ≤ c
        · rw [Nat.cast_sub hkc]; linarith
        · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hkc)]
          simp; exact le_trans (Nat.cast_nonneg a) hx0
      rw [nmax_def, nat_sub_eq, Nat.cast_max]
      exact ⟨max_le hx0 hsub, hx1⟩

public theorem execA3_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ} (hAdm : Admissible11 sStar P)
    {st st' : State11T} (hP : InState11T P st)
    {i j ax kind k : Nat} {expectEmpty : Bool}
    (hex : execA3 st i j ax kind k expectEmpty = some st') :
    if expectEmpty then False else InState11T P st' := by
  unfold execA3 at hex
  cases hguard : band (nlt i 11) (band (nlt j 11) (ne1 i j))
  · rw [hguard] at hex; dsimp only at hex; cases hex
  · rw [hguard] at hex; dsimp only at hex
    rcases band_eq_true hguard with ⟨hi_b, h2⟩
    rcases band_eq_true h2 with ⟨hj_b, hne_b⟩
    have hi : i < 11 := nlt_eq_true hi_b
    have hj : j < 11 := nlt_eq_true hj_b
    have hne : (⟨i, hi⟩ : Fin 11) ≠ ⟨j, hj⟩ := fun heq =>
      ne1_eq_true hne_b (congrArg Fin.val heq)
    have hPi := hP ⟨i, hi⟩
    have hPj := hP ⟨j, hj⟩
    have hlo : (L11 : ℝ) ≤ distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) :=
      le_trans hAdm.hsStar_ge (hAdm.hsep _ _ hne)
    have hhi : distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) ≤ (U2 : ℝ) := hAdm.hdiam _ _ hne
    rcases hgi : State11T.get st i with ⟨ix0, ix1, iy0, iy1⟩
    rcases hgj : State11T.get st j with ⟨jx0, jx1, jy0, jy1⟩
    rw [hgi] at hPi hex
    rw [hgj] at hPj hex
    dsimp only at hex
    rcases hPi with ⟨hix0, hix1, hiy0, hiy1⟩
    rcases hPj with ⟨hjx0, hjx1, hjy0, hjy1⟩
    cases hax : Nat.beq ax 0
    · rw [hax] at hex; dsimp only at hex
      cases hchk : checkRelAxis iy0 iy1 jy0 jy1 (natGap ix0 ix1 jx0 jx1)
          (natReach ix0 ix1 jx0 jx1) kind k with
      | none => rw [hchk] at hex; dsimp only at hex; cases hex
      | some p =>
        rcases p with ⟨ny0, ny1⟩
        rw [hchk] at hex; dsimp only at hex
        have hminO := natGap_sq_le hix0 hix1 hjx0 hjx1
        have hmaxO := sq_le_natReach_sq hix0 hix1 hjx0 hjx1
        have hhi' : ((P ⟨i, hi⟩).2 - (P ⟨j, hj⟩).2) ^ 2 +
            ((P ⟨i, hi⟩).1 - (P ⟨j, hj⟩).1) ^ 2 ≤ (U2 : ℝ) := by
          unfold distSq at hhi; linarith
        have hlo' : (L11 : ℝ) ≤ ((P ⟨i, hi⟩).2 - (P ⟨j, hj⟩).2) ^ 2 +
            ((P ⟨i, hi⟩).1 - (P ⟨j, hj⟩).1) ^ 2 := by
          unfold distSq at hlo; linarith
        have ⟨hny0, hny1⟩ := checkRelAxis_sound hiy0 hiy1 hjy0 hjy1 hminO hmaxO hhi' hlo' hchk
        cases hemp : nlt ny1 ny0
        · rw [hemp] at hex; dsimp only at hex
          cases expectEmpty
          · dsimp only at hex ⊢
            cases Option.some.inj hex
            exact inState11T_set hP hi ⟨hix0, hix1, hny0, hny1⟩
          · dsimp only at hex; cases hex
        · rw [hemp] at hex; dsimp only at hex
          have hlt : (ny1 : ℝ) < (ny0 : ℝ) := by exact_mod_cast nlt_eq_true hemp
          cases expectEmpty
          · dsimp only at hex; cases hex
          · simp only [ite_true]; linarith
    · rw [hax] at hex; dsimp only at hex
      cases hchk : checkRelAxis ix0 ix1 jx0 jx1 (natGap iy0 iy1 jy0 jy1)
          (natReach iy0 iy1 jy0 jy1) kind k with
      | none => rw [hchk] at hex; dsimp only at hex; cases hex
      | some p =>
        rcases p with ⟨nx0, nx1⟩
        rw [hchk] at hex; dsimp only at hex
        have hminO := natGap_sq_le hiy0 hiy1 hjy0 hjy1
        have hmaxO := sq_le_natReach_sq hiy0 hiy1 hjy0 hjy1
        have ⟨hnx0, hnx1⟩ := checkRelAxis_sound hix0 hix1 hjx0 hjx1 hminO hmaxO hhi hlo hchk
        cases hemp : nlt nx1 nx0
        · rw [hemp] at hex; dsimp only at hex
          cases expectEmpty
          · dsimp only at hex ⊢
            cases Option.some.inj hex
            exact inState11T_set hP hi ⟨hnx0, hnx1, hiy0, hiy1⟩
          · dsimp only at hex; cases hex
        · rw [hemp] at hex; dsimp only at hex
          have hlt : (nx1 : ℝ) < (nx0 : ℝ) := by exact_mod_cast nlt_eq_true hemp
          cases expectEmpty
          · dsimp only at hex; cases hex
          · simp only [ite_true]; linarith

/-! ### `OP_SPLIT_CUT` Soundness -/

public theorem execSplitCut_sound {P : Fin 11 → ℝ × ℝ} {cur : State11T}
    {stack : List State11T} {deps : List BoxKey} {idx ax cut : Nat}
    (hP : InState11T P cur) (hok : (execSplitCut cur stack deps idx ax cut).ok = true) :
    let vm' := execSplitCut cur stack deps idx ax cut
    vm'.active = true ∧ vm'.deps = deps ∧ vm'.fAcc = FarkasAccT.zero ∧
      (InState11T P vm'.cur ∨ ∃ st ∈ vm'.stack, InState11T P st) := by
  unfold execSplitCut at hok ⊢
  cases hguard : band (Nat.ble 2 idx) (nlt idx 11)
  · rw [hguard] at hok; dsimp only at hok; cases hok
  · rw [hguard] at hok; dsimp only at hok ⊢
    rcases band_eq_true hguard with ⟨_, hi_b⟩
    have hi : idx < 11 := nlt_eq_true hi_b
    have hPi : InBox2 (P ⟨idx, hi⟩) (State11T.get cur idx) := hP ⟨idx, hi⟩
    cases hg : State11T.get cur idx with
    | mk x0 x1 y0 y1 =>
      rw [hg] at hPi hok; dsimp only at hok ⊢
      rcases hPi with ⟨hx0, hx1, hy0, hy1⟩
      cases hax : Nat.beq ax 0
      · rw [hax] at hok; dsimp only at hok ⊢
        cases hc : band (nlt y0 cut) (nlt cut y1)
        · rw [hc] at hok; dsimp only at hok; cases hok
        · dsimp only
          refine ⟨rfl, rfl, rfl, ?_⟩
          rcases le_total (P ⟨idx, hi⟩).2 (cut : ℝ) with hle | hge
          · left; exact inState11T_set hP hi ⟨hx0, hx1, hy0, hle⟩
          · right; exact ⟨State11T.set cur idx ⟨x0, x1, cut, y1⟩, by simp,
              inState11T_set hP hi ⟨hx0, hx1, hge, hy1⟩⟩
      · rw [hax] at hok; dsimp only at hok ⊢
        cases hc : band (nlt x0 cut) (nlt cut x1)
        · rw [hc] at hok; dsimp only at hok; cases hok
        · dsimp only
          refine ⟨rfl, rfl, rfl, ?_⟩
          rcases le_total (P ⟨idx, hi⟩).1 (cut : ℝ) with hle | hge
          · left; exact inState11T_set hP hi ⟨hx0, hle, hy0, hy1⟩
          · right; exact ⟨State11T.set cur idx ⟨cut, x1, y0, y1⟩, by simp,
              inState11T_set hP hi ⟨hge, hx1, hy0, hy1⟩⟩

/-! ### `OP_FARKAS_TERM` and `OP_FARKAS_FINISH` Soundness -/

@[expose] public def evalCoefPair (p : ℝ × ℝ) (cp : CoefPair) : ℝ :=
  ((cp.xp : ℝ) - (cp.xn : ℝ)) * p.1 + ((cp.yp : ℝ) - (cp.yn : ℝ)) * p.2

@[expose] public def evalCoef11 (P : Fin 11 → ℝ × ℝ) (c : Coef11T) : ℝ :=
  match c with
  | ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10⟩⟩ =>
    evalCoefPair (P ⟨0, by decide⟩) c0 + evalCoefPair (P ⟨1, by decide⟩) c1 +
    evalCoefPair (P ⟨2, by decide⟩) c2 + evalCoefPair (P ⟨3, by decide⟩) c3 +
    evalCoefPair (P ⟨4, by decide⟩) c4 + evalCoefPair (P ⟨5, by decide⟩) c5 +
    evalCoefPair (P ⟨6, by decide⟩) c6 + evalCoefPair (P ⟨7, by decide⟩) c7 +
    evalCoefPair (P ⟨8, by decide⟩) c8 + evalCoefPair (P ⟨9, by decide⟩) c9 +
    evalCoefPair (P ⟨10, by decide⟩) c10

/-- Semantic loop invariant for the Farkas accumulator on configuration `P`. -/
@[expose] public def FarkasValid (P : Fin 11 → ℝ × ℝ) (acc : FarkasAccT) : Prop :=
  evalCoef11 P acc.coef ≤ (acc.rp : ℝ) - (acc.rn : ℝ)

public theorem farkasValid_zero (P : Fin 11 → ℝ × ℝ) : FarkasValid P FarkasAccT.zero := by
  simp [FarkasValid, FarkasAccT.zero, evalCoef11, Coef11T.zero, CGroup4.zero, CGroup3.zero,
    evalCoefPair, CoefPair.zero]

private theorem evalCoefPair_add (p : ℝ × ℝ) (cp : CoefPair) (dxp dxn dyp dyn : Nat) :
    evalCoefPair p (CoefPair.add cp dxp dxn dyp dyn) =
      evalCoefPair p cp + (((dxp : ℝ) - (dxn : ℝ)) * p.1 + ((dyp : ℝ) - (dyn : ℝ)) * p.2) := by
  unfold evalCoefPair CoefPair.add
  simp only [nat_add_eq, Nat.cast_add]
  ring

public theorem evalCoef11_addAt (P : Fin 11 → ℝ × ℝ) (c : Coef11T)
    {i : Nat} (hi : i < 11) (dxp dxn dyp dyn : Nat) :
    evalCoef11 P (Coef11T.addAt c i dxp dxn dyp dyn) =
      evalCoef11 P c + (((dxp : ℝ) - (dxn : ℝ)) * (P ⟨i, hi⟩).1 +
        ((dyp : ℝ) - (dyn : ℝ)) * (P ⟨i, hi⟩).2) := by
  rcases c with ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10⟩⟩
  interval_cases i <;>
    simp only [Coef11T.addAt, CGroup4.addAt, CGroup3.addAt, evalCoef11, evalCoefPair_add] <;>
    ac_rfl

public theorem farkasAxis_upper_bound {x0 x1 y0 y1 w : Nat} {x y : ℝ}
    (ad : AxisDelta) (had : farkasAxis x0 x1 y0 y1 w true = ad) :
    ((ad.dp : ℝ) - (ad.dn : ℝ)) * (x - y) ≤
      (ad.drp : ℝ) - (ad.drn : ℝ) + 4 * (w : ℝ) * (x - y) ^ 2 := by
  unfold farkasAxis at had; dsimp only at had
  cases hble : Nat.ble (Nat.add y0 y1) (Nat.add x0 x1)
  · rw [hble] at had; dsimp only [farkasAxisUpper] at had
    rcases had with rfl
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    set s : ℝ := ((Nat.sub (Nat.add y0 y1) (Nat.add x0 x1) : Nat) : ℝ)
    simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    nlinarith [sq_nonneg (2 * (x - y) + s)]
  · rw [hble] at had; dsimp only [farkasAxisUpper] at had
    rcases had with rfl
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    set s : ℝ := ((Nat.sub (Nat.add x0 x1) (Nat.add y0 y1) : Nat) : ℝ)
    simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    nlinarith [sq_nonneg (2 * (x - y) - s)]

public theorem farkasAxis_lower_bound {x0 x1 y0 y1 w : Nat} {x y : ℝ}
    (hx0 : (x0 : ℝ) ≤ x) (hx1 : x ≤ (x1 : ℝ))
    (hy0 : (y0 : ℝ) ≤ y) (hy1 : y ≤ (y1 : ℝ))
    (ad : AxisDelta) (had : farkasAxis x0 x1 y0 y1 w false = ad) :
    ((ad.dp : ℝ) - (ad.dn : ℝ)) * (x - y) + (w : ℝ) * (x - y) ^ 2 ≤
      (ad.drp : ℝ) - (ad.drn : ℝ) := by
  set a : ℝ := (x0 : ℝ) - (y1 : ℝ)
  set b : ℝ := (x1 : ℝ) - (y0 : ℝ)
  have hx01 : x0 ≤ x1 := by exact_mod_cast le_trans hx0 hx1
  have hy01 : y0 ≤ y1 := by exact_mod_cast le_trans hy0 hy1
  have hda : a ≤ x - y := by linarith
  have hdb : x - y ≤ b := by linarith
  have hsec : -(a + b) * (x - y) + (x - y) ^ 2 ≤ -(a * b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hda) (sub_nonneg.mpr hdb)]
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hsecW : (w : ℝ) * (-(a + b) * (x - y) + (x - y) ^ 2) ≤ (w : ℝ) * (-(a * b)) :=
    mul_le_mul_of_nonneg_left hsec hw
  have hcast : ∀ (sAbs : Nat) (sPos : Bool),
      (if sPos = true then (sAbs : ℝ) = a + b else (sAbs : ℝ) = -(a + b)) →
      let res := farkasAxisLower x0 x1 y0 y1 sAbs w sPos
      ((res.dp : ℝ) - (res.dn : ℝ)) = -(w : ℝ) * (a + b) ∧
      ((res.drp : ℝ) - (res.drn : ℝ)) = -(w : ℝ) * (a * b) := by
    intro sAbs sPos hs
    have hdp :
        let res := farkasAxisLower x0 x1 y0 y1 sAbs w sPos
        (res.dp : ℝ) - (res.dn : ℝ) = -(w : ℝ) * (a + b) := by
      unfold farkasAxisLower
      cases sPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs
        cases Nat.ble y1 x0 <;> (cases Nat.ble x1 y0) <;>
          simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_zero, hs] <;> ring
      · simp only [↓reduceIte] at hs
        cases Nat.ble y1 x0 <;> (cases Nat.ble x1 y0) <;>
          simp only [nat_mul_eq, Nat.cast_mul, Nat.cast_zero, hs] <;> ring
    refine ⟨hdp, ?_⟩
    unfold farkasAxisLower; dsimp only
    cases h1 : Nat.ble y1 x0
    · cases h2 : Nat.ble x1 y0
      · dsimp only
        have hlt1 : x0 ≤ y1 := Nat.le_of_lt (ble_eq_false h1)
        have hlt2 : y0 ≤ x1 := Nat.le_of_lt (ble_eq_false h2)
        simp only [nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_sub hlt1,
          Nat.cast_sub hlt2, Nat.cast_zero]
        dsimp only [a, b]; ring
      · dsimp only
        have hle2 : x1 ≤ y0 := ble_eq_true h2
        have hle1 : x0 ≤ y1 := Nat.le_trans hx01 (Nat.le_trans hle2 hy01)
        simp only [nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_sub hle1,
          Nat.cast_sub hle2, Nat.cast_zero]
        dsimp only [a, b]; ring
    · dsimp only
      have hle1 : y1 ≤ x0 := ble_eq_true h1
      have hle2 : y0 ≤ x1 := Nat.le_trans hy01 (Nat.le_trans hle1 hx01)
      simp only [nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_sub hle1,
        Nat.cast_sub hle2, Nat.cast_zero]
      dsimp only [a, b]; ring
  unfold farkasAxis at had; dsimp only at had
  cases hble : Nat.ble (Nat.add y0 y1) (Nat.add x0 x1)
  · rw [hble] at had; dsimp only at had
    have hlt : x0 + x1 ≤ y0 + y1 := Nat.le_of_lt (ble_eq_false hble)
    have hs : ((Nat.sub (Nat.add y0 y1) (Nat.add x0 x1) : Nat) : ℝ) = -(a + b) := by
      rw [nat_sub_eq, nat_add_eq, nat_add_eq, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_add]
      dsimp only [a, b]; ring
    have ⟨hc, hr⟩ := hcast (Nat.sub (Nat.add y0 y1) (Nat.add x0 x1)) false (by simpa using hs)
    rw [had] at hc hr
    rw [hc, hr]; linarith
  · rw [hble] at had; dsimp only at had
    have hle : y0 + y1 ≤ x0 + x1 := ble_eq_true hble
    have hs : ((Nat.sub (Nat.add x0 x1) (Nat.add y0 y1) : Nat) : ℝ) = a + b := by
      rw [nat_sub_eq, nat_add_eq, nat_add_eq, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add]
      dsimp only [a, b]; ring
    have ⟨hc, hr⟩ := hcast (Nat.sub (Nat.add x0 x1) (Nat.add y0 y1)) true (by simpa using hs)
    rw [had] at hc hr
    rw [hc, hr]; linarith

public theorem execFarkasTerm_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {st : State11T} (hP : InState11T P st)
    {acc acc' : FarkasAccT} (hacc : FarkasValid P acc) {code w : Nat}
    (hex : execFarkasTerm st acc code w = some acc') :
    FarkasValid P acc' := by
  unfold execFarkasTerm at hex
  cases hw0 : Nat.beq w 0
  · rw [hw0] at hex; dsimp only at hex
    set isUpper := Nat.beq (Nat.mod code 2) 1
    set edge := Nat.div code 2
    set i := Nat.div edge 11
    set j := Nat.mod edge 11
    cases hji : Nat.ble j i
    · rw [hji] at hex; dsimp only at hex
      cases hj11 : Nat.ble 11 j
      · rw [hj11] at hex; dsimp only at hex
        have hij : i < j := ble_eq_false hji
        have hj : j < 11 := ble_eq_false hj11
        have hi : i < 11 := Nat.lt_trans hij hj
        have hne : (⟨i, hi⟩ : Fin 11) ≠ ⟨j, hj⟩ := fun h =>
          Nat.ne_of_lt hij (congrArg Fin.val h)
        rcases acc with ⟨coef, rp, rn⟩
        rcases hgi : State11T.get st i with ⟨ix0, ix1, iy0, iy1⟩
        rcases hgj : State11T.get st j with ⟨jx0, jx1, jy0, jy1⟩
        have hPi := hP ⟨i, hi⟩; rw [hgi] at hPi
        have hPj := hP ⟨j, hj⟩; rw [hgj] at hPj
        rw [hgi, hgj] at hex; dsimp only at hex
        rcases hadx : farkasAxis ix0 ix1 jx0 jx1 w isUpper with ⟨dxp, dxn, drpx, drnx⟩
        rcases hady : farkasAxis iy0 iy1 jy0 jy1 w isUpper with ⟨dyp, dyn, drpy, drny⟩
        rw [hadx, hady] at hex; dsimp only at hex
        have heval : evalCoef11 P
            (Coef11T.addAt (Coef11T.addAt coef i dxp dxn dyp dyn) j dxn dxp dyn dyp) =
            evalCoef11 P coef +
              ((dxp : ℝ) - (dxn : ℝ)) * ((P ⟨i, hi⟩).1 - (P ⟨j, hj⟩).1) +
              ((dyp : ℝ) - (dyn : ℝ)) * ((P ⟨i, hi⟩).2 - (P ⟨j, hj⟩).2) := by
          rw [evalCoef11_addAt P _ hj, evalCoef11_addAt P _ hi]; ring
        have hfv : evalCoef11 P coef ≤ (rp : ℝ) - (rn : ℝ) := hacc
        have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
        cases hup : isUpper
        · rw [hup] at hex hadx hady; dsimp only at hex
          cases Option.some.inj hex
          have hbx := farkasAxis_lower_bound hPi.1 hPi.2.1 hPj.1 hPj.2.1 _ hadx
          have hby := farkasAxis_lower_bound hPi.2.2.1 hPi.2.2.2 hPj.2.2.1 hPj.2.2.2 _ hady
          have hlo : (L11 : ℝ) ≤ distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) :=
            le_trans hAdm.hsStar_ge (hAdm.hsep _ _ hne)
          have hloW : (w : ℝ) * (L11 : ℝ) ≤ (w : ℝ) * distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) :=
            mul_le_mul_of_nonneg_left hlo hw_nn
          unfold FarkasValid
          rw [heval]
          simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, distSq] at hloW ⊢
          linarith
        · rw [hup] at hex hadx hady; dsimp only at hex
          cases Option.some.inj hex
          have hbx := farkasAxis_upper_bound (x := (P ⟨i, hi⟩).1) (y := (P ⟨j, hj⟩).1) _ hadx
          have hby := farkasAxis_upper_bound (x := (P ⟨i, hi⟩).2) (y := (P ⟨j, hj⟩).2) _ hady
          have hhi : distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) ≤ (U2 : ℝ) := hAdm.hdiam _ _ hne
          have hhiW : 4 * (w : ℝ) * distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) ≤ 4 * (w : ℝ) * (U2 : ℝ) :=
            mul_le_mul_of_nonneg_left hhi (by linarith)
          unfold FarkasValid
          rw [heval]
          simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            distSq] at hhiW ⊢
          linarith
      · rw [hj11] at hex; dsimp only at hex; cases hex
    · rw [hji] at hex; dsimp only at hex; cases hex
  · rw [hw0] at hex; dsimp only at hex; cases hex

public theorem evalBoxMin_sound {p : ℝ × ℝ} {b : Box2} (hp : InBox2 p b)
    (cp : CoefPair) (acc : MinPair) :
    let res := evalBoxMin b cp acc
    (res.mp : ℝ) - (res.mn : ℝ) ≤
      ((acc.mp : ℝ) - (acc.mn : ℝ)) + evalCoefPair p cp := by
  rcases b with ⟨x0, x1, y0, y1⟩
  rcases cp with ⟨xp, xn, yp, yn⟩
  rcases acc with ⟨mp, mn⟩
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  dsimp only at hx0 hx1 hy0 hy1
  unfold evalBoxMin evalCoefPair; dsimp only
  cases hx : Nat.ble xn xp <;> cases hy : Nat.ble yn yp
  · have hxn : xp ≤ xn := Nat.le_of_lt (ble_eq_false hx)
    have hyn : yp ≤ yn := Nat.le_of_lt (ble_eq_false hy)
    have hxnR : (xp : ℝ) ≤ (xn : ℝ) := by exact_mod_cast hxn
    have hynR : (yp : ℝ) ≤ (yn : ℝ) := by exact_mod_cast hyn
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hxn, Nat.cast_sub hyn]
    nlinarith
  · have hxn : xp ≤ xn := Nat.le_of_lt (ble_eq_false hx)
    have hyp : yn ≤ yp := ble_eq_true hy
    have hxnR : (xp : ℝ) ≤ (xn : ℝ) := by exact_mod_cast hxn
    have hypR : (yn : ℝ) ≤ (yp : ℝ) := by exact_mod_cast hyp
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hxn, Nat.cast_sub hyp]
    nlinarith
  · have hxp : xn ≤ xp := ble_eq_true hx
    have hyn : yp ≤ yn := Nat.le_of_lt (ble_eq_false hy)
    have hxpR : (xn : ℝ) ≤ (xp : ℝ) := by exact_mod_cast hxp
    have hynR : (yp : ℝ) ≤ (yn : ℝ) := by exact_mod_cast hyn
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hxp, Nat.cast_sub hyn]
    nlinarith
  · have hxp : xn ≤ xp := ble_eq_true hx
    have hyp : yn ≤ yp := ble_eq_true hy
    have hxpR : (xn : ℝ) ≤ (xp : ℝ) := by exact_mod_cast hxp
    have hypR : (yn : ℝ) ≤ (yp : ℝ) := by exact_mod_cast hyp
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hxp, Nat.cast_sub hyp]
    nlinarith

public theorem farkasFinishT_sound {P : Fin 11 → ℝ × ℝ} {st : State11T}
    (hP : InState11T P st) {acc : FarkasAccT} (hacc : FarkasValid P acc)
    (hfin : farkasFinishT st acc = true) : False := by
  rcases st with ⟨⟨p0, p1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩
  rcases acc with ⟨⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10⟩⟩, rp, rn⟩
  have hb0 : InBox2 (P ⟨0, by decide⟩) p0 := hP ⟨0, by decide⟩
  have hb1 : InBox2 (P ⟨1, by decide⟩) p1 := hP ⟨1, by decide⟩
  have hb2 : InBox2 (P ⟨2, by decide⟩) p2 := hP ⟨2, by decide⟩
  have hb3 : InBox2 (P ⟨3, by decide⟩) p3 := hP ⟨3, by decide⟩
  have hb4 : InBox2 (P ⟨4, by decide⟩) p4 := hP ⟨4, by decide⟩
  have hb5 : InBox2 (P ⟨5, by decide⟩) p5 := hP ⟨5, by decide⟩
  have hb6 : InBox2 (P ⟨6, by decide⟩) p6 := hP ⟨6, by decide⟩
  have hb7 : InBox2 (P ⟨7, by decide⟩) p7 := hP ⟨7, by decide⟩
  have hb8 : InBox2 (P ⟨8, by decide⟩) p8 := hP ⟨8, by decide⟩
  have hb9 : InBox2 (P ⟨9, by decide⟩) p9 := hP ⟨9, by decide⟩
  have hb10 : InBox2 (P ⟨10, by decide⟩) p10 := hP ⟨10, by decide⟩
  unfold farkasFinishT at hfin
  dsimp only at hfin
  set m0 := evalBoxMin p0 c0 ⟨0, 0⟩
  set m1 := evalBoxMin p1 c1 m0
  set m2 := evalBoxMin p2 c2 m1
  set m3 := evalBoxMin p3 c3 m2
  set m4 := evalBoxMin p4 c4 m3
  set m5 := evalBoxMin p5 c5 m4
  set m6 := evalBoxMin p6 c6 m5
  set m7 := evalBoxMin p7 c7 m6
  set m8 := evalBoxMin p8 c8 m7
  set m9 := evalBoxMin p9 c9 m8
  set m10 := evalBoxMin p10 c10 m9
  have s0 : (m0.mp : ℝ) - (m0.mn : ℝ) ≤ 0 + evalCoefPair (P ⟨0, by decide⟩) c0 := by
    simpa [m0] using evalBoxMin_sound hb0 c0 ⟨0, 0⟩
  have s1 : (m1.mp : ℝ) - (m1.mn : ℝ) ≤ (m0.mp : ℝ) - (m0.mn : ℝ) +
      evalCoefPair (P ⟨1, by decide⟩) c1 := evalBoxMin_sound hb1 c1 m0
  have s2 : (m2.mp : ℝ) - (m2.mn : ℝ) ≤ (m1.mp : ℝ) - (m1.mn : ℝ) +
      evalCoefPair (P ⟨2, by decide⟩) c2 := evalBoxMin_sound hb2 c2 m1
  have s3 : (m3.mp : ℝ) - (m3.mn : ℝ) ≤ (m2.mp : ℝ) - (m2.mn : ℝ) +
      evalCoefPair (P ⟨3, by decide⟩) c3 := evalBoxMin_sound hb3 c3 m2
  have s4 : (m4.mp : ℝ) - (m4.mn : ℝ) ≤ (m3.mp : ℝ) - (m3.mn : ℝ) +
      evalCoefPair (P ⟨4, by decide⟩) c4 := evalBoxMin_sound hb4 c4 m3
  have s5 : (m5.mp : ℝ) - (m5.mn : ℝ) ≤ (m4.mp : ℝ) - (m4.mn : ℝ) +
      evalCoefPair (P ⟨5, by decide⟩) c5 := evalBoxMin_sound hb5 c5 m4
  have s6 : (m6.mp : ℝ) - (m6.mn : ℝ) ≤ (m5.mp : ℝ) - (m5.mn : ℝ) +
      evalCoefPair (P ⟨6, by decide⟩) c6 := evalBoxMin_sound hb6 c6 m5
  have s7 : (m7.mp : ℝ) - (m7.mn : ℝ) ≤ (m6.mp : ℝ) - (m6.mn : ℝ) +
      evalCoefPair (P ⟨7, by decide⟩) c7 := evalBoxMin_sound hb7 c7 m6
  have s8 : (m8.mp : ℝ) - (m8.mn : ℝ) ≤ (m7.mp : ℝ) - (m7.mn : ℝ) +
      evalCoefPair (P ⟨8, by decide⟩) c8 := evalBoxMin_sound hb8 c8 m7
  have s9 : (m9.mp : ℝ) - (m9.mn : ℝ) ≤ (m8.mp : ℝ) - (m8.mn : ℝ) +
      evalCoefPair (P ⟨9, by decide⟩) c9 := evalBoxMin_sound hb9 c9 m8
  have s10 : (m10.mp : ℝ) - (m10.mn : ℝ) ≤ (m9.mp : ℝ) - (m9.mn : ℝ) +
      evalCoefPair (P ⟨10, by decide⟩) c10 := evalBoxMin_sound hb10 c10 m9
  have hlt : ((rp + m10.mn : Nat) : ℝ) < ((m10.mp + rn : Nat) : ℝ) := by
    exact_mod_cast nlt_eq_true hfin
  push_cast at hlt
  unfold FarkasValid evalCoef11 at hacc
  linarith

end

end N11Gate2
