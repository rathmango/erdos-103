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
    simp_all [State11T.get, State11T.set]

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
  unfold natGap; dsimp only
  cases Nat.ble (Nat.sub a d) (Nat.sub c b)
  · simpa [nat_sub_eq] using h1
  · simpa [nat_sub_eq] using h2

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
  have hda : y - x ≤ ((d - a : Nat) : ℝ) := by
    by_cases had : a ≤ d
    · rw [Nat.cast_sub had]; linarith
    · have hlt : (d : ℝ) < (a : ℝ) := by exact_mod_cast Nat.lt_of_not_ge had
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge had)]; simp; linarith
  have hbc : x - y ≤ ((b - c : Nat) : ℝ) := by
    by_cases hcb : c ≤ b
    · rw [Nat.cast_sub hcb]; linarith
    · have hlt : (b : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hcb
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hcb)]; simp; linarith
  unfold natReach; dsimp only
  cases h : Nat.ble (Nat.sub b c) (Nat.sub d a)
  · dsimp only
    have hlt : d - a ≤ b - c := Nat.le_of_lt (ble_eq_false h)
    have hleR : ((d - a : Nat) : ℝ) ≤ ((b - c : Nat) : ℝ) := by exact_mod_cast hlt
    rw [abs_le, nat_sub_eq]; constructor <;> linarith
  · dsimp only
    have hle : b - c ≤ d - a := ble_eq_true h
    have hleR : ((b - c : Nat) : ℝ) ≤ ((d - a : Nat) : ℝ) := by exact_mod_cast hle
    rw [abs_le, nat_sub_eq]; constructor <;> linarith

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

/-! ### Discrete Fast-Path Equivalences (`gapFast`, `reachFast`, `getFast`, `setFast`, `execA3Fast`) -/

private theorem gapFast_eq (a b c d : Nat) : gapFast a b c d = natGap a b c d := by
  unfold gapFast natGap; dsimp only; cases Nat.ble (Nat.sub a d) (Nat.sub c b) <;> rfl

private theorem reachFast_eq (a b c d : Nat) : reachFast a b c d = natReach a b c d := by
  unfold reachFast natReach; dsimp only; cases Nat.ble (Nat.sub b c) (Nat.sub d a) <;> rfl

private theorem getFast_eq (s : State11T) (i : Nat) : getFast s i = State11T.get s i := by
  rcases s with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10⟩⟩
  unfold getFast State11T.get
  cases Nat.ble i 3
  · cases Nat.ble i 7
    · cases Nat.beq i 8 <;> cases Nat.beq i 9 <;> rfl
    · cases Nat.ble i 5 <;> cases Nat.beq i 4 <;> cases Nat.beq i 6 <;> rfl
  · cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.beq i 2 <;> rfl

private theorem setFast_eq (s : State11T) (i : Nat) (b : Box2) :
    setFast s i b = State11T.set s i b := by
  rcases s with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10⟩⟩
  unfold setFast State11T.set
  cases Nat.ble i 3
  · cases Nat.ble i 7
    · cases Nat.beq i 8 <;> cases Nat.beq i 9 <;> rfl
    · cases Nat.ble i 5 <;> cases Nat.beq i 4 <;> cases Nat.beq i 6 <;> rfl
  · cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.beq i 2 <;> rfl

private theorem addSignedPairFast_eq (p : CoefPair) (xP : Bool) (fx : Nat) (yP : Bool) (fy : Nat) :
    addSignedPairFast p xP fx yP fy = CoefPair.addSigned p xP fx yP fy := by
  rcases p with ⟨xp, xn, yp, yn⟩; cases xP <;> cases yP <;> rfl

private theorem addSignedAtFast_eq (c : Coef11T) (i : Nat) (xP : Bool) (fx : Nat)
    (yP : Bool) (fy : Nat) :
    addSignedAtFast c i xP fx yP fy = Coef11T.addSignedAt c i xP fx yP fy := by
  rcases c with ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10⟩⟩
  unfold addSignedAtFast Coef11T.addSignedAt
  cases Nat.ble i 3
  · cases Nat.ble i 7
    · cases Nat.beq i 8 <;> cases Nat.beq i 9 <;> simp only [addSignedPairFast_eq]
    · cases Nat.ble i 5 <;> cases Nat.beq i 4 <;> cases Nat.beq i 6 <;>
        simp only [addSignedPairFast_eq]
  · cases Nat.ble i 1 <;> cases Nat.beq i 0 <;> cases Nat.beq i 2 <;>
      simp only [addSignedPairFast_eq]

private theorem a3_guard_eq {i j : Nat}
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    band (nlt i 11) (band (nlt j 11) (ne1 i j)) = true := by
  simp only [band, nlt, ne1, hi, hj, hij]

private theorem a3k0_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k0 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 0 0 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k0 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [gapFast_eq, setFast_eq, nmax, nlt]
  cases Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul _ _))
  · rfl
  · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)

private theorem a3k1_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k1 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 1 0 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k1 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [gapFast_eq, setFast_eq, nmax, nlt]
  cases Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul _ _))
  · rfl
  · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)

private theorem a3k2_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k2 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 0 1 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k2 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [gapFast_eq, setFast_eq, nmin, nlt]
  cases Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul _ _))
  · rfl
  · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)

private theorem a3k3_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k3 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 1 1 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k3 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [gapFast_eq, setFast_eq, nmin, nlt]
  cases Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul _ _))
  · rfl
  · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)

private theorem a3k4_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k4 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 0 2 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k4 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [reachFast_eq, setFast_eq, nmin, nlt]
  cases Nat.ble (Nat.add (Nat.mul k k) (Nat.mul _ _)) L11
  · rfl
  · dsimp only
    cases Nat.ble (Nat.add _ k) _
    · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)
    · rfl

private theorem a3k5_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k5 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 1 2 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k5 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [reachFast_eq, setFast_eq, nmin, nlt]
  cases Nat.ble (Nat.add (Nat.mul k k) (Nat.mul _ _)) L11
  · rfl
  · dsimp only
    cases Nat.ble (Nat.add _ k) _
    · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)
    · rfl

private theorem a3k6_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k6 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 0 3 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k6 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [reachFast_eq, setFast_eq, nmax, nlt]
  cases Nat.ble (Nat.add (Nat.mul k k) (Nat.mul _ _)) L11
  · rfl
  · dsimp only
    cases Nat.ble (Nat.add _ k) _
    · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)
    · rfl

private theorem a3k7_eq (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (i j k : Nat)
    (hi : Nat.ble 11 i = false) (hj : Nat.ble 11 j = false) (hij : Nat.beq i j = false) :
    a3k7 cur stack deps fAcc i k (State11T.get cur i) (State11T.get cur j) =
      match execA3 cur i j 1 3 k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  unfold a3k7 execA3 checkRelAxis
  rw [a3_guard_eq hi hj hij]
  cases State11T.get cur i; cases State11T.get cur j
  simp only [reachFast_eq, setFast_eq, nmax, nlt]
  cases Nat.ble (Nat.add (Nat.mul k k) (Nat.mul _ _)) L11
  · rfl
  · dsimp only
    cases Nat.ble (Nat.add _ k) _
    · dsimp only; cases Nat.ble _ _ <;> (dsimp only; cases Nat.ble _ _ <;> rfl)
    · rfl

public theorem execA3Fast_eq_execA3 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (r : Nat) :
    let i := Nat.mod r SHIFT_16;       let r1 := Nat.div r SHIFT_16
    let j := Nat.mod r1 SHIFT_16;      let r2 := Nat.div r1 SHIFT_16
    let ax := Nat.mod r2 (nat_lit 2);  let r3 := Nat.div r2 (nat_lit 2)
    let kind := Nat.mod r3 (nat_lit 4); let k := Nat.div r3 (nat_lit 4)
    execA3Fast cur stack deps fAcc r =
      match execA3 cur i j ax kind k false with
      | none => vmFailCur cur
      | some cur' => ⟨true, true, cur', stack, deps, fAcc, false⟩ := by
  dsimp only
  set i := Nat.mod r SHIFT_16
  set r1 := Nat.div r SHIFT_16
  set j := Nat.mod r1 SHIFT_16
  set r2 := Nat.div r1 SHIFT_16
  unfold execA3Fast
  dsimp only
  cases hi : Nat.ble 11 i
  · cases hj : Nat.ble 11 j
    · cases hij : Nat.beq i j
      · dsimp only
        rw [getFast_eq, getFast_eq]
        have hdiv : Nat.div (Nat.div r2 2) 4 = Nat.div r2 8 := Nat.div_div_eq_div_mul r2 2 4
        have hax : Nat.mod r2 2 = Nat.mod r2 8 % 2 := by
          change r2 % 2 = (r2 % 8) % 2; omega
        have hkd : Nat.mod (Nat.div r2 2) 4 = Nat.mod r2 8 / 2 := by
          change (r2 / 2) % 4 = (r2 % 8) / 2; omega
        rw [hdiv, hax, hkd]
        have hak_lt : Nat.mod r2 8 < 8 := Nat.mod_lt r2 (by decide)
        generalize Nat.mod r2 8 = ak at hak_lt ⊢
        interval_cases ak
        · exact a3k0_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k1_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k2_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k3_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k4_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k5_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k6_eq cur stack deps fAcc i j _ hi hj hij
        · exact a3k7_eq cur stack deps fAcc i j _ hi hj hij
      · unfold execA3; simp only [band, nlt, ne1, hi, hj, hij]
    · unfold execA3; simp only [band, nlt, hi, hj]
  · unfold execA3; simp only [band, nlt, hi]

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

/-! ### `OP_FARKAS_TERM` and `OP_FARKAS_FINISH` Soundness (Compact Whole-State Architecture) -/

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

private theorem evalCoefPair_addSigned (p : ℝ × ℝ) (cp : CoefPair)
    (xPos : Bool) (fx : Nat) (yPos : Bool) (fy : Nat) :
    evalCoefPair p (CoefPair.addSigned cp xPos fx yPos fy) =
      evalCoefPair p cp +
        (if xPos then (fx : ℝ) else -(fx : ℝ)) * p.1 +
        (if yPos then (fy : ℝ) else -(fy : ℝ)) * p.2 := by
  rcases cp with ⟨xp, xn, yp, yn⟩
  cases xPos <;> cases yPos <;>
    simp only [CoefPair.addSigned, evalCoefPair, nat_add_eq, Nat.cast_add,
      Bool.false_eq_true, ↓reduceIte] <;> ring

public theorem evalCoef11_addSignedAt (P : Fin 11 → ℝ × ℝ) (c : Coef11T)
    {i : Nat} (hi : i < 11) (xPos : Bool) (fx : Nat) (yPos : Bool) (fy : Nat) :
    evalCoef11 P (Coef11T.addSignedAt c i xPos fx yPos fy) =
      evalCoef11 P c +
        (if xPos then (fx : ℝ) else -(fx : ℝ)) * (P ⟨i, hi⟩).1 +
        (if yPos then (fy : ℝ) else -(fy : ℝ)) * (P ⟨i, hi⟩).2 := by
  rcases c with ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10⟩⟩
  interval_cases i <;>
    simp only [Coef11T.addSignedAt, evalCoef11, evalCoefPair_addSigned] <;>
    ac_rfl

private theorem evalCoef11_addSignedPair (P : Fin 11 → ℝ × ℝ) (c : Coef11T)
    {i j : Nat} (hi : i < 11) (hj : j < 11) (xP : Bool) (fx : Nat) (yP : Bool) (fy : Nat) :
    evalCoef11 P
      (addSignedAtFast (addSignedAtFast c i xP fx yP fy) j
        (@Bool.rec (fun _ => Bool) true false xP) fx
        (@Bool.rec (fun _ => Bool) true false yP) fy) =
      evalCoef11 P c +
        (if xP then (fx : ℝ) else -(fx : ℝ)) * ((P ⟨i, hi⟩).1 - (P ⟨j, hj⟩).1) +
        (if yP then (fy : ℝ) else -(fy : ℝ)) * ((P ⟨i, hi⟩).2 - (P ⟨j, hj⟩).2) := by
  rw [addSignedAtFast_eq, addSignedAtFast_eq,
    evalCoef11_addSignedAt P _ hj, evalCoef11_addSignedAt P _ hi]
  cases xP <;> cases yP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem farkas_upper_scalar (x y : ℝ) (x0 x1 y0 y1 w : Nat) :
    let b := Nat.ble (Nat.add y0 y1) (Nat.add x0 x1)
    let s := @Bool.rec (fun _ => Nat) (Nat.sub (Nat.add y0 y1) (Nat.add x0 x1))
      (Nat.sub (Nat.add x0 x1) (Nat.add y0 y1)) b
    (if b then ((Nat.mul (Nat.mul 4 w) s : Nat) : ℝ) else
      -((Nat.mul (Nat.mul 4 w) s : Nat) : ℝ)) * (x - y) ≤
      (w : ℝ) * (s : ℝ) ^ 2 + 4 * (w : ℝ) * (x - y) ^ 2 := by
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  dsimp only
  cases Nat.ble (Nat.add y0 y1) (Nat.add x0 x1)
  · simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [sq_nonneg (2 * (x - y) + ((Nat.sub (Nat.add y0 y1) (Nat.add x0 x1) : Nat) : ℝ))]
  · simp only [↓reduceIte, nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [sq_nonneg (2 * (x - y) - ((Nat.sub (Nat.add x0 x1) (Nat.add y0 y1) : Nat) : ℝ))]

private theorem farkas_lower_scalar {x y : ℝ} {x0 x1 y0 y1 : Nat} (w : Nat)
    (hx0 : (x0 : ℝ) ≤ x) (hx1 : x ≤ (x1 : ℝ)) (hy0 : (y0 : ℝ) ≤ y) (hy1 : y ≤ (y1 : ℝ)) :
    let b := Nat.ble (Nat.add y0 y1) (Nat.add x0 x1)
    let s := @Bool.rec (fun _ => Nat) (Nat.sub (Nat.add y0 y1) (Nat.add x0 x1))
      (Nat.sub (Nat.add x0 x1) (Nat.add y0 y1)) b
    (if @Bool.rec (fun _ => Bool) true false b then ((Nat.mul w s : Nat) : ℝ) else
      -((Nat.mul w s : Nat) : ℝ)) * (x - y) + (w : ℝ) * (x - y) ^ 2 ≤
      -(w : ℝ) * (((x0 : ℝ) - (y1 : ℝ)) * ((x1 : ℝ) - (y0 : ℝ))) := by
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hsec : -(((x0 : ℝ) - (y1 : ℝ)) + ((x1 : ℝ) - (y0 : ℝ))) * (x - y) + (x - y) ^ 2 ≤
      -(((x0 : ℝ) - (y1 : ℝ)) * ((x1 : ℝ) - (y0 : ℝ))) := by
    nlinarith [mul_nonneg (show 0 ≤ (x - y) - ((x0 : ℝ) - (y1 : ℝ)) by linarith)
      (show 0 ≤ ((x1 : ℝ) - (y0 : ℝ)) - (x - y) by linarith)]
  have hsecW := mul_le_mul_of_nonneg_left hsec hw
  dsimp only
  cases hb : Nat.ble (Nat.add y0 y1) (Nat.add x0 x1)
  · have hlt : x0 + x1 ≤ y0 + y1 := Nat.le_of_lt (ble_eq_false hb)
    simp only [↓reduceIte, nat_mul_eq, nat_sub_eq, nat_add_eq, Nat.cast_mul, Nat.cast_sub hlt,
      Nat.cast_add]
    linarith
  · have hle : y0 + y1 ≤ x0 + x1 := ble_eq_true hb
    simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_sub_eq, nat_add_eq, Nat.cast_mul,
      Nat.cast_sub hle, Nat.cast_add]
    linarith

private theorem farkasLowerAddY_spec (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (c2 : Coef11T) (rp rn w iy0 iy1 jy0 jy1 ap an : Nat) :
    ∃ rp1 rn1,
      farkasLowerAddY cur stack deps c2 rp rn w iy0 iy1 jy0 jy1 ap an =
        ⟨true, true, cur, stack, deps, ⟨c2, rp1, rn1⟩, true⟩ ∧
      (iy0 ≤ iy1 → jy0 ≤ jy1 →
        (rp1 : ℝ) - (rn1 : ℝ) =
          ((rp : ℝ) - (rn : ℝ)) + (w : ℝ) * ((ap : ℝ) - (an : ℝ)) -
            (w : ℝ) * (((iy0 : ℝ) - (jy1 : ℝ)) * ((iy1 : ℝ) - (jy0 : ℝ)))) := by
  have hrp0 : ((@Bool.rec (fun _ => Nat) (Nat.add rp (Nat.mul w ap)) rp (Nat.beq ap 0) : Nat) :
      ℝ) = (rp : ℝ) + (w : ℝ) * (ap : ℝ) := by
    cases hap : Nat.beq ap 0
    · simp
    · have h0 : ap = 0 := beq_eq_true hap; subst h0; simp
  unfold farkasLowerAddY
  cases hy1 : Nat.ble jy1 iy0
  · cases hy2 : Nat.ble iy1 jy0
    · refine ⟨_, _, rfl, fun _ _ => ?_⟩
      have hlt1 : iy0 ≤ jy1 := Nat.le_of_lt (ble_eq_false hy1)
      have hlt2 : jy0 ≤ iy1 := Nat.le_of_lt (ble_eq_false hy2)
      simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hlt1, Nat.cast_sub hlt2]
      ring
    · refine ⟨_, _, rfl, fun hiy01 hjy01 => ?_⟩
      have hle2 : iy1 ≤ jy0 := ble_eq_true hy2
      have hle1 : iy0 ≤ jy1 := Nat.le_trans hiy01 (Nat.le_trans hle2 hjy01)
      dsimp only; rw [hrp0]
      simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hle1, Nat.cast_sub hle2]
      ring
  · refine ⟨_, _, rfl, fun hiy01 hjy01 => ?_⟩
    have hle1 : jy1 ≤ iy0 := ble_eq_true hy1
    have hle2 : jy0 ≤ iy1 := Nat.le_trans hjy01 (Nat.le_trans hle1 hiy01)
    dsimp only; rw [hrp0]
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring

private theorem farkasLowerStep_spec {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) {i j : Nat} (hi : i < 11) (hj : j < 11) (hij : i < j) (w : Nat) :
    ∃ fAcc',
      farkasLowerStep cur stack deps fAcc i j w (State11T.get cur i) (State11T.get cur j) =
        ⟨true, true, cur, stack, deps, fAcc', true⟩ ∧
      (InState11T P cur → FarkasValid P fAcc → FarkasValid P fAcc') := by
  have hne : (⟨i, hi⟩ : Fin 11) ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
  rcases fAcc with ⟨coef, rp, rn⟩
  cases hgi : State11T.get cur i with
  | mk ix0 ix1 iy0 iy1 =>
    cases hgj : State11T.get cur j with
    | mk jx0 jx1 jy0 jy1 =>
      unfold farkasLowerStep; dsimp only
      set sxp := Nat.add ix0 ix1; set sxn := Nat.add jx0 jx1
      set xLe := Nat.ble sxn sxp
      set fx := Nat.mul w (@Bool.rec (fun _ => Nat) (Nat.sub sxn sxp) (Nat.sub sxp sxn) xLe)
      set syp := Nat.add iy0 iy1; set syn := Nat.add jy0 jy1
      set yLe := Nat.ble syn syp
      set fy := Nat.mul w (@Bool.rec (fun _ => Nat) (Nat.sub syn syp) (Nat.sub syp syn) yLe)
      set c2 := addSignedAtFast
        (addSignedAtFast coef i (@Bool.rec (fun _ => Bool) true false xLe) fx
          (@Bool.rec (fun _ => Bool) true false yLe) fy)
        j xLe fx yLe fy
      have hfinish : ∀ (ap an : Nat)
          (hx : ix0 ≤ ix1 → jx0 ≤ jx1 →
            ((ap : ℝ) - (an : ℝ)) =
              -(L11 : ℝ) - (((ix0 : ℝ) - (jx1 : ℝ)) * ((ix1 : ℝ) - (jx0 : ℝ)))),
          ∃ fAcc',
            farkasLowerAddY cur stack deps c2 rp rn w iy0 iy1 jy0 jy1 ap an =
              ⟨true, true, cur, stack, deps, fAcc', true⟩ ∧
            (InState11T P cur → FarkasValid P ⟨coef, rp, rn⟩ → FarkasValid P fAcc') := by
        intro ap an hx
        rcases farkasLowerAddY_spec cur stack deps c2 rp rn w iy0 iy1 jy0 jy1 ap an with
          ⟨rp1, rn1, heq, hrp⟩
        refine ⟨⟨c2, rp1, rn1⟩, heq, fun hP hfv => ?_⟩
        have hPi := hP ⟨i, hi⟩; rw [hgi] at hPi
        have hPj := hP ⟨j, hj⟩; rw [hgj] at hPj
        have hix01 : ix0 ≤ ix1 := by exact_mod_cast le_trans hPi.1 hPi.2.1
        have hjx01 : jx0 ≤ jx1 := by exact_mod_cast le_trans hPj.1 hPj.2.1
        have hiy01 : iy0 ≤ iy1 := by exact_mod_cast le_trans hPi.2.2.1 hPi.2.2.2
        have hjy01 : jy0 ≤ jy1 := by exact_mod_cast le_trans hPj.2.2.1 hPj.2.2.2
        have hbx := farkas_lower_scalar w hPi.1 hPi.2.1 hPj.1 hPj.2.1
        have hby := farkas_lower_scalar w hPi.2.2.1 hPi.2.2.2 hPj.2.2.1 hPj.2.2.2
        have hlo : (L11 : ℝ) ≤ distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) :=
          le_trans hAdm.hsStar_ge (hAdm.hsep _ _ hne)
        have hloW := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg w)
        unfold distSq at hloW
        unfold FarkasValid at hfv ⊢; dsimp only at hfv ⊢
        rw [hrp hiy01 hjy01, hx hix01 hjx01]
        have hpair := evalCoef11_addSignedPair P coef hi hj
          (@Bool.rec (fun _ => Bool) true false xLe) fx
          (@Bool.rec (fun _ => Bool) true false yLe) fy
        have hnot2 : ∀ b : Bool,
            (@Bool.rec (fun _ => Bool) true false (@Bool.rec (fun _ => Bool) true false b)) = b :=
          fun b => by cases b <;> rfl
        rw [hnot2, hnot2] at hpair
        change evalCoef11 P c2 ≤ _
        rw [hpair]
        dsimp only [fx, fy, xLe, yLe, sxp, sxn, syp, syn] at hbx hby ⊢
        linarith
      cases hx1 : Nat.ble jx1 ix0
      · cases hx2 : Nat.ble ix1 jx0
        · refine hfinish _ _ (fun _ _ => ?_)
          have hlt1 : ix0 ≤ jx1 := Nat.le_of_lt (ble_eq_false hx1)
          have hlt2 : jx0 ≤ ix1 := Nat.le_of_lt (ble_eq_false hx2)
          simp only [nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_sub hlt1, Nat.cast_sub hlt2]
          ring
        · refine hfinish _ _ (fun hix01 hjx01 => ?_)
          have hle2 : ix1 ≤ jx0 := ble_eq_true hx2
          have hle1 : ix0 ≤ jx1 := Nat.le_trans hix01 (Nat.le_trans hle2 hjx01)
          simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_zero, Nat.cast_add, Nat.cast_mul,
            Nat.cast_sub hle1, Nat.cast_sub hle2]
          ring
      · refine hfinish _ _ (fun hix01 hjx01 => ?_)
        have hle1 : jx1 ≤ ix0 := ble_eq_true hx1
        have hle2 : jx0 ≤ ix1 := Nat.le_trans hjx01 (Nat.le_trans hle1 hix01)
        simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.cast_zero, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub hle1, Nat.cast_sub hle2]
        ring

private theorem farkasUpperStep_spec {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) {i j : Nat} (hi : i < 11) (hj : j < 11) (hij : i < j) (w : Nat) :
    ∃ fAcc',
      farkasUpperStep cur stack deps fAcc i j w (State11T.get cur i) (State11T.get cur j) =
        ⟨true, true, cur, stack, deps, fAcc', true⟩ ∧
      (InState11T P cur → FarkasValid P fAcc → FarkasValid P fAcc') := by
  have hne : (⟨i, hi⟩ : Fin 11) ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
  rcases fAcc with ⟨coef, rp, rn⟩
  cases State11T.get cur i with
  | mk ix0 ix1 iy0 iy1 =>
    cases State11T.get cur j with
    | mk jx0 jx1 jy0 jy1 =>
      unfold farkasUpperStep; dsimp only
      refine ⟨_, rfl, fun _ hfv => ?_⟩
      unfold FarkasValid at hfv ⊢; dsimp only at hfv ⊢
      rw [evalCoef11_addSignedPair P coef hi hj]
      have h4u2 : (FOUR_U2 : ℝ) = 4 * (U2 : ℝ) := by
        have : FOUR_U2 = 4 * U2 := by decide
        exact_mod_cast this
      have hhi : distSq (P ⟨i, hi⟩) (P ⟨j, hj⟩) ≤ (U2 : ℝ) := hAdm.hdiam _ _ hne
      have hhiW := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ 4 * (w : ℝ) by
        have := Nat.cast_nonneg (α := ℝ) w; linarith)
      unfold distSq at hhiW
      have hbx := farkas_upper_scalar (P ⟨i, hi⟩).1 (P ⟨j, hj⟩).1 ix0 ix1 jx0 jx1 w
      have hby := farkas_upper_scalar (P ⟨i, hi⟩).2 (P ⟨j, hj⟩).2 iy0 iy1 jy0 jy1 w
      dsimp only at hbx hby
      simp only [nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, h4u2, sq] at hbx hby ⊢
      linarith

public theorem execFarkasTermFast_inv {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) (cur : State11T) (stack : List State11T) (deps : List BoxKey)
    (fAcc : FarkasAccT) (code w : Nat) :
    execFarkasTermFast cur stack deps fAcc code w = vmFailCur cur ∨
    ∃ fAcc',
      execFarkasTermFast cur stack deps fAcc code w =
        ⟨true, true, cur, stack, deps, fAcc', true⟩ ∧
      (InState11T P cur → FarkasValid P fAcc → FarkasValid P fAcc') := by
  unfold execFarkasTermFast
  cases hw0 : Nat.beq w 0
  · dsimp only
    set edge := Nat.div code 2
    set i := Nat.div edge 11
    set j := Nat.mod edge 11
    cases hji : Nat.ble j i
    · dsimp only
      cases hj11 : Nat.ble 11 j
      · dsimp only
        have hij : i < j := ble_eq_false hji
        have hj : j < 11 := ble_eq_false hj11
        have hi : i < 11 := Nat.lt_trans hij hj
        rw [getFast_eq, getFast_eq]
        cases Nat.beq (Nat.mod code 2) 1
        · exact Or.inr (farkasLowerStep_spec hAdm cur stack deps fAcc hi hj hij w)
        · exact Or.inr (farkasUpperStep_spec hAdm cur stack deps fAcc hi hj hij w)
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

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
