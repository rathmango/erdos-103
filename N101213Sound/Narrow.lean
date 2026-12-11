module

public import N101213Sound.Basic

/-!
# `N101213Sound.Narrow`: the `NARROW` word (ISA 4.2)

`NarrowStep n U2 L cur sn stack deps i v` describes the outcome `v` of a narrowing step of
point `i` with current box `cur` and snapshot `sn`: either `v` is `VM.fail`, or there is a box
`b'` that contains point `i` of every shifted configuration `Y` with the pair bounds
`L ≤ ‖Y_a - Y_b‖² ≤ U2` lying in both `cur` and `sn` (outward contraction), and

* `v = VM.run (setFast cur i b') sn stack deps` (the narrowed box, same snapshot), or
* `b'` is empty and `v = closeLeaf stack deps` (interval leaf).

`nk0_step` … `nk7_step` prove this for the eight kinds, `execNarrow_step` for the word: the
snapshot is `snap`, or `cur` itself when the `s` bit is set.

The one-dimensional facts are `hi_abs` (`U2 ≤ k² + m²` and a gap `m` on the other axis give
`|x - y| ≤ k`) and `lo_abs` (`k² + m² ≤ L` and a reach `m` on the other axis give
`k ≤ |x - y|`), and the four bounds `hi_lo_bound`, `hi_hi_bound`, `lo_hi_bound`, `lo_lo_bound`.
Truncated subtraction only weakens a bound.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### One-dimensional rules -/

/-- Upper rule: `U2 ≤ k² + m²`, `m ≤ |o|` and `(x - y)² + o² ≤ U2` give `|x - y| ≤ k`. -/
theorem hi_abs {x y o : ℝ} {k m U2 : ℕ} (hU : U2 ≤ k * k + m * m)
    (hd : (x - y) ^ 2 + o ^ 2 ≤ (U2 : ℝ)) (hm : (m : ℝ) ≤ |o|) : |x - y| ≤ (k : ℝ) := by
  have hUR : (U2 : ℝ) ≤ (k : ℝ) * k + (m : ℝ) * m := by exact_mod_cast hU
  have h1 := sq_le_sq_of_le_abs (Nat.cast_nonneg m) hm
  have h2 : (x - y) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq h2 (Nat.cast_nonneg k)

/-- Lower rule: `k² + m² ≤ L`, `|o| ≤ m` and `L ≤ (x - y)² + o²` give `k ≤ |x - y|`. -/
theorem lo_abs {x y o : ℝ} {k m L : ℕ} (hL : k * k + m * m ≤ L)
    (hd : (L : ℝ) ≤ (x - y) ^ 2 + o ^ 2) (hm : |o| ≤ (m : ℝ)) : (k : ℝ) ≤ |x - y| := by
  have hLR : (k : ℝ) * k + (m : ℝ) * m ≤ (L : ℝ) := by exact_mod_cast hL
  have h1 := sq_le_sq_of_abs_le hm
  have h2 : (k : ℝ) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
  have h3 := sq_le_sq.mp h2
  rwa [abs_of_nonneg (Nat.cast_nonneg k)] at h3

/-- `HI_LO`: the lower end rises to `max i0 (j0 ∸ k)`. -/
theorem hi_lo_bound {x y : ℝ} {i0 j0 k : ℕ} (habs : |x - y| ≤ (k : ℝ)) (hx : (i0 : ℝ) ≤ x)
    (hy : (j0 : ℝ) ≤ y) : ((max i0 (j0 - k) : ℕ) : ℝ) ≤ x := by
  rw [Nat.cast_max]
  refine max_le hx (cast_natSub_le (le_trans (Nat.cast_nonneg _) hx) ?_)
  linarith [(abs_le.mp habs).1]

/-- `HI_HI`: the upper end falls to `min i1 (j1 + k)`. -/
theorem hi_hi_bound {x y : ℝ} {i1 j1 k : ℕ} (habs : |x - y| ≤ (k : ℝ)) (hx : x ≤ (i1 : ℝ))
    (hy : y ≤ (j1 : ℝ)) : x ≤ ((min i1 (j1 + k) : ℕ) : ℝ) := by
  rw [Nat.cast_min, Nat.cast_add]
  refine le_min hx ?_
  linarith [(abs_le.mp habs).2]

/-- `LO_HI`: if `i1 < j0 + k` the upper end falls to `min i1 (j1 ∸ k)`. -/
theorem lo_hi_bound {x y : ℝ} {i1 j0 j1 k : ℕ} (habs : (k : ℝ) ≤ |x - y|)
    (hg : ¬ j0 + k ≤ i1) (hx : x ≤ (i1 : ℝ)) (hy : (j0 : ℝ) ≤ y ∧ y ≤ (j1 : ℝ)) :
    x ≤ ((min i1 (j1 - k) : ℕ) : ℝ) := by
  rw [Nat.cast_min]
  refine le_min hx (le_trans ?_ (le_cast_natSub j1 k))
  have hgR : (i1 : ℝ) < (j0 : ℝ) + k := by exact_mod_cast Nat.lt_of_not_le hg
  rcases abs_choice (x - y) with h | h
  · rw [h] at habs
    linarith [hy.1]
  · rw [h] at habs
    linarith [hy.2]

/-- `LO_LO`: if `j1 < i0 + k` the lower end rises to `max i0 (j0 + k)`. -/
theorem lo_lo_bound {x y : ℝ} {i0 j0 j1 k : ℕ} (habs : (k : ℝ) ≤ |x - y|)
    (hg : ¬ i0 + k ≤ j1) (hx : (i0 : ℝ) ≤ x) (hy : (j0 : ℝ) ≤ y ∧ y ≤ (j1 : ℝ)) :
    ((max i0 (j0 + k) : ℕ) : ℝ) ≤ x := by
  rw [Nat.cast_max, Nat.cast_add]
  refine max_le hx ?_
  have hgR : (j1 : ℝ) < (i0 : ℝ) + k := by exact_mod_cast Nat.lt_of_not_le hg
  rcases abs_choice (x - y) with h | h
  · rw [h] at habs
    linarith [hy.1]
  · rw [h] at habs
    linarith [hy.2]

/-! ### Outcome of a narrowing step -/

/-- The outcome `v` of a narrowing step of point `i` (see the file header). -/
def NarrowStep (n U2 L : ℕ) (cur sn : State) (stack : List State) (deps : List Key) (i : ℕ)
    (v : VM) : Prop :=
  v = VM.fail ∨ ∃ b' : Box2,
    (∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y → InB b' (Y i)) ∧
    (v = VM.run (setFast cur i b') sn stack deps ∨
      ((b'.x1 < b'.x0 ∨ b'.y1 < b'.y0) ∧ v = closeLeaf stack deps))

/-- `NARROW` kind 0 (x HI_LO). -/
theorem nk0_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk0 U2 cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk0
  simp only [brec_max, gapFast_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : U2 ≤ k * k + max (oy0 - jy1) (jy0 - oy1) * max (oy0 - jy1) (jy0 - oy1) →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨max ix0 (jx0 - k), ix1, iy0, iy1⟩ (Y i) := by
    intro h1 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.upper i j hi hj
    unfold distSq at hd
    have habs := hi_abs h1 hd (gap_le_abs ⟨qi.2.2.1, qi.2.2.2⟩ ⟨qj.2.2.1, qj.2.2.2⟩)
    exact ⟨hi_lo_bound habs pi.1 qj.1, pi.2.1, pi.2.2.1, pi.2.2.2⟩
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1, Or.inr ⟨Or.inl (Nat.lt_of_not_le h2), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 1 (x HI_HI). -/
theorem nk1_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk1 U2 cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk1
  simp only [brec_min, gapFast_eq, Nat.add_eq, Nat.mul_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : U2 ≤ k * k + max (oy0 - jy1) (jy0 - oy1) * max (oy0 - jy1) (jy0 - oy1) →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨ix0, min ix1 (jx1 + k), iy0, iy1⟩ (Y i) := by
    intro h1 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.upper i j hi hj
    unfold distSq at hd
    have habs := hi_abs h1 hd (gap_le_abs ⟨qi.2.2.1, qi.2.2.2⟩ ⟨qj.2.2.1, qj.2.2.2⟩)
    exact ⟨pi.1, hi_hi_bound habs pi.2.1 qj.2.1, pi.2.2.1, pi.2.2.2⟩
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1, Or.inr ⟨Or.inl (Nat.lt_of_not_le h2), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 2 (x LO_HI). -/
theorem nk2_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk2 L cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk2
  simp only [brec_min, reachFast_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : k * k + max (oy1 - jy0) (jy1 - oy0) * max (oy1 - jy0) (jy1 - oy0) ≤ L → ¬ jx0 + k ≤ ix1 →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨ix0, min ix1 (jx1 - k), iy0, iy1⟩ (Y i) := by
    intro h1 h2 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.lower i j hi hj hij
    unfold distSq at hd
    have habs := lo_abs h1 hd (abs_le_reach ⟨qi.2.2.1, qi.2.2.2⟩ ⟨qj.2.2.1, qj.2.2.2⟩)
    exact ⟨pi.1, lo_hi_bound habs h2 pi.2.1 ⟨qj.1, qj.2.1⟩, pi.2.2.1, pi.2.2.2⟩
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1 h2, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1 h2, Or.inr ⟨Or.inl (Nat.lt_of_not_le h3), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 3 (x LO_LO). -/
theorem nk3_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk3 L cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk3
  simp only [brec_max, reachFast_eq, Nat.add_eq, Nat.mul_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : k * k + max (oy1 - jy0) (jy1 - oy0) * max (oy1 - jy0) (jy1 - oy0) ≤ L → ¬ ix0 + k ≤ jx1 →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨max ix0 (jx0 + k), ix1, iy0, iy1⟩ (Y i) := by
    intro h1 h2 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.lower i j hi hj hij
    unfold distSq at hd
    have habs := lo_abs h1 hd (abs_le_reach ⟨qi.2.2.1, qi.2.2.2⟩ ⟨qj.2.2.1, qj.2.2.2⟩)
    exact ⟨lo_lo_bound habs h2 pi.1 ⟨qj.1, qj.2.1⟩, pi.2.1, pi.2.2.1, pi.2.2.2⟩
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1 h2, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1 h2, Or.inr ⟨Or.inl (Nat.lt_of_not_le h3), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 4 (y HI_LO). -/
theorem nk4_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk4 U2 cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk4
  simp only [brec_max, gapFast_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : U2 ≤ k * k + max (ox0 - jx1) (jx0 - ox1) * max (ox0 - jx1) (jx0 - ox1) →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨ix0, ix1, max iy0 (jy0 - k), iy1⟩ (Y i) := by
    intro h1 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.upper i j hi hj
    unfold distSq at hd
    have hd' : ((Y i).2 - (Y j).2) ^ 2 + ((Y i).1 - (Y j).1) ^ 2 ≤ (U2 : ℝ) := by linarith
    have habs := hi_abs h1 hd' (gap_le_abs ⟨qi.1, qi.2.1⟩ ⟨qj.1, qj.2.1⟩)
    exact ⟨pi.1, pi.2.1, hi_lo_bound habs pi.2.2.1 qj.2.2.1, pi.2.2.2⟩
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1, Or.inr ⟨Or.inr (Nat.lt_of_not_le h2), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 5 (y HI_HI). -/
theorem nk5_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk5 U2 cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk5
  simp only [brec_min, gapFast_eq, Nat.add_eq, Nat.mul_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : U2 ≤ k * k + max (ox0 - jx1) (jx0 - ox1) * max (ox0 - jx1) (jx0 - ox1) →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨ix0, ix1, iy0, min iy1 (jy1 + k)⟩ (Y i) := by
    intro h1 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.upper i j hi hj
    unfold distSq at hd
    have hd' : ((Y i).2 - (Y j).2) ^ 2 + ((Y i).1 - (Y j).1) ^ 2 ≤ (U2 : ℝ) := by linarith
    have habs := hi_abs h1 hd' (gap_le_abs ⟨qi.1, qi.2.1⟩ ⟨qj.1, qj.2.1⟩)
    exact ⟨pi.1, pi.2.1, pi.2.2.1, hi_hi_bound habs pi.2.2.2 qj.2.2.2⟩
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1, Or.inr ⟨Or.inr (Nat.lt_of_not_le h2), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 6 (y LO_HI). -/
theorem nk6_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk6 L cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk6
  simp only [brec_min, reachFast_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : k * k + max (ox1 - jx0) (jx1 - ox0) * max (ox1 - jx0) (jx1 - ox0) ≤ L → ¬ jy0 + k ≤ iy1 →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨ix0, ix1, iy0, min iy1 (jy1 - k)⟩ (Y i) := by
    intro h1 h2 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.lower i j hi hj hij
    unfold distSq at hd
    have hd' : (L : ℝ) ≤ ((Y i).2 - (Y j).2) ^ 2 + ((Y i).1 - (Y j).1) ^ 2 := by linarith
    have habs := lo_abs h1 hd' (abs_le_reach ⟨qi.1, qi.2.1⟩ ⟨qj.1, qj.2.1⟩)
    exact ⟨pi.1, pi.2.1, pi.2.2.1, lo_hi_bound habs h2 pi.2.2.2 ⟨qj.2.2.1, qj.2.2.2⟩⟩
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1 h2, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1 h2, Or.inr ⟨Or.inr (Nat.lt_of_not_le h3), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- `NARROW` kind 7 (y LO_LO). -/
theorem nk7_step {n U2 L : ℕ} (cur sn : State) (stack : List State) (deps : List Key)
    (e : Bool) {i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) {bi si sj : Box2}
    (hbi : getFast cur i = bi) (hsi : getFast sn i = si) (hsj : getFast sn j = sj) :
    NarrowStep n U2 L cur sn stack deps i (nk7 L cur sn stack deps e i k bi si sj) := by
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨ox0, ox1, oy0, oy1⟩ := si
  obtain ⟨jx0, jx1, jy0, jy1⟩ := sj
  unfold nk7
  simp only [brec_max, reachFast_eq, Nat.add_eq, Nat.mul_eq]
  simp only [boolRec_eq, ble_iff]
  have sem : k * k + max (ox1 - jx0) (jx1 - ox0) * max (ox1 - jx0) (jx1 - ox0) ≤ L → ¬ iy0 + k ≤ jy1 →
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → InSt n sn Y →
        InB ⟨ix0, ix1, max iy0 (jy0 + k), iy1⟩ (Y i) := by
    intro h1 h2 Y hY hc hs
    have pi := hc i hi
    rw [hbi] at pi
    have qi := hs i hi
    rw [hsi] at qi
    have qj := hs j hj
    rw [hsj] at qj
    have hd := hY.lower i j hi hj hij
    unfold distSq at hd
    have hd' : (L : ℝ) ≤ ((Y i).2 - (Y j).2) ^ 2 + ((Y i).1 - (Y j).1) ^ 2 := by linarith
    have habs := lo_abs h1 hd' (abs_le_reach ⟨qi.1, qi.2.1⟩ ⟨qj.1, qj.2.1⟩)
    exact ⟨pi.1, pi.2.1, lo_lo_bound habs h2 pi.2.2.1 ⟨qj.2.2.1, qj.2.2.2⟩, pi.2.2.2⟩
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, sem h1 h2, Or.inl rfl⟩
  · exact Or.inr ⟨_, sem h1 h2, Or.inr ⟨Or.inr (Nat.lt_of_not_le h3), rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-! ### The word -/

/-- Outcome of a `NARROW` word: failure, or a narrowing step of some point `i < n` against
the snapshot `snap` (`s = 0`) or against `cur` itself (`s = 1`). -/
def NarrowWord (geo : Geo) (cur snap : State) (stack : List State) (deps : List Key)
    (v : VM) : Prop :=
  v = VM.fail ∨ ∃ i, i < geo.n ∧
    (NarrowStep geo.n geo.U2 geo.L cur snap stack deps i v ∨
      NarrowStep geo.n geo.U2 geo.L cur cur stack deps i v)

/-- The eight-way dispatch on `kind`. -/
theorem kind_ind {P : VM → Prop} {v0 v1 v2 v3 v4 v5 v6 v7 : VM} {c0 c1 c2 c3 c4 c5 c6 : Bool}
    (h0 : P v0) (h1 : P v1) (h2 : P v2) (h3 : P v3) (h4 : P v4) (h5 : P v5) (h6 : P v6)
    (h7 : P v7) :
    P (@Bool.rec (fun _ => VM)
      (@Bool.rec (fun _ => VM) (@Bool.rec (fun _ => VM) v7 v6 c6)
        (@Bool.rec (fun _ => VM) v5 v4 c4) c5)
      (@Bool.rec (fun _ => VM) (@Bool.rec (fun _ => VM) v3 v2 c2)
        (@Bool.rec (fun _ => VM) v1 v0 c0) c1) c3) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
    assumption

/-- **`NARROW` word.** -/
theorem execNarrow_step (geo : Geo) (cur snap : State) (stack : List State) (deps : List Key)
    (r : ℕ) : NarrowWord geo cur snap stack deps (execNarrow geo cur snap stack deps r) := by
  obtain ⟨n, U2, L⟩ := geo
  unfold execNarrow
  dsimp only
  refine brec_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) (fun _ => Or.inl rfl)
    fun _ => ?_
  refine brec_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) (fun hni => ?_)
    fun _ => Or.inl rfl
  refine brec_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) (fun hnj => ?_)
    fun _ => Or.inl rfl
  refine brec_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) (fun hij => ?_)
    fun _ => Or.inl rfl
  refine brec_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) (fun _ => ?_)
    fun _ => Or.inl rfl
  refine brec_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) (fun _ => ?_) fun _ => ?_
  · refine kind_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk0_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk1_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk2_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk3_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk4_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk5_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk6_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inl (nk7_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
  · refine kind_ind (P := NarrowWord ⟨n, U2, L⟩ cur snap stack deps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk0_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk1_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk2_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk3_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk4_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk5_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk6_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩
    · exact Or.inr ⟨_, lt_of_ble_false hni, Or.inr (nk7_step _ _ _ _ _ _
        (lt_of_ble_false hni) (lt_of_ble_false hnj) (Nat.ne_of_beq_eq_false hij) rfl rfl rfl)⟩

end N101213Sound
