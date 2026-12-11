module

public import N101213Sound.Basic
public import N101213Core.Farkas

/-!
# `N101213Sound.Farkas`: the `FTERM` and `FFIN` words (ISA 4.6)

The accumulator `acc : FAcc` stands for the linear inequality

  `lin acc.coef Y + acc.rn ≤ acc.rp`   (`AccLe acc Y`)

in the shifted coordinates of a configuration `Y`, where `lin coef Y` sums, over the 16 slots,
`(x⁺ - x⁻) · Y_m.x + (y⁺ - y⁻) · Y_m.y`. Differences of points are translation invariant, so
the shift never enters.

* `farkasLower_spec`, `farkasUpper_spec`: adding a term keeps `AccLe` for every configuration
  of `cur` with the pair bounds (lower secant `farkas_secant`, upper tangent `farkas_tangent`
  of `N101213Core.Farkas`, times the weight `w ≥ 0`), and keeps the coefficients of the slots
  `≥ n` equal to zero (`CoefZero`).
* `farkasOk_false`: if `FFIN` passes (`rp + mn < mp + rn`, with `mp - mn` the exact box
  minimum of the linear form) no configuration of `cur` satisfies `AccLe` (Farkas leaf).
* `execFTerm_word`, `execFFin_word`: the two words.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### The linear form of a coefficient tree -/

/-- Contribution of one slot: `(x⁺ - x⁻) · p.x + (y⁺ - y⁻) · p.y`. -/
def fterm (c : Box2) (p : ℝ × ℝ) : ℝ :=
  ((c.x0 : ℝ) - c.x1) * p.1 + ((c.y0 : ℝ) - c.y1) * p.2

/-- The linear form of a coefficient tree at the shifted configuration `Y`. -/
noncomputable def lin (coef : State) (Y : ℕ → ℝ × ℝ) : ℝ :=
  ∑ m ∈ Finset.range 16, fterm (getFast coef m) (Y m)

/-- The accumulator's inequality holds at `Y`. -/
def AccLe (acc : FAcc) (Y : ℕ → ℝ × ℝ) : Prop :=
  lin acc.coef Y + acc.rn ≤ acc.rp

/-- The coefficients of the slots `n ≤ m < 16` are zero. -/
def CoefZero (n : ℕ) (coef : State) : Prop :=
  ∀ m, n ≤ m → m < 16 → getFast coef m = Box2.zero

/-- A signed natural: `f` if `p`, `-f` otherwise. -/
def sg (p : Bool) (f : ℕ) : ℝ := if p = true then (f : ℝ) else -(f : ℝ)

theorem fterm_zero (p : ℝ × ℝ) : fterm Box2.zero p = 0 := by
  show (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * p.1 + (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * p.2 = 0
  simp

theorem lin_zero (Y : ℕ → ℝ × ℝ) : lin State.zero Y = 0 := by
  unfold lin
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [getFast_zero, fterm_zero]

theorem coefZero_zero (n : ℕ) : CoefZero n State.zero := fun m _ _ => getFast_zero m

theorem fterm_addSigned (c : Box2) (xPos : Bool) (fx : ℕ) (yPos : Bool) (fy : ℕ)
    (p : ℝ × ℝ) : fterm (addSigned c xPos fx yPos fy) p =
      fterm c p + sg xPos fx * p.1 + sg yPos fy * p.2 := by
  obtain ⟨xp, xn, yp, yn⟩ := c
  cases xPos <;> cases yPos <;>
    simp only [addSigned, fterm, sg, Nat.add_eq, Bool.false_eq_true, ↓reduceIte] <;>
    push_cast <;> ring

theorem sum_setFast (F : Box2 → ℕ → ℝ) (c : State) {i : ℕ} (hi : i < 16) (b : Box2) :
    ∑ m ∈ Finset.range 16, F (getFast (setFast c i b) m) m =
      ∑ m ∈ Finset.range 16, F (getFast c m) m + (F b i - F (getFast c i) i) := by
  have hmem : i ∈ Finset.range 16 := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase (Finset.range 16) (fun m => F (getFast c m) m) hmem,
    getFast_setFast_self c hi]
  have e : ∑ m ∈ (Finset.range 16).erase i, F (getFast (setFast c i b) m) m =
      ∑ m ∈ (Finset.range 16).erase i, F (getFast c m) m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [getFast_setFast_ne c hi (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
      (Finset.ne_of_mem_erase hm)]
  rw [e]
  ring

theorem lin_addCoef (c : State) {i : ℕ} (hi : i < 16) (xPos : Bool) (fx : ℕ) (yPos : Bool)
    (fy : ℕ) (Y : ℕ → ℝ × ℝ) : lin (addCoef c i xPos fx yPos fy) Y =
      lin c Y + sg xPos fx * (Y i).1 + sg yPos fy * (Y i).2 := by
  unfold lin addCoef
  rw [sum_setFast (fun b m => fterm b (Y m)) c hi, fterm_addSigned]
  ring

theorem coefZero_addCoef {n : ℕ} (hn : n ≤ 16) {c : State} (h : CoefZero n c) {i : ℕ}
    (hi : i < n) (xPos : Bool) (fx : ℕ) (yPos : Bool) (fy : ℕ) :
    CoefZero n (addCoef c i xPos fx yPos fy) := by
  intro m hm hm16
  unfold addCoef
  rw [getFast_setFast_ne c (Nat.lt_of_lt_of_le hi hn) hm16 (by omega)]
  exact h m hm hm16

/-! ### Signs and products on naturals -/

theorem absDiff_cast (a b : ℕ) : ((absDiff a b : ℕ) : ℝ) =
    if Nat.ble b a = true then (a : ℝ) - b else (b : ℝ) - a := by
  unfold absDiff
  cases h : Nat.ble b a
  · have hle : a ≤ b := Nat.le_of_lt (lt_of_ble_false h)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
    rw [Nat.cast_sub hle]
  · have hle : b ≤ a := ble_iff.mp h
    simp only [↓reduceIte, Nat.sub_eq]
    rw [Nat.cast_sub hle]

theorem sg_ble (a b w : ℕ) :
    sg (Nat.ble b a) (w * absDiff a b) = (w : ℝ) * ((a : ℝ) - b) := by
  unfold sg
  rw [Nat.cast_mul, absDiff_cast]
  cases Nat.ble b a <;> simp only [Bool.false_eq_true, ↓reduceIte]
  ring

theorem sg_bnot_ble (a b w : ℕ) :
    sg (bnot (Nat.ble b a)) (w * absDiff a b) = -((w : ℝ) * ((a : ℝ) - b)) := by
  unfold sg
  rw [Nat.cast_mul, absDiff_cast]
  cases Nat.ble b a <;> simp only [bnot, Bool.false_eq_true, ↓reduceIte]
  ring

theorem absDiff_sq_cast (a b : ℕ) :
    ((absDiff a b : ℕ) : ℝ) * ((absDiff a b : ℕ) : ℝ) = ((a : ℝ) - b) ^ 2 := by
  rw [absDiff_cast]
  split_ifs <;> ring

/-- `prodPos - prodNeg` is the product `(i0 - j1) (i1 - j0)` for non-empty intervals. -/
theorem prod_cast {i0 i1 j0 j1 : ℕ} (hi : i0 ≤ i1) (hj : j0 ≤ j1) :
    ((prodPos i0 i1 j0 j1 : ℕ) : ℝ) - ((prodNeg i0 i1 j0 j1 : ℕ) : ℝ) =
      ((i0 : ℝ) - j1) * ((i1 : ℝ) - j0) := by
  unfold prodPos prodNeg
  cases h1 : Nat.ble j1 i0
  · have a := Nat.le_of_lt (lt_of_ble_false h1)
    cases h2 : Nat.ble i1 j0
    · have b := Nat.le_of_lt (lt_of_ble_false h2)
      simp only [Nat.mul_eq, Nat.sub_eq]
      rw [Nat.cast_mul, Nat.cast_sub a, Nat.cast_sub b]
      simp only [Nat.cast_zero]
      ring
    · have b := ble_iff.mp h2
      simp only [Nat.mul_eq, Nat.sub_eq]
      rw [Nat.cast_mul, Nat.cast_sub a, Nat.cast_sub b]
      simp only [Nat.cast_zero]
      ring
  · have a := ble_iff.mp h1
    have b : j0 ≤ i1 := by omega
    simp only [Nat.mul_eq, Nat.sub_eq]
    rw [Nat.cast_mul, Nat.cast_sub a, Nat.cast_sub b]
    simp only [Nat.cast_zero]
    ring

/-! ### Terms -/

theorem farkasLower_eq (L w i j ix0 ix1 iy0 iy1 jx0 jx1 jy0 jy1 : ℕ) (coef : State)
    (rp rn : ℕ) :
    farkasLower L w i j ⟨ix0, ix1, iy0, iy1⟩ ⟨jx0, jx1, jy0, jy1⟩ ⟨coef, rp, rn⟩ =
      ⟨addCoef (addCoef coef i (bnot (Nat.ble (jx0 + jx1) (ix0 + ix1)))
            (w * absDiff (ix0 + ix1) (jx0 + jx1)) (bnot (Nat.ble (jy0 + jy1) (iy0 + iy1)))
            (w * absDiff (iy0 + iy1) (jy0 + jy1)))
          j (Nat.ble (jx0 + jx1) (ix0 + ix1)) (w * absDiff (ix0 + ix1) (jx0 + jx1))
          (Nat.ble (jy0 + jy1) (iy0 + iy1)) (w * absDiff (iy0 + iy1) (jy0 + jy1)),
        rp + w * (prodNeg ix0 ix1 jx0 jx1 + prodNeg iy0 iy1 jy0 jy1),
        rn + w * (L + (prodPos ix0 ix1 jx0 jx1 + prodPos iy0 iy1 jy0 jy1))⟩ := rfl

theorem farkasUpper_eq (U2 w i j ix0 ix1 iy0 iy1 jx0 jx1 jy0 jy1 : ℕ) (coef : State)
    (rp rn : ℕ) :
    farkasUpper U2 w i j ⟨ix0, ix1, iy0, iy1⟩ ⟨jx0, jx1, jy0, jy1⟩ ⟨coef, rp, rn⟩ =
      ⟨addCoef (addCoef coef i (Nat.ble (jx0 + jx1) (ix0 + ix1))
            (4 * w * absDiff (ix0 + ix1) (jx0 + jx1)) (Nat.ble (jy0 + jy1) (iy0 + iy1))
            (4 * w * absDiff (iy0 + iy1) (jy0 + jy1)))
          j (bnot (Nat.ble (jx0 + jx1) (ix0 + ix1))) (4 * w * absDiff (ix0 + ix1) (jx0 + jx1))
          (bnot (Nat.ble (jy0 + jy1) (iy0 + iy1))) (4 * w * absDiff (iy0 + iy1) (jy0 + jy1)),
        rp + w * (4 * U2 + (absDiff (ix0 + ix1) (jx0 + jx1) * absDiff (ix0 + ix1) (jx0 + jx1) +
          absDiff (iy0 + iy1) (jy0 + jy1) * absDiff (iy0 + iy1) (jy0 + jy1))),
        rn⟩ := rfl

/-- A lower term (`‖Y_i - Y_j‖² ≥ L`, secant form on the box) keeps the accumulator valid. -/
theorem farkasLower_spec {n U2 L : ℕ} (hn : n ≤ 16) {cur : State} {i j : ℕ} (hi : i < n)
    (hj : j < n) (hij : i ≠ j) (w : ℕ) (acc : FAcc) :
    (CoefZero n acc.coef →
        CoefZero n (farkasLower L w i j (getFast cur i) (getFast cur j) acc).coef) ∧
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → AccLe acc Y →
        AccLe (farkasLower L w i j (getFast cur i) (getFast cur j) acc) Y := by
  generalize hbi : getFast cur i = bi
  generalize hbj : getFast cur j = bj
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨jx0, jx1, jy0, jy1⟩ := bj
  obtain ⟨coef, rp, rn⟩ := acc
  rw [farkasLower_eq]
  refine ⟨fun hz => coefZero_addCoef hn (coefZero_addCoef hn hz hi _ _ _ _) hj _ _ _ _, ?_⟩
  intro Y hY hin h
  have pi := hin i hi
  rw [hbi] at pi
  have pj := hin j hj
  rw [hbj] at pj
  obtain ⟨p1, p2, p3, p4⟩ := pi
  obtain ⟨q1, q2, q3, q4⟩ := pj
  dsimp only at p1 p2 p3 p4 q1 q2 q3 q4
  have hix : ix0 ≤ ix1 := by exact_mod_cast p1.trans p2
  have hiy : iy0 ≤ iy1 := by exact_mod_cast p3.trans p4
  have hjx : jx0 ≤ jx1 := by exact_mod_cast q1.trans q2
  have hjy : jy0 ≤ jy1 := by exact_mod_cast q3.trans q4
  have hPx := prod_cast hix hjx
  have hPy := prod_cast hiy hjy
  have hd := hY.lower i j hi hj hij
  unfold distSq at hd
  have hsec := farkas_secant (δx := (Y i).1 - (Y j).1) (δy := (Y i).2 - (Y j).2)
    (αx := (ix0 : ℝ) - jx1) (βx := (ix1 : ℝ) - jx0) (αy := (iy0 : ℝ) - jy1)
    (βy := (iy1 : ℝ) - jy0) (L := (L : ℝ)) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ hd
  have hmul := mul_le_mul_of_nonneg_left hsec (Nat.cast_nonneg w)
  unfold AccLe at h ⊢
  dsimp only at h ⊢
  rw [lin_addCoef _ (Nat.lt_of_lt_of_le hj hn), lin_addCoef _ (Nat.lt_of_lt_of_le hi hn),
    sg_ble, sg_ble, sg_bnot_ble, sg_bnot_ble]
  push_cast
  linear_combination h + hmul + (w : ℝ) * hPx + (w : ℝ) * hPy

/-- An upper term (`‖Y_i - Y_j‖² ≤ U2`, tangent form) keeps the accumulator valid. -/
theorem farkasUpper_spec {n U2 L : ℕ} (hn : n ≤ 16) {cur : State} {i j : ℕ} (hi : i < n)
    (hj : j < n) (w : ℕ) (acc : FAcc) :
    (CoefZero n acc.coef →
        CoefZero n (farkasUpper U2 w i j (getFast cur i) (getFast cur j) acc).coef) ∧
      ∀ Y : ℕ → ℝ × ℝ, VAdm n U2 L Y → InSt n cur Y → AccLe acc Y →
        AccLe (farkasUpper U2 w i j (getFast cur i) (getFast cur j) acc) Y := by
  generalize getFast cur i = bi
  generalize getFast cur j = bj
  obtain ⟨ix0, ix1, iy0, iy1⟩ := bi
  obtain ⟨jx0, jx1, jy0, jy1⟩ := bj
  obtain ⟨coef, rp, rn⟩ := acc
  rw [farkasUpper_eq]
  refine ⟨fun hz => coefZero_addCoef hn (coefZero_addCoef hn hz hi _ _ _ _) hj _ _ _ _, ?_⟩
  intro Y hY _ h
  have hd := hY.upper i j hi hj
  unfold distSq at hd
  have htan := farkas_tangent (δx := (Y i).1 - (Y j).1) (δy := (Y i).2 - (Y j).2)
    (sx := ((ix0 : ℝ) + ix1) - ((jx0 : ℝ) + jx1)) (sy := ((iy0 : ℝ) + iy1) - ((jy0 : ℝ) + jy1))
    (U2 := (U2 : ℝ)) hd
  have hmul := mul_le_mul_of_nonneg_left htan (Nat.cast_nonneg w)
  unfold AccLe at h ⊢
  dsimp only at h ⊢
  rw [lin_addCoef _ (Nat.lt_of_lt_of_le hj hn), lin_addCoef _ (Nat.lt_of_lt_of_le hi hn),
    sg_ble, sg_ble, sg_bnot_ble, sg_bnot_ble]
  push_cast
  rw [absDiff_sq_cast, absDiff_sq_cast]
  push_cast
  linear_combination h + hmul

/-- Outcome of an `FTERM` word. -/
def FTermWord (geo : Geo) (cur : State) (stack : List State) (deps : List Key) (acc : FAcc)
    (v : VM) : Prop :=
  v = VM.fail ∨ ∃ acc' : FAcc, v = VM.far cur stack deps acc' ∧
    (CoefZero geo.n acc.coef → CoefZero geo.n acc'.coef) ∧
    ∀ Y : ℕ → ℝ × ℝ, VAdm geo.n geo.U2 geo.L Y → InSt geo.n cur Y → AccLe acc Y → AccLe acc' Y

theorem execFTerm_word (geo : Geo) (hn : geo.n ≤ 16) (cur : State) (stack : List State)
    (deps : List Key) (acc : FAcc) (r : ℕ) :
    FTermWord geo cur stack deps acc (execFTerm geo cur stack deps acc r) := by
  obtain ⟨n, U2, L⟩ := geo
  unfold execFTerm
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hb
    have h3 := (band_iff.mp (band_iff.mp (band_iff.mp hb).2).2)
    have hij := nlt_iff.mp h3.1
    have hj := nlt_iff.mp h3.2
    split
    · exact Or.inr ⟨_, rfl, farkasUpper_spec hn (Nat.lt_trans hij hj) hj _ acc⟩
    · exact Or.inr ⟨_, rfl, farkasLower_spec hn (Nat.lt_trans hij hj) hj (Nat.ne_of_lt hij) _ acc⟩

/-! ### `FFIN` -/

/-- Exact box minimum of one slot's contribution. -/
def minT (b c : Box2) : ℝ :=
  (if Nat.ble c.x1 c.x0 = true then ((c.x0 - c.x1 : ℕ) : ℝ) * b.x0
    else -(((c.x1 - c.x0 : ℕ) : ℝ) * b.x1)) +
  (if Nat.ble c.y1 c.y0 = true then ((c.y0 - c.y1 : ℕ) : ℝ) * b.y0
    else -(((c.y1 - c.y0 : ℕ) : ℝ) * b.y1))

/-- The signed value `mp - mn` of a `MinPair`. -/
def mval (a : MinPair) : ℝ := (a.mp : ℝ) - a.mn

theorem evalBoxMin_val (b c : Box2) (a : MinPair) :
    mval (evalBoxMin b c a) = mval a + minT b c := by
  obtain ⟨x0, x1, y0, y1⟩ := b
  obtain ⟨xp, xn, yp, yn⟩ := c
  obtain ⟨mp, mn⟩ := a
  unfold evalBoxMin minT mval
  cases hx : Nat.ble xn xp <;> cases hy : Nat.ble yn yp <;>
    simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] <;>
    push_cast <;> ring

theorem minT_le {b c : Box2} {p : ℝ × ℝ} (hp : InB b p) : minT b c ≤ fterm c p := by
  obtain ⟨x0, x1, y0, y1⟩ := b
  obtain ⟨xp, xn, yp, yn⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := hp
  dsimp only at h1 h2 h3 h4
  unfold minT fterm
  dsimp only
  refine add_le_add ?_ ?_
  · split_ifs with h
    · rw [Nat.cast_sub (ble_iff.mp h)]
      exact mul_le_mul_of_nonneg_left h1 (by
        have : (xn : ℝ) ≤ xp := by exact_mod_cast ble_iff.mp h
        linarith)
    · have hlt : xp ≤ xn := Nat.le_of_lt (Nat.lt_of_not_le fun hle => h (ble_iff.mpr hle))
      rw [Nat.cast_sub hlt]
      have hc : (xp : ℝ) ≤ xn := by exact_mod_cast hlt
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc)]
  · split_ifs with h
    · rw [Nat.cast_sub (ble_iff.mp h)]
      exact mul_le_mul_of_nonneg_left h3 (by
        have : (yn : ℝ) ≤ yp := by exact_mod_cast ble_iff.mp h
        linarith)
    · have hlt : yp ≤ yn := Nat.le_of_lt (Nat.lt_of_not_le fun hle => h (ble_iff.mpr hle))
      rw [Nat.cast_sub hlt]
      have hc : (yp : ℝ) ≤ yn := by exact_mod_cast hlt
      nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hc)]

theorem minT_zero (b : Box2) : minT b Box2.zero = 0 := by
  show (if Nat.ble 0 0 = true then ((0 - 0 : ℕ) : ℝ) * b.x0 else -(((0 - 0 : ℕ) : ℝ) * b.x1)) +
    (if Nat.ble 0 0 = true then ((0 - 0 : ℕ) : ℝ) * b.y0 else -(((0 - 0 : ℕ) : ℝ) * b.y1)) = 0
  simp

theorem evalGroupMin_val (g c : Group4) (a : MinPair) :
    mval (evalGroupMin g c a) = mval a +
      (minT g.b0 c.b0 + minT g.b1 c.b1 + minT g.b2 c.b2 + minT g.b3 c.b3) := by
  obtain ⟨b0, b1, b2, b3⟩ := g
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [evalGroupMin, evalBoxMin_val]
  ring

theorem lin_mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Box2)
    (Y : ℕ → ℝ × ℝ) :
    lin ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10, c11⟩, ⟨c12, c13, c14, c15⟩⟩ Y =
      fterm c0 (Y 0) + fterm c1 (Y 1) + fterm c2 (Y 2) + fterm c3 (Y 3) + fterm c4 (Y 4) +
        fterm c5 (Y 5) + fterm c6 (Y 6) + fterm c7 (Y 7) + fterm c8 (Y 8) + fterm c9 (Y 9) +
        fterm c10 (Y 10) + fterm c11 (Y 11) + fterm c12 (Y 12) + fterm c13 (Y 13) +
        fterm c14 (Y 14) + fterm c15 (Y 15) := by
  unfold lin
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

/-- **Farkas leaf.** If the `FFIN` test passes, no shifted configuration in the first `n`
slots of `cur` satisfies the accumulated inequality. -/
theorem farkasOk_false {n : ℕ} {cur : State} {acc : FAcc} (h : farkasOk cur acc = true)
    (hz : CoefZero n acc.coef) {Y : ℕ → ℝ × ℝ} (hin : InSt n cur Y) (hle : AccLe acc Y) :
    False := by
  have key : ∀ m, m < 16 →
      minT (getFast cur m) (getFast acc.coef m) ≤ fterm (getFast acc.coef m) (Y m) := by
    intro m hm
    rcases Nat.lt_or_ge m n with hmn | hmn
    · exact minT_le (hin m hmn)
    · rw [hz m hmn hm, minT_zero, fterm_zero]
  obtain ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩, ⟨b8, b9, b10, b11⟩, ⟨b12, b13, b14, b15⟩⟩ := cur
  obtain ⟨⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10, c11⟩, ⟨c12, c13, c14, c15⟩⟩,
    rp, rn⟩ := acc
  unfold AccLe at hle
  dsimp only at hle key
  rw [lin_mk] at hle
  have k0 : minT b0 c0 ≤ fterm c0 (Y 0) := key 0 (by norm_num)
  have k1 : minT b1 c1 ≤ fterm c1 (Y 1) := key 1 (by norm_num)
  have k2 : minT b2 c2 ≤ fterm c2 (Y 2) := key 2 (by norm_num)
  have k3 : minT b3 c3 ≤ fterm c3 (Y 3) := key 3 (by norm_num)
  have k4 : minT b4 c4 ≤ fterm c4 (Y 4) := key 4 (by norm_num)
  have k5 : minT b5 c5 ≤ fterm c5 (Y 5) := key 5 (by norm_num)
  have k6 : minT b6 c6 ≤ fterm c6 (Y 6) := key 6 (by norm_num)
  have k7 : minT b7 c7 ≤ fterm c7 (Y 7) := key 7 (by norm_num)
  have k8 : minT b8 c8 ≤ fterm c8 (Y 8) := key 8 (by norm_num)
  have k9 : minT b9 c9 ≤ fterm c9 (Y 9) := key 9 (by norm_num)
  have k10 : minT b10 c10 ≤ fterm c10 (Y 10) := key 10 (by norm_num)
  have k11 : minT b11 c11 ≤ fterm c11 (Y 11) := key 11 (by norm_num)
  have k12 : minT b12 c12 ≤ fterm c12 (Y 12) := key 12 (by norm_num)
  have k13 : minT b13 c13 ≤ fterm c13 (Y 13) := key 13 (by norm_num)
  have k14 : minT b14 c14 ≤ fterm c14 (Y 14) := key 14 (by norm_num)
  have k15 : minT b15 c15 ≤ fterm c15 (Y 15) := key 15 (by norm_num)
  unfold farkasOk at h
  dsimp only at h
  generalize hE : evalGroupMin _ _ (evalGroupMin _ _ (evalGroupMin _ _ (evalGroupMin _ _ _))) = E
    at h
  have hv := congrArg mval hE
  rw [evalGroupMin_val, evalGroupMin_val, evalGroupMin_val, evalGroupMin_val] at hv
  obtain ⟨mp, mn⟩ := E
  dsimp only at h
  have hlt : ((rp + mn : ℕ) : ℝ) < ((mp + rn : ℕ) : ℝ) := by exact_mod_cast nlt_iff.mp h
  push_cast at hlt
  have h0 : mval ⟨nat_lit 0, nat_lit 0⟩ = 0 := by
    show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 0
    simp
  rw [h0] at hv
  unfold mval at hv
  dsimp only at hv
  linarith

/-- Outcome of an `FFIN` word. -/
def FFinWord (cur : State) (stack : List State) (deps : List Key) (acc : FAcc) (v : VM) : Prop :=
  v = VM.fail ∨ (v = closeLeaf stack deps ∧ farkasOk cur acc = true)

theorem execFFin_word (cur : State) (stack : List State) (deps : List Key) (acc : FAcc)
    (r : ℕ) : FFinWord cur stack deps acc (execFFin cur stack deps acc r) := by
  unfold execFFin
  split
  · rename_i hb
    exact Or.inr ⟨rfl, (band_iff.mp hb).2⟩
  · exact Or.inl rfl

end N101213Sound
