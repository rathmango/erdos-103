module

public import N101213Core.Cells
public import N101213Core.DFSRules
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# `n = 10, 12, 13` core (M3b): the real-number half of the `V₄` root cover

Generic in the grid parameters (`Grid`, `Grid.WF`) and in the number `k` of free points.

* `Admissible.coord_bounds`, `Admissible.abs_y_lt` — a point of an admissible configuration has
  `0 ≤ x ≤ U` and `|y| ≤ (√3/2)·U < YMAX` (stated without square roots).
* `cellOf g p` — the lowest id among the cells containing `p` (a deterministic choice for points
  on cell boundaries); `cellOf_spec`, `cellOf_le`.
* **Point-to-cell lemma**: `inBox_cellOf`, `validCell_cellOf`, `cellOf_ne_of_ne`,
  `cellCompat_cellOf`.
* `CellsOf g X f` — an assignment of a containing cell to each free point; `cellsOf_flipX`,
  `cellsOf_flipY` transport it along the existing flips with the maps `rho1`, `rho2`.
* `exists_v4_minLex` — one of the four `V₄` images of a set of cells passes the `min_lex` test.
* `RootCells g k C` — `C` is a strictly increasing list of `k` valid, pairwise compatible cell
  ids that is `min_lex`-canonical; `rootBox g C` — the box of the anchors and the cells of `C`.
* `root_cover` — **root cover**: every admissible configuration is `GridEquiv` to an admissible
  configuration inside `rootBox g C` for some `RootCells g k C`.
* `boxCover_of_rootCells`, `RootCells.visit`, `boxCover_of_visit` — the covering hypothesis of
  `global_soundness_of_boxCover` from closed root boxes, in cell-id and in search form.
* `exists_rootCells` — non-vacuity: some list satisfies `RootCells g k`.
-/

@[expose] public section

namespace N101213Core

/-! ### Free indices -/

/-- The index `t + 2` of the free point number `t`. -/
def freeIdx {k : ℕ} (t : Fin k) : Fin (k + 2) := ⟨t.val + 2, Nat.add_lt_add_right t.isLt 2⟩

theorem freeIdx_val {k : ℕ} (t : Fin k) : (freeIdx t).val = t.val + 2 := rfl

theorem freeIdx_ne_zero {k : ℕ} (t : Fin k) : freeIdx t ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [freeIdx] at this

theorem freeIdx_ne_one {k : ℕ} (t : Fin k) : freeIdx t ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp [freeIdx] at this

theorem freeIdx_injective {k : ℕ} : Function.Injective (freeIdx (k := k)) := by
  intro t u h
  have := congrArg Fin.val h
  simp only [freeIdx_val] at this
  exact Fin.ext (by omega)

theorem exists_freeIdx {k : ℕ} {i : Fin (k + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    ∃ t : Fin k, i = freeIdx t := by
  have hi0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hi1 : i.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
  have hlt := i.isLt
  exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp only [freeIdx_val]; omega)⟩

/-- The free points correspond to the indices `≥ 2`. -/
def freeEquiv (k : ℕ) : Fin k ≃ {i : Fin (k + 2) // 2 ≤ i.val} where
  toFun t := ⟨freeIdx t, Nat.le_add_left 2 t.val⟩
  invFun i := ⟨i.1.val - 2, by have h1 := i.1.isLt; have h2 := i.2; omega⟩
  left_inv t := Fin.ext (by simp [freeIdx])
  right_inv i := Subtype.ext (Fin.ext (by have h2 := i.2; simp only [freeIdx_val]; omega))

/-- Extension of a permutation of the free points to all indices; it fixes both anchors. -/
def liftPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 2)) :=
  σ.extendDomain (freeEquiv k)

theorem liftPerm_freeIdx {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : Fin k) :
    liftPerm σ (freeIdx t) = freeIdx (σ t) :=
  σ.extendDomain_apply_image (freeEquiv k) t

theorem liftPerm_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) : liftPerm σ 0 = 0 :=
  σ.extendDomain_apply_not_subtype (freeEquiv k) (by simp)

theorem liftPerm_one {k : ℕ} (σ : Equiv.Perm (Fin k)) : liftPerm σ 1 = 1 :=
  σ.extendDomain_apply_not_subtype (freeEquiv k) (by simp)

/-! ### Where the points of an admissible configuration lie -/

/-- Every point of an admissible configuration is within `U` of both anchors, hence
`0 ≤ x ≤ U` and `y² ≤ (3/4)·U²`. -/
theorem Admissible.coord_bounds {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hU : 0 < U) (hX : Admissible U s X) (i : Fin (k + 2)) :
    0 ≤ (X i).1 ∧ (X i).1 ≤ (U : ℝ) ∧ 4 * (X i).2 ^ 2 ≤ 3 * (U : ℝ) ^ 2 := by
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have h0 := hX.upper i 0
  have h1 := hX.upper i 1
  rw [hX.anchor0] at h0
  rw [hX.anchor1] at h1
  unfold distSq at h0 h1
  simp only [sub_zero] at h0 h1
  have hx0 : 0 ≤ (X i).1 := by
    by_contra hneg
    push Not at hneg
    have := mul_pos hUR (neg_pos.2 hneg)
    nlinarith [sq_nonneg (X i).1, sq_nonneg (X i).2]
  have hx1 : (X i).1 ≤ (U : ℝ) := by
    by_contra hgt
    push Not at hgt
    nlinarith [sq_nonneg (X i).2]
  exact ⟨hx0, hx1, by nlinarith [sq_nonneg (2 * (X i).1 - (U : ℝ))]⟩

/-- Every point of an admissible configuration has `|y| < YMAX = 7U/8`
(because `3/4 < 49/64`). -/
theorem Admissible.abs_y_lt {k : ℕ} {g : Grid} (hg : g.WF) {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible g.U s X) (i : Fin (k + 2)) :
    -(g.YMAX : ℝ) < (X i).2 ∧ (X i).2 < (g.YMAX : ℝ) := by
  have hUR : (0 : ℝ) < (g.U : ℝ) := by exact_mod_cast hg.U_pos
  have hY : 8 * (g.YMAX : ℝ) = 7 * (g.U : ℝ) := by exact_mod_cast hg.eight_YMAX
  have hYpos : (0 : ℝ) < (g.YMAX : ℝ) := by exact_mod_cast hg.YMAX_pos
  have hy := (hX.coord_bounds hg.U_pos i).2.2
  have hY2 : 64 * (g.YMAX : ℝ) ^ 2 = 49 * (g.U : ℝ) ^ 2 := by
    rw [show 64 * (g.YMAX : ℝ) ^ 2 = (8 * (g.YMAX : ℝ)) ^ 2 by ring, hY]
    ring
  have hU2 : 0 < (g.U : ℝ) ^ 2 := by positivity
  constructor
  · by_contra hle
    push Not at hle
    have h1 : 0 ≤ (-(X i).2 - (g.YMAX : ℝ)) * (-(X i).2 + (g.YMAX : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · by_contra hle
    push Not at hle
    have h1 : 0 ≤ ((X i).2 - (g.YMAX : ℝ)) * ((X i).2 + (g.YMAX : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- A real number in `[0, n·d]` lies in one of the `n` consecutive intervals of length `d`. -/
theorem exists_step (d : ℝ) : ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 ≤ t → t ≤ (n : ℝ) * d →
    ∃ i : ℕ, i < n ∧ (i : ℝ) * d ≤ t ∧ t ≤ ((i : ℝ) + 1) * d
  | 0, h, _, _, _ => absurd h (lt_irrefl 0)
  | 1, _, t, h0, h1 => ⟨0, Nat.one_pos, by simpa using h0, by simpa using h1⟩
  | n + 2, _, t, h0, h1 => by
    by_cases hle : t ≤ ((n + 1 : ℕ) : ℝ) * d
    · obtain ⟨i, hi, h⟩ := exists_step d (n + 1) (Nat.succ_pos n) t h0 hle
      exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · push Not at hle
      refine ⟨n + 1, Nat.lt_succ_self _, hle.le, ?_⟩
      have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [← hcast]
      exact h1

theorem inBox_cellBox_cellId {g : Grid} {ix iy : ℕ} (hiy : iy < g.ny) {p : ℝ × ℝ}
    (hx0 : (ix : ℝ) * (g.DX : ℝ) ≤ p.1) (hx1 : p.1 ≤ ((ix : ℝ) + 1) * (g.DX : ℝ))
    (hy0 : -(g.YMAX : ℝ) + (iy : ℝ) * (g.DY : ℝ) ≤ p.2)
    (hy1 : p.2 ≤ -(g.YMAX : ℝ) + ((iy : ℝ) + 1) * (g.DY : ℝ)) :
    InBox (cellBox g (cellId g.ny ix iy)) p := by
  rw [cellBox_cellId g hiy]
  simp only [InBox]
  push_cast
  exact ⟨hx0, hx1, hy0, hy1⟩

/-- The cells cover the rectangle `[0, U] × [-YMAX, YMAX]`. -/
theorem exists_cell_of_mem {g : Grid} (hg : g.WF) {p : ℝ × ℝ} (hx0 : 0 ≤ p.1)
    (hx1 : p.1 ≤ (g.U : ℝ)) (hy0 : -(g.YMAX : ℝ) ≤ p.2) (hy1 : p.2 ≤ (g.YMAX : ℝ)) :
    ∃ c, c < 4 * g.ny ∧ InBox (cellBox g c) p := by
  have h4 : ((4 : ℕ) : ℝ) * (g.DX : ℝ) = (g.U : ℝ) := by exact_mod_cast hg.four_DX
  have h2 : 2 * (g.YMAX : ℝ) = (g.ny : ℝ) * (g.DY : ℝ) := by exact_mod_cast hg.two_YMAX
  obtain ⟨ix, hix, hxa, hxb⟩ := exists_step (g.DX : ℝ) 4 (by norm_num) p.1 hx0 (by rw [h4]; exact hx1)
  obtain ⟨iy, hiy, hya, hyb⟩ := exists_step (g.DY : ℝ) g.ny hg.ny_pos (p.2 + (g.YMAX : ℝ))
    (by linarith) (by linarith)
  exact ⟨cellId g.ny ix iy, cellId_lt hix hiy,
    inBox_cellBox_cellId hiy hxa hxb (by linarith) (by linarith)⟩

/-! ### The point-to-cell lemma -/

open Classical in
/-- The lowest id among the cells containing `p` (and `0` if there is none): a deterministic
choice of the cell of a point, also for points on cell boundaries. -/
noncomputable def cellOf (g : Grid) (p : ℝ × ℝ) : ℕ :=
  if h : ∃ c, c < 4 * g.ny ∧ InBox (cellBox g c) p then Nat.find h else 0

theorem cellOf_spec {g : Grid} {p : ℝ × ℝ} (h : ∃ c, c < 4 * g.ny ∧ InBox (cellBox g c) p) :
    cellOf g p < 4 * g.ny ∧ InBox (cellBox g (cellOf g p)) p := by
  classical
  unfold cellOf
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- `cellOf g p` is the lowest id among the cells containing `p`. -/
theorem cellOf_le {g : Grid} {p : ℝ × ℝ} {c : ℕ} (hc : c < 4 * g.ny)
    (hp : InBox (cellBox g c) p) : cellOf g p ≤ c := by
  classical
  unfold cellOf
  rw [dite_eq_left ⟨c, hc, hp⟩]
  exact Nat.find_min' _ ⟨hc, hp⟩

theorem inBox_anchor0 {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible U s X) : InBox (IntBox.point 0 0) (X 0) := by
  rw [inBox_point_iff, hX.anchor0]
  simp

theorem inBox_anchor1 {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible U s X) : InBox (IntBox.point U 0) (X 1) := by
  rw [inBox_point_iff, hX.anchor1]
  simp

/-- Boxes containing two distinct points of an admissible configuration are compatible. -/
theorem boxCompat_of_inBox {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) {i j : Fin (k + 2)} (hij : i ≠ j)
    {P Q : IntBox} (hP : InBox P (X i)) (hQ : InBox Q (X j)) : BoxCompat U L P Q := by
  constructor
  · have h1 := gapSq_le_distSq hP hQ
    have h2 := hX.upper i j
    have h3 : ((gapSq P Q : Int) : ℝ) ≤ ((U ^ 2 : Int) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  · have h1 := distSq_le_reachSq hP hQ
    have h2 := hX.lower i j hij
    have h3 : (L : ℝ) ≤ ((reachSq P Q : Int) : ℝ) := by linarith
    exact_mod_cast h3

/-- A cell containing a free point of an admissible configuration is valid. -/
theorem validCell_of_inBox {k : ℕ} {g : Grid} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s) {i : Fin (k + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1)
    {c : ℕ} (hc : c < 4 * g.ny) (hp : InBox (cellBox g c) (X i)) : ValidCell g c :=
  ⟨hc, boxCompat_of_inBox hX hL h0 hp (inBox_anchor0 hX),
    boxCompat_of_inBox hX hL h1 hp (inBox_anchor1 hX)⟩

theorem reachSq_cellBox_self (g : Grid) (c : ℕ) :
    reachSq (cellBox g c) (cellBox g c) = g.DX ^ 2 + g.DY ^ 2 := by
  unfold reachSq reach1 cellBox
  simp only [max_self]
  ring

/-- With `DX² + DY² < L`, no cell contains two distinct points of an admissible configuration. -/
theorem not_inBox_same_cell {k : ℕ} {g : Grid} (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L) {s : ℝ}
    {X : Fin (k + 2) → ℝ × ℝ} (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s)
    {i j : Fin (k + 2)} (hij : i ≠ j) {c : ℕ} (hi : InBox (cellBox g c) (X i))
    (hj : InBox (cellBox g c) (X j)) : False := by
  have h1 := distSq_le_reachSq hi hj
  rw [reachSq_cellBox_self] at h1
  have h2 := hX.lower i j hij
  have h3 : ((g.DX ^ 2 + g.DY ^ 2 : Int) : ℝ) < (g.L : ℝ) := by exact_mod_cast hdiag
  linarith

section PointToCell

variable {k : ℕ} {g : Grid} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}

/-- **Point-to-cell lemma**, existence: every point of an admissible configuration lies in the
cell `cellOf g (X i)`, whose id is in range. -/
theorem inBox_cellOf (hg : g.WF) (hX : Admissible g.U s X) (i : Fin (k + 2)) :
    cellOf g (X i) < 4 * g.ny ∧ InBox (cellBox g (cellOf g (X i))) (X i) := by
  obtain ⟨hx0, hx1, -⟩ := hX.coord_bounds hg.U_pos i
  obtain ⟨hy0, hy1⟩ := hX.abs_y_lt hg i
  exact cellOf_spec (exists_cell_of_mem hg hx0 hx1 hy0.le hy1.le)

/-- **Point-to-cell lemma**, validity: the cell of a free point is valid. -/
theorem validCell_cellOf (hg : g.WF) (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s)
    {i : Fin (k + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) : ValidCell g (cellOf g (X i)) :=
  validCell_of_inBox hX hL h0 h1 (inBox_cellOf hg hX i).1 (inBox_cellOf hg hX i).2

/-- **Point-to-cell lemma**, separation: two distinct points never share a cell. -/
theorem cellOf_ne_of_ne (hg : g.WF) (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L)
    (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s) {i j : Fin (k + 2)} (hij : i ≠ j) :
    cellOf g (X i) ≠ cellOf g (X j) := by
  intro h
  have hi := (inBox_cellOf hg hX i).2
  rw [h] at hi
  exact not_inBox_same_cell hdiag hX hL hij hi (inBox_cellOf hg hX j).2

/-- **Point-to-cell lemma**, compatibility: the cells of two distinct points are compatible. -/
theorem cellCompat_cellOf (hg : g.WF) (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s)
    {i j : Fin (k + 2)} (hij : i ≠ j) : CellCompat g (cellOf g (X i)) (cellOf g (X j)) :=
  boxCompat_of_inBox hX hL hij (inBox_cellOf hg hX i).2 (inBox_cellOf hg hX j).2

end PointToCell

/-! ### Cell assignments and their `V₄` transport -/

/-- `CellsOf g X f`: for each free point number `t`, the cell `f t` is in range and contains
the point `X (t + 2)`. -/
def CellsOf (g : Grid) {k : ℕ} (X : Fin (k + 2) → ℝ × ℝ) (f : Fin k → ℕ) : Prop :=
  ∀ t, f t < 4 * g.ny ∧ InBox (cellBox g (f t)) (X (freeIdx t))

theorem cellsOf_cellOf {k : ℕ} {g : Grid} (hg : g.WF) {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible g.U s X) : CellsOf g X fun t => cellOf g (X (freeIdx t)) :=
  fun t => inBox_cellOf hg hX (freeIdx t)

theorem CellsOf.injective {k : ℕ} {g : Grid} (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L) {s : ℝ}
    {X : Fin (k + 2) → ℝ × ℝ} (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s) {f : Fin k → ℕ}
    (hf : CellsOf g X f) : Function.Injective f := by
  intro t u htu
  by_contra hne
  have ht := (hf t).2
  rw [htu] at ht
  exact not_inBox_same_cell hdiag hX hL (fun h => hne (freeIdx_injective h)) ht (hf u).2

theorem CellsOf.valid {k : ℕ} {g : Grid} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s) {f : Fin k → ℕ} (hf : CellsOf g X f)
    (t : Fin k) : ValidCell g (f t) :=
  validCell_of_inBox hX hL (freeIdx_ne_zero t) (freeIdx_ne_one t) (hf t).1 (hf t).2

theorem CellsOf.compat {k : ℕ} {g : Grid} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s) {f : Fin k → ℕ} (hf : CellsOf g X f)
    {t u : Fin k} (htu : t ≠ u) : CellCompat g (f t) (f u) :=
  boxCompat_of_inBox hX hL (fun h => htu (freeIdx_injective h)) (hf t).2 (hf u).2

theorem inBox_flipX {U : Int} {b : IntBox} {p : ℝ × ℝ} (h : InBox b p) :
    InBox (b.flipX U) ((U : ℝ) - p.1, p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [InBox, IntBox.flipX]
  push_cast
  exact ⟨by linarith, by linarith, h3, h4⟩

theorem inBox_flipY {b : IntBox} {p : ℝ × ℝ} (h : InBox b p) : InBox b.flipY (p.1, -p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [InBox, IntBox.flipY]
  push_cast
  exact ⟨h1, h2, by linarith, by linarith⟩

theorem flipX_freeIdx {k : ℕ} (U : Int) (X : Fin (k + 2) → ℝ × ℝ) (t : Fin k) :
    flipX U X (freeIdx t) = ((U : ℝ) - (X (freeIdx t)).1, (X (freeIdx t)).2) := by
  have hsw : Equiv.swap (0 : Fin (k + 2)) 1 (freeIdx t) = freeIdx t :=
    Equiv.swap_apply_of_ne_of_ne (freeIdx_ne_zero t) (freeIdx_ne_one t)
  simp only [flipX, hsw]

/-- `x ↦ U - x` (with anchor swap) transports a cell assignment along `ρ1`. -/
theorem cellsOf_flipX {k : ℕ} {g : Grid} (hg : g.WF) {X : Fin (k + 2) → ℝ × ℝ}
    {f : Fin k → ℕ} (hf : CellsOf g X f) :
    CellsOf g (flipX g.U X) fun t => rho1 g.ny (f t) := by
  intro t
  refine ⟨rho1_lt hg.ny_pos, ?_⟩
  rw [cellBox_rho1 hg (hf t).1, flipX_freeIdx]
  exact inBox_flipX (hf t).2

/-- `y ↦ -y` transports a cell assignment along `ρ2`. -/
theorem cellsOf_flipY {k : ℕ} {g : Grid} (hg : g.WF) {X : Fin (k + 2) → ℝ × ℝ}
    {f : Fin k → ℕ} (hf : CellsOf g X f) : CellsOf g (flipY X) fun t => rho2 g.ny (f t) := by
  intro t
  refine ⟨rho2_lt hg.ny_pos (hf t).1, ?_⟩
  rw [cellBox_rho2 hg]
  exact inBox_flipY (hf t).2

/-! ### A canonical `V₄` image -/

theorem image_image_eq {C : Finset ℕ} {f g h : ℕ → ℕ} (H : ∀ c ∈ C, g (f c) = h c) :
    (C.image f).image g = C.image h := by
  rw [Finset.image_image]
  exact Finset.image_congr fun c hc => H c (Finset.mem_coe.1 hc)

theorem image_image_self {C : Finset ℕ} {f g : ℕ → ℕ} (H : ∀ c ∈ C, g (f c) = c) :
    (C.image f).image g = C := by
  rw [image_image_eq (h := id) H, Finset.image_id]

/-- For a set `C` of cell ids in range, one of `C`, `ρ1(C)`, `ρ2(C)`, `ρ3(C)` passes the
full-orbit `min_lex` test (the `LexLt`-least set of the orbit does). -/
theorem exists_v4_minLex {ny : ℕ} (hny : 0 < ny) (C : Finset ℕ) (hC : ∀ c ∈ C, c < 4 * ny) :
    MinLex (rhoList ny) C ∨ MinLex (rhoList ny) (C.image (rho1 ny)) ∨
      MinLex (rhoList ny) (C.image (rho2 ny)) ∨ MinLex (rhoList ny) (C.image (rho3 ny)) := by
  have hclosed : ∀ D ∈ [C, C.image (rho1 ny), C.image (rho2 ny), C.image (rho3 ny)],
      ∀ ρ ∈ rhoList ny,
        D.image ρ ∈ [C, C.image (rho1 ny), C.image (rho2 ny), C.image (rho3 ny)] := by
    intro D hD ρ hρ
    simp only [rhoList, List.mem_cons, List.not_mem_nil, or_false] at hD hρ ⊢
    rcases hD with rfl | rfl | rfl | rfl <;> rcases hρ with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (image_image_self fun c hc => rho1_rho1 hny (hC c hc))
    · exact Or.inr (Or.inr (Or.inr (image_image_eq fun c _ => rho2_rho1 hny)))
    · exact Or.inr (Or.inr (Or.inl (image_image_eq fun c hc => rho3_rho1 hny (hC c hc))))
    · exact Or.inr (Or.inr (Or.inr (image_image_eq fun c _ => rfl)))
    · exact Or.inl (image_image_self fun c _ => rho2_rho2 hny)
    · exact Or.inr (Or.inl (image_image_eq fun c _ => rho3_rho2 hny))
    · exact Or.inr (Or.inr (Or.inl (image_image_eq fun c hc => rho1_rho3 hny (hC c hc))))
    · exact Or.inr (Or.inl (image_image_eq fun c _ => rho2_rho3 hny))
    · exact Or.inl (image_image_self fun c hc => rho3_rho3 hny (hC c hc))
  obtain ⟨D, hD, hmin⟩ := exists_minLex_of_closed (rhoList ny) _ (List.cons_ne_nil _ _) hclosed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact Or.inl hmin
  · exact Or.inr (Or.inl hmin)
  · exact Or.inr (Or.inr (Or.inl hmin))
  · exact Or.inr (Or.inr (Or.inr hmin))

/-! ### Sorting the free points by cell id -/

/-- An injective cell assignment can be sorted: after a relabelling of the free points the
cells form a strictly increasing list. -/
theorem exists_sorted_relabel {k : ℕ} {g : Grid} {X : Fin (k + 2) → ℝ × ℝ} {f : Fin k → ℕ}
    (hf : CellsOf g X f) (hinj : Function.Injective f) :
    ∃ (π : Equiv.Perm (Fin (k + 2))) (C : List ℕ), π 0 = 0 ∧ π 1 = 1 ∧ C.length = k ∧
      C.Pairwise (· < ·) ∧ C.toFinset = Finset.univ.image f ∧
      ∀ t : Fin k, InBox (cellBox g (C.getD t.val 0)) ((X ∘ π) (freeIdx t)) := by
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  refine ⟨liftPerm (Tuple.sort f), List.ofFn (f ∘ Tuple.sort f), liftPerm_zero _, liftPerm_one _,
    List.length_ofFn, ?_, ?_, ?_⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact lt_of_le_of_ne (hmono hij.le) fun h => hij.ne ((Tuple.sort f).injective (hinj h))
  · ext c
    rw [List.mem_toFinset, List.mem_ofFn, Finset.mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Tuple.sort f t, Finset.mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩
      exact ⟨(Tuple.sort f).symm u, by simp⟩
  · intro t
    have hlen : t.val < (List.ofFn (f ∘ Tuple.sort f)).length := by
      rw [List.length_ofFn]
      exact t.isLt
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]
    show InBox (cellBox g (f (Tuple.sort f t))) (X (liftPerm (Tuple.sort f) (freeIdx t)))
    rw [liftPerm_freeIdx]
    exact (hf _).2

/-! ### Root cells, root boxes and the root cover -/

/-- `RootCells g k C`: `C` is a strictly increasing list of `k` valid, pairwise compatible cell
ids that passes the full-orbit `min_lex` test for the `V₄` maps `ρ1`, `ρ2`, `ρ3`. -/
structure RootCells (g : Grid) (k : ℕ) (C : List ℕ) : Prop where
  length : C.length = k
  sorted : C.Pairwise (· < ·)
  valid : ∀ c ∈ C, ValidCell g c
  compat : C.Pairwise (CellCompat g)
  canon : MinLex (rhoList g.ny) C.toFinset

/-- The root box of a cell list: the two anchor point-boxes and, for the free point number `t`
(index `t + 2`), the box of the cell `C[t]`. -/
def rootBox (g : Grid) {k : ℕ} (C : List ℕ) (i : Fin (k + 2)) : IntBox :=
  if i.val = 0 then IntBox.point 0 0
  else if i.val = 1 then IntBox.point g.U 0
  else cellBox g (C.getD (i.val - 2) 0)

theorem rootBox_zero (g : Grid) {k : ℕ} (C : List ℕ) :
    rootBox g C (0 : Fin (k + 2)) = IntBox.point 0 0 := by
  simp [rootBox]

theorem rootBox_one (g : Grid) {k : ℕ} (C : List ℕ) :
    rootBox g C (1 : Fin (k + 2)) = IntBox.point g.U 0 := by
  simp [rootBox]

theorem rootBox_freeIdx (g : Grid) {k : ℕ} (C : List ℕ) (t : Fin k) :
    rootBox g C (freeIdx t) = cellBox g (C.getD t.val 0) := by
  simp [rootBox, freeIdx]

/-- In a strictly increasing list, a relation that holds pairwise holds for every increasing
pair of members. -/
theorem pairwise_lt_forall {R : ℕ → ℕ → Prop} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a < b → R a b
  | [], _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, hs, hR, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at hs hR
    rcases List.mem_cons.1 ha with hax | hal
    · rcases List.mem_cons.1 hb with hbx | hbl
      · exact absurd hab (by rw [hax, hbx]; exact lt_irrefl _)
      · exact hax ▸ hR.1 b hbl
    · rcases List.mem_cons.1 hb with hbx | hbl
      · exact absurd (hbx ▸ hs.1 a hal) (lt_asymm hab)
      · exact pairwise_lt_forall hs.2 hR.2 a hal b hbl hab

/-- **Root cover** (real-number half of the `V₄` root cover). Let the grid be well formed with
`DX² + DY² < L` and let `X` be admissible with `L ≤ s`. Then `X` is `GridEquiv` (a `V₄` image
followed by a relabelling of the free points) to an admissible `X'` whose anchors are in the
anchor point-boxes and whose free points `2 … k+1` lie in the cells of a list `C` with
`RootCells g k C`. -/
theorem root_cover {k : ℕ} {g : Grid} (hg : g.WF) (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L) {s : ℝ}
    (hs : (g.L : ℝ) ≤ s) {X : Fin (k + 2) → ℝ × ℝ} (hX : Admissible g.U s X) :
    ∃ (X' : Fin (k + 2) → ℝ × ℝ) (C : List ℕ), GridEquiv X X' ∧ Admissible g.U s X' ∧
      RootCells g k C ∧ InBoxes (rootBox g C) X' := by
  -- a `V₄` image with a canonical cell set
  obtain ⟨X1, f1, hge1, hX1, hf1, hcanon⟩ : ∃ (X1 : Fin (k + 2) → ℝ × ℝ) (f1 : Fin k → ℕ),
      GridEquiv X X1 ∧ Admissible g.U s X1 ∧ CellsOf g X1 f1 ∧
        MinLex (rhoList g.ny) (Finset.univ.image f1) := by
    have hf0 := cellsOf_cellOf hg hX
    have hC0 : ∀ c ∈ Finset.univ.image (fun t : Fin k => cellOf g (X (freeIdx t))),
        c < 4 * g.ny := by
      intro c hc
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hc
      exact (hf0 t).1
    rcases exists_v4_minLex hg.ny_pos _ hC0 with h | h | h | h
    · exact ⟨X, _, GridEquiv.refl X, hX, hf0, h⟩
    · refine ⟨flipX g.U X, _, gridEquiv_flipX g.U X, hX.flipX, cellsOf_flipX hg hf0, ?_⟩
      rw [Finset.image_image] at h
      exact h
    · refine ⟨flipY X, _, gridEquiv_flipY X, hX.flipY, cellsOf_flipY hg hf0, ?_⟩
      rw [Finset.image_image] at h
      exact h
    · refine ⟨flipX g.U (flipY X), _, (gridEquiv_flipY X).trans (gridEquiv_flipX g.U _),
        hX.flipY.flipX, cellsOf_flipX hg (cellsOf_flipY hg hf0), ?_⟩
      rw [Finset.image_image] at h
      exact h
  -- sort the free points by cell id
  have hinj := hf1.injective hdiag hX1 hs
  obtain ⟨π, C, hπ0, hπ1, hlen, hsorted, hset, hin⟩ := exists_sorted_relabel hf1 hinj
  have hX' : Admissible g.U s (X1 ∘ π) := hX1.relabel π hπ0 hπ1
  have hmem : ∀ c ∈ C, ∃ t, f1 t = c := by
    intro c hc
    have : c ∈ Finset.univ.image f1 := hset ▸ List.mem_toFinset.2 hc
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 this
    exact ⟨t, ht⟩
  refine ⟨X1 ∘ π, C, hge1.trans (gridEquiv_relabel X1 π), hX', ⟨hlen, hsorted, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨t, rfl⟩ := hmem c hc
    exact hf1.valid hX1 hs t
  · refine hsorted.imp_of_mem ?_
    intro a b ha hb hab
    obtain ⟨t, rfl⟩ := hmem a ha
    obtain ⟨u, rfl⟩ := hmem b hb
    exact hf1.compat hX1 hs fun htu => hab.ne (by rw [htu])
  · rw [hset]
    exact hcanon
  · intro i
    by_cases h0 : i = 0
    · rw [h0, rootBox_zero]
      exact inBox_anchor0 hX'
    · by_cases h1 : i = 1
      · rw [h1, rootBox_one]
        exact inBox_anchor1 hX'
      · obtain ⟨t, rfl⟩ := exists_freeIdx h0 h1
        rw [rootBox_freeIdx]
        exact hin t

/-! ### From closed root boxes to the covering hypothesis -/

/-- **Bridging contract, cell-id form.** If the root box of every `RootCells g k C` is
`BoxClosed`, then the covering hypothesis of `global_soundness_of_boxCover` holds. -/
theorem boxCover_of_rootCells {k : ℕ} {g : Grid} (hg : g.WF)
    (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L) {z : ℝ} (S : Fin (k + 2) → ℝ × ℝ)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z)
    (hclosed : ∀ C : List ℕ, RootCells g k C → BoxClosed g.U z S (rootBox g C)) :
    ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (g.U : ℝ) ^ 2 / z ≤ s → Admissible g.U s X →
      ∃ X', GridEquiv X X' ∧ Admissible g.U s X' ∧
        ∃ B : Fin (k + 2) → IntBox, InBoxes B X' ∧ BoxClosed g.U z S B := by
  intro s X hs hX
  obtain ⟨X', C, hge, hX', hC, hin⟩ := root_cover hg hdiag (hL.trans hs) hX
  exact ⟨X', hge, hX', rootBox g C, hin, hclosed C hC⟩

/-- **Non-vacuity.** If a candidate `S` with all squared distances in `[1, z]` exists and
`L ≤ U² / z`, then some list satisfies `RootCells g k` (the cells of a normalized minimiser), so
the hypothesis of `boxCover_of_rootCells` is never vacuous. -/
theorem exists_rootCells {k : ℕ} {g : Grid} (hg : g.WF) (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L)
    {z : ℝ} (hz : 0 < z) (S : Fin (k + 2) → ℝ × ℝ)
    (hS1 : ∀ i j, i ≠ j → 1 ≤ distSq (S i) (S j)) (hS2 : ∀ i j, distSq (S i) (S j) ≤ z)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) : ∃ C : List ℕ, RootCells g k C := by
  obtain ⟨-, hSmem, hSdiam⟩ := candidateSet_mem hS1 hS2
  have hDle : Erdos103.minDiam (k + 2) ≤ Real.sqrt z :=
    (Erdos103.minDiam_le_of_mem hSmem).trans hSdiam
  have hD : 0 < Erdos103.minDiam (k + 2) := by linarith [one_le_minDiam k]
  have hD2le : Erdos103.minDiam (k + 2) ^ 2 ≤ z := by
    have := pow_le_pow_left₀ hD.le hDle 2
    rwa [Real.sq_sqrt hz.le] at this
  have hUR : (0 : ℝ) < (g.U : ℝ) := by exact_mod_cast hg.U_pos
  have hcz : (g.U : ℝ) ^ 2 / z ≤ (g.U : ℝ) ^ 2 / Erdos103.minDiam (k + 2) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hD2le
  obtain ⟨A, hA⟩ := Erdos103.exists_isMinimiser (k + 2)
  obtain ⟨X, -, hX⟩ := exists_normalized_frame hg.U_pos hA
  obtain ⟨-, C, -, -, hC, -⟩ := root_cover hg hdiag (hL.trans hcz) hX
  exact ⟨C, hC⟩

/-- The `V₄` maps induced on pool indices (`g_1, g_2, g_3` in `ISA.md`). -/
def poolMaps (g : Grid) : List (ℕ → ℕ) := (rhoList g.ny).map (poolMap g)

/-- Each induced map `g_t` sends pool indices in range to pool indices in range. -/
theorem poolMaps_lt {g : Grid} (hg : g.WF) {g' : ℕ → ℕ} (hg' : g' ∈ poolMaps g) {v : ℕ}
    (hv : v < (pool g).length) : g' v < (pool g).length := by
  unfold poolMaps at hg'
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hg'
  exact poolIdx_lt (validCell_of_mem_rhoList hg hρ (validCell_poolCell hv))

/-- Each induced map `g_t` is injective on the pool indices in range (the hypothesis of
`symPruned_full_iff` for sets of pool indices). -/
theorem poolMaps_injOn {g : Grid} (hg : g.WF) {g' : ℕ → ℕ} (hg' : g' ∈ poolMaps g) :
    Set.InjOn g' ↑(Finset.range (pool g).length) := by
  unfold poolMaps at hg'
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hg'
  intro a ha b hb hab
  have ha' : a < (pool g).length := Finset.mem_range.1 (Finset.mem_coe.1 ha)
  have hb' : b < (pool g).length := Finset.mem_range.1 (Finset.mem_coe.1 hb)
  have hva := validCell_of_mem_rhoList hg hρ (validCell_poolCell ha')
  have hvb := validCell_of_mem_rhoList hg hρ (validCell_poolCell hb')
  have h1 : ρ (poolCell g a) = ρ (poolCell g b) := by
    rw [← poolCell_poolIdx hva, ← poolCell_poolIdx hvb]
    exact congrArg (poolCell g) hab
  exact poolCell_injOn ha' hb'
    (inj_of_mem_rhoList hg.ny_pos hρ (validCell_poolCell ha').lt (validCell_poolCell hb').lt h1)

/-- Every `RootCells` list is found by the pruned search on pool indices: its set `P` of pool
indices is a state of `Visit` at depth `k`, and the cells of `P` are the members of `C`. -/
theorem RootCells.visit {k : ℕ} {g : Grid} (hg : g.WF) {C : List ℕ} (hC : RootCells g k C) :
    ∃ P avail : Finset ℕ,
      Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail ∧
        P.card = k ∧ P.image (poolCell g) = C.toFinset := by
  have hvalid : ∀ c ∈ C.toFinset, ValidCell g c := fun c hc => hC.valid c (List.mem_toFinset.1 hc)
  have himg : (C.toFinset.image (poolIdx g)).image (poolCell g) = C.toFinset :=
    image_image_self fun c hc => poolCell_poolIdx (hvalid c hc)
  have hsub : C.toFinset.image (poolIdx g) ⊆ Finset.range (pool g).length := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_range.2 (poolIdx_lt (hvalid c hc))
  have hcard : (C.toFinset.image (poolIdx g)).card = k := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hC.sorted.nodup, hC.length]
    intro a ha b hb hab
    rw [← poolCell_poolIdx (hvalid a ha), ← poolCell_poolIdx (hvalid b hb), hab]
  have hclique : ∀ a ∈ C.toFinset.image (poolIdx g), ∀ b ∈ C.toFinset.image (poolIdx g),
      a < b → PoolCompat g a b := by
    intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hb
    unfold PoolCompat
    rw [poolCell_poolIdx (hvalid c hc), poolCell_poolIdx (hvalid c' hc')]
    rcases Nat.lt_trichotomy c c' with h | h | h
    · exact pairwise_lt_forall hC.sorted hC.compat c (List.mem_toFinset.1 hc) c'
        (List.mem_toFinset.1 hc') h
    · exact absurd (h ▸ hab) (lt_irrefl _)
    · exact (pairwise_lt_forall hC.sorted hC.compat c' (List.mem_toFinset.1 hc') c
        (List.mem_toFinset.1 hc) h).symm
  have hφ : ∀ x ∈ Finset.range (pool g).length, ∀ y ∈ Finset.range (pool g).length, x < y →
      poolCell g x < poolCell g y :=
    fun x _ y hy hxy => poolCell_lt_poolCell (Finset.mem_range.1 hy) hxy
  have hrel1 : ∀ ρ ∈ rhoList g.ny, (∀ x ∈ Finset.range (pool g).length,
      poolMap g ρ x ∈ Finset.range (pool g).length) ∧
        ∀ x ∈ Finset.range (pool g).length, ρ (poolCell g x) = poolCell g (poolMap g ρ x) := by
    intro ρ hρ
    have hv : ∀ x ∈ Finset.range (pool g).length, ValidCell g (ρ (poolCell g x)) :=
      fun x hx => validCell_of_mem_rhoList hg hρ (validCell_poolCell (Finset.mem_range.1 hx))
    exact ⟨fun x hx => Finset.mem_range.2 (poolIdx_lt (hv x hx)),
      fun x hx => (poolCell_poolIdx (hv x hx)).symm⟩
  have hrel : List.Forall₂ (fun g' ρ => (∀ x ∈ Finset.range (pool g).length,
      g' x ∈ Finset.range (pool g).length) ∧
        ∀ x ∈ Finset.range (pool g).length, ρ (poolCell g x) = poolCell g (g' x))
      (poolMaps g) (rhoList g.ny) := by
    unfold poolMaps
    rw [List.forall₂_map_left_iff]
    exact List.forall₂_same.2 hrel1
  have hcanon : MinLex (poolMaps g) (C.toFinset.image (poolIdx g)) := by
    rw [← minLex_image_iff hφ hrel hsub, himg]
    exact hC.canon
  obtain ⟨avail, hvis⟩ := visit_complete_full hsub hcard hclique hcanon
  exact ⟨_, avail, hvis, hcard, himg⟩

/-- **Bridging contract, search form.** Suppose that for every state `(P, avail)` of the pruned
search `Visit` on pool indices with `|P| = k`, the root box of the increasing list `C` of the
cells of `P` is `BoxClosed`. Then the covering hypothesis of `global_soundness_of_boxCover`
holds. -/
theorem boxCover_of_visit {k : ℕ} {g : Grid} (hg : g.WF) (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L)
    {z : ℝ} (S : Fin (k + 2) → ℝ × ℝ) (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z)
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail → P.card = k →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell g) →
          BoxClosed g.U z S (rootBox g C)) :
    ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (g.U : ℝ) ^ 2 / z ≤ s → Admissible g.U s X →
      ∃ X', GridEquiv X X' ∧ Admissible g.U s X' ∧
        ∃ B : Fin (k + 2) → IntBox, InBoxes B X' ∧ BoxClosed g.U z S B :=
  boxCover_of_rootCells hg hdiag S hL fun C hC => by
    obtain ⟨P, avail, hvis, hcard, himg⟩ := hC.visit hg
    exact hclosed P avail hvis hcard C hC.sorted himg.symm

end N101213Core
