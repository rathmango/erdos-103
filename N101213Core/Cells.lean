module

public import N101213Core.Global
public import Mathlib.Data.List.GetD

/-!
# `n = 10, 12, 13` core (M3b): root cells, compatibility, the pool and the `V₄` maps

Integer side of the root layer (`gen_n10_12_13/ISA.md`, Section 2), generic in the grid
parameters. Coordinates are **unshifted and signed**, as in `IntBox`; the shift `S = 2U` of the
VM is a translation and `gap1`/`reach1` are translation invariant (`gap1_add_right`,
`reach1_add_right`).

* `Grid` — the parameters `U`, `ny`, `L` (`nx = 4` is fixed); `Grid.DX = U / 4`,
  `Grid.DY = 7U / (4·ny)`, `Grid.YMAX = 7U / 8`; `Grid.WF` — positivity and the three
  divisibility hypotheses.
* `cellBox g c` — the closed box of the cell with id `c = ny·ix + iy`.
* `BoxCompat U L P Q` — `gap² ≤ U²` and `reach² ≥ L`; `CellCompat`, `ValidCell`, `pool`.
* `poolCell`, `poolIdx`, `poolMap`, `PoolCompat` — the pool-index view used by the search.
* `rho1`, `rho2`, `rho3` — the `V₄` maps on cell ids; `cellBox_rho1`, `cellBox_rho2` identify
  them with the box flips; `ValidCell.rho1/2/3` and `cellCompat_rho1/2/3` — they preserve
  validity and compatibility.
* `gap1_natCast`, `reach1_natCast` — the truncated natural-number formulas of the VM.
-/

@[expose] public section

namespace N101213Core

/-! ### Grid parameters -/

/-- Grid parameters of the root layer: the diameter unit `U`, the number `ny` of cell rows
(the number of columns is `nx = 4`) and the integer cutoff `L`. -/
structure Grid where
  /-- The diameter in grid units. -/
  U : Int
  /-- The number of cell rows. -/
  ny : ℕ
  /-- The integer cutoff for squared distances. -/
  L : Int

/-- Cell width `DX = U / 4`. -/
def Grid.DX (g : Grid) : Int := g.U / 4

/-- Cell height `DY = 7U / (4·ny)`. -/
def Grid.DY (g : Grid) : Int := 7 * g.U / (4 * (g.ny : Int))

/-- Half height of the grid, `YMAX = 7U / 8`. -/
def Grid.YMAX (g : Grid) : Int := 7 * g.U / 8

/-- Positivity and divisibility hypotheses on the grid parameters. -/
structure Grid.WF (g : Grid) : Prop where
  U_pos : 0 < g.U
  ny_pos : 0 < g.ny
  dvd_DX : 4 ∣ g.U
  dvd_DY : 4 * (g.ny : Int) ∣ 7 * g.U
  dvd_YMAX : 8 ∣ 7 * g.U

theorem Grid.WF.four_DX {g : Grid} (h : g.WF) : 4 * g.DX = g.U :=
  Int.mul_ediv_cancel' h.dvd_DX

theorem Grid.WF.ny_DY {g : Grid} (h : g.WF) : 4 * (g.ny : Int) * g.DY = 7 * g.U :=
  Int.mul_ediv_cancel' h.dvd_DY

theorem Grid.WF.eight_YMAX {g : Grid} (h : g.WF) : 8 * g.YMAX = 7 * g.U :=
  Int.mul_ediv_cancel' h.dvd_YMAX

/-- The `ny` rows fill `[-YMAX, YMAX]` exactly. -/
theorem Grid.WF.two_YMAX {g : Grid} (h : g.WF) : 2 * g.YMAX = (g.ny : Int) * g.DY := by
  have h1 := h.ny_DY
  have h2 := h.eight_YMAX
  have h3 : 4 * (g.ny : Int) * g.DY = 4 * ((g.ny : Int) * g.DY) := by ring
  omega

theorem Grid.WF.DX_pos {g : Grid} (h : g.WF) : 0 < g.DX := by
  have h1 := h.four_DX
  have h2 := h.U_pos
  omega

theorem Grid.WF.YMAX_pos {g : Grid} (h : g.WF) : 0 < g.YMAX := by
  have h1 := h.eight_YMAX
  have h2 := h.U_pos
  omega

theorem Grid.WF.DY_pos {g : Grid} (h : g.WF) : 0 < g.DY := by
  have h1 := h.two_YMAX
  have h2 := h.YMAX_pos
  have h3 : (0 : Int) < (g.ny : Int) := by exact_mod_cast h.ny_pos
  by_contra hle
  push Not at hle
  have h4 : (g.ny : Int) * g.DY ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3.le hle
  omega

/-! ### Cells -/

/-- The id of the cell in column `ix` and row `iy`. -/
def cellId (ny ix iy : ℕ) : ℕ := ny * ix + iy

theorem cellId_div {ny ix iy : ℕ} (hiy : iy < ny) : cellId ny ix iy / ny = ix := by
  unfold cellId
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hiy), Nat.div_eq_of_lt hiy, Nat.add_zero]

theorem cellId_mod {ny ix iy : ℕ} (hiy : iy < ny) : cellId ny ix iy % ny = iy := by
  unfold cellId
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hiy]

theorem cellId_lt {ny ix iy : ℕ} (hix : ix < 4) (hiy : iy < ny) : cellId ny ix iy < 4 * ny := by
  unfold cellId
  have h1 : ny * ix ≤ ny * 3 := Nat.mul_le_mul_left ny (by omega)
  omega

theorem cellId_div_mod (ny c : ℕ) : cellId ny (c / ny) (c % ny) = c := Nat.div_add_mod c ny

theorem div_lt_four {ny c : ℕ} (hc : c < 4 * ny) : c / ny < 4 :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hc)

/-- The closed box of the cell with id `c` (column `c / ny`, row `c % ny`):
`[ix·DX, (ix+1)·DX] × [-YMAX + iy·DY, -YMAX + (iy+1)·DY]`, unshifted. -/
def cellBox (g : Grid) (c : ℕ) : IntBox :=
  ⟨((c / g.ny : ℕ) : Int) * g.DX, (((c / g.ny : ℕ) : Int) + 1) * g.DX,
    -g.YMAX + ((c % g.ny : ℕ) : Int) * g.DY, -g.YMAX + (((c % g.ny : ℕ) : Int) + 1) * g.DY⟩

theorem cellBox_cellId (g : Grid) {ix iy : ℕ} (hiy : iy < g.ny) :
    cellBox g (cellId g.ny ix iy) =
      ⟨(ix : Int) * g.DX, ((ix : Int) + 1) * g.DX,
        -g.YMAX + (iy : Int) * g.DY, -g.YMAX + ((iy : Int) + 1) * g.DY⟩ := by
  unfold cellBox
  rw [cellId_div hiy, cellId_mod hiy]

/-! ### Symmetry and invariance of gap and reach -/

theorem gap1_comm (a0 a1 b0 b1 : Int) : gap1 a0 a1 b0 b1 = gap1 b0 b1 a0 a1 := by
  unfold gap1
  rw [max_comm (a0 - b1)]

theorem reach1_comm (a0 a1 b0 b1 : Int) : reach1 a0 a1 b0 b1 = reach1 b0 b1 a0 a1 := by
  unfold reach1
  rw [max_comm]

theorem gap1_sub_left (U a0 a1 b0 b1 : Int) :
    gap1 (U - a1) (U - a0) (U - b1) (U - b0) = gap1 a0 a1 b0 b1 := by
  unfold gap1
  rw [show U - a1 - (U - b0) = b0 - a1 by ring, show U - b1 - (U - a0) = a0 - b1 by ring,
    max_comm (b0 - a1)]

theorem reach1_sub_left (U a0 a1 b0 b1 : Int) :
    reach1 (U - a1) (U - a0) (U - b1) (U - b0) = reach1 a0 a1 b0 b1 := by
  unfold reach1
  rw [show U - a0 - (U - b1) = b1 - a0 by ring, show U - b0 - (U - a1) = a1 - b0 by ring,
    max_comm]

theorem gap1_neg (a0 a1 b0 b1 : Int) : gap1 (-a1) (-a0) (-b1) (-b0) = gap1 a0 a1 b0 b1 := by
  have h := gap1_sub_left 0 a0 a1 b0 b1
  simpa using h

theorem reach1_neg (a0 a1 b0 b1 : Int) :
    reach1 (-a1) (-a0) (-b1) (-b0) = reach1 a0 a1 b0 b1 := by
  have h := reach1_sub_left 0 a0 a1 b0 b1
  simpa using h

/-- Translation invariance of the gap (the VM stores `v + S`). -/
theorem gap1_add_right (S a0 a1 b0 b1 : Int) :
    gap1 (a0 + S) (a1 + S) (b0 + S) (b1 + S) = gap1 a0 a1 b0 b1 := by
  unfold gap1
  rw [show a0 + S - (b1 + S) = a0 - b1 by ring, show b0 + S - (a1 + S) = b0 - a1 by ring]

/-- Translation invariance of the reach. -/
theorem reach1_add_right (S a0 a1 b0 b1 : Int) :
    reach1 (a0 + S) (a1 + S) (b0 + S) (b1 + S) = reach1 a0 a1 b0 b1 := by
  unfold reach1
  rw [show a1 + S - (b0 + S) = a1 - b0 by ring, show b1 + S - (a0 + S) = b1 - a0 by ring]

/-- The VM's gap of two natural intervals, `max(a ∸ d, c ∸ b)` with truncated subtraction,
is `gap1`. -/
theorem gap1_natCast (a b c d : ℕ) :
    gap1 (a : Int) (b : Int) (c : Int) (d : Int) = ((max (a - d) (c - b) : ℕ) : Int) := by
  unfold gap1
  omega

/-- The VM's reach of two non-empty natural intervals, `max(b ∸ c, d ∸ a)` with truncated
subtraction, is `reach1`. -/
theorem reach1_natCast {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    reach1 (a : Int) (b : Int) (c : Int) (d : Int) = ((max (b - c) (d - a) : ℕ) : Int) := by
  unfold reach1
  omega

theorem gapSq_comm (P Q : IntBox) : gapSq P Q = gapSq Q P := by
  unfold gapSq
  rw [gap1_comm P.xLo, gap1_comm P.yLo]

theorem reachSq_comm (P Q : IntBox) : reachSq P Q = reachSq Q P := by
  unfold reachSq
  rw [reach1_comm P.xLo, reach1_comm P.yLo]

theorem gapSq_flipX (U : Int) (P Q : IntBox) : gapSq (P.flipX U) (Q.flipX U) = gapSq P Q := by
  unfold gapSq IntBox.flipX
  rw [gap1_sub_left]

theorem reachSq_flipX (U : Int) (P Q : IntBox) :
    reachSq (P.flipX U) (Q.flipX U) = reachSq P Q := by
  unfold reachSq IntBox.flipX
  rw [reach1_sub_left]

theorem gapSq_flipY (P Q : IntBox) : gapSq P.flipY Q.flipY = gapSq P Q := by
  unfold gapSq IntBox.flipY
  rw [gap1_neg]

theorem reachSq_flipY (P Q : IntBox) : reachSq P.flipY Q.flipY = reachSq P Q := by
  unfold reachSq IntBox.flipY
  rw [reach1_neg]

/-! ### Compatibility -/

/-- Two boxes are **compatible** iff `gap_x² + gap_y² ≤ U²` and `reach_x² + reach_y² ≥ L`. -/
def BoxCompat (U L : Int) (P Q : IntBox) : Prop :=
  gapSq P Q ≤ U ^ 2 ∧ L ≤ reachSq P Q

instance (U L : Int) (P Q : IntBox) : Decidable (BoxCompat U L P Q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem BoxCompat.symm {U L : Int} {P Q : IntBox} (h : BoxCompat U L P Q) :
    BoxCompat U L Q P := by
  unfold BoxCompat at h ⊢
  rwa [gapSq_comm Q P, reachSq_comm Q P]

theorem boxCompat_flipX {U L : Int} (V : Int) (P Q : IntBox) :
    BoxCompat U L (P.flipX V) (Q.flipX V) ↔ BoxCompat U L P Q := by
  unfold BoxCompat
  rw [gapSq_flipX, reachSq_flipX]

theorem boxCompat_flipY {U L : Int} (P Q : IntBox) :
    BoxCompat U L P.flipY Q.flipY ↔ BoxCompat U L P Q := by
  unfold BoxCompat
  rw [gapSq_flipY, reachSq_flipY]

/-- Two cells are compatible iff their boxes are. -/
def CellCompat (g : Grid) (a b : ℕ) : Prop :=
  BoxCompat g.U g.L (cellBox g a) (cellBox g b)

instance (g : Grid) : DecidableRel (CellCompat g) :=
  fun a b => inferInstanceAs (Decidable (BoxCompat g.U g.L (cellBox g a) (cellBox g b)))

theorem CellCompat.symm {g : Grid} {a b : ℕ} (h : CellCompat g a b) : CellCompat g b a :=
  BoxCompat.symm h

/-- A cell is **valid** iff its id is in range and its box is compatible with both anchor
point-boxes `{(0, 0)}` and `{(U, 0)}`. -/
def ValidCell (g : Grid) (c : ℕ) : Prop :=
  c < 4 * g.ny ∧ BoxCompat g.U g.L (cellBox g c) (IntBox.point 0 0) ∧
    BoxCompat g.U g.L (cellBox g c) (IntBox.point g.U 0)

instance (g : Grid) : DecidablePred (ValidCell g) :=
  fun c => inferInstanceAs (Decidable (c < 4 * g.ny ∧
    BoxCompat g.U g.L (cellBox g c) (IntBox.point 0 0) ∧
      BoxCompat g.U g.L (cellBox g c) (IntBox.point g.U 0)))

theorem ValidCell.lt {g : Grid} {c : ℕ} (h : ValidCell g c) : c < 4 * g.ny := h.1

/-- The **pool**: the list of valid cells in increasing id. -/
def pool (g : Grid) : List ℕ :=
  (List.range (4 * g.ny)).filter fun c => decide (ValidCell g c)

theorem mem_pool {g : Grid} {c : ℕ} : c ∈ pool g ↔ ValidCell g c := by
  unfold pool
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem pool_pairwise (g : Grid) : (pool g).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- The cell id at pool index `v`. -/
def poolCell (g : Grid) (v : ℕ) : ℕ := (pool g).getD v 0

/-- The pool index of the cell `c`. -/
def poolIdx (g : Grid) (c : ℕ) : ℕ := (pool g).idxOf c

/-- The map induced on pool indices by a map `ρ` of cell ids (`g_t` in `ISA.md`). -/
def poolMap (g : Grid) (ρ : ℕ → ℕ) (v : ℕ) : ℕ := poolIdx g (ρ (poolCell g v))

/-- Compatibility of two pool indices. -/
def PoolCompat (g : Grid) (v w : ℕ) : Prop := CellCompat g (poolCell g v) (poolCell g w)

instance (g : Grid) : DecidableRel (PoolCompat g) :=
  fun v w => inferInstanceAs (Decidable (CellCompat g (poolCell g v) (poolCell g w)))

theorem poolIdx_lt {g : Grid} {c : ℕ} (hc : ValidCell g c) : poolIdx g c < (pool g).length :=
  List.idxOf_lt_length_of_mem (mem_pool.2 hc)

theorem poolCell_poolIdx {g : Grid} {c : ℕ} (hc : ValidCell g c) :
    poolCell g (poolIdx g c) = c := by
  have hlt : (pool g).idxOf c < (pool g).length := poolIdx_lt hc
  unfold poolCell poolIdx
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

theorem validCell_poolCell {g : Grid} {v : ℕ} (hv : v < (pool g).length) :
    ValidCell g (poolCell g v) := by
  unfold poolCell
  rw [List.getD_eq_getElem _ _ hv]
  exact mem_pool.1 (List.getElem_mem hv)

/-- Pool index `↦` cell id is strictly increasing. -/
theorem poolCell_lt_poolCell {g : Grid} {v w : ℕ} (hw : w < (pool g).length) (hvw : v < w) :
    poolCell g v < poolCell g w := by
  unfold poolCell
  rw [List.getD_eq_getElem _ _ (hvw.trans hw), List.getD_eq_getElem _ _ hw]
  exact List.pairwise_iff_getElem.1 (pool_pairwise g) v w (hvw.trans hw) hw hvw

/-- Pool index `↦` cell id is injective on the pool indices in range. -/
theorem poolCell_injOn {g : Grid} {v w : ℕ} (hv : v < (pool g).length)
    (hw : w < (pool g).length) (h : poolCell g v = poolCell g w) : v = w := by
  rcases Nat.lt_trichotomy v w with hlt | heq | hgt
  · exact absurd h (poolCell_lt_poolCell hw hlt).ne
  · exact heq
  · exact absurd h (poolCell_lt_poolCell hv hgt).ne'

/-! ### The `V₄` maps on cell ids -/

/-- `ρ1(ix, iy) = (3 - ix, iy)`: the cell-id form of `x ↦ U - x`. -/
def rho1 (ny c : ℕ) : ℕ := cellId ny (3 - c / ny) (c % ny)

/-- `ρ2(ix, iy) = (ix, ny - 1 - iy)`: the cell-id form of `y ↦ -y`. -/
def rho2 (ny c : ℕ) : ℕ := cellId ny (c / ny) (ny - 1 - c % ny)

/-- `ρ3 = ρ1 ∘ ρ2`. -/
def rho3 (ny c : ℕ) : ℕ := rho1 ny (rho2 ny c)

/-- The three non-trivial `V₄` maps. -/
def rhoList (ny : ℕ) : List (ℕ → ℕ) := [rho1 ny, rho2 ny, rho3 ny]

section Rho

variable {ny c : ℕ}

theorem rho1_div (hny : 0 < ny) : rho1 ny c / ny = 3 - c / ny :=
  cellId_div (Nat.mod_lt c hny)

theorem rho1_mod (hny : 0 < ny) : rho1 ny c % ny = c % ny :=
  cellId_mod (Nat.mod_lt c hny)

theorem rho1_lt (hny : 0 < ny) : rho1 ny c < 4 * ny :=
  cellId_lt (Nat.lt_of_le_of_lt (Nat.sub_le 3 _) (by decide)) (Nat.mod_lt c hny)

theorem rho2_div (hny : 0 < ny) : rho2 ny c / ny = c / ny :=
  cellId_div (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hny Nat.one_pos))

theorem rho2_mod (hny : 0 < ny) : rho2 ny c % ny = ny - 1 - c % ny :=
  cellId_mod (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hny Nat.one_pos))

theorem rho2_lt (hny : 0 < ny) (hc : c < 4 * ny) : rho2 ny c < 4 * ny :=
  cellId_lt (div_lt_four hc) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hny Nat.one_pos))

theorem rho3_lt (hny : 0 < ny) : rho3 ny c < 4 * ny := rho1_lt hny

theorem rho1_rho1 (hny : 0 < ny) (hc : c < 4 * ny) : rho1 ny (rho1 ny c) = c := by
  have hq := div_lt_four hc
  have h : rho1 ny (rho1 ny c) = cellId ny (3 - rho1 ny c / ny) (rho1 ny c % ny) := rfl
  rw [h, rho1_div hny, rho1_mod hny, Nat.sub_sub_self (Nat.le_of_lt_succ hq)]
  exact cellId_div_mod ny c

theorem rho2_rho2 (hny : 0 < ny) : rho2 ny (rho2 ny c) = c := by
  have hr : c % ny ≤ ny - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt c hny)
  have h : rho2 ny (rho2 ny c) = cellId ny (rho2 ny c / ny) (ny - 1 - rho2 ny c % ny) := rfl
  rw [h, rho2_div hny, rho2_mod hny, Nat.sub_sub_self hr]
  exact cellId_div_mod ny c

theorem rho2_rho1 (hny : 0 < ny) : rho2 ny (rho1 ny c) = rho1 ny (rho2 ny c) := by
  have h1 : rho2 ny (rho1 ny c) = cellId ny (rho1 ny c / ny) (ny - 1 - rho1 ny c % ny) := rfl
  have h2 : rho1 ny (rho2 ny c) = cellId ny (3 - rho2 ny c / ny) (rho2 ny c % ny) := rfl
  rw [h1, h2, rho1_div hny, rho1_mod hny, rho2_div hny, rho2_mod hny]

theorem rho3_rho3 (hny : 0 < ny) (hc : c < 4 * ny) : rho3 ny (rho3 ny c) = c := by
  unfold rho3
  rw [rho2_rho1 hny, rho2_rho2 hny, rho1_rho1 hny hc]

theorem rho1_rho3 (hny : 0 < ny) (hc : c < 4 * ny) : rho1 ny (rho3 ny c) = rho2 ny c := by
  unfold rho3
  rw [rho1_rho1 hny (rho2_lt hny hc)]

theorem rho2_rho3 (hny : 0 < ny) : rho2 ny (rho3 ny c) = rho1 ny c := by
  unfold rho3
  rw [rho2_rho1 hny, rho2_rho2 hny]

theorem rho3_rho1 (hny : 0 < ny) (hc : c < 4 * ny) : rho3 ny (rho1 ny c) = rho2 ny c := by
  unfold rho3
  rw [rho2_rho1 hny, rho1_rho1 hny (rho2_lt hny hc)]

theorem rho3_rho2 (hny : 0 < ny) : rho3 ny (rho2 ny c) = rho1 ny c := by
  unfold rho3
  rw [rho2_rho2 hny]

end Rho

/-! ### The `V₄` maps are the box flips -/

theorem point_zero_flipX (U : Int) : (IntBox.point 0 0).flipX U = IntBox.point U 0 := by
  simp [IntBox.point, IntBox.flipX]

theorem point_U_flipX (U : Int) : (IntBox.point U 0).flipX U = IntBox.point 0 0 := by
  simp [IntBox.point, IntBox.flipX]

theorem point_flipY (x : Int) : (IntBox.point x 0).flipY = IntBox.point x 0 := by
  simp [IntBox.point, IntBox.flipY]

/-- The box of `ρ1 c` is the image of the box of `c` under `x ↦ U - x`. -/
theorem cellBox_rho1 {g : Grid} (h : g.WF) {c : ℕ} (hc : c < 4 * g.ny) :
    cellBox g (rho1 g.ny c) = (cellBox g c).flipX g.U := by
  have hq := div_lt_four hc
  have hcast : ((3 - c / g.ny : ℕ) : Int) = 3 - ((c / g.ny : ℕ) : Int) := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ hq)]
    rfl
  have h4 := h.four_DX
  unfold cellBox IntBox.flipX
  rw [rho1_div h.ny_pos, rho1_mod h.ny_pos, hcast, IntBox.mk.injEq]
  refine ⟨?_, ?_, rfl, rfl⟩
  · linear_combination h4
  · linear_combination h4

/-- The box of `ρ2 c` is the image of the box of `c` under `y ↦ -y`. -/
theorem cellBox_rho2 {g : Grid} (h : g.WF) (c : ℕ) :
    cellBox g (rho2 g.ny c) = (cellBox g c).flipY := by
  have hr : c % g.ny ≤ g.ny - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt c h.ny_pos)
  have hcast : ((g.ny - 1 - c % g.ny : ℕ) : Int) = (g.ny : Int) - 1 - ((c % g.ny : ℕ) : Int) := by
    rw [Nat.cast_sub hr, Nat.cast_sub h.ny_pos]
    rfl
  have h2 := h.two_YMAX
  unfold cellBox IntBox.flipY
  rw [rho2_div h.ny_pos, rho2_mod h.ny_pos, hcast, IntBox.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · linear_combination (-1 : Int) * h2
  · linear_combination (-1 : Int) * h2

/-- The box of `ρ3 c` is the image of the box of `c` under `(x, y) ↦ (U - x, -y)`. -/
theorem cellBox_rho3 {g : Grid} (h : g.WF) {c : ℕ} (hc : c < 4 * g.ny) :
    cellBox g (rho3 g.ny c) = ((cellBox g c).flipY).flipX g.U := by
  unfold rho3
  rw [cellBox_rho1 h (rho2_lt h.ny_pos hc), cellBox_rho2 h]

/-! ### The `V₄` maps preserve compatibility and validity -/

theorem cellCompat_rho1 {g : Grid} (h : g.WF) {a b : ℕ} (ha : a < 4 * g.ny)
    (hb : b < 4 * g.ny) : CellCompat g (rho1 g.ny a) (rho1 g.ny b) ↔ CellCompat g a b := by
  unfold CellCompat
  rw [cellBox_rho1 h ha, cellBox_rho1 h hb, boxCompat_flipX]

theorem cellCompat_rho2 {g : Grid} (h : g.WF) (a b : ℕ) :
    CellCompat g (rho2 g.ny a) (rho2 g.ny b) ↔ CellCompat g a b := by
  unfold CellCompat
  rw [cellBox_rho2 h, cellBox_rho2 h, boxCompat_flipY]

theorem cellCompat_rho3 {g : Grid} (h : g.WF) {a b : ℕ} (ha : a < 4 * g.ny)
    (hb : b < 4 * g.ny) : CellCompat g (rho3 g.ny a) (rho3 g.ny b) ↔ CellCompat g a b := by
  unfold rho3
  rw [cellCompat_rho1 h (rho2_lt h.ny_pos ha) (rho2_lt h.ny_pos hb), cellCompat_rho2 h]

/-- `ρ1` preserves validity (the two anchor boxes are swapped by `x ↦ U - x`). -/
theorem ValidCell.rho1 {g : Grid} (h : g.WF) {c : ℕ} (hv : ValidCell g c) :
    ValidCell g (rho1 g.ny c) := by
  obtain ⟨hc, h0, h1⟩ := hv
  refine ⟨rho1_lt h.ny_pos, ?_, ?_⟩
  · rw [cellBox_rho1 h hc, ← point_U_flipX g.U, boxCompat_flipX]
    exact h1
  · rw [cellBox_rho1 h hc, ← point_zero_flipX g.U, boxCompat_flipX]
    exact h0

/-- `ρ2` preserves validity (both anchor boxes are fixed by `y ↦ -y`). -/
theorem ValidCell.rho2 {g : Grid} (h : g.WF) {c : ℕ} (hv : ValidCell g c) :
    ValidCell g (rho2 g.ny c) := by
  obtain ⟨hc, h0, h1⟩ := hv
  refine ⟨rho2_lt h.ny_pos hc, ?_, ?_⟩
  · rw [cellBox_rho2 h, ← point_flipY 0, boxCompat_flipY]
    exact h0
  · rw [cellBox_rho2 h, ← point_flipY g.U, boxCompat_flipY]
    exact h1

/-- `ρ3` preserves validity. -/
theorem ValidCell.rho3 {g : Grid} (h : g.WF) {c : ℕ} (hv : ValidCell g c) :
    ValidCell g (rho3 g.ny c) :=
  ValidCell.rho1 h (ValidCell.rho2 h hv)

/-- Each `V₄` map of `rhoList` preserves the pool. -/
theorem validCell_of_mem_rhoList {g : Grid} (h : g.WF) {ρ : ℕ → ℕ} (hρ : ρ ∈ rhoList g.ny)
    {c : ℕ} (hv : ValidCell g c) : ValidCell g (ρ c) := by
  unfold rhoList at hρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl
  · exact ValidCell.rho1 h hv
  · exact ValidCell.rho2 h hv
  · exact ValidCell.rho3 h hv

/-- Each `V₄` map of `rhoList` is injective on the cell ids in range. -/
theorem inj_of_mem_rhoList {ny : ℕ} (hny : 0 < ny) {ρ : ℕ → ℕ} (hρ : ρ ∈ rhoList ny)
    {a b : ℕ} (ha : a < 4 * ny) (hb : b < 4 * ny) (hab : ρ a = ρ b) : a = b := by
  unfold rhoList at hρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl
  · rw [← rho1_rho1 hny ha, ← rho1_rho1 hny hb, hab]
  · rw [← rho2_rho2 (c := a) hny, ← rho2_rho2 (c := b) hny, hab]
  · rw [← rho3_rho3 hny ha, ← rho3_rho3 hny hb, hab]

end N101213Core
