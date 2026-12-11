module

public import N101213Core.RootCover
public import N13Cert.Main

/-!
# `N13Cert`: the root cover for `n = 13`

Instance of the generic root cover of `N101213Core.RootCover` (Milestone M3b) for the grid of
`n = 13`: `U = U13 = 9·2²⁵`, `ny = 9`, cutoff `L13`, `k = 11` free points.

* `grid13`, `grid13_wf` (positivity and the three divisibility hypotheses), `grid13_DX`,
  `grid13_DY`, `grid13_YMAX`, `grid13_diag` (`DX² + DY² < L13`).
* `pool13`, `pool13_length` — the pool of valid cells is the explicit list of 30 cell ids.
* `root_cover13` — every admissible configuration is `GridEquiv` to an admissible configuration
  in the root box of a `RootCells grid13 11` list.
* `exists_rootCells13` — non-vacuity of `RootCells grid13 11`.
* `cover13_of_rootCells`, `cover13_of_visit` — `Cover13` from closed root boxes (the bridging
  contract of `N101213Core/README_M3b.md`); `n13_of_rootCells`, `n13_of_visit` — the conclusion
  of `n13_conditional` under the same hypotheses.
-/

@[expose] public section

namespace N13Cert

open N101213Core Erdos103

/-- The root grid of `n = 13`: `U = 9·2²⁵`, `ny = 9`, cutoff `L13`. -/
def grid13 : Grid := ⟨U13, 9, L13⟩

theorem grid13_DX : grid13.DX = 75497472 := by decide +kernel

theorem grid13_DY : grid13.DY = 58720256 := by decide +kernel

theorem grid13_YMAX : grid13.YMAX = 264241152 := by decide +kernel

/-- Positivity and the divisibility hypotheses `4 ∣ U`, `4·ny ∣ 7U`, `8 ∣ 7U` for `n = 13`. -/
theorem grid13_wf : grid13.WF where
  U_pos := by decide +kernel
  ny_pos := by decide
  dvd_DX := by decide +kernel
  dvd_DY := by decide +kernel
  dvd_YMAX := by decide +kernel

/-- `DX² + DY² < L13`: no cell can hold two points at squared distance `≥ L13`. -/
theorem grid13_diag : grid13.DX ^ 2 + grid13.DY ^ 2 < grid13.L := by decide +kernel

/-- The pool of `n = 13`: the valid cells in increasing id. -/
theorem pool13 : pool grid13 =
    [1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34] := by
  decide +kernel

/-- The pool of `n = 13` has 30 cells. -/
theorem pool13_length : (pool grid13).length = 30 := by decide +kernel

/-- **Root cover for `n = 13`.** Every admissible configuration (with `L13 ≤ s`) is `GridEquiv`
to an admissible configuration whose free points `2 … 12` lie in the cells of a strictly
increasing list of `11` valid, pairwise compatible, `min_lex`-canonical cell ids. -/
theorem root_cover13 {s : ℝ} (hs : (L13 : ℝ) ≤ s) {X : Fin 13 → ℝ × ℝ}
    (hX : Admissible (k := 11) U13 s X) :
    ∃ (X' : Fin 13 → ℝ × ℝ) (C : List ℕ), GridEquiv X X' ∧ Admissible (k := 11) U13 s X' ∧
      RootCells grid13 11 C ∧ InBoxes (rootBox grid13 C) X' :=
  root_cover (k := 11) grid13_wf grid13_diag hs hX

/-- Non-vacuity for `n = 13`: some list satisfies `RootCells grid13 11`. -/
theorem exists_rootCells13 : ∃ C : List ℕ, RootCells grid13 11 C :=
  exists_rootCells (k := 11) grid13_wf grid13_diag z13_pos S13 S13_sep S13_le_z13 cutoff13

/-- Bridging contract for `n = 13`, cell-id form: if the root box of every
`RootCells grid13 11` list is `BoxClosed`, the covering hypothesis `Cover13` holds. -/
theorem cover13_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid13 11 C →
      BoxClosed (k := 11) U13 z13 S13 (rootBox grid13 C)) : Cover13 :=
  boxCover_of_rootCells (k := 11) grid13_wf grid13_diag S13 cutoff13 hclosed

/-- Bridging contract for `n = 13`, search form: if for every state `(P, avail)` of the pruned
search on the 30 pool indices with `|P| = 11` the root box of the increasing list of the cells
of `P` is `BoxClosed`, the covering hypothesis `Cover13` holds. -/
theorem cover13_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid13) (poolMaps grid13) 11 (Finset.range 30) P avail → P.card = 11 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid13) →
          BoxClosed (k := 11) U13 z13 S13 (rootBox grid13 C)) : Cover13 :=
  boxCover_of_visit (k := 11) grid13_wf grid13_diag S13 cutoff13 fun P avail hvis =>
    hclosed P avail (pool13_length ▸ hvis)

/-- The conclusion of `n13_conditional` from closed root boxes (cell-id form). -/
theorem n13_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid13 11 C →
      BoxClosed (k := 11) U13 z13 S13 (rootBox grid13 C)) :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional (cover13_of_rootCells hclosed)

/-- The conclusion of `n13_conditional` from closed root boxes (search form). -/
theorem n13_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid13) (poolMaps grid13) 11 (Finset.range 30) P avail → P.card = 11 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid13) →
          BoxClosed (k := 11) U13 z13 S13 (rootBox grid13 C)) :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional (cover13_of_visit hclosed)

end N13Cert
