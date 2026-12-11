module

public import N101213Core.RootCover
public import N10Cert.Main

/-!
# `N10Cert`: the root cover for `n = 10`

Instance of the generic root cover of `N101213Core.RootCover` (Milestone M3b) for the grid of
`n = 10`: `U = U10 = 2²⁵`, `ny = 8`, cutoff `L10`, `k = 8` free points.

* `grid10`, `grid10_wf` (positivity and the three divisibility hypotheses), `grid10_DX`,
  `grid10_DY`, `grid10_YMAX`, `grid10_diag` (`DX² + DY² < L10`).
* `pool10`, `pool10_length` — the pool of valid cells is the explicit list of 28 cell ids.
* `root_cover10` — every admissible configuration is `GridEquiv` to an admissible configuration
  in the root box of a `RootCells grid10 8` list.
* `exists_rootCells10` — non-vacuity of `RootCells grid10 8`.
* `cover10_of_rootCells`, `cover10_of_visit` — `Cover10` from closed root boxes (the bridging
  contract of `N101213Core/README_M3b.md`); `n10_of_rootCells`, `n10_of_visit` — the conclusion
  of `n10_conditional` under the same hypotheses.
-/

@[expose] public section

namespace N10Cert

open N101213Core Erdos103

/-- The root grid of `n = 10`: `U = 2²⁵`, `ny = 8`, cutoff `L10`. -/
def grid10 : Grid := ⟨U10, 8, L10⟩

theorem grid10_DX : grid10.DX = 8388608 := by decide +kernel

theorem grid10_DY : grid10.DY = 7340032 := by decide +kernel

theorem grid10_YMAX : grid10.YMAX = 29360128 := by decide +kernel

/-- Positivity and the divisibility hypotheses `4 ∣ U`, `4·ny ∣ 7U`, `8 ∣ 7U` for `n = 10`. -/
theorem grid10_wf : grid10.WF where
  U_pos := by decide +kernel
  ny_pos := by decide
  dvd_DX := by decide +kernel
  dvd_DY := by decide +kernel
  dvd_YMAX := by decide +kernel

/-- `DX² + DY² < L10`: no cell can hold two points at squared distance `≥ L10`. -/
theorem grid10_diag : grid10.DX ^ 2 + grid10.DY ^ 2 < grid10.L := by decide +kernel

/-- The pool of `n = 10`: the valid cells in increasing id. -/
theorem pool10 : pool grid10 =
    [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31] := by
  decide +kernel

/-- The pool of `n = 10` has 28 cells. -/
theorem pool10_length : (pool grid10).length = 28 := by decide +kernel

/-- **Root cover for `n = 10`.** Every admissible configuration (with `L10 ≤ s`) is `GridEquiv`
to an admissible configuration whose free points `2 … 9` lie in the cells of a strictly
increasing list of `8` valid, pairwise compatible, `min_lex`-canonical cell ids. -/
theorem root_cover10 {s : ℝ} (hs : (L10 : ℝ) ≤ s) {X : Fin 10 → ℝ × ℝ}
    (hX : Admissible (k := 8) U10 s X) :
    ∃ (X' : Fin 10 → ℝ × ℝ) (C : List ℕ), GridEquiv X X' ∧ Admissible (k := 8) U10 s X' ∧
      RootCells grid10 8 C ∧ InBoxes (rootBox grid10 C) X' :=
  root_cover (k := 8) grid10_wf grid10_diag hs hX

/-- Non-vacuity for `n = 10`: some list satisfies `RootCells grid10 8`. -/
theorem exists_rootCells10 : ∃ C : List ℕ, RootCells grid10 8 C :=
  exists_rootCells (k := 8) grid10_wf grid10_diag z10_pos S10 S10_sep S10_le_z10 cutoff10

/-- Bridging contract for `n = 10`, cell-id form: if the root box of every
`RootCells grid10 8` list is `BoxClosed`, the covering hypothesis `Cover10` holds. -/
theorem cover10_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid10 8 C →
      BoxClosed (k := 8) U10 z10 S10 (rootBox grid10 C)) : Cover10 :=
  boxCover_of_rootCells (k := 8) grid10_wf grid10_diag S10 cutoff10 hclosed

/-- Bridging contract for `n = 10`, search form: if for every state `(P, avail)` of the pruned
search on the 28 pool indices with `|P| = 8` the root box of the increasing list of the cells
of `P` is `BoxClosed`, the covering hypothesis `Cover10` holds. -/
theorem cover10_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid10) (poolMaps grid10) 8 (Finset.range 28) P avail → P.card = 8 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid10) →
          BoxClosed (k := 8) U10 z10 S10 (rootBox grid10 C)) : Cover10 :=
  boxCover_of_visit (k := 8) grid10_wf grid10_diag S10 cutoff10 fun P avail hvis =>
    hclosed P avail (pool10_length ▸ hvis)

/-- The conclusion of `n10_conditional` from closed root boxes (cell-id form). -/
theorem n10_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid10 8 C →
      BoxClosed (k := 8) U10 z10 S10 (rootBox grid10 C)) :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional (cover10_of_rootCells hclosed)

/-- The conclusion of `n10_conditional` from closed root boxes (search form). -/
theorem n10_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid10) (poolMaps grid10) 8 (Finset.range 28) P avail → P.card = 8 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid10) →
          BoxClosed (k := 8) U10 z10 S10 (rootBox grid10 C)) :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional (cover10_of_visit hclosed)

end N10Cert
