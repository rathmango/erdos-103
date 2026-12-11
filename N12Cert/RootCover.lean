module

public import N101213Core.RootCover
public import N12Cert.Main

/-!
# `N12Cert`: the root cover for `n = 12`

Instance of the generic root cover of `N101213Core.RootCover` (Milestone M3b) for the grid of
`n = 12`: `U = U12 = 2²⁵`, `ny = 8`, cutoff `L12`, `k = 10` free points.

* `grid12`, `grid12_wf` (positivity and the three divisibility hypotheses), `grid12_DX`,
  `grid12_DY`, `grid12_YMAX`, `grid12_diag` (`DX² + DY² < L12`).
* `pool12`, `pool12_length` — the pool of valid cells is the explicit list of 28 cell ids.
* `root_cover12` — every admissible configuration is `GridEquiv` to an admissible configuration
  in the root box of a `RootCells grid12 10` list.
* `exists_rootCells12` — non-vacuity of `RootCells grid12 10`.
* `cover12_of_rootCells`, `cover12_of_visit` — `Cover12` from closed root boxes (the bridging
  contract of `N101213Core/README_M3b.md`); `n12_of_rootCells`, `n12_of_visit` — the conclusion
  of `n12_conditional` under the same hypotheses.
-/

@[expose] public section

namespace N12Cert

open N101213Core Erdos103

/-- The root grid of `n = 12`: `U = 2²⁵`, `ny = 8`, cutoff `L12`. -/
def grid12 : Grid := ⟨U12, 8, L12⟩

theorem grid12_DX : grid12.DX = 8388608 := by decide +kernel

theorem grid12_DY : grid12.DY = 7340032 := by decide +kernel

theorem grid12_YMAX : grid12.YMAX = 29360128 := by decide +kernel

/-- Positivity and the divisibility hypotheses `4 ∣ U`, `4·ny ∣ 7U`, `8 ∣ 7U` for `n = 12`. -/
theorem grid12_wf : grid12.WF where
  U_pos := by decide +kernel
  ny_pos := by decide
  dvd_DX := by decide +kernel
  dvd_DY := by decide +kernel
  dvd_YMAX := by decide +kernel

/-- `DX² + DY² < L12`: no cell can hold two points at squared distance `≥ L12`. -/
theorem grid12_diag : grid12.DX ^ 2 + grid12.DY ^ 2 < grid12.L := by decide +kernel

/-- The pool of `n = 12`: the valid cells in increasing id. -/
theorem pool12 : pool grid12 =
    [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31] := by
  decide +kernel

/-- The pool of `n = 12` has 28 cells. -/
theorem pool12_length : (pool grid12).length = 28 := by decide +kernel

/-- **Root cover for `n = 12`.** Every admissible configuration (with `L12 ≤ s`) is `GridEquiv`
to an admissible configuration whose free points `2 … 11` lie in the cells of a strictly
increasing list of `10` valid, pairwise compatible, `min_lex`-canonical cell ids. -/
theorem root_cover12 {s : ℝ} (hs : (L12 : ℝ) ≤ s) {X : Fin 12 → ℝ × ℝ}
    (hX : Admissible (k := 10) U12 s X) :
    ∃ (X' : Fin 12 → ℝ × ℝ) (C : List ℕ), GridEquiv X X' ∧ Admissible (k := 10) U12 s X' ∧
      RootCells grid12 10 C ∧ InBoxes (rootBox grid12 C) X' :=
  root_cover (k := 10) grid12_wf grid12_diag hs hX

/-- Non-vacuity for `n = 12`: some list satisfies `RootCells grid12 10`. -/
theorem exists_rootCells12 : ∃ C : List ℕ, RootCells grid12 10 C :=
  exists_rootCells (k := 10) grid12_wf grid12_diag z12_pos S12 S12_sep S12_le_z12 cutoff12

/-- Bridging contract for `n = 12`, cell-id form: if the root box of every
`RootCells grid12 10` list is `BoxClosed`, the covering hypothesis `Cover12` holds. -/
theorem cover12_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid12 10 C →
      BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)) : Cover12 :=
  boxCover_of_rootCells (k := 10) grid12_wf grid12_diag S12 cutoff12 hclosed

/-- Bridging contract for `n = 12`, search form: if for every state `(P, avail)` of the pruned
search on the 28 pool indices with `|P| = 10` the root box of the increasing list of the cells
of `P` is `BoxClosed`, the covering hypothesis `Cover12` holds. -/
theorem cover12_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid12) (poolMaps grid12) 10 (Finset.range 28) P avail → P.card = 10 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
          BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)) : Cover12 :=
  boxCover_of_visit (k := 10) grid12_wf grid12_diag S12 cutoff12 fun P avail hvis =>
    hclosed P avail (pool12_length ▸ hvis)

/-- The conclusion of `n12_conditional` from closed root boxes (cell-id form). -/
theorem n12_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid12 10 C →
      BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)) :
    minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 :=
  n12_conditional (cover12_of_rootCells hclosed)

/-- The conclusion of `n12_conditional` from closed root boxes (search form). -/
theorem n12_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid12) (poolMaps grid12) 10 (Finset.range 28) P avail → P.card = 10 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
          BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)) :
    minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 :=
  n12_conditional (cover12_of_visit hclosed)

end N12Cert
