import N101213Core
import N12Cert
import N10Cert
import N13Cert

open N101213Core N12Cert N10Cert N13Cert

-- auditor-side decidability instances (definitional unfolding only)
instance (A B : Finset ℕ) : Decidable (LexLt A B) :=
  inferInstanceAs (Decidable (∃ e ∈ A, e ∉ B ∧ ∀ x, x < e → (x ∈ A ↔ x ∈ B)))
instance (gs : List (ℕ → ℕ)) (C : Finset ℕ) : Decidable (MinLex gs C) :=
  inferInstanceAs (Decidable (∀ g ∈ gs, C.image g ≠ C → LexLt C (C.image g)))
instance (gs : List (ℕ → ℕ)) (M : Finset ℕ) (v : ℕ) : Decidable (SymPruned gs M v) :=
  inferInstanceAs (Decidable (∃ g ∈ gs, ∃ e ∈ (M.image g \ M).filter (· < v),
    (∀ x ∈ (M.image g \ M).filter (· < v), e ≤ x) ∧ (M \ M.image g).filter (· < e) = ∅))

/-! Auditor's adversarial probes (L3, M3b). -/

-- (A1) A grid instance with `DX² + DY² ≥ L`: the 4×8 grid at the n = 13 scale. The diagonal
-- hypothesis of `root_cover` is false, so no instance can be built from it.
def bad13 : Grid := ⟨U13, 8, L13⟩
example : bad13.WF := ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel,
  by decide +kernel⟩
example : ¬ (bad13.DX ^ 2 + bad13.DY ^ 2 < bad13.L) := by decide +kernel
-- ny = 9 at n = 12 scale: divisibility `4·ny ∣ 7U` fails, so `Grid.WF` cannot be proved
example : ¬ (4 * ((9 : ℕ) : Int) ∣ 7 * U12) := by decide +kernel

-- (A2) Mis-sized pools are rejected by the kernel.
example : (pool grid12).length ≠ 27 := by decide +kernel
example : (pool grid12).length ≠ 29 := by decide +kernel
example : (pool grid13).length ≠ 28 := by decide +kernel
-- out-of-range pool index silently maps to cell 0 (getD default): only harmless because the
-- search form is stated on `Finset.range 28`.
example : poolCell grid12 28 = 0 := by decide +kernel
example : poolCell grid13 30 = 0 := by decide +kernel
example : ¬ ValidCell grid13 (poolCell grid13 30) := by decide +kernel

-- (A3) A point on a four-cell corner: (U/2, 0) for n = 12 lies in the closed cells 11, 12, 19,
-- 20, all valid; `cellOf` chooses one of them (≤ 11).
theorem corner_in (c : ℕ) (hc : c = 11 ∨ c = 12 ∨ c = 19 ∨ c = 20) :
    InBox (cellBox grid12 c) (((U12 : ℝ) / 2), 0) := by
  have hU : (U12 : ℝ) = 33554432 := by norm_num [U12]
  rcases hc with rfl | rfl | rfl | rfl <;>
  · simp only [InBox, cellBox, Grid.DX, Grid.DY, Grid.YMAX, grid12, hU]
    norm_num [U12]
example : ValidCell grid12 11 ∧ ValidCell grid12 12 ∧ ValidCell grid12 19 ∧
    ValidCell grid12 20 := by decide +kernel
example : cellOf grid12 (((U12 : ℝ) / 2), 0) ≤ 11 :=
  cellOf_le (by decide) (corner_in 11 (Or.inl rfl))

-- (A4) A clique whose only canonical V4 image is the composite one (ρ3 = ρ1 ∘ ρ2), n = 12.
def S0 : List ℕ := [2, 5, 6, 9, 10, 11, 20, 26, 29, 30]
example : ¬ MinLex (rhoList 8) S0.toFinset := by decide +kernel
example : ¬ MinLex (rhoList 8) (S0.toFinset.image (rho1 8)) := by decide +kernel
example : ¬ MinLex (rhoList 8) (S0.toFinset.image (rho2 8)) := by decide +kernel
example : MinLex (rhoList 8) (S0.toFinset.image (rho3 8)) := by decide +kernel
example : (S0.toFinset.image (rho3 8)) = ({1, 2, 5, 11, 20, 21, 22, 25, 26, 29} : Finset ℕ) := by
  decide +kernel
-- and the ρ3 image satisfies all fields of `RootCells grid12 10` (concrete non-vacuity)
def C3 : List ℕ := [1, 2, 5, 11, 20, 21, 22, 25, 26, 29]
theorem C3_root : RootCells grid12 10 C3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
-- the original S0 is a valid compatible clique but NOT canonical
example : S0.Pairwise (CellCompat grid12) ∧ ∀ c ∈ S0, ValidCell grid12 c := by decide +kernel

-- (A5) Non-vacuity of the search-form hypothesis: a `Visit` state of size 10 exists.
example : ∃ P avail : Finset ℕ,
    Visit (PoolCompat grid12) (poolMaps grid12) 10 (Finset.range 28) P avail ∧ P.card = 10 := by
  obtain ⟨P, avail, hv, hc, -⟩ := C3_root.visit grid12_wf
  exact ⟨P, avail, pool12_length ▸ hv, hc⟩

-- (A6) Full-depth agreement of the symmetry rule with min_lex on the concrete clique, in pool
-- index space (no injectivity side condition needed when decided directly).
def P3 : Finset ℕ := C3.toFinset.image (poolIdx grid12)
example : ¬ SymPruned (poolMaps grid12) P3 (P3.max' (by decide +kernel)) := by decide +kernel
def PS0 : Finset ℕ := S0.toFinset.image (poolIdx grid12)
example : SymPruned (poolMaps grid12) PS0 (PS0.max' (by decide +kernel)) := by decide +kernel

-- (A7) The irreparable rule fires strictly before full depth: on the depth-3 prefix of S0
-- (pool indices {2, 3, 4}, v = 4), but not at depth 2; and pruning there is sound because S0
-- (any completion with new elements > 4) is not MinLex (`not_minLex_of_symPruned`).
example : PS0 = ({2, 3, 4, 7, 8, 9, 18, 24, 25, 26} : Finset ℕ) := by decide +kernel
example : ¬ SymPruned (poolMaps grid12) ({2, 3} : Finset ℕ) 3 := by decide +kernel
example : SymPruned (poolMaps grid12) ({2, 3, 4} : Finset ℕ) 4 := by decide +kernel
example : ¬ MinLex (poolMaps grid12) PS0 :=
  not_minLex_of_symPruned (M := {2, 3, 4}) (v := 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
-- the pool-index map of ρ3 transported back to cell ids gives the canonical C3
example : (P3.image (poolCell grid12)) = C3.toFinset := by decide +kernel

#check @root_cover
#check @root_cover12
#check @root_cover10
#check @root_cover13
#check @cover12_of_visit
#check @cover10_of_visit
#check @cover13_of_visit
#check @boxCover_of_visit
#check @symPruned_full_iff
#check @visit_complete_full
