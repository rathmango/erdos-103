module

public import N101213RootSound.Main
public import N101213VM.Env12
public import N12Cert.RootCover

/-!
# `N101213RootSound.Inst12`: the tables of `env12` and the root layer of `n = 12`

`rootTablesOK12 : RootTablesOK env12 grid12 10` — every clause by `decide +kernel` — and
`programAccepted_leaves12`, the instance of `programAccepted_leaves` whose hypothesis on the
search is literally the one of `N12Cert.n12_of_visit` (`Finset.range 28`).
`cover12_of_programAccepted` composes it with `N12Cert.cover12_of_visit` under an explicit
hypothesis for the chunk side.
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core N12Cert

/-- The tables of `env12` encode the root grid `grid12` with `10` free points. -/
theorem rootTablesOK12 : RootTablesOK env12 grid12 10 where
  k_eq := by decide +kernel
  k_pos := by decide
  k_le := by decide
  m_eq := by decide +kernel
  m_le := by decide +kernel
  pool_length := by decide +kernel
  bm_eq := by decide +kernel
  U_eq := by decide +kernel
  SU_eq := by decide +kernel
  idx_eq := by decide +kernel
  bitB_eq := by decide +kernel
  w_eq := by decide +kernel
  rbit_eq := by decide +kernel
  row_iff := by decide +kernel
  rowRev_digit := by decide +kernel
  g1_eq := by decide +kernel
  g2_eq := by decide +kernel
  g3_eq := by decide +kernel
  box_eq := by decide +kernel

/-- **Root layer of `n = 12`.** If the program of `env12` is accepted, every state `(P, avail)`
of the pruned search on the 28 pool indices with `|P| = 10` has a chunk that is accepted on
the leaf box `leafState env12 P`, with covered dependencies. -/
theorem programAccepted_leaves12 (h : ProgramAccepted env12) : ∀ P avail : Finset ℕ,
    Visit (PoolCompat grid12) (poolMaps grid12) 10 (Finset.range 28) P avail → P.card = 10 →
      ∃ deps code, verifyFrom env12 (leafState env12 P) deps code = true ∧
        BoxListCovered (BoxCovered env12) deps := by
  have key := programAccepted_leaves grid12_wf rootTablesOK12 h
  rw [pool12_length] at key
  exact key

/-- **Composition with the chunk side for `n = 12` (conditional).** `hchunk` is the statement
the chunk-soundness milestone has to supply: an accepted chunk with covered dependencies on
the leaf box of a `10`-set `P` of pool indices closes the root box of the cells of `P`. With
it, an accepted program gives the covering hypothesis `Cover12` of `n12_conditional`. The
hypothesis of `cover12_of_visit` is matched literally. -/
theorem cover12_of_programAccepted
    (hchunk : ∀ P : Finset ℕ, P ⊆ Finset.range 28 → P.card = 10 → ∀ deps code,
      verifyFrom env12 (leafState env12 P) deps code = true →
      BoxListCovered (BoxCovered env12) deps →
      ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
        BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C))
    (hacc : ProgramAccepted env12) : Cover12 :=
  cover12_of_visit fun P avail hvis hcard C hC hCP => by
    obtain ⟨deps, code, hok, hd⟩ := programAccepted_leaves12 hacc P avail hvis hcard
    have hsub : P ⊆ Finset.range 28 := by
      have h := visit_subset_range (g := grid12) (k := 10) (pool12_length ▸ hvis)
      rwa [pool12_length] at h
    exact hchunk P hsub hcard deps code hok hd C hC hCP

/-- Non-vacuity of `programAccepted_leaves12`: the search has states with `|P| = 10`
(`exists_rootCells12`, `RootCells.visit`), so an accepted program has at least one accepted
chunk on a leaf box. -/
theorem exists_accepted_leaf12 (hacc : ProgramAccepted env12) :
    ∃ (P : Finset ℕ) (deps : List Key) (code : Code), P.card = 10 ∧
      verifyFrom env12 (leafState env12 P) deps code = true := by
  obtain ⟨C, hC⟩ := exists_rootCells12
  obtain ⟨P, avail, hvis, hcard, -⟩ := hC.visit grid12_wf
  rw [pool12_length] at hvis
  obtain ⟨deps, code, hok, -⟩ := programAccepted_leaves12 hacc P avail hvis hcard
  exact ⟨P, deps, code, hcard, hok⟩

end N101213RootSound
