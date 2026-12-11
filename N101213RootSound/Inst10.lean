module

public import N101213RootSound.Main
public import N101213VM.Env10
public import N10Cert.RootCover

/-!
# `N101213RootSound.Inst10`: the tables of `env10` and the root layer of `n = 10`

`rootTablesOK10 : RootTablesOK env10 grid10 8` (`n = 10` has `k = 8` free points) — every
clause by `decide +kernel` — and `programAccepted_leaves10`, the instance of
`programAccepted_leaves` whose hypothesis on the search is literally the one of
`N10Cert.n10_of_visit` (`Finset.range 28`). Like `n = 12`, the root layer of `n = 10` has
`root_sweep = 0`. `cover10_of_programAccepted` composes it with `N10Cert.cover10_of_visit` under
an explicit hypothesis for the chunk side.
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core N10Cert

/-- The tables of `env10` encode the root grid `grid10` with `8` free points. -/
theorem rootTablesOK10 : RootTablesOK env10 grid10 8 where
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

/-- **Root layer of `n = 10`.** If the program of `env10` is accepted, every state `(P, avail)`
of the pruned search on the 28 pool indices with `|P| = 8` has a chunk that is accepted on the
leaf box `leafState env10 P`, with covered dependencies. -/
theorem programAccepted_leaves10 (h : ProgramAccepted env10) : ∀ P avail : Finset ℕ,
    Visit (PoolCompat grid10) (poolMaps grid10) 8 (Finset.range 28) P avail → P.card = 8 →
      ∃ deps code, verifyFrom env10 (leafState env10 P) deps code = true ∧
        BoxListCovered (BoxCovered env10) deps := by
  have key := programAccepted_leaves grid10_wf rootTablesOK10 h
  rw [pool10_length] at key
  exact key

/-- **Composition with the chunk side for `n = 10` (conditional).** `hchunk` is the statement
the chunk-soundness milestone has to supply: an accepted chunk with covered dependencies on
the leaf box of a `8`-set `P` of pool indices closes the root box of the cells of `P`. With
it, an accepted program gives the covering hypothesis `Cover10` of `n10_conditional`. The
hypothesis of `cover10_of_visit` is matched literally. -/
theorem cover10_of_programAccepted
    (hchunk : ∀ P : Finset ℕ, P ⊆ Finset.range 28 → P.card = 8 → ∀ deps code,
      verifyFrom env10 (leafState env10 P) deps code = true →
      BoxListCovered (BoxCovered env10) deps →
      ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid10) →
        BoxClosed (k := 8) U10 z10 S10 (rootBox grid10 C))
    (hacc : ProgramAccepted env10) : Cover10 :=
  cover10_of_visit fun P avail hvis hcard C hC hCP => by
    obtain ⟨deps, code, hok, hd⟩ := programAccepted_leaves10 hacc P avail hvis hcard
    have hsub : P ⊆ Finset.range 28 := by
      have h := visit_subset_range (g := grid10) (k := 8) (pool10_length ▸ hvis)
      rwa [pool10_length] at h
    exact hchunk P hsub hcard deps code hok hd C hC hCP

end N101213RootSound
