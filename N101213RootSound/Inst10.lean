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
`root_sweep = 0`.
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

end N101213RootSound
