module

public import N101213RootSound.Main
public import N101213VM.Env12
public import N12Cert.RootCover

/-!
# `N101213RootSound.Inst12`: the tables of `env12` and the root layer of `n = 12`

`rootTablesOK12 : RootTablesOK env12 grid12 10` — every clause by `decide +kernel` — and
`programAccepted_leaves12`, the instance of `programAccepted_leaves` whose hypothesis on the
search is literally the one of `N12Cert.n12_of_visit` (`Finset.range 28`).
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

end N101213RootSound
