module

public import N101213CoreRootSound.Main
public import N13Bridge.Cover13

/-!
# `N101213CoreRootSound.Inst13`: the core-table root layer of `n = 13`

`n13_rootLayer`: the instance of `coreProgramAccepted_leaves` for `env13`, `grid13`, `k = 11`,
stated for an arbitrary core table `tab`, with the hypothesis on the search literally the one
of `N13Bridge.cover13_of_rootLayer` (`Finset.range 30`). The two hypotheses of the generic
statement are discharged by `N13Cert.grid13_wf` and `N101213RootSound.rootTablesOK13`; there
is no side condition on `tab`.

The second disjunct is the hypothesis of the core-body statement
(`coreOK env13 core = true`, `gt`, `image gt ⊆ P`); composing it with
`coreOK env13 core = true → CoreRefuted grid13 …` gives `N13Bridge.CoreClosed13 P`, and
`N13Bridge.n13_of_rootLayer` then gives the conclusion for `n = 13`. This file imports
neither the replay (`N13Replay`) nor the core-body soundness.

`exists_leaf_or_core13` is the non-vacuity statement: the search has states with `|P| = 11`,
so an accepted program has at least one accepted leaf chunk or one refuted core.
-/

@[expose] public section

namespace N101213CoreRootSound

open N101213VM N101213CoreVM N101213RootSound N101213Core N13Cert

/-- **Root layer of `n = 13`.** If the core-table program of `env13` with the table `tab` is
accepted, every state `(P, avail)` of the pruned search on the 30 pool indices with `|P| = 11`
is an accepted leaf (`N13Bridge.LeafAccepted13 P`), or `P` contains the image, under the
identity or one of `poolMaps grid13`, of the cell indices of a core with
`coreOK env13 core = true`. -/
theorem n13_rootLayer {tab : CoreTab} (hacc : CoreProgramAccepted env13 tab) :
    ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid13) (poolMaps grid13) 11 (Finset.range 30) P avail → P.card = 11 →
        N13Bridge.LeafAccepted13 P ∨
        ∃ (core : Core) (gt : ℕ → ℕ), coreOK env13 core = true ∧
          (gt = id ∨ gt ∈ poolMaps grid13) ∧ (core.cells.map Cell.idx).toFinset.image gt ⊆ P := by
  have key := coreProgramAccepted_leaves grid13_wf rootTablesOK13 hacc
  rw [pool13_length] at key
  exact key

/-- Non-vacuity of `n13_rootLayer`: the search has states with `|P| = 11`
(`exists_rootCells13`, `RootCells.visit`), so an accepted program has at least one accepted
chunk on a leaf box or at least one core with `coreOK` whose image lies in such a state. -/
theorem exists_leaf_or_core13 {tab : CoreTab} (hacc : CoreProgramAccepted env13 tab) :
    ∃ P : Finset ℕ, P.card = 11 ∧
      ((∃ (deps : List Key) (code : Code),
          verifyFrom env13 (leafState env13 P) deps code = true) ∨
        ∃ (core : Core) (gt : ℕ → ℕ), coreOK env13 core = true ∧
          (gt = id ∨ gt ∈ poolMaps grid13) ∧
          (core.cells.map Cell.idx).toFinset.image gt ⊆ P) := by
  obtain ⟨C, hC⟩ := exists_rootCells13
  obtain ⟨P, avail, hvis, hcard, -⟩ := hC.visit grid13_wf
  rw [pool13_length] at hvis
  rcases n13_rootLayer hacc P avail hvis hcard with ⟨deps, code, hok, -⟩ | hcore
  · exact ⟨P, hcard, Or.inl ⟨deps, code, hok⟩⟩
  · exact ⟨P, hcard, Or.inr hcore⟩

end N101213CoreRootSound
