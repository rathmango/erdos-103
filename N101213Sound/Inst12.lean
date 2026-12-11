module

public import N101213Sound.Decode
public import N101213Sound.Tables12
public import N101213RootSound.Inst12

/-!
# `N101213Sound.Inst12`: chunk side and covering for `n = 12`

* `leafChunk_closed12`: the hypothesis `hchunk` of
  `N101213RootSound.cover12_of_programAccepted`, literally: an accepted chunk with covered
  dependencies on the leaf box of a 10-set `P` of pool indices closes the root box of the cells
  of `P`.  It is `rootBox_closed` with `chunkTables12` and `rootTablesOK12`.
* `cover12_of_accepted : ProgramAccepted env12 → Cover12`: the covering hypothesis of
  `N12Cert.n12_conditional` from an accepted replay program.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N101213RootSound N12Cert

/-- **Chunk side for `n = 12`.** -/
theorem leafChunk_closed12 : ∀ P : Finset ℕ, P ⊆ Finset.range 28 → P.card = 10 →
    ∀ deps code, verifyFrom env12 (leafState env12 P) deps code = true →
    BoxListCovered (BoxCovered env12) deps →
    ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
      BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C) :=
  fun _ hsub hcard _ _ h hd _ hC hCP =>
    rootBox_closed chunkTables12 rootTablesOK12
      (fun v hv => by rw [pool12_length]; exact Finset.mem_range.mp (hsub hv)) hcard h hd hC hCP

/-- **Covering for `n = 12`** from an accepted replay program. -/
theorem cover12_of_accepted (hacc : ProgramAccepted env12) : Cover12 :=
  cover12_of_programAccepted leafChunk_closed12 hacc

end N101213Sound
