module

public import N101213Sound.Decode
public import N101213Sound.Tables10
public import N101213RootSound.Inst10

/-!
# `N101213Sound.Inst10`: chunk side and covering for `n = 10`

* `leafChunk_closed10`: the hypothesis `hchunk` of
  `N101213RootSound.cover10_of_programAccepted`, literally: an accepted chunk with covered
  dependencies on the leaf box of a 8-set `P` of pool indices closes the root box of the cells
  of `P`.  It is `rootBox_closed` with `chunkTables10` and `rootTablesOK10`.
* `cover10_of_accepted : ProgramAccepted env10 → Cover10`: the covering hypothesis of
  `N10Cert.n10_conditional` from an accepted replay program.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N101213RootSound N10Cert

/-- **Chunk side for `n = 10`.** -/
theorem leafChunk_closed10 : ∀ P : Finset ℕ, P ⊆ Finset.range 28 → P.card = 8 →
    ∀ deps code, verifyFrom env10 (leafState env10 P) deps code = true →
    BoxListCovered (BoxCovered env10) deps →
    ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid10) →
      BoxClosed (k := 8) U10 z10 S10 (rootBox grid10 C) :=
  fun _ hsub hcard _ _ h hd _ hC hCP =>
    rootBox_closed chunkTables10 rootTablesOK10
      (fun v hv => by rw [pool10_length]; exact Finset.mem_range.mp (hsub hv)) hcard h hd hC hCP

/-- **Covering for `n = 10`** from an accepted replay program. -/
theorem cover10_of_accepted (hacc : ProgramAccepted env10) : Cover10 :=
  cover10_of_programAccepted leafChunk_closed10 hacc

end N101213Sound
