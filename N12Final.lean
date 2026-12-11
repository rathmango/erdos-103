module

public import N12Cert
public import N12Replay.Top
public import N101213Sound
public import N101213RootSound

/-!
# `N12Final`: the unconditional theorem for `n = 12`

`n12_main : minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1`.

The chain, each link a named theorem:

1. `N12Replay.n12_program_accepted : ProgramAccepted env12` — the replay program of `n = 12`
   is accepted by the VM (kernel evaluation of the generated shards);
2. `N101213RootSound.programAccepted_leaves12` (inside `cover12_of_programAccepted`) — every
   leaf of the pruned root search has an accepted chunk with covered dependencies on its leaf
   state `leafState env12 P`;
3. `N101213Sound.leafChunk_closed12` — chunk soundness (`boxClosed_of_verifyFrom` with
   `chunkTables12`) and the decode lemma (`stateBox_leafState` with `rootTablesOK12`): the
   root box `rootBox grid12 C` of that leaf is `BoxClosed`;
4. `N101213Sound.cover12_of_accepted` — hence the covering hypothesis `Cover12`
   (`N12Cert.cover12_of_visit`, the root cover of the core);
5. `N12Cert.n12_conditional` — global soundness of the core.
-/

@[expose] public section

namespace N12Final

open Erdos103 N12Cert

/-- **Erdős #103 for `n = 12`**: the minimum diameter is `√(5 + 2√3)` and the minimizer is
unique up to isometry (`h 12 = 1`). -/
theorem n12_main : minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 :=
  n12_conditional (N101213Sound.cover12_of_accepted N12Replay.n12_program_accepted)

end N12Final
