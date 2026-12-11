module

public import N101213CoreSound.Main
public import N13Bridge.Cover13

/-!
# `N101213CoreSound.Inst13`: accepted cores of `env13` are refuted cores of `grid13`

Milestone M5c-body. The `n = 13` instance of `coreRefuted_of_coreOK`, with the hypotheses
discharged by `N13Bridge.scalars13`, `N101213RootSound.rootTablesOK13` and
`N13Bridge.env13_L_le`; `(pool grid13).length = 30` (`N13Cert.pool13_length`).

`coreClosed13_of_coreOK` is the same statement in the shape of `N13Bridge.CoreClosed13`: a
prefix `P` that contains the image `g_t(Q)` of the index set `Q` of an accepted core is
`CoreClosed13`.
-/

@[expose] public section

namespace N101213CoreSound

open N101213Core N101213VM N101213CoreVM N101213Sound N101213RootSound N13Cert N13Bridge

/-- **Soundness of the core-body runner for `n = 13`.** -/
theorem coreRefuted13_of_coreOK {core : N101213CoreVM.Core}
    (h : N101213CoreVM.coreOK env13 core = true) :
    (∀ v ∈ (core.cells.map Cell.idx).toFinset, v < 30) ∧
    CoreRefuted grid13
      ((((core.cells.map Cell.idx).toFinset).sort (· ≤ ·)).map (poolCell grid13)) := by
  have h' := coreRefuted_of_coreOK scalars13 rootTablesOK13 env13_L_le h
  rw [pool13_length] at h'
  exact h'

/-- A prefix that contains an image of the index set of an accepted core of `env13` is
`CoreClosed13`. -/
theorem coreClosed13_of_coreOK {core : N101213CoreVM.Core}
    (h : N101213CoreVM.coreOK env13 core = true) {gt : ℕ → ℕ}
    (hgt : gt = id ∨ gt ∈ poolMaps grid13) {P : Finset ℕ}
    (hsub : (core.cells.map Cell.idx).toFinset.image gt ⊆ P) : CoreClosed13 P :=
  ⟨_, gt, (coreRefuted13_of_coreOK h).1, hgt, hsub, (coreRefuted13_of_coreOK h).2⟩

end N101213CoreSound
