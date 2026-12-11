module

public import N101213CoreSound.Runner
public import N101213CoreSound.Cells
public import N101213Sound.CoreBody

/-!
# `N101213CoreSound.Main`: an accepted core is a refuted core

Milestone M5c-body. The generic soundness theorem of the core-body runner of
`N101213CoreVM.Body` (ISA 4.10):

```
coreOK env core = true  →  CoreRefuted g (cell list of core)
```

under the scalar and root-table facts of `env` (`Scalars env g.U`, `RootTablesOK env g k`) and
`env.geo.L ≤ g.L`. The cell list is stated as in `N13Bridge.CoreClosed13`: with
`Q := (core.cells.map Cell.idx).toFinset` (the pool indices of the core), it is
`(Q.sort (· ≤ ·)).map (poolCell g)`, and every element of `Q` is `< (pool g).length`.

Proof map:

1. `coreCellsOk` gives `1 ≤ q ≤ env.k = k ≤ 14` (`q = cells.length`) and, through
   `cellsOK_of_cellsIn`, that the cells are pool records with strictly increasing `idx`; so
   `Q.card = q` and the increasing list of `Q` is `cells.map Cell.idx`.
2. `coreBodyOk_eq`: the body test is `vmAccepted (runCoreCode env.geo.n (coreGeo env q) code
   (VM.run st st [] []))` with `st = coreState env cells`.
3. `goodR_runCoreCode` (file `Runner`): `GoodR (coreGeo env q) (VM.run st st [] [])`.
4. `getFast_coreState` (file `Cells`): `st` agrees with `leafSlot env Q` on the slots
   `< q + 2`; `N101213Sound.coreRefuted_of_goodR` (M5c-pre) concludes.
-/

@[expose] public section

namespace N101213CoreSound

open N101213Core N101213VM N101213CoreVM N101213Sound N101213RootSound

/-- The body test of a core, with the pair-bound record written as `coreGeo env q`. -/
theorem coreBodyOk_eq (env : Env) (cells : List Cell) (code : Code) :
    coreBodyOk env ⟨cells, code⟩ =
      vmAccepted (runCoreCode env.geo.n (coreGeo env (lenC cells)) code
        (VM.run (coreState env cells) (coreState env cells) [] [])) := by
  cases env
  rfl

/-- The three parts of `coreCellsOk`. -/
theorem coreCellsOk_iff (env : Env) (cells : List Cell) :
    coreCellsOk env cells = true ↔
      1 ≤ cells.length ∧ cells.length ≤ env.k ∧ cellsIn env.pool cells = true := by
  unfold coreCellsOk
  rw [band_iff, band_iff, ble_iff, ble_iff, lenC_eq_length]

/-- The two parts of `coreOK`. -/
theorem coreOK_iff (env : Env) (core : Core) :
    coreOK env core = true ↔ coreCellsOk env core.cells = true ∧ coreBodyOk env core = true := by
  unfold coreOK
  exact band_iff

/-- **An accepted core body empties its core box.** For `q = cells.length` with `q + 2 ≤ 16`
points, no configuration with the pair bounds `L ≤ ‖Y_i - Y_j‖² ≤ U2` of `env.geo` lies in the
first `q + 2` slots of `coreState env cells`. No table is used. -/
theorem stEmpty_of_coreBodyOk {env : Env} {cells : List Cell} {code : Code}
    (hlen : cells.length ≤ 14) (h : coreBodyOk env ⟨cells, code⟩ = true) :
    StEmpty (coreGeo env cells.length) (coreState env cells) := by
  rw [coreBodyOk_eq, lenC_eq_length] at h
  exact stEmpty_of_runCoreCode (geo := coreGeo env cells.length)
    (by show cells.length + 2 ≤ 16; omega) env.geo.n h

/-- **Soundness of the core-body runner.** If `coreOK env core = true`, the pool indices `Q`
of the core are in range and the cell list of `Q` is a refuted core. -/
theorem coreRefuted_of_coreOK {env : Env} {g : Grid} {k : ℕ} (hS : Scalars env g.U)
    (hT : RootTablesOK env g k) (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {core : Core}
    (h : coreOK env core = true) :
    (∀ v ∈ (core.cells.map Cell.idx).toFinset, v < (pool g).length) ∧
    CoreRefuted g ((((core.cells.map Cell.idx).toFinset).sort (· ≤ ·)).map (poolCell g)) := by
  obtain ⟨cells, code⟩ := core
  show (∀ v ∈ (cells.map Cell.idx).toFinset, v < (pool g).length) ∧
    CoreRefuted g ((((cells.map Cell.idx).toFinset).sort (· ≤ ·)).map (poolCell g))
  have hcells : coreCellsOk env cells = true := ((coreOK_iff _ _).mp h).1
  have hbody := ((coreOK_iff _ _).mp h).2
  obtain ⟨h1, hk, hin⟩ := (coreCellsOk_iff _ _).mp hcells
  have hlen : cells.length ≤ 14 := by
    have := hT.k_eq
    have := hT.k_le
    omega
  have hC : CellsOK env g cells := cellsOK_of_cellsIn hT hin
  have hQ := mem_toFinset_idx_lt hC
  have hcard := card_toFinset_idx hC
  refine ⟨hQ, ?_⟩
  have hempty := stEmpty_of_coreBodyOk hlen hbody
  rw [← hcard] at hempty
  exact coreRefuted_of_stEmpty hS hT hLe hQ (by omega) (by omega)
    (fun i hi => getFast_coreState hC hlen (by omega)) hempty

end N101213CoreSound
