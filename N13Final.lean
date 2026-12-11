module

public import N13Cert.Main
public import N13Replay.Top
public import N13Bridge.Cover13
public import N101213CoreSound.Inst13
public import N101213CoreRootSound.Inst13

/-!
# `N13Final`: the unconditional theorem for `n = 13`

`n13_main`: the squared minimum diameter of 13 unit-separated points in the plane is the
unique root `z` of the explicit degree-18 polynomial `P13` in `[9.93, 9.94]`, and the
minimizer is unique up to isometry (`h 13 = 1`).

The chain, each link a named theorem:

1. `N13Replay.n13_program_accepted : CoreProgramAccepted env13 coreTab` — the regenerated
   replay program of `n = 13` with its core-table root layer is accepted by the VM (kernel
   evaluation of the generated shards and core groups);
2. `N101213CoreRootSound.n13_rootLayer` — root-layer soundness: every size-11 state of the
   pruned search has an accepted leaf chunk, or contains the image `g_t(Q)` of the cells `Q`
   of a core whose body is accepted;
3. `N101213CoreSound.coreClosed13_of_coreOK` — core-body soundness: such a state is
   `CoreClosed13` (the core is refuted, `N101213Core.CoreRefuted`);
4. `N13Bridge.cover13_of_rootLayer` — chunk soundness (`chunkTables13`) and closed prefixes give
   the covering hypothesis `Cover13`;
5. `N13Cert.n13_conditional` — the exact algebra of `P13` and `S13`, the Lemma 3.1 frames and
   global soundness of the core.

Variants with the seal's tighter bracket and with `∃!` follow from the corresponding
`N13Cert.n13_conditional_*` theorems in the same way.
-/

@[expose] public section

namespace N13Final

open Erdos103 N13Cert

/-- The covering hypothesis of `n = 13`, from the accepted replay program. -/
theorem cover13 : Cover13 :=
  N13Bridge.cover13_of_rootLayer fun P avail hvis hcard =>
    (N101213CoreRootSound.n13_rootLayer N13Replay.n13_program_accepted P avail hvis hcard).imp id
      fun ⟨_, _, hok, hgt, hsub⟩ => N101213CoreSound.coreClosed13_of_coreOK hok hgt hsub

/-- **Erdős #103 for `n = 13`**: `D(13)² = z` for the unique root `z ∈ [9.93, 9.94]` of `P13`,
and the minimizer is unique up to isometry (`h 13 = 1`). -/
theorem n13_main :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional cover13

/-- `n13_main` in `∃!` form. -/
theorem n13_main_existsUnique :
    (∃! z : ℝ, z ∈ Set.Icc (993 / 100 : ℝ) (994 / 100) ∧ P13 z = 0 ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional_existsUnique cover13

/-- `n13_main` on the 50-decimal bracket of seal 009. -/
theorem n13_main_seal :
    (∃ z : ℝ, P13 z = 0 ∧ (zSealLo : ℝ) ≤ z ∧ z ≤ (zSealHi : ℝ) ∧
      (∀ w : ℝ, (zSealLo : ℝ) ≤ w → w ≤ (zSealHi : ℝ) → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional_seal cover13

end N13Final
