module

public import N10Cert
public import N10Replay.Top
public import N101213Sound

/-!
# `N10Final`: the unconditional theorem for `n = 10`

`n10_main`: the squared minimum diameter of 10 unit-separated points in the plane is the
unique root `z` of the explicit degree-22 polynomial `P10` in `[7.71, 7.72]`, and the
minimizer is unique up to isometry (`h 10 = 1`).

The chain, each link a named theorem:

1. `N10Replay.n10_program_accepted : ProgramAccepted env10` — the regenerated replay program of
   `n = 10` is accepted by the VM (kernel evaluation of the generated shards);
2. `N101213Sound.cover10_of_accepted` — root-layer soundness
   (`N101213RootSound.cover10_of_programAccepted`, `rootTablesOK10`) and chunk soundness
   (`leafChunk_closed10`, `chunkTables10`) give the covering hypothesis `Cover10`;
3. `N10Cert.n10_conditional` — the exact algebra of `P10` and `S10`, the Lemma 3.1 frames and
   global soundness of the core.

Variants with the certificate's and the seal's tighter brackets and with `∃!` follow from the
corresponding `N10Cert.n10_conditional_*` theorems in the same way.
-/

@[expose] public section

namespace N10Final

open Erdos103 N10Cert

/-- **Erdős #103 for `n = 10`**: `D(10)² = z` for the unique root `z ∈ [7.71, 7.72]` of `P10`,
and the minimizer is unique up to isometry (`h 10 = 1`). -/
theorem n10_main :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional (N101213Sound.cover10_of_accepted N10Replay.n10_program_accepted)

/-- `n10_main` in `∃!` form. -/
theorem n10_main_existsUnique :
    (∃! z : ℝ, z ∈ Set.Icc (771 / 100 : ℝ) (772 / 100) ∧ P10 z = 0 ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional_existsUnique (N101213Sound.cover10_of_accepted N10Replay.n10_program_accepted)

/-- `n10_main` on the 50-decimal bracket of seal 009. -/
theorem n10_main_seal :
    (∃ z : ℝ, P10 z = 0 ∧ (zSealLo : ℝ) ≤ z ∧ z ≤ (zSealHi : ℝ) ∧
      (∀ w : ℝ, (zSealLo : ℝ) ≤ w → w ≤ (zSealHi : ℝ) → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional_seal (N101213Sound.cover10_of_accepted N10Replay.n10_program_accepted)

end N10Final
