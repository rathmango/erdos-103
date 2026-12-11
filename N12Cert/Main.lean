module

public import N12Cert.Frames

/-!
# `N12Cert`: the conditional theorem for `n = 12`

`n12_conditional` — **covering hypothesis ⇒ `minDiam 12 = √(5 + 2√3)` and `h 12 = 1`.**

The covering hypothesis is the one of `N101213Core.global_soundness_of_boxCover` at
`k = 10`, `U = U12 = 2²⁵`, `z = z12 = 5 + 2√3`, `S = S12`: every admissible normalized
configuration is, up to relabelling and a planar isometry (`GridEquiv`), an admissible
configuration lying in a `BoxClosed` product box. Every other hypothesis of the closing
theorem is proved in `Candidate.lean`; the leaf rules that produce `BoxClosed` need only
`cutoff12` (interval, FBBT and Farkas rules) and `boxClosed_local_n12` (local leaves), all
proved here. No hypothesis about the candidate, the frames or the cutoff remains.
-/

@[expose] public section

namespace N12Cert

open N101213Core Erdos103

/-- The covering hypothesis of `n = 12` (box form): every admissible normalized configuration
with scale `s ≥ U12² / z12` is `GridEquiv` to an admissible configuration inside a `BoxClosed`
product box. -/
def Cover12 : Prop :=
  ∀ (s : ℝ) (X : Fin 12 → ℝ × ℝ), (U12 : ℝ) ^ 2 / z12 ≤ s → Admissible (k := 10) U12 s X →
    ∃ X', GridEquiv X X' ∧ Admissible (k := 10) U12 s X' ∧
      ∃ B : Fin 12 → IntBox, InBoxes B X' ∧ BoxClosed (k := 10) U12 z12 S12 B

/-- Full conclusion of the closing theorem for `n = 12` under the covering hypothesis. -/
theorem n12_global (hcover : Cover12) :
    minDiam 12 = Real.sqrt z12 ∧ IsMinimiser 12 (candidateSet S12) ∧
      (∀ A, IsMinimiser 12 A → Congruent A (candidateSet S12)) ∧ h 12 = 1 :=
  global_soundness_of_boxCover (k := 10) U12_pos z12_pos S12 S12_sep S12_le_z12 S12_active hcover

/-- **Conditional result for `n = 12`**: the covering hypothesis implies
`D(12) = √(5 + 2√3)` and `h(12) = 1`. -/
theorem n12_conditional (hcover : Cover12) :
    minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 :=
  ⟨(n12_global hcover).1, (n12_global hcover).2.2.2⟩

/-- The same conclusion from the abstract cover of `global_soundness` (cone-improvable or
frame-identified representatives instead of closed boxes). -/
theorem n12_conditional_of_cover
    (hcover : ∀ (s : ℝ) (X : Fin 12 → ℝ × ℝ), (U12 : ℝ) ^ 2 / z12 ≤ s →
      Admissible (k := 10) U12 s X →
      ∃ X', GridEquiv X X' ∧ Admissible (k := 10) U12 s X' ∧
        (ConeImprovable (k := 10) U12 s X' ∨ FrameIdentified (k := 10) U12 z12 S12 s X')) :
    minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 :=
  have key := global_soundness (k := 10) U12_pos z12_pos S12 S12_sep S12_le_z12 S12_active hcover
  ⟨key.1, key.2.2.2⟩

end N12Cert
