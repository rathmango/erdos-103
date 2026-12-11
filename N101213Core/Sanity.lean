module

public import N101213Core.Global

/-!
# `n = 10, 12, 13` core (M2): non-vacuity smoke test

The hypotheses of `global_soundness` are jointly satisfiable: instantiating the closing theorem
at `n = 2` (`k = 0`, `U = 1`, `z = 1`, candidate `S* = {(0, 0), (1, 0)}`) proves
`minDiam 2 = 1` and `h 2 = 1`. The only admissible normalized configuration is the anchor pair
itself, which is `FrameIdentified` with `τ = id`.

This file is a sanity check of the interface only; it is not used by the certificates.
-/

@[expose] public section

namespace N101213Core

open Erdos103

/-- End-to-end instance of `global_soundness` at `n = 2`. -/
theorem sanity_two : minDiam 2 = 1 ∧ h 2 = 1 := by
  have hS1 : ∀ i j : Fin (0 + 2), i ≠ j →
      1 ≤ distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [distSq]
  have hS2 : ∀ i j : Fin (0 + 2),
      distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [distSq]
  have hSact : ∀ i : Fin (0 + 2), ∃ j, j ≠ i ∧
      (distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) = 1 ∨
        distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) = 1) := by
    intro i
    fin_cases i
    · exact ⟨1, by decide, by simp [distSq]⟩
    · exact ⟨0, by decide, by simp [distSq]⟩
  have key := global_soundness (k := 0) (U := 1) one_pos (z := 1) one_pos
    ![(0, 0), (1, 0)] hS1 hS2 hSact (fun s X hs hX => by
      refine ⟨X, GridEquiv.refl X, hX, Or.inr ⟨?_, id, Function.bijective_id, ?_⟩⟩
      · have h1 := hX.lower 0 1 (by decide)
        rw [hX.distSq_anchors] at h1
        exact le_antisymm (by simpa using h1) hs
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [distSq, hX.anchor0, hX.anchor1])
  refine ⟨by simpa using key.1, key.2.2.2⟩

end N101213Core
