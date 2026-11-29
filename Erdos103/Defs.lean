import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Bounds.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Separated

/-!
# Erdős Problem 103 — Core Definitions

Core definitions matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/103.lean`, Lean `v4.33.1`).
All declarations in this file are strictly `sorry`-free.
-/

namespace Erdos103

/-- The Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The sets of `n` points in `ℝ²` whose pairwise distances are all at least `1`. -/
def separatedSets (n : ℕ) : Set (Finset Plane) :=
  {B | B.card = n ∧ Metric.IsSeparated' 1 (B : Set Plane)}

/-- `A` is a diameter minimiser for `n` if it is a unit-separated `n`-point set whose
diameter is minimal among all unit-separated `n`-point sets. -/
def IsMinimiser (n : ℕ) (A : Finset Plane) : Prop :=
  A ∈ separatedSets n ∧
    IsMinOn (fun B : Finset Plane => Metric.diam (B : Set Plane)) (separatedSets n) A

/-- Two finite sets of points in `ℝ²` are congruent if an isometry of `ℝ²` maps one onto the other. -/
def Congruent (A B : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) = (B : Set Plane)

/-- `h n` is the number of congruence classes of diameter minimisers for `n` unit-separated
points in `ℝ²`, valued in `ℕ∞` (`⊤` if infinitely many). -/
noncomputable def h (n : ℕ) : ℕ∞ :=
  ⨆ (S : Finset (Finset Plane)) (_ : (∀ A ∈ S, IsMinimiser n A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B), (S.card : ℕ∞)

theorem congruent_refl (A : Finset Plane) : Congruent A A :=
  ⟨IsometryEquiv.refl Plane, by simp⟩

theorem congruent_symm {A B : Finset Plane} (hAB : Congruent A B) : Congruent B A := by
  rcases hAB with ⟨f, hf⟩
  refine ⟨f.symm, ?_⟩
  rw [← hf, Set.image_image]
  simp

theorem congruent_trans {A B C : Finset Plane}
    (hAB : Congruent A B) (hBC : Congruent B C) : Congruent A C := by
  rcases hAB with ⟨f, hf⟩
  rcases hBC with ⟨g, hg⟩
  refine ⟨f.trans g, ?_⟩
  change (g ∘ f) '' (A : Set Plane) = (C : Set Plane)
  rw [Set.image_comp, hf, hg]

end Erdos103
