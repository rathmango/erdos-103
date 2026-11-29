import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Bounds.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem 103 — Core Definitions

Core definitions matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/103.lean` and
`FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean`, Lean `v4.33.1`).
All declarations in this file are strictly `sorry`-free.
-/

open scoped ENNReal

namespace Erdos103

/-- The Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A set `s` is `≥ ε`-separated if distinct elements are pairwise at extended distance `≥ ε`.
Matches `Metric.IsSeparated'` in `FormalConjecturesForMathlib`. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

/-- On `ℝ²`, `IsSeparated' 1 s` is equivalent to pairwise Euclidean distance `≥ 1`. -/
theorem isSeparated'_one_iff_dist (s : Set Plane) :
    IsSeparated' 1 s ↔ s.Pairwise (fun x y => (1 : ℝ) ≤ dist x y) := by
  refine forall₅_congr fun x _ y _ _ => ?_
  dsimp only
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- The sets of `n` points in `ℝ²` whose pairwise distances are all at least `1`. -/
def separatedSets (n : ℕ) : Set (Finset Plane) :=
  {B | B.card = n ∧ IsSeparated' 1 (B : Set Plane)}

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
  ⟨IsometryEquiv.refl Plane, Set.image_id _⟩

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
