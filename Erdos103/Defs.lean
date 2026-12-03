module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem 103 — Core Definitions

Core definitions matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/103.lean` and
`FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean`) up to the
`Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace, together with the
diameter and planar-lattice definitions shared byte-for-byte with `Challenge.lean`.
All declarations in this file are strictly `sorry`-free.
-/

open scoped ENNReal

@[expose] public section

namespace Erdos103

/-! ### Core Problem Definitions -/

/-- The Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A set `s` is `≥ ε`-separated if distinct elements are pairwise at extended distance `≥ ε`.
Matches `Metric.IsSeparated'` in `FormalConjecturesForMathlib`. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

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

/-- The set of achievable diameters of unit-separated `n`-point sets in `ℝ²`. -/
noncomputable def diamImage (n : ℕ) : Set ℝ :=
  (fun B : Finset Plane => Metric.diam (B : Set Plane)) '' separatedSets n

/-- Minimum possible diameter `D(n)` of a unit-separated `n`-point set in `ℝ²`. -/
noncomputable def minDiam (n : ℕ) : ℝ :=
  sInf (diamImage n)

/-! ### Planar Lattice Definitions -/

/-- The lattice vector `a e₁ + b e₂ ∈ ℝ²` of the unit triangular lattice `A₂`. -/
noncomputable def a2Vec (p : ℤ × ℤ) : Plane :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2)]

/-- The unit triangular lattice `A₂ = {a e₁ + b e₂ : a, b ∈ ℤ}` in `ℝ²`. -/
noncomputable def a2Lattice : Set Plane :=
  Set.range a2Vec

/-- A finite planar point set `A` is an `A₂`-lattice configuration if some planar isometry
maps `A` into the unit triangular lattice `A₂`. -/
def IsTriangularLatticeSubset (A : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) ⊆ a2Lattice

/-- The planar lattice `Λ(v₁, v₂) = {a v₁ + b v₂ : a, b ∈ ℤ} ⊂ ℝ²`. -/
def planarLattice (v₁ v₂ : Plane) : Set Plane :=
  Set.range fun p : ℤ × ℤ => (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂

/-- The covolume `|det(v₁, v₂)| = |v₁(0) v₂(1) - v₂(0) v₁(1)|` of the lattice spanned by `v₁, v₂`. -/
def covolume (v₁ v₂ : Plane) : ℝ :=
  |v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1|

/-- `A` is congruent to a subset of the planar lattice `Λ(v₁, v₂)`. -/
def IsLatticeSubset (v₁ v₂ : Plane) (A : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) ⊆ planarLattice v₁ v₂

/-! ### Supporting Diametral-Hull Definitions & Basic Lemmas -/

/-- The diametral hull of a finite set `A`: all points in `ℝ²` at distance `≤ diam A` from every
point of `A` (i.e., points adjoinable to `A` without increasing the diameter). -/
def diamHull (A : Finset Plane) : Set Plane :=
  {z : Plane | ∀ x ∈ A, dist z x ≤ Metric.diam (A : Set Plane)}

/-- `A` unit-saturates its diametral hull if every point of `diamHull A` lies in the open unit
ball of at least one point of `A`. -/
def IsUnitSaturated (A : Finset Plane) : Prop :=
  ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1

/-- On `ℝ²`, `IsSeparated' 1 s` is equivalent to pairwise Euclidean distance `≥ 1`. -/
theorem isSeparated'_one_iff_dist (s : Set Plane) :
    IsSeparated' 1 s ↔ s.Pairwise (fun x y => (1 : ℝ) ≤ dist x y) := by
  refine forall₅_congr fun x _ y _ _ => ?_
  dsimp only
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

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
