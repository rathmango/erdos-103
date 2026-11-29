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
# Erdős Problem #103 — Exact Algebraic `n = 48` Non-Congruent Twins and Planar Lattice Dichotomy

Challenge statements for Project 103 (`github:rathmango/erdos-103`), self-contained over
canonical Mathlib. The core problem definitions (`Plane`, `IsSeparated'`, `separatedSets`,
`IsMinimiser`, `Congruent`, `h`) match `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/103.lean` and `Metric.IsSeparated'`) up to the
`Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace.

Erdős Problem #103 asks whether `h(n) → ∞` as `n → ∞`, where `h(n)` counts the number of
pairwise incongruent (modulo planar isometries `Plane ≃ᵢ Plane`, including reflections)
unit-separated `n`-point sets in `ℝ²` minimizing Euclidean diameter `minDiam n`.
Both Erdős Problem #103 (`h(n) → ∞`) and its weaker variant `2 ≤ h(n)` for all large `n`
remain open. This Challenge states four machine-checked constructive and asymptotic theorems
around the problem:

1. `exists_noncongruent_48_equal_diam_and_two_le_h` (**Unconditional Exact Algebraic `n = 48`
   Non-Congruent Pair & Conditional Multiplicity**):
   Explicit exact algebraic construction of two pairwise incongruent unit-separated 48-point
   configurations sharing the exact same diameter `D` (`44.97 < D² < 44.99`, which isolates
   the largest real root `≈ 44.9816882247` of the irreducible sextic
   `x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0`), proving
   `minDiam 48 ≤ D` unconditionally and `minDiam 48 = D → 2 ≤ h 48` conditionally on global
   optimality at `n = 48`. *(Local rigidity and zero-rattler status of both configurations
   are verified numerically via Krawczyk/LP certificates in `experiments/` and are not part of
   this formal Lean statement.)*
2. `eventually_not_isMinimiser_of_covolume_gt` (**Unconditional & Non-Vacuous Strict Covolume
   Exclusion**):
   Any planar lattice `Λ = ℤ v₁ + ℤ v₂` with `covolume v₁ v₂ > √3 / 2` contains no isometric
   copy of an `n`-point diameter minimiser for all sufficiently large `n`.
3. `eventually_h_eq_top_of_triangularLattice_minimiser` (**Triangular-Lattice Minimiser
   Bridge Theorem**):
   Motivated by Erdős's `[Er94b]` discussion (recorded at `erdosproblems.com/99`, cf. `/103`)
   of the relationship between diameter minimisers and the triangular lattice: for all
   sufficiently large `n`, any `n`-point minimiser congruent to a subset of the unit
   triangular lattice `A₂` forces `h n = ⊤` (infinitely many incongruent minimisers).
4. `eventually_h_eq_top_of_lattice_minimiser` (**General Unit-Separated Planar Lattice
   Dichotomy**):
   For any planar lattice `Λ = ℤ v₁ + ℤ v₂` whose nonzero vectors have length `≥ 1` (which
   automatically implies full rank via Dirichlet's pigeonhole principle), for all sufficiently
   large `n`, if an `n`-point minimiser is congruent to a subset of `Λ`, then
   `covolume v₁ v₂ = √3 / 2` (so `Λ` is isometric to `A₂`) and `h n = ⊤`.
   *(Note: it is not known whether the lattice-minimiser antecedent in items 3–4 holds for
   arbitrarily large `n`; the contrapositive rules out all lattice minimisers whenever
   `h n < ⊤`, whereas items 1–2 are unconditionally non-vacuous.)*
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

/-! ### Compared Main Theorems -/

/-- **Unconditional Exact Algebraic `n = 48` Non-Congruent Twins & Conditional Multiplicity:**
There exists an exact diameter `D > 0` with `44.97 < D² < 44.99` (isolating the largest real
root `≈ 44.9816882247` of the irreducible sextic
`x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0`) such that `minDiam 48 ≤ D`,
there exist two pairwise incongruent unit-separated 48-point configurations both of diameter `D`,
and if `minDiam 48 = D` then `2 ≤ Erdos103.h 48`. -/
theorem exists_noncongruent_48_equal_diam_and_two_le_h :
    ∃ D : ℝ,
      0 < D ∧
      (4497 / 100 : ℝ) < D ^ 2 ∧
      D ^ 2 < (4499 / 100 : ℝ) ∧
      (let x := D ^ 2
       x ^ 6 - 74 * x ^ 5 + 1453 * x ^ 4 - 6944 * x ^ 3 +
         13760 * x ^ 2 - 12288 * x + 4096 = 0) ∧
      minDiam 48 ≤ D ∧
      (∃ A B : Finset Plane,
        A ∈ separatedSets 48 ∧ B ∈ separatedSets 48 ∧ ¬ Congruent A B ∧
        Metric.diam (A : Set Plane) = D ∧ Metric.diam (B : Set Plane) = D) ∧
      (minDiam 48 = D → (2 : ℕ∞) ≤ h 48) := by
  sorry

/-- **Strict Covolume Exclusion (Unconditional & Non-Vacuous):**
If a planar lattice `Λ(v₁, v₂)` has covolume strictly exceeding `√3 / 2`, then for all
sufficiently large `n`, no `n`-point diameter minimiser is congruent to a subset of `Λ`. -/
theorem eventually_not_isMinimiser_of_covolume_gt (v₁ v₂ : Plane)
    (hgt : Real.sqrt 3 / 2 < covolume v₁ v₂) :
    ∀ᶠ n in Filter.atTop,
      ¬ ∃ A : Finset Plane, IsMinimiser n A ∧ IsLatticeSubset v₁ v₂ A := by
  sorry

/-- **Triangular-Lattice Minimiser Bridge Theorem:**
For all sufficiently large `n : ℕ`, if an `n`-point diameter minimiser is congruent to a
subset of the unit triangular lattice `A₂`, then `Erdos103.h n = ⊤`. -/
theorem eventually_h_eq_top_of_triangularLattice_minimiser :
    ∀ᶠ n in Filter.atTop,
      (∃ A : Finset Plane, IsMinimiser n A ∧ IsTriangularLatticeSubset A) → h n = ⊤ := by
  sorry

/-- **General Unit-Separated Planar Lattice Dichotomy:**
Let `Λ = ℤ v₁ + ℤ v₂ ⊂ ℝ²` be any planar lattice whose nonzero integer combinations all have
length `≥ 1`. Then for all sufficiently large `n : ℕ`, if there exists an `n`-point diameter
minimiser congruent to a subset of `Λ`, then `covolume v₁ v₂ = √3 / 2` (so `Λ` is isometric
to `A₂`) and `Erdos103.h n = ⊤`. -/
theorem eventually_h_eq_top_of_lattice_minimiser (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) :
    ∀ᶠ n in Filter.atTop,
      (∃ A : Finset Plane, IsMinimiser n A ∧ IsLatticeSubset v₁ v₂ A) →
        covolume v₁ v₂ = Real.sqrt 3 / 2 ∧ h n = ⊤ := by
  sorry

end Erdos103
