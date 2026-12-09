module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem #103 at `n = 11` — Exact Minimum Diameter & Continuum Multiplicity (Challenge)

Self-contained Challenge statements over canonical Mathlib alone (`trust_level = high`),
matching the core problem definitions (`Erdos103.Plane`, `Erdos103.IsSeparated'`,
`Erdos103.separatedSets`, `Erdos103.IsMinimiser`, `Erdos103.Congruent`, `Erdos103.h`,
`Erdos103.diamImage`, `Erdos103.minDiam`) of `PALOMAR-2026-11-30-000030` (`Challenge.lean`)
and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/103.lean`, up to
the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace) verbatim.

Erdős Problem #103 asks whether `h(n) → ∞` as `n → ∞`, where `h(n) ∈ ℕ∞` counts pairwise
non-congruent (modulo the full planar isometry group `Plane ≃ᵢ Plane`, including reflections)
unit-separated `n`-point sets in `ℝ²` attaining the minimum Euclidean diameter `minDiam n`.
Both Erdős Problem #103 asymptotically and exact optimality at `n = 10` remain open.

This Challenge states two unconditional theorems for `n = 11`:
1. `N11Gate2.erdos103_minDiam_11`: `Erdos103.minDiam 11 = √z`, where `z ≥ 8` is the unique
   real root in `[8, ∞)` of `9z⁴ - 90z³ + 132z² - 6z + 19 = 0`, isolated to
   `[8.2222953116864506, 8.2222953116864507]` (`D(11) ≈ 2.86745450036900336`).
2. `N11Gate2.erdos103_h_11`: `Erdos103.h 11 = ⊤` (infinitely many pairwise non-congruent
   unit-separated 11-point diameter minimisers in `ℝ²`).

Scope note: Global geometric uniqueness of every 11-point minimiser as `B₁₀* ∪ {p}` (proved
in the companion manuscript `paper_n11/main.tex`, Zenodo `10.5281/zenodo.24939551`) and the
associated `n = 11` case of Erdős Problem #99 are not stated or proved in this entry.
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

end Erdos103

namespace N11Gate2

/-! ### Principal Theorems (`n = 11`, Unconditional) -/

/-- **Exact Minimum Diameter at `n = 11` (Unconditional):**
`Erdos103.minDiam 11 = √z`, where `z ≥ 8` is the unique real root in `[8, ∞)` of the
quartic `9z⁴ - 90z³ + 132z² - 6z + 19 = 0`, satisfying
`8.2222953116864506 ≤ z ≤ 8.2222953116864507`. -/
public theorem erdos103_minDiam_11 :
    ∃ z : ℝ,
      9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
      8 ≤ z ∧
      (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
      (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
      z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
      Erdos103.minDiam 11 = Real.sqrt z := sorry

/-- **Infinite Multiplicity at `n = 11` (Unconditional):**
There are infinitely many pairwise non-congruent (modulo full planar isometries `Plane ≃ᵢ Plane`)
unit-separated 11-point configurations in `ℝ²` attaining `Erdos103.minDiam 11`, i.e.,
`Erdos103.h 11 = ⊤`. -/
public theorem erdos103_h_11 :
    Erdos103.h 11 = ⊤ := sorry

end N11Gate2

end
