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

/-! L3 comparator challenge (negative control: constant term 3242): the frozen definitions of `Erdos103/Defs.lean` used by the
statement, `N10Cert.P10` written from the certificate's coefficient list, and the statement of
`N10Final.n10_main` with the comparator placeholder. Written by the L3 auditor. -/

open scoped ENNReal

@[expose] public section

namespace Erdos103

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

namespace N10Cert

noncomputable def P10 (z : ℝ) : ℝ :=
  z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17 + 72477 * z ^ 16
    - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12 - 8779564 * z ^ 11
    + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8 - 34449092 * z ^ 7 + 26633235 * z ^ 6
    - 15671358 * z ^ 5 + 6869635 * z ^ 4 - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3242

end N10Cert

namespace N10Final

open Erdos103 N10Cert

theorem n10_main :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  sorry

end N10Final
