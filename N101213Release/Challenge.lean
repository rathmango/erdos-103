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
# Erdős Problem #103 at `n = 10, 12, 13`: exact minimum diameters and congruence uniqueness (Challenge)

Self-contained Challenge statements over Mathlib alone. The core problem definitions
(`Erdos103.Plane`, `Erdos103.IsSeparated'`, `Erdos103.separatedSets`, `Erdos103.IsMinimiser`,
`Erdos103.Congruent`, `Erdos103.h`, `Erdos103.diamImage`, `Erdos103.minDiam`) are copied verbatim
from `PALOMAR-2026-11-30-000030` (`Challenge.lean`) and `PALOMAR-2026-12-09-000040`
(`N11Gate2/N11FullChallenge.lean`); they restate `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/103.lean`) up to the `Plane`/`ℝ²` abbreviation and the
`Erdos103.IsSeparated'` namespace.

`Erdos103.minDiam n` is the least diameter of `n` points in `ℝ²` with pairwise distances at
least `1`, and `Erdos103.h n ∈ ℕ∞` counts the minimisers up to planar isometry (reflections
included).

Five theorems are stated. For each `n ∈ {10, 12, 13}` they give the exact value of
`Erdos103.minDiam n` and `Erdos103.h n = 1`:

* `N101213Release.erdos103_n10`, `N101213Release.erdos103_n10_seal`: `minDiam 10 = √z` with `z`
  the unique root of an explicit degree-22 polynomial in `[7.71, 7.72]` (resp. in a bracket
  of width about `1.19·10⁻³⁴`), and `h 10 = 1`;
* `N101213Release.erdos103_n12`: `minDiam 12 = √(5 + 2√3)` and `h 12 = 1`;
* `N101213Release.erdos103_n13`, `N101213Release.erdos103_n13_seal`: `minDiam 13 = √z` with `z`
  the unique root of an explicit degree-18 polynomial in `[9.93, 9.94]` (resp. in a bracket
  of width about `2.0·10⁻³⁸`), and `h 13 = 1`.

Scope note: the companion manuscript (Zenodo `10.5281/zenodo.25035738`) also determines the
symmetry groups of the minimisers (Theorem 1.2) and their unit equilateral triangle counts
(Corollary 1.3), and states the irreducibility and total real-root counts of the polynomials.
None of these is stated here.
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

namespace N101213Release

/-! ### Principal theorems -/

/-- **`n = 10` (paper Theorem 1.1(a)).** `D(10)² = z` for the unique real root `z` of the
monic degree-22 integer polynomial `P₁₀` in `[7.71, 7.72]`, and the minimiser is unique up to
planar isometry (`h 10 = 1`). -/
public theorem erdos103_n10 :
    (∃ z : ℝ,
        (z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
            + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
            - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
            - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
            - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3241) = 0 ∧
        771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
        (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 →
          (w ^ 22 - 16 * w ^ 21 + 83 * w ^ 20 - 132 * w ^ 19 + 240 * w ^ 18 - 8260 * w ^ 17
            + 72477 * w ^ 16 - 328324 * w ^ 15 + 971449 * w ^ 14 - 2184966 * w ^ 13 + 4394183 * w ^ 12
            - 8779564 * w ^ 11 + 16603299 * w ^ 10 - 26716230 * w ^ 9 + 34351525 * w ^ 8
            - 34449092 * w ^ 7 + 26633235 * w ^ 6 - 15671358 * w ^ 5 + 6869635 * w ^ 4
            - 2160096 * w ^ 3 + 456488 * w ^ 2 - 57530 * w + 3241) = 0 → w = z) ∧
        Erdos103.minDiam 10 = Real.sqrt z) ∧
      Erdos103.h 10 = 1 := sorry

/-- **`n = 10`, tight bracket.** The same statement with the root isolated in an interval with
endpoints written to 50 decimals and width `11899478113889597·10⁻⁵⁰ ≈ 1.19·10⁻³⁴`, which fixes
`z = 7.713455164156201887590456626646761…` to 33 decimals. The interval lies inside the paper's
30-digit enclosure of `z₁₀*`. -/
public theorem erdos103_n10_seal :
    (∃ z : ℝ,
        (z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
            + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
            - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
            - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
            - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3241) = 0 ∧
        (771345516415620188759045662664676161537345489159702 : ℝ) / 10 ^ 50 ≤ z ∧ z ≤ (771345516415620188759045662664676173436823603049299 : ℝ) / 10 ^ 50 ∧
        (∀ w : ℝ, (771345516415620188759045662664676161537345489159702 : ℝ) / 10 ^ 50 ≤ w → w ≤ (771345516415620188759045662664676173436823603049299 : ℝ) / 10 ^ 50 →
          (w ^ 22 - 16 * w ^ 21 + 83 * w ^ 20 - 132 * w ^ 19 + 240 * w ^ 18 - 8260 * w ^ 17
            + 72477 * w ^ 16 - 328324 * w ^ 15 + 971449 * w ^ 14 - 2184966 * w ^ 13 + 4394183 * w ^ 12
            - 8779564 * w ^ 11 + 16603299 * w ^ 10 - 26716230 * w ^ 9 + 34351525 * w ^ 8
            - 34449092 * w ^ 7 + 26633235 * w ^ 6 - 15671358 * w ^ 5 + 6869635 * w ^ 4
            - 2160096 * w ^ 3 + 456488 * w ^ 2 - 57530 * w + 3241) = 0 → w = z) ∧
        Erdos103.minDiam 10 = Real.sqrt z) ∧
      Erdos103.h 10 = 1 := sorry

/-- **`n = 12` (paper Theorem 1.1(b)).** `D(12) = √(5 + 2√3)`, and the minimiser is unique up to
planar isometry (`h 12 = 1`). -/
public theorem erdos103_n12 :
    Erdos103.minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ Erdos103.h 12 = 1 := sorry

/-- **`n = 13` (paper Theorem 1.1(c)).** `D(13)² = z` for the unique real root `z` of the
monic degree-18 integer polynomial `P₁₃` in `[9.93, 9.94]`, and the minimiser is unique up to
planar isometry (`h 13 = 1`). -/
public theorem erdos103_n13 :
    (∃ z : ℝ,
        (z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
            + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
            + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
            - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439) = 0 ∧
        993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
        (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 →
          (w ^ 18 - 22 * w ^ 17 + 182 * w ^ 16 - 882 * w ^ 15 + 2638 * w ^ 14 + 2513 * w ^ 13
            + 8477 * w ^ 12 - 498360 * w ^ 11 + 1369615 * w ^ 10 + 3837571 * w ^ 9 - 19128796 * w ^ 8
            + 12844442 * w ^ 7 + 45552497 * w ^ 6 - 97943616 * w ^ 5 + 79165406 * w ^ 4
            - 30073926 * w ^ 3 + 5748313 * w ^ 2 - 1191972 * w + 218439) = 0 → w = z) ∧
        Erdos103.minDiam 13 = Real.sqrt z) ∧
      Erdos103.h 13 = 1 := sorry

/-- **`n = 13`, tight bracket.** The same statement with the root isolated in an interval with
endpoints written to 50 decimals and width `2000000000001·10⁻⁵⁰ ≈ 2.0·10⁻³⁸`, which fixes
`z = 9.9300357887730309050644953808958608283…` to 37 decimals. The interval lies inside the
paper's 30-digit enclosure of `z₁₃*`. -/
public theorem erdos103_n13_seal :
    (∃ z : ℝ,
        (z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
            + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
            + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
            - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439) = 0 ∧
        (993003578877303090506449538089586082833212207330992 : ℝ) / 10 ^ 50 ≤ z ∧ z ≤ (993003578877303090506449538089586082835212207330993 : ℝ) / 10 ^ 50 ∧
        (∀ w : ℝ, (993003578877303090506449538089586082833212207330992 : ℝ) / 10 ^ 50 ≤ w → w ≤ (993003578877303090506449538089586082835212207330993 : ℝ) / 10 ^ 50 →
          (w ^ 18 - 22 * w ^ 17 + 182 * w ^ 16 - 882 * w ^ 15 + 2638 * w ^ 14 + 2513 * w ^ 13
            + 8477 * w ^ 12 - 498360 * w ^ 11 + 1369615 * w ^ 10 + 3837571 * w ^ 9 - 19128796 * w ^ 8
            + 12844442 * w ^ 7 + 45552497 * w ^ 6 - 97943616 * w ^ 5 + 79165406 * w ^ 4
            - 30073926 * w ^ 3 + 5748313 * w ^ 2 - 1191972 * w + 218439) = 0 → w = z) ∧
        Erdos103.minDiam 13 = Real.sqrt z) ∧
      Erdos103.h 13 = 1 := sorry

end N101213Release

end
