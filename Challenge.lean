module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem #103 — Sharp Onset (`n ≤ 7` vs `n = 8`), Planar Lattice Obstructions, and Constructive Families

Challenge statements for Project 103 (`github:rathmango/erdos-103`, `v1.2.0`), self-contained
over canonical Mathlib. All `v1.0.0` (`PALOMAR-2026-11-30-000030`) problem and planar-lattice
definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`, `h`,
`diamImage`, `minDiam`, `a2Vec`, `a2Lattice`, `IsTriangularLatticeSubset`, `planarLattice`,
`covolume`, `IsLatticeSubset`) are preserved verbatim from `v1.0.0`. Upstream
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/103.lean` and
`FormalConjecturesForMathlib`'s `Metric.IsSeparated'`) defines `separatedSets`, `IsMinimiser`,
`Congruent`, and `h` with the same construction up to the `Plane`/`ℝ²` abbreviation and
`Erdos103.IsSeparated'` namespace, whereas `diamImage`, `minDiam`, the planar-lattice
definitions, `unitNeighbors`, and `sqSum` are project-defined auxiliaries.

Erdős Problem #103 asks whether `h(n) → ∞` as `n → ∞`, where `h(n)` counts the number of
pairwise incongruent (modulo planar isometries `Plane ≃ᵢ Plane`, including reflections)
unit-separated `n`-point sets in `ℝ²` minimizing Euclidean diameter `minDiam n`.
Both Erdős Problem #103 (`h(n) → ∞`) and its weaker variant `2 ≤ h(n)` for all large `n`
remain open. This Challenge states 25 machine-checked theorems organized into four pillars:

1. **Exact Small-`n` Diameters (`n ≤ 8`), Uniqueness (`n ≤ 7`) & Sharp Onset at `n = 8` (9 unconditional theorems):**
   - `minDiam_four`, `minDiam_five`, `minDiam_six`, `minDiam_seven`, `minDiam_eight`:
     exact minimal diameters for `4 ≤ n ≤ 8` (classical unit square for `n = 4`;
     Bateman–Erdős 1951 for `n = 5, 6, 7`; Bezdek–Fodor 1999 for `n = 8`; `n ≤ 3` also proved
     in `Erdos103/SmallN.lean`).
   - `h_eq_one_of_le_seven`: `∀ n ≤ 7, h n = 1` (unique minimiser up to congruence).
   - `h_eight`: `h 8 = ⊤` (infinitely many pairwise incongruent diameter minimisers at `n = 8`,
     proved unconditionally).
   - `least_n_two_le_h`, `least_n_h_eq_top`: `n = 8` is simultaneously the exact least integer
     with `2 ≤ h n` and with `h n = ⊤`.
2. **Original `v1.0.0` Flagships (`PALOMAR-2026-11-30-000030`, 4 theorems — preserved verbatim):**
   - `exists_noncongruent_48_equal_diam_and_two_le_h`: exact algebraic `n = 48` non-congruent
     equal-diameter pair with `44.97 < D² < 44.99` satisfying the degree-6 polynomial
     `x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0`.
   - `eventually_not_isMinimiser_of_covolume_gt`: strict covolume `> √3 / 2` lattice exclusion.
   - `eventually_h_eq_top_of_triangularLattice_minimiser`: `A₂`-minimiser bridge theorem.
   - `eventually_h_eq_top_of_lattice_minimiser`: general unit-separated planar lattice dichotomy.
3. **Uniform Covolume Exclusion, Quantitative Lattice Defects & Interior Caging (5 theorems):**
   - `eventually_uniform_not_isMinimiser_of_covolume_ge`: uniform covolume-gap `≥ √3 / 2 + η`
     exclusion across unit-separated planar lattices with `N(η)` independent of `(v₁, v₂)`.
   - `eventually_lattice_defect_linear_of_covolume_gt`: unconditional `Ω(n)` off-lattice defect
     lower bound for any planar lattice of covolume `> √3 / 2`.
   - `eventually_lattice_defect_gt_pow`: quantitative `> n^{1/m}` (`∀ m ≥ 9`) off-lattice defect
     lower bound for every unit-separated planar lattice whenever `h n < ⊤`.
   - `three_le_unitNeighbor_card_of_interior`, `h_eq_top_of_interior_deg_le_two`: every interior
     point of a minimiser (`n ≥ 2`) with `h n < ⊤` has unit-distance degree at least `3`
     (contrapositively, any interior point of degree `≤ 2` forces `h n = ⊤`).
4. **Constructive Multiplicity Families & CurvedHex `6k`-gon Refutation (7 theorems):**
   - `h_55_eq_top_of_minDiam_eq`: conditional `h 55 = ⊤` (infinitely many pairwise incongruent
     diameter minimisers) if `minDiam 55 = 2√13`.
   - `exists_three_noncongruent_61_equal_diam`, `three_le_h_61_of_minDiam_eq`: three pairwise
     incongruent 61-point configurations adapted from the Lubachevsky–Graham `24`-gon family
     (including a `sqSum`-equal non-congruent pair) at exact diameter `1 / sin(π / 24)`.
   - `exists_curvedHex_family`, `curvedHex_h_lower_bound`, `twelve_le_h_91_of_minDiam_eq`:
     general `max 1 ((k - 1)! / 2)` pairwise incongruent `6k`-gon family adapted from
     Lubachevsky–Graham (1997) for all `k ≥ 1` at `n = 1 + 3k(k + 1)` and exact diameter
     `1 / sin(π / (6k))`, together with the `k = 5`, `n = 91` conditional specialization
     `12 ≤ h 91`.
   - `minDiam_curvedHex_lt_of_eight_le`: unconditional refutation of `6k`-gon diameter optimality
     for every `k ≥ 8` (`n ≥ 217`), proved via explicit rational-centre `A₂` disk cuts for
     `k = 8, 9` (`n = 217, 271`) and the asymptotic lattice-averaging bound
     `(π / 4) * minDiam n ^ 2 ≤ (√3 / 2) * n` with elementary trigonometric bounds for `k ≥ 10`
     (`n ≥ 331`).
-/

open scoped BigOperators ENNReal Classical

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

/-! ### Planar Lattice & Structural Auxiliary Definitions -/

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

/-- The unit-distance neighbors of `p` inside `A`: `{q ∈ A | q ≠ p ∧ dist p q = 1}`. -/
noncomputable def unitNeighbors (A : Finset Plane) (p : Plane) : Finset Plane := by
  classical
  exact A.filter (fun q => q ≠ p ∧ dist p q = 1)

/-- Isometry invariant: sum of all ordered squared pairwise distances in `A`. -/
noncomputable def sqSum (A : Finset Plane) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, dist p q ^ 2

/-! ### Pillar 1: Exact Small-`n` Diameters (`n ≤ 8`), Uniqueness (`n ≤ 7`) & Sharp Onset at `n = 8` -/

/-- Exact minimal diameter at `n = 4`: `minDiam 4 = √2` (unit square). -/
theorem minDiam_four : minDiam 4 = Real.sqrt 2 := by
  sorry

/-- **Bateman–Erdős (1951), `n = 5`:** Exact minimal diameter `minDiam 5 = (1 + √5) / 2`. -/
theorem minDiam_five : minDiam 5 = (1 + Real.sqrt 5) / 2 := by
  sorry

/-- **Bateman–Erdős (1951), `n = 6`:** Exact minimal diameter `minDiam 6 = √((5 + √5) / 2)`. -/
theorem minDiam_six : minDiam 6 = Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  sorry

/-- **Bateman–Erdős (1951), `n = 7`:** Exact minimal diameter `minDiam 7 = 2`. -/
theorem minDiam_seven : minDiam 7 = 2 := by
  sorry

/-- **Bezdek–Fodor (1999), `n = 8` (Unconditional):**
Exact minimal diameter `minDiam 8 = 1 / (2 * sin(π / 14))`. -/
theorem minDiam_eight : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14)) := by
  sorry

/-- **Complete Uniqueness Below `n = 8` (Bateman–Erdős 1951 & Small-`n` Baselines):**
For every `n ≤ 7`, the minimal-diameter unit-separated `n`-point set is unique up to congruence. -/
theorem h_eq_one_of_le_seven {n : ℕ} (hn : n ≤ 7) : h n = 1 := by
  sorry

/-- **Unconditional Infinitely Many Minimisers at `n = 8` (Bezdek–Fodor 1999 + Free-Point Release):**
There are infinitely many pairwise incongruent diameter minimisers at `n = 8` (`Erdos103.h 8 = ⊤`). -/
theorem h_eight : h 8 = ⊤ := by
  sorry

/-- **Sharp Onset of Non-Uniqueness for Erdős Problem #103:**
`n = 8` is the least natural number with `2 ≤ h n`. -/
theorem least_n_two_le_h : IsLeast {n : ℕ | (2 : ℕ∞) ≤ h n} 8 := by
  sorry

/-- **Sharp Onset of Infinitely Many Minimisers for Erdős Problem #103:**
`n = 8` is the least natural number with `h n = ⊤`. -/
theorem least_n_h_eq_top : IsLeast {n : ℕ | h n = ⊤} 8 := by
  sorry

/-! ### Pillar 2: Original `v1.0.0` Flagships (`PALOMAR-2026-11-30-000030`) -/

/-- **Unconditional Exact Algebraic `n = 48` Non-Congruent Twins & Conditional Multiplicity:**
There exists an exact diameter `D > 0` with `44.97 < D² < 44.99` satisfying the degree-6 polynomial
`x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0` at `x = D²` such that
`minDiam 48 ≤ D`, there exist two pairwise incongruent unit-separated 48-point configurations both
of diameter `D`, and if `minDiam 48 = D` then `2 ≤ Erdos103.h 48`. -/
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

/-! ### Pillar 3: Uniform Covolume Exclusion, Quantitative Lattice Defects & Interior Caging -/

/-- **Uniform Covolume-Gap Exclusion Theorem (Unconditional):**
For every `η > 0`, there is a threshold `N(η)` independent of `(v₁, v₂)` such that for all
`n ≥ N(η)`, no unit-separated planar lattice of covolume `≥ √3 / 2 + η` contains an isometric
copy of an `n`-point diameter minimiser. -/
theorem eventually_uniform_not_isMinimiser_of_covolume_ge {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      ∀ v₁ v₂ : Plane,
        (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) →
        Real.sqrt 3 / 2 + η ≤ covolume v₁ v₂ →
        ¬ ∃ A : Finset Plane, IsMinimiser n A ∧ IsLatticeSubset v₁ v₂ A := by
  sorry

/-- **Unconditional Linear Defect Obstruction (`covolume > √3 / 2`):**
For every planar lattice `Λ(v₁, v₂)` with `Δ = covolume v₁ v₂ > √3 / 2` and every `ε > 0`,
for all sufficiently large `n`, every `n`-point diameter minimiser places at least
`(1 - √3 / (2 Δ) - ε) * n` points outside every isometric copy of `Λ`. -/
theorem eventually_lattice_defect_linear_of_covolume_gt (v₁ v₂ : Plane)
    (hgt : Real.sqrt 3 / 2 < covolume v₁ v₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
        (1 - Real.sqrt 3 / (2 * covolume v₁ v₂) - ε) * (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  sorry

/-- **General Unit-Separated Planar Lattice Quantitative Defect Theorem (`∀ m ≥ 9`):**
For every unit-separated planar lattice `Λ(v₁, v₂)` and every integer `m ≥ 9`, for all
sufficiently large `n`, if `h n < ⊤`, then every `n`-point diameter minimiser places strictly
more than `n^{1/m}` points outside every isometric copy of `Λ(v₁, v₂)`. -/
theorem eventually_lattice_defect_gt_pow (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    (m : ℕ) (hm : 9 ≤ m) :
    ∀ᶠ n in Filter.atTop,
      h n < ⊤ →
        ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
          n < ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card ^ m := by
  sorry

/-- **Interior Minimum-Degree Obstruction:**
For every `n ≥ 2` with `h n < ⊤`, every interior point `p ∈ A ∩ interior (convexHull ℝ A)`
of every `n`-point minimiser `A` has at least `3` unit-distance neighbors in `A`. -/
theorem three_le_unitNeighbor_card_of_interior {n : ℕ} (hn : 2 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hpInt : p ∈ interior (convexHull ℝ (A : Set Plane))) :
    3 ≤ (unitNeighbors A p).card := by
  sorry

/-- **Interior Degree-≤2 Release Theorem (Contrapositive):**
If an `n`-point minimiser (`n ≥ 2`) contains an interior point with at most `2` unit-distance
neighbors, then `h n = ⊤`. -/
theorem h_eq_top_of_interior_deg_le_two {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hpInt : p ∈ interior (convexHull ℝ (A : Set Plane)))
    (hdeg : (unitNeighbors A p).card ≤ 2) :
    h n = ⊤ := by
  sorry

/-! ### Pillar 4: Constructive Multiplicity Families & CurvedHex `6k`-gon Refutation -/

/-- **Conditional Infinitely Many Minimisers at `n = 55`:**
If `minDiam 55 = 2√13`, then `h 55 = ⊤` (infinitely many pairwise incongruent diameter minimisers). -/
theorem h_55_eq_top_of_minDiam_eq (hmin : minDiam 55 = 2 * Real.sqrt 13) :
    h 55 = ⊤ := by
  sorry

/-- **Unconditional `n = 61` Non-Congruent Triplet (`24`-gon Lubachevsky–Graham Family):**
Three pairwise incongruent unit-separated 61-point configurations sharing the exact diameter
`1 / sin(π / 24)`, with `sqSum A = sqSum C` (`sqSum`-equal non-congruent pair) and
`sqSum A ≠ sqSum B`. -/
theorem exists_three_noncongruent_61_equal_diam :
    ∃ A B C : Finset Plane,
      A ∈ separatedSets 61 ∧
      B ∈ separatedSets 61 ∧
      C ∈ separatedSets 61 ∧
      Metric.diam (A : Set Plane) = 1 / Real.sin (Real.pi / 24) ∧
      Metric.diam (B : Set Plane) = 1 / Real.sin (Real.pi / 24) ∧
      Metric.diam (C : Set Plane) = 1 / Real.sin (Real.pi / 24) ∧
      sqSum A = sqSum C ∧
      sqSum A ≠ sqSum B ∧
      ¬ Congruent A B ∧
      ¬ Congruent A C ∧
      ¬ Congruent B C := by
  sorry

/-- **Conditional Multiplicity at `n = 61`:** If `minDiam 61 = 1 / sin(π / 24)`, then `3 ≤ h 61`. -/
theorem three_le_h_61_of_minDiam_eq
    (hmin : minDiam 61 = 1 / Real.sin (Real.pi / 24)) :
    (3 : ℕ∞) ≤ h 61 := by
  sorry

/-- **General Lubachevsky–Graham Curved-Hexagon Family (`∀ k ≥ 1`, Unconditional):**
At `n = 1 + 3k(k + 1)`, there exist `max 1 ((k - 1)! / 2)` pairwise incongruent unit-separated
`n`-point configurations all sharing the exact diameter `1 / sin(π / (6k))`. -/
theorem exists_curvedHex_family {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset (Finset Plane),
      S.card = max 1 ((k - 1).factorial / 2) ∧
      (∀ A ∈ S, A ∈ separatedSets (1 + 3 * k * (k + 1)) ∧
        Metric.diam (A : Set Plane) = 1 / Real.sin (Real.pi / (6 * (k : ℝ)))) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B) := by
  sorry

/-- **Conditional Curved-Hexagon Multiplicity Lower Bound (`∀ k ≥ 1`):**
If `minDiam (1 + 3k(k + 1)) = 1 / sin(π / (6k))`, then `max 1 ((k - 1)! / 2) ≤ h (1 + 3k(k + 1))`
(note: the optimality hypothesis is provably false for `k ≥ 8` by `minDiam_curvedHex_lt_of_eight_le`). -/
theorem curvedHex_h_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (hmin : minDiam (1 + 3 * k * (k + 1)) = 1 / Real.sin (Real.pi / (6 * (k : ℝ)))) :
    ((max 1 ((k - 1).factorial / 2) : ℕ) : ℕ∞) ≤ h (1 + 3 * k * (k + 1)) := by
  sorry

/-- **Conditional `12 ≤ h 91` Instance (`k = 5`):**
If `minDiam 91 = 1 / sin(π / 30)`, then `12 ≤ h 91`. -/
theorem twelve_le_h_91_of_minDiam_eq
    (hmin : minDiam 91 = 1 / Real.sin (Real.pi / 30)) :
    (12 : ℕ∞) ≤ h 91 := by
  sorry

/-- **Unconditional Curved-Hexagon `6k`-gon Refutation (`∀ k ≥ 8`, `n ≥ 217`):**
For every `k ≥ 8`, the Lubachevsky–Graham `6k`-gon diameter `1 / sin(π / (6k))` is strictly
suboptimal at `n = 1 + 3k(k + 1)` (proved via explicit rational-centre `A₂` disk cuts for
`k = 8, 9` and via the lattice-averaging bound `(π / 4) * minDiam n ^ 2 ≤ (√3 / 2) * n` with
elementary trigonometric inequalities for `k ≥ 10`). -/
theorem minDiam_curvedHex_lt_of_eight_le {k : ℕ} (hk : 8 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
  sorry

end Erdos103
