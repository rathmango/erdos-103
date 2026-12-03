module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem #103 (Paper 3) — Two-Sided Bulk Hexagonal Crystallinity, Micro-Gap-Immune Contact Planarity, Symmetry and Topological Rigidity Obstructions, and Exponential Pocket-Switch Multiplicity

Self-contained Mathlib-only Challenge specification for the third standalone formalization package
of Project 103 (`github:rathmango/erdos-103`, anchored at audited Cycle 25 commit `e7c36b6`),
covering **110 new machine-checked flagship theorems** across all 15 `sorry`-free Lean 4 modules
added in Cycles 21–25 (`15,720` lines added since Paper 2; `49` `sorry`-free `Erdos103/*.lean`
modules total) as **distinct comparator targets and statements** from Paper 1's 25 theorems
(`PALOMAR-2026-11-30-000030`, `v1.2.0`, Zenodo `10.5281/zenodo.24679838`) and Paper 2's 54 theorems
(`paper2-v2.0.0`, Zenodo `10.5281/zenodo.24742542`), building on earlier results from both
companion packages.

Core problem definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`,
`h`, `diamImage`, `minDiam`, `a2Vec`, `a2Lattice`, `IsTriangularLatticeSubset`, `planarLattice`,
`covolume`, `IsLatticeSubset`, `diamHull`, `unitNeighbors`, `diamPartners`, `incidentUnitEdges`,
`diamEdges`, plus `Paper3.secondOrderDefect`) are preserved verbatim from Paper 1 / Paper 2 and
`google-deepmind/formal-conjectures` (`103.lean`).
Erdős Problem #103 itself (`h(n) → ∞` as `n → ∞`, as well as `limsup h(n) ≥ 2`, eventual `h(n) ≥ 2`,
and exact `minDiam n` for `n ≥ 9`) remains unconditionally open. Throughout this file, `h n = ⊤` in
`ℕ∞` asserts the existence of infinitely many pairwise `E(2)`-incongruent `n`-point diameter
minimisers.

## Four Unified Sections (110 Flagship Theorems)

1. **Section I — Two-Sided Bulk Hexagonal Crystallinity, Micro-Gap-Immune `(1 + η)`-Contact
   Planarity, Harborth Stability, and Mandatory `$K_3$` Domain Fracture (42 theorems;
   `BulkCrystallinityAndDefectScaling`, `ApproximateHexagonStability`,
   `NearPlanarityAndHarborthStability`, `UnitContactAndDegreeBounds`,
   `K3DomainsAndCrystallinity`):**
   - Truncated Voronoi cell area floor `≥ √3 / 2` across all `p ∈ A` (including boundary/extreme
     sites) and strict area excesses `+ 1 / 92` (`η = 1 / 10`) and `+ 1 / 36` (`η = 1 / 7`) outside
     `nearDegSix A η`, paired with `(1 - 3η)` Chebyshev diameter shrinking to prove unconditional
     two-sided `Θ(D)` defect sandwiches (`(π/5 + (π/√3) c_n) D - 1 ≤ |A \ A_{6,1/10}| ≤ 475 D` and
     `(π/14 + (π/√3) c_n) D - 1 ≤ |A \ A_{6,1/7}| ≤ 190 D`), `1 - O(n^{-1/2})` bulk hexagonal
     crystallinity, and the two-sided near-unit Harborth edge sandwich `3n - 1425 D ≤ |E_{1/10}| <
     3n - (π(2√3 - 3)/20 + (π/√3) c_n) D + 1`.
   - Universal `(1 + η)`-kissing cap `≤ 6` (`0 ≤ η ≤ 1 / 7`), `< 2 / √3` neighbor cap `≤ 7`,
     quantitative `O(η)` hexagonal `rot60Vec`-orbit stability (`0 ≤ η ≤ 1 / 10`), sharp crossing-chord
     identity `4 ≤ d₁² + d₂²` forcing crossing-free planarity of `nearUnitEdges A η` for all
     `(1 + η)² < 2` (and exact unit struts at `η = 0`), frontier `(1 + η)`-degree cap `≤ 4`, and
     exact `η = 0` degree/Harborth bounds.
   - Isometric `A₂` embedding of every degree-6 star and every edge-sharing `$K_3$` connected domain
     `k3Domain A T₀`, eventual (`∀ᶠ n in Filter.atTop`, for all sufficiently large `n`)
     `(3 / 500) √n` non-single-domain fracture outside every single `k3Domain A T₀` (combining
     Paper 2's triangular-lattice defect theorem with single-`A₂` domain embedding), empty unit
     triangles with disjoint open interiors, and unit-triangle area packing
     `(√3 / 4) |T₁(A)| ≤ hullArea P`.

2. **Section II — Unconditional Local Weyl Equidistribution, Global Covering Radius, 2D
   Diametral-Cable Spanning, and Central / `$C_6$` / `$D_6$` Symmetry Obstructions (18 theorems;
   `WeylEquidistributionAndCavities`, `UnconditionalCablesAndHullConstants`,
   `ChiralWidthAndSymmetryObstruction`):**
   - Two-sided local Weyl ball-counting (`∀ n ≥ 3`, zero `h n < ⊤`), interior cavity bound `< 1 + ρ`,
     and unconditional boundary-inclusive global covering radius `< 8 √(minDiam n) + 1` (plus sharp
     defect-sensitive `1 + 2(E_w + E_out + ρ)`) on `diamHull A`.
   - Non-parallelism of distinct diametral cables, unconditional 2D spanning of `diamEdges A` and
     `2 ≤ |diamEdges A|` (`∀ n ≥ 3`), sharp conditional `Ω(√D)` extreme-point and cable lower bounds,
     and exact optimality of Lubachevsky–Graham `CurvedHex` at `k = 1` (`n = 7`, bracketing the
     survival window alongside Paper 2's `∀ k ≥ 6` refutation while `k ∈ {2, 3, 4, 5}` remain open).
   - Circumradius collapse `≤ D / 2`, even-cardinality `1 / 2`-ball central cavity, identical
     annihilation of centered odd support harmonics (`centeredOdd ≡ 0`) and concentric hull pinning
     under central symmetry, and `$C_6$` / `$D_6$` modulo-6 quantization (`n % 6 ∈ {0, 1}`, ruling
     out `$D_6$` symmetry for `4 / 6` of all integers `n`).

3. **Section III — Universal Unit-Graph Connectivity, Cayley Rotation, Cut/Bridge/Antipodal Arch
   Obstructions, Exact Triangle Conservation, Interior Degree-3 Forests, and Sharp Maxwell–Harborth
   Bounds (43 theorems; `UnitGraphConnectivityAndRotation`, `InfinitesimalRigidityAndSharpMaxwell`,
   `CutVerticesAndBridges`, `InteriorSparsityAndDegreeLaws`,
   `TriangleConservationAndStraightChains`, `AntipodalReleaseAndArchObstructions`):**
   - Pairwise distance injectivity release, rational `SO(2)` Cayley hinge-rotation release,
     continuous alternating chord-crossing (proved without algebraic topology), and universal
     pairwise-reachability unit-graph connectivity under `h n < ⊤` for all `n : ℕ` (vacuously
     satisfied for `n ≤ 1`).
   - Infinitesimal flex lower bound `3 ≤ dim V_flex` (`2 ≤ |A|`), infinitesimal rigidity active
     edge-type sum bound `2 |A| - 3 ≤ |E_unit| + |E_diam|` (counting unit and diametral edge sets
     separately, which double-counts when `diam A = 1`), unconditional `|ext(A)| ≤ π D(n)`,
     `+3`-sharpened Maxwell lower bound `2n - 2π D(n) + 1 ≤ |E_unit|`, and the sharp
     Maxwell–Harborth unit-edge sandwich.
   - Opposite-sign `det2` cross-cable torque laws and `≥ 2` cross cables across every unit
     cut-vertex, `≥ 2` cross cables (`3 ≤ n`), strict opposite hinge torques (`2 ≤ |A₂|`), and
     exterior-ray torque obstructions (`0 < lam ∨ 2 ≤ |A₂|`) across unit bridges, zero interior
     peninsulas, degree-1 extreme-leaf partner laws, exact equivalence
     `p ∈ ext(A) ↔ diamPartners A p ≠ ∅` (`2 ≤ n`, `h n < ⊤`), and `|ext(A)| + |A₁| ≤ 2 |E_diam(A)|`.
   - Exact unit-triangle / boundary-edge / degree-deficit conservation `3 |T₁| + ∑ (6 - d₁) + |E_b|
     + 2 |E₀| = 6 n`, Harborth unit-triangle upper bound `< 2n - (π/(3√3))(1 + 2 c_n) D + 2/3`,
     strict acyclicity (forest sparsity) and global upper bound on `interiorDegThree A`, and
     unconditional `h n = ⊤` releases from one-sided antipodal or collinear (`≥ 2`) unit stars
     (forcing strict two-sided `d₁ ≥ 4` interiority and banning straight chains at `d₁ ≤ 3` under
     `h n < ⊤`).

4. **Section IV — Fixed-Hull Interior Pocket-Switch Combinatorial Multiplicity and Infinite-Pocket
   Release (7 theorems; `PocketSwitchMultiplicity`):**
   - Extreme-point preservation under planar isometries, minimiser and extreme-set invariance across
     decoupled interior pocket configurations `pocketConfig B c`, injectivity of `pocketConfig B`,
     product and exponential multiplicity bounds `∏ |F_i| ≤ 2 |ext(A)| h(n)`, `2^k ≤ 2 |ext(A)| h(n)`,
     `2^k ≤ 2π D(n) (h n).toNat`, and `h n = ⊤` from a single infinite interior pocket.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### Core Problem & Planar Lattice Definitions (Preserved Verbatim from Paper 1 & Paper 2) -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

def separatedSets (n : ℕ) : Set (Finset Plane) :=
  {B | B.card = n ∧ IsSeparated' 1 (B : Set Plane)}

def IsMinimiser (n : ℕ) (A : Finset Plane) : Prop :=
  A ∈ separatedSets n ∧
    IsMinOn (fun B : Finset Plane => Metric.diam (B : Set Plane)) (separatedSets n) A

def Congruent (A B : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) = (B : Set Plane)

noncomputable def h (n : ℕ) : ℕ∞ :=
  ⨆ (S : Finset (Finset Plane)) (_ : (∀ A ∈ S, IsMinimiser n A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B), (S.card : ℕ∞)

noncomputable def diamImage (n : ℕ) : Set ℝ :=
  (fun B : Finset Plane => Metric.diam (B : Set Plane)) '' separatedSets n

noncomputable def minDiam (n : ℕ) : ℝ :=
  sInf (diamImage n)

noncomputable def a2Vec (p : ℤ × ℤ) : Plane :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2)]

noncomputable def a2Lattice : Set Plane :=
  Set.range a2Vec

def IsTriangularLatticeSubset (A : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) ⊆ a2Lattice

def planarLattice (v₁ v₂ : Plane) : Set Plane :=
  Set.range fun p : ℤ × ℤ => (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂

def covolume (v₁ v₂ : Plane) : ℝ :=
  |v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1|

def IsLatticeSubset (v₁ v₂ : Plane) (A : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) ⊆ planarLattice v₁ v₂

def diamHull (A : Finset Plane) : Set Plane :=
  {z : Plane | ∀ x ∈ A, dist z x ≤ Metric.diam (A : Set Plane)}

noncomputable def unitNeighbors (A : Finset Plane) (p : Plane) : Finset Plane := by
  classical
  exact A.filter (fun q => q ≠ p ∧ dist p q = 1)

noncomputable def diamPartners (A : Finset Plane) (p : Plane) : Finset Plane := by
  classical
  exact A.filter (fun q => q ≠ p ∧ dist p q = Metric.diam (A : Set Plane))

noncomputable def incidentUnitEdges (A S : Finset Plane) : Finset (Sym2 Plane) := by
  classical
  exact ((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1 ∧ (e.1 ∈ S ∨ e.2 ∈ S))).image
    (fun e => s(e.1, e.2))

noncomputable def diamEdges (A : Finset Plane) : Finset (Sym2 Plane) := by
  classical
  exact ((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = Metric.diam (A : Set Plane))).image
    (fun e => s(e.1, e.2))

namespace BezdekFodor8

noncomputable def extremePts (A : Finset Plane) : Finset Plane := by
  classical
  exact A.filter (fun v => v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane))

def cyclicNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

end BezdekFodor8

/-! ### Cycles 21–25 Structural Definitions (Verbatim Tactic-Free Definitions from `Erdos103`) -/

/-- Unit equilateral triangles `{x, y, z} ⊆ A` with all pairwise distances equal to `1`. -/
noncomputable def unitTriangles (A : Finset Plane) : Finset (Finset Plane) :=
  (A.powersetCard 3).filter (fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1)

/-- Edge-sharing adjacency (`2 ≤ |T₁ ∩ T₂|`) between unit equilateral triangles in `A`. -/
def K3Adj (A : Finset Plane) (T₁ T₂ : Finset Plane) : Prop :=
  T₁ ∈ unitTriangles A ∧ T₂ ∈ unitTriangles A ∧ 2 ≤ (T₁ ∩ T₂).card

/-- Connected component of `T₀` in the edge-sharing `$K_3$` graph of `A`. -/
noncomputable def k3Component (A : Finset Plane) (T₀ : Finset Plane) : Finset (Finset Plane) :=
  (unitTriangles A).filter (Relation.ReflTransGen (K3Adj A) T₀)

/-- Vertex union of the edge-sharing `$K_3$` connected component of `T₀` in `A`. -/
noncomputable def k3Domain (A : Finset Plane) (T₀ : Finset Plane) : Finset Plane :=
  (k3Component A T₀).biUnion id

/-- Unit-distance adjacency in `A`. -/
def UnitAdj (A : Finset Plane) (p q : Plane) : Prop :=
  p ∈ A ∧ q ∈ A ∧ dist p q = 1

/-- Connectivity of the unit-distance graph `(A, E_unit(A))`. -/
def IsUnitGraphConnected (A : Finset Plane) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, Relation.ReflTransGen (UnitAdj A) p q

/-- Unordered diametral cables of `A` crossing between `S` and `R`. -/
noncomputable def crossDiamEdges (A S R : Finset Plane) : Finset (Sym2 Plane) :=
  (((S ×ˢ R).filter (fun e => e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 ∧
    dist e.1 e.2 = Metric.diam (A : Set Plane)))).image (fun e => s(e.1, e.2))

/-- Non-extreme vertices of `A` having exact unit-distance degree `3`. -/
noncomputable def interiorDegThree (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card = 3)

/-- Non-extreme vertices of `A` having unit-distance degree at most `4`. -/
noncomputable def interiorDegLeFour (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card ≤ 4)

/-- `(1 + η)`-near neighbors `{q ∈ A | q ≠ p ∧ dist p q ≤ 1 + η}`. -/
noncomputable def nearNeighbors (A : Finset Plane) (η : ℝ) (p : Plane) : Finset Plane :=
  A.filter (fun q => q ≠ p ∧ dist p q ≤ 1 + η)

/-- Sites `p ∈ A` with exact `(1 + η)`-coordination number `6`. -/
noncomputable def nearDegSix (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => (nearNeighbors A η p).card = 6)

/-- Unordered `(1 + η)`-near-unit edges of `A`. -/
noncomputable def nearUnitEdges (A : Finset Plane) (η : ℝ) : Finset (Sym2 Plane) :=
  (((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ≤ 1 + η))).image (fun e => s(e.1, e.2))

/-- Sites `p ∈ A` with `(1 + η)`-coordination number at least `5`. -/
noncomputable def nearDegGeFive (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => 5 ≤ (nearNeighbors A η p).card)

/-- Sites `p ∈ A` with `(1 + η)`-coordination number at most `4`. -/
noncomputable def nearDegLeFour (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => (nearNeighbors A η p).card ≤ 4)

/-- Vertices belonging to at least one unit equilateral triangle in `A`. -/
noncomputable def triangleVertices (A : Finset Plane) : Finset Plane :=
  (unitTriangles A).biUnion id

/-- Unit struts contained in exactly `1` unit equilateral triangle of `A`. -/
noncomputable def boundaryTriangleEdges (A : Finset Plane) : Finset (Sym2 Plane) :=
  (incidentUnitEdges A A).filter (fun e =>
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 1)

/-- Unit struts contained in `0` unit equilateral triangles of `A`. -/
noncomputable def nonTriangleUnitEdges (A : Finset Plane) : Finset (Sym2 Plane) :=
  (incidentUnitEdges A A).filter (fun e =>
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 0)

/-- Non-extreme vertices of `A` having exact unit-distance degree `4`. -/
noncomputable def interiorDegFour (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card = 4)

/-- Assembled configuration `B ∪ ⋃ i, (c i).1` for an interior pocket-choice tuple `c`. -/
noncomputable def pocketConfig (B : Finset Plane) {k : ℕ} {F : Fin k → Finset (Finset Plane)}
    (c : ∀ i : Fin k, F i) : Finset Plane :=
  B ∪ Finset.univ.biUnion (fun i => (c i).1)

/-- Valid decoupled interior pocket-switching family around fixed shell
`extremePts A ⊆ B ⊆ convexHull ℝ (extremePts A)`. -/
def IsPocketSwitchFamily (A B : Finset Plane) {k : ℕ}
    (sz : Fin k → ℕ) (F : Fin k → Finset (Finset Plane)) : Prop :=
  BezdekFodor8.extremePts A ⊆ B ∧
  (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
  IsSeparated' 1 (B : Set Plane) ∧
  B.card + ∑ i : Fin k, sz i = A.card ∧
  (∀ i : Fin k, ∀ P ∈ F i,
    P.card = sz i ∧
    IsSeparated' 1 (P : Set Plane) ∧
    (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
    ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) ∧
  (∀ i j : Fin k, i ≠ j → ∀ P ∈ F i, ∀ Q ∈ F j, ∀ x ∈ P, ∀ y ∈ Q, 1 ≤ dist x y)

/-! ### Paper 3 Auxiliary Polygon, Support-Function, and Flex Definitions (Zero `by` Blocks) -/

namespace Paper3

open BezdekFodor8

local instance (priority := 10000) instAtLeastTwo2 : Nat.AtLeastTwo 2 :=
  ⟨Nat.le_refl 2⟩

local instance (priority := 10000) instAtLeastTwo3 : Nat.AtLeastTwo 3 :=
  ⟨Nat.le_succ 2⟩

local instance (priority := 10000) instAtLeastTwo6 : Nat.AtLeastTwo 6 :=
  ⟨Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2)))⟩

def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩

def dot2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩ + u ⟨1, Nat.one_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩

noncomputable def uVec (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

/-- Second-order diameter defect `c_n = √((2√3 / π) * n) - minDiam n`. -/
noncomputable def secondOrderDefect (n : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n

/-- Counterclockwise `60°` rotation `(u₀ / 2 - (√3 / 2) u₁, (√3 / 2) u₀ + u₁ / 2)`. -/
noncomputable def rot60Vec (u : Plane) : Plane :=
  !₂[(1 / 2 : ℝ) * u ⟨0, Nat.zero_lt_two⟩ - (Real.sqrt 3 / 2) * u ⟨1, Nat.one_lt_two⟩,
     (Real.sqrt 3 / 2) * u ⟨0, Nat.zero_lt_two⟩ + (1 / 2 : ℝ) * u ⟨1, Nat.one_lt_two⟩]

/-- Truncated open Voronoi cell `{x | dist x p < 1 / √3 ∧ ∀ q ∈ A.erase p, dist x p < dist x q}`. -/
noncomputable def truncatedVoronoiCell (A : Finset Plane) (p : Plane) : Set Plane :=
  {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ ∀ q ∈ A.erase p, dist x p < dist x q}

/-- Point-inversion central symmetry around `c₀` (`∀ x ∈ A, 2 • c₀ - x ∈ A`). -/
def IsCentrallySymmetric (c₀ : Plane) (A : Finset Plane) : Prop :=
  ∀ x ∈ A, (2 : ℝ) • c₀ - x ∈ A

/-- `$C_6$` (`60°` rotational) symmetry around the origin (`∀ x ∈ A, rot60Vec x ∈ A`). -/
def IsC6Symmetric (A : Finset Plane) : Prop :=
  ∀ x ∈ A, rot60Vec x ∈ A

/-- Full dihedral `$D_6$` symmetry around the origin (`rot60Vec` and `x`-axis reflection). -/
def IsD6Symmetric (A : Finset Plane) : Prop :=
  (∀ x ∈ A, rot60Vec x ∈ A) ∧
    (∀ x ∈ A, (!₂[x ⟨0, Nat.zero_lt_two⟩, -x ⟨1, Nat.one_lt_two⟩] : Plane) ∈ A)

/-- Counterclockwise enumeration of `extremePts A` as a convex `m`-gon (`3 ≤ m`), matching
`Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m` field-for-field with zero `by` blocks.
Inhabitance at `m = (extremePts A).card` is certified directly inside the existential conjuncts
of `sqrt_three_div_four_mul_card_unitTriangles_le_hullArea` and
`steinerCentroid_eq_and_centeredOdd_eq_zero_of_isCentrallySymmetric` below. -/
structure HullPoly (A : Finset Plane) (m : ℕ) where
  hm : 3 ≤ m
  v : Fin m → Plane
  v_mem : ∀ i, v i ∈ extremePts A
  v_inj : Function.Injective v
  v_surj : ∀ x ∈ extremePts A, ∃ i, v i = x
  det_edge_pos : ∀ i : Fin m,
    0 < det2 (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i) - v i)
             (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)
                  (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i)) -
              v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i))
  support_nonneg : ∀ i : Fin m,
    ∀ p ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      0 ≤ det2 (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i) - v i) (p - v i)
  perim_le : ∀ D : ℝ, 0 ≤ D →
    (∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D) →
      ∑ i : Fin m, dist (v i) (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i)) ≤
        2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ)))

theorem HullPoly.hmPos {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : 0 < m :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) P.hm

noncomputable def hullArea {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : ℝ :=
  ∑ k : Fin (m - 2),
    det2 (P.v ⟨k.1 + 1,
            Nat.lt_trans (Nat.lt_succ_self (k.1 + 1))
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 2)
                (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 2) P.hm)).le)⟩ -
          P.v ⟨0, P.hmPos⟩)
         (P.v ⟨k.1 + 2,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 2)
              (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 2) P.hm)).le⟩ -
          P.v ⟨0, P.hmPos⟩) / 2

noncomputable def hullSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hmPos⟩, Finset.mem_univ _⟩
    (fun i : Fin m => dot2 (P.v i) (uVec θ))

noncomputable def hullOddSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  (hullSupport P θ - hullSupport P (θ + Real.pi)) / 2

noncomputable def hullSteinerCentroid {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.sin θ]

noncomputable def hullCenteredOdd {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  hullOddSupport P θ - dot2 (hullSteinerCentroid P) (uVec θ)

noncomputable def curvedHexStep (k : ℕ) : ℝ := Real.pi / (3 * (k : ℝ))

noncomputable def curvedHexUVec (k : ℕ) (m : ℤ) : Plane :=
  uVec ((m : ℝ) * curvedHexStep k)

noncomputable def curvedHexWinPt {k : ℕ} (perm : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ) : Plane :=
  ∑ j ∈ (Finset.range k).filter (fun (j : ℕ) => (perm.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 < r),
    curvedHexUVec k (m + (j : ℤ))

noncomputable def curvedHexLayer {k : ℕ} (perm : Fin k ≃ ZMod k) (r : ℕ) : Finset Plane :=
  (Finset.range (6 * k)).image (fun (m : ℕ) => curvedHexWinPt perm r (m : ℤ))

noncomputable def curvedHex {k : ℕ} (perm : Fin k ≃ ZMod k) : Finset Plane :=
  (Finset.range (k + 1)).biUnion (fun r => curvedHexLayer perm r)

noncomputable def bilateralFlexSubspace (A : Finset Plane) : Submodule ℝ (A → Plane) where
  carrier := {v |
    (∀ p : A, ∀ q : A, p ≠ q → dist p.1 q.1 = 1 → dot2 (p.1 - q.1) (v p - v q) = 0) ∧
    (∀ p : A, ∀ q : A, p ≠ q → dist p.1 q.1 = Metric.diam (A : Set Plane) →
      dot2 (p.1 - q.1) (v p - v q) = 0)}
  add_mem' := fun {u w} hu hw =>
    ⟨fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (add_sub_add_comm (u p) (w p) (u q) (w q))).trans
        ((add_add_add_comm
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (u p - u q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (w p - w q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (u p - u q) ⟨1, Nat.one_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (w p - w q) ⟨1, Nat.one_lt_two⟩) ▸
          congrArg₂ (· + ·)
            (mul_add ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩)
              ((u p - u q) ⟨0, Nat.zero_lt_two⟩) ((w p - w q) ⟨0, Nat.zero_lt_two⟩))
            (mul_add ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩)
              ((u p - u q) ⟨1, Nat.one_lt_two⟩) ((w p - w q) ⟨1, Nat.one_lt_two⟩))).trans
          ((congrArg₂ (· + ·) (hu.1 p q hpq hd) (hw.1 p q hpq hd)).trans (add_zero 0))),
     fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (add_sub_add_comm (u p) (w p) (u q) (w q))).trans
        ((add_add_add_comm
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (u p - u q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (w p - w q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (u p - u q) ⟨1, Nat.one_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (w p - w q) ⟨1, Nat.one_lt_two⟩) ▸
          congrArg₂ (· + ·)
            (mul_add ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩)
              ((u p - u q) ⟨0, Nat.zero_lt_two⟩) ((w p - w q) ⟨0, Nat.zero_lt_two⟩))
            (mul_add ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩)
              ((u p - u q) ⟨1, Nat.one_lt_two⟩) ((w p - w q) ⟨1, Nat.one_lt_two⟩))).trans
          ((congrArg₂ (· + ·) (hu.2 p q hpq hd) (hw.2 p q hpq hd)).trans (add_zero 0)))⟩
  zero_mem' :=
    ⟨fun p q _ _ =>
      (congrArg (dot2 (p.1 - q.1)) (sub_zero 0)).trans
        ((congrArg₂ (· + ·) (mul_zero _) (mul_zero _)).trans (add_zero 0)),
     fun p q _ _ =>
      (congrArg (dot2 (p.1 - q.1)) (sub_zero 0)).trans
        ((congrArg₂ (· + ·) (mul_zero _) (mul_zero _)).trans (add_zero 0))⟩
  smul_mem' := fun r {u} hu =>
    ⟨fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (smul_sub r (u p) (u q)).symm).trans
        (((congrArg₂ (· + ·)
            (mul_left_comm ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩) r ((u p - u q) ⟨0, Nat.zero_lt_two⟩))
            (mul_left_comm ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩) r ((u p - u q) ⟨1, Nat.one_lt_two⟩))).trans
          (mul_add r _ _).symm).trans
          ((congrArg (r * ·) (hu.1 p q hpq hd)).trans (mul_zero r))),
     fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (smul_sub r (u p) (u q)).symm).trans
        (((congrArg₂ (· + ·)
            (mul_left_comm ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩) r ((u p - u q) ⟨0, Nat.zero_lt_two⟩))
            (mul_left_comm ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩) r ((u p - u q) ⟨1, Nat.one_lt_two⟩))).trans
          (mul_add r _ _).symm).trans
          ((congrArg (r * ·) (hu.2 p q hpq hd)).trans (mul_zero r)))⟩

end Paper3

/-! ## Section I: Two-Sided Bulk Hexagonal Crystallinity, Micro-Gap-Immune `(1 + η)`-Contact Planarity, Harborth Stability, and Mandatory `$K_3$` Domain Fracture (42 Theorems) -/

/-- **8-Neighbor Exclusion Inside `B(p, 2 / √3)`:**
Every point `p` in a unit-separated planar set `A` has at most `7` neighbors at distance `< 2 / √3`. -/
theorem card_filter_dist_lt_two_div_sqrt_three_le_seven {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 7 := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Universal Truncated Voronoi Area Floor (`≥ √3 / 2` on Unit-Separated Planar Sets):**
For every `p ∈ A` in a unit-separated planar set `A` (including boundary and extreme vertices),
`volume (truncatedVoronoiCell A p) ≥ √3 / 2`. -/
theorem sqrt_three_div_two_le_volume_truncatedVoronoiCell {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    ENNReal.ofReal (Real.sqrt 3 / 2) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Strict Truncated Voronoi Excess (`+ 1 / 92`) Outside `nearDegSix A (1 / 10)` on Unit-Separated Planar Sets:** -/
theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hp : p ∈ A \ nearDegSix A (1 / 10)) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + 1 / 92) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Strict Truncated Voronoi Excess (`+ 1 / 36`) Outside `nearDegSix A (1 / 7)` on Unit-Separated Planar Sets:** -/
theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hp : p ∈ A \ nearDegSix A (1 / 7)) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + 1 / 36) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional `O(D)` Non-Hexagonal Defect Upper Bound at `η = 1 / 10` (`∀ n ≥ 3`):** -/
theorem card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤
      92 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n ∧
    ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional `O(D)` Non-Hexagonal Defect Upper Bound at `η = 1 / 7` (`∀ n ≥ 3`):** -/
theorem card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤
      36 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n ∧
    ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n := by
  sorry

end Paper3

/-- **Unconditional `1 - O(n^{-1/2})` Bulk Hexagonal Crystallinity (`∀ n ≥ 3`):** -/
theorem card_nearDegSix_ge_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) - 475 * minDiam n ≤ ((nearDegSix A (1 / 10)).card : ℝ) ∧
    (n : ℝ) - 190 * minDiam n ≤ ((nearDegSix A (1 / 7)).card : ℝ) := by
  sorry

/-- **Chebyshev `(1 - 3η)` Near-Hexagonal Diameter Shrinking (`0 ≤ η ≤ 1 / 7`):** -/
theorem dist_nearDegSix_le_sub_sqrt_three_mul_one_sub_three_mul {A : Finset Plane} {D η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p₁ p₂ : Plane} (hp₁ : p₁ ∈ nearDegSix A η) (hp₂ : p₂ ∈ nearDegSix A η) :
    dist p₁ p₂ ≤ D - Real.sqrt 3 * (1 - 3 * η) := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Sharp `Ω(D)` Non-Hexagonal Defect Lower Bound (`0 ≤ η ≤ 1 / 7`):** -/
theorem card_sdiff_nearDegSix_ge_sharp_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    (Real.pi / 2 - 3 * Real.pi * η + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A η).card : ℝ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Two-Sided `Θ(D)` Bulk Hexagonal Defect Sandwich (`∀ n ≥ 3`, `η = 1/10, 1/7`):** -/
theorem card_sdiff_nearDegSix_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ∧
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n) ∧
    ((Real.pi / 14 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ∧
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Two-Sided `3n - Θ(D)` Near-Unit Harborth Edge Sandwich (`∀ n ≥ 3`, `η = 1 / 10`):** -/
theorem card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * (n : ℝ) - 1425 * minDiam n ≤ ((nearUnitEdges A (1 / 10)).card : ℝ) ∧
    ((nearUnitEdges A (1 / 10)).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
        (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := by
  sorry

end Paper3

/-- **Universal `(1 + η)`-Kissing Number Cap `≤ 6` (`0 ≤ η ≤ 1 / 7`):** -/
theorem card_nearNeighbors_le_six {A : Finset Plane} (hsep : IsSeparated' 1 (A : Set Plane))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) {p : Plane} (hpA : p ∈ A) :
    (nearNeighbors A η p).card ≤ 6 := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Near-Hexagonal Cardinality Upper Bound (`0 ≤ η ≤ 1 / 10`):** -/
theorem card_nearDegSix_le_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearDegSix A η).card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n -
        (10 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1 := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Quantitative `O(η)` Hexagonal `rot60Vec`-Orbit Stability (`0 ≤ η ≤ 1 / 10`):** -/
theorem nearNeighbors_degSix_approx_rot60_orbit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    {p : Plane} (hpA : p ∈ A) (hdeg6 : 6 ≤ (nearNeighbors A η p).card) :
    (nearNeighbors A η p).card = 6 ∧
    ∃ v : Fin 6 → Plane,
      Function.Injective v ∧
      Finset.univ.image v = nearNeighbors A η p ∧
      (∀ j : Fin 6, ‖(v j - p) - (rot60Vec^[j.1]) (v ⟨0, Nat.zero_lt_succ 5⟩ - p)‖ ≤ 12 * η) ∧
      (∀ j : Fin 6,
        1 ≤ dist (v j) (v ⟨(j.1 + 1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩) ∧
        dist (v j) (v ⟨(j.1 + 1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩) ≤ 1 + 13 * η) := by
  sorry

end Paper3


/-- **Exact `η = 0` Specialization (`nearNeighbors A 0 p = unitNeighbors A p`):** -/
theorem nearNeighbors_zero_eq_unitNeighbors {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    nearNeighbors A 0 p = unitNeighbors A p := by
  sorry

/-- **Exact `η = 0` Specialization (`nearUnitEdges A 0 = incidentUnitEdges A A`):** -/
theorem nearUnitEdges_zero_eq_incidentUnitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    nearUnitEdges A 0 = incidentUnitEdges A A := by
  sorry

/-- **Sharp Crossing-Segment Sum-of-Squares Law (`4 ≤ d₁² + d₂²`, Vertex-Disjoint Closed Segments):** -/
theorem four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂})
    (hinter : (segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
  sorry

/-- **Sharp Crossing-Segment Sum-of-Squares Law (`4 ≤ d₁² + d₂²`, Distinct Open Segments):** -/
theorem four_le_dist_sq_add_dist_sq_of_openSegment_inter {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hne₁ : p₁ ≠ q₁) (hne₂ : p₂ ≠ q₂) (hne_edge : s(p₁, q₁) ≠ s(p₂, q₂))
    (hinter : (openSegment ℝ p₁ q₁ ∩ openSegment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
  sorry

/-- **Micro-Gap-Immune Open-Segment Planarity Across `(1 + η)² < 2` (Sharp at Unit Square):** -/
theorem disjoint_openSegment_of_nearUnitEdges {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : (1 + η) ^ 2 < 2)
    {p₁ q₁ p₂ q₂ : Plane}
    (he₁ : s(p₁, q₁) ∈ nearUnitEdges A η) (he₂ : s(p₂, q₂) ∈ nearUnitEdges A η)
    (hne : s(p₁, q₁) ≠ s(p₂, q₂)) :
    Disjoint (openSegment ℝ p₁ q₁) (openSegment ℝ p₂ q₂) := by
  sorry

/-- **Micro-Gap-Immune Closed-Segment Planarity Across `(1 + η)² < 2`:** -/
theorem disjoint_segment_of_disjoint_nearUnitEdges {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : (1 + η) ^ 2 < 2)
    {p₁ q₁ p₂ q₂ : Plane}
    (he₁ : s(p₁, q₁) ∈ nearUnitEdges A η) (he₂ : s(p₂, q₂) ∈ nearUnitEdges A η)
    (hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂}) :
    Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂) := by
  sorry

/-- **Convex-Hull Frontier `(1 + η)`-Degree Cap `≤ 4` (`0 ≤ η ≤ 1 / 7`):** -/
theorem card_nearNeighbors_le_four_of_mem_frontier {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p : Plane} (hp : p ∈ A) (hfr : p ∈ frontier (convexHull ℝ (A : Set Plane))) :
    (nearNeighbors A η p).card ≤ 4 := by
  sorry

/-- **High-Degree `(1 + η)` Diameter Shrinking (`dist p₁ p₂ ≤ D - 1 + 4η`, `0 ≤ η ≤ 1 / 7`):** -/
theorem dist_nearDegGeFive_le_sub_one_add {A : Finset Plane} {D η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p₁ p₂ : Plane} (hp₁ : p₁ ∈ nearDegGeFive A η) (hp₂ : p₂ ∈ nearDegGeFive A η) :
    dist p₁ p₂ ≤ D - 1 + 4 * η := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Quantitative Low-Degree `nearDegLeFour` Inequality (`0 ≤ η ≤ 1 / 7`, Leading Coefficient Positive When `c_n > √3/2 - 1 + 4η`):** -/
theorem card_nearDegLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
      (4 / Real.sqrt 3) * η) * minDiam n - 1 <
      ((nearDegLeFour A η).card : ℝ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Micro-Gap-Immune Harborth Near-Unit Edge Upper Bound (`0 ≤ η ≤ 1 / 10`):** -/
theorem card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearUnitEdges A η).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) -
        (7 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1 := by
  sorry

end Paper3

/-- **Exact Unit-Strut Open-Segment Non-Crossing:** -/
theorem disjoint_openSegment_of_unitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    {e₁ e₂ : Sym2 Plane} (he₁ : e₁ ∈ incidentUnitEdges A A) (he₂ : e₂ ∈ incidentUnitEdges A A)
    (hne : e₁ ≠ e₂) {p₁ q₁ p₂ q₂ : Plane}
    (hs₁ : s(p₁, q₁) = e₁) (hs₂ : s(p₂, q₂) = e₂) :
    Disjoint (openSegment ℝ p₁ q₁) (openSegment ℝ p₂ q₂) := by
  sorry

/-- **Exact Unit-Strut Vertex-Disjoint Closed-Segment Non-Crossing:** -/
theorem disjoint_segment_of_disjoint_unitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    {p₁ q₁ p₂ q₂ : Plane} (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hd₁ : dist p₁ q₁ = 1) (hd₂ : dist p₂ q₂ = 1)
    (hdisj : ({p₁, q₁} : Finset Plane) ∩ {p₂, q₂} = ∅) :
    Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂) := by
  sorry

/-- **Combinatorial Handshake–Extreme-Point Unit-Edge Bound (`2 |E_unit| ≤ 6 |A| - 3 |ext(A)|`):** -/
theorem two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    2 * (incidentUnitEdges A A).card ≤ 6 * A.card - 3 * (BezdekFodor8.extremePts A).card := by
  sorry

/-- **Exact Degree-`≥ 5` Diameter Shrinking (`dist p₁ p₂ ≤ D - 1`):** -/
theorem diam_degFive_le_sub_one {A : Finset Plane} {D : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    {p₁ p₂ : Plane} (_hp₁ : p₁ ∈ A) (_hp₂ : p₂ ∈ A)
    (hdeg₁ : 5 ≤ (unitNeighbors A p₁).card) (hdeg₂ : 5 ≤ (unitNeighbors A p₂).card) :
    dist p₁ p₂ ≤ D - 1 := by
  sorry

/-- **Exact Degree-`6` Diameter Shrinking (`dist p₁ p₂ ≤ D - √3`):** -/
theorem diam_degSix_le_sub_sqrt_three {A : Finset Plane} {D : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    {p₁ p₂ : Plane} (_hp₁ : p₁ ∈ A) (_hp₂ : p₂ ∈ A)
    (hdeg₁ : 6 ≤ (unitNeighbors A p₁).card) (hdeg₂ : 6 ≤ (unitNeighbors A p₂).card) :
    dist p₁ p₂ ≤ D - Real.sqrt 3 := by
  sorry

/-- **Strict Universal Diameter-Bounded Oler Inequality (`1 ≤ D`, Collinear or Non-Collinear):** -/
theorem card_lt_sharp_oler_of_diam_le {S : Finset Plane} {D : ℝ} (hD : 1 ≤ D)
    (hsep : IsSeparated' 1 (S : Set Plane))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) < (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + (Real.pi / 2) * D + 1 := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Exact Degree-`6` Upper Bound (`∀ n ≥ 3`):** -/
theorem card_degSix_le_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A.filter (fun p => (unitNeighbors A p).card = 6)).card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional `Ω(√n)` Low-Degree (`d₁ ≤ 4`) Defect Layer (`∀ n ≥ 3`):** -/
theorem card_degLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3) * minDiam n - 1 <
      ((A.filter (fun p => (unitNeighbors A p).card ≤ 4)).card : ℝ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Harborth-Type Unit-Edge Upper Bound (`∀ n ≥ 3`):** -/
theorem card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((incidentUnitEdges A A).card : ℝ) <
      3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Exact `rot60Vec` Regular-Hexagon Orbit at Degree `6`:** -/
theorem unitNeighbors_degSix_eq_rot60_orbit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q₀ : Plane}
    (hdeg6 : 6 ≤ (unitNeighbors A p).card) (hq₀ : q₀ ∈ unitNeighbors A p) :
    (unitNeighbors A p).card = 6 ∧
    unitNeighbors A p = (Finset.univ : Finset (Fin 6)).image (fun j => p + (rot60Vec^[j.1]) (q₀ - p)) ∧
    ∀ j : Fin 6, dist (p + (rot60Vec^[j.1]) (q₀ - p)) (p + (rot60Vec^[j.1 + 1]) (q₀ - p)) = 1 := by
  sorry

end Paper3

/-- **Isometric `A₂` Embedding of Every Degree-`6` Star:** -/
theorem isTriangularLatticeSubset_insert_degSix {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hdeg6 : 6 ≤ (unitNeighbors A p).card) :
    IsTriangularLatticeSubset (insert p (unitNeighbors A p)) := by
  sorry

/-- **Shared-Edge Unit-Triangle Reflection Law (`r₁ + r₂ = p + q ∧ dist r₁ r₂ = √3`):** -/
theorem eq_add_sub_of_shared_unitEdge_triangles {A T₁ T₂ : Finset Plane}
    (hT1 : T₁ ∈ unitTriangles A) (hT2 : T₂ ∈ unitTriangles A) (hne : T₁ ≠ T₂)
    {p q r₁ r₂ : Plane} (h1 : T₁ = {p, q, r₁}) (h2 : T₂ = {p, q, r₂}) :
    r₁ + r₂ = p + q ∧ dist r₁ r₂ = Real.sqrt 3 := by
  sorry

/-- **Rigid Single-`A₂` Embedding of Every Edge-Sharing `$K_3$` Domain (`k3Domain A T₀`):** -/
theorem isTriangularLatticeSubset_of_k3Domain {A T₀ : Finset Plane}
    (hT0 : T₀ ∈ unitTriangles A) :
    IsTriangularLatticeSubset (k3Domain A T₀) := by
  sorry

/-- **Eventual (`∀ᶠ n in Filter.atTop`, For All Sufficiently Large `n`) `(3 / 500) √n` Non-Single-Domain Fracture Across Every `$K_3$` Domain:** -/
theorem eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ T₀ : Finset Plane,
        (3 / 500 : ℝ) * Real.sqrt (n : ℝ) ≤ ((A \ k3Domain A T₀).card : ℝ) := by
  sorry

/-- **Unconditional Large-`n` Exclusion of Single-`$K_3$`-Domain Minimisers:** -/
theorem eventually_k3Domain_ne_self_of_isMinimiser :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ T₀ : Finset Plane, k3Domain A T₀ ≠ A := by
  sorry

/-- **Empty Convex Hull of Every Unit Equilateral Triangle (`conv(T) ∩ A = T`):** -/
theorem convexHull_unitTriangle_inter_eq {A T : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hT : T ∈ unitTriangles A) :
    convexHull ℝ (T : Set Plane) ∩ (A : Set Plane) = (T : Set Plane) := by
  sorry

/-- **Pairwise Disjoint Open Interiors of Distinct Unit Equilateral Triangles:** -/
theorem disjoint_interior_convexHull_of_ne_unitTriangles {A T₁ T₂ : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hT1 : T₁ ∈ unitTriangles A) (hT2 : T₂ ∈ unitTriangles A) (hne : T₁ ≠ T₂) :
    Disjoint (interior (convexHull ℝ (T₁ : Set Plane)))
             (interior (convexHull ℝ (T₂ : Set Plane))) := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unit-Triangle Area Packing Bound (`(√3 / 4) |T₁(A)| ≤ hullArea P`, Certified Inhabited):** -/
theorem sqrt_three_div_four_mul_card_unitTriangles_le_hullArea {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    (∃ P : HullPoly A (BezdekFodor8.extremePts A).card,
      (Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ) ≤ hullArea P) ∧
    (∀ m : ℕ, ∀ P : HullPoly A m,
      (Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ) ≤ hullArea P) := by
  sorry

end Paper3


/-! ## Section II: Unconditional Local Weyl Equidistribution, Global Covering Radius, 2D Diametral-Cable Spanning, and Central / `$C_6$` / `$D_6$` Symmetry Obstructions (18 Theorems) -/

/-- **Inclusion `convexHull ℝ A ⊆ diamHull A`:** -/
theorem convexHull_subset_diamHull (A : Finset Plane) :
    convexHull ℝ (A : Set Plane) ⊆ diamHull A := by
  sorry

/-- **Translation-Averaged `A₂` Disk Packing Lower Bound (`(2π / √3) R² ≤ |S|`):** -/
theorem exists_a2_subset_closedBall_card_ge (z : Plane) {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset Plane,
      IsSeparated' 1 (S : Set Plane) ∧
      IsTriangularLatticeSubset S ∧
      (S : Set Plane) ⊆ Metric.closedBall z R ∧
      (2 * Real.pi / Real.sqrt 3) * R ^ 2 ≤ (S.card : ℝ) := by
  sorry

/-- **Local Weyl Upper Ball-Counting Bound (`|A ∩ closedBall z r| ≤ (2π / √3) r² + π r + 1`):** -/
theorem card_inter_closedBall_le_of_isSeparated {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (z : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ((A.filter (· ∈ Metric.closedBall z r)).card : ℝ) ≤
      (2 * Real.pi / Real.sqrt 3) * r ^ 2 + Real.pi * r + 1 := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Local Weyl Lower Ball-Counting Bound Inside `diamHull A` (`∀ n ≥ 3`):** -/
theorem card_inter_ball_gt_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (z : Plane) {r : ℝ} (hr : 1 ≤ r)
    (hsub : Metric.closedBall z (r - 1) ⊆ diamHull A) :
    (2 * Real.pi / Real.sqrt 3) * (r - 1) ^ 2 -
        (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n - 1 <
      ((A.filter (· ∈ Metric.ball z r)).card : ℝ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Interior Cavity Radius Bound (`< 1 + ρ` Inside `diamHull A`, `∀ n ≥ 3`):** -/
theorem exists_mem_dist_lt_of_closedBall_subset_diamHull {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (z : Plane)
    (hsub : Metric.closedBall z
      (Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (2 * Real.pi))) ⊆ diamHull A) :
    ∃ x ∈ A, dist z x < 1 +
      Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (2 * Real.pi)) := by
  sorry

end Paper3

/-- **Unconditional Boundary-Inclusive Global Covering Radius (`< 8 √(minDiam n) + 1`, `∀ n ≥ 3`):** -/
theorem exists_mem_dist_lt_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 8 * Real.sqrt (minDiam n) + 1 := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Defect-Sensitive Sharp Global Covering Radius (`< 1 + 2(E_w + E_out + ρ)`, `∀ n ≥ 3`):** -/
theorem exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (hfit :
      let D := minDiam n
      let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
      E_w + E_out + ρ ≤ D / 2) :
    let D := minDiam n
    let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1 + 2 * (E_w + E_out + ρ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Non-Parallelism of Distinct Diametral Chords (`det2 ≠ 0`):** -/
theorem not_parallel_of_ne_diamEdges {A : Finset Plane} {p₁ q₁ p₂ q₂ : Plane}
    (h₁ : s(p₁, q₁) ∈ diamEdges A) (h₂ : s(p₂, q₂) ∈ diamEdges A)
    (hne : s(p₁, q₁) ≠ s(p₂, q₂)) :
    det2 (q₁ - p₁) (q₂ - p₂) ≠ 0 := by
  sorry

end Paper3

/-- **Unconditional 2D Spanning of Active Diametral Cables (`∀ n ≥ 3`, Zero `h n < ⊤`):** -/
theorem diamEdges_span_plane_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∀ u_perp : Plane, u_perp ≠ 0 →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = Metric.diam (A : Set Plane) ∧
        inner ℝ (p - q) u_perp ≠ 0 := by
  sorry

/-- **Unconditional Minimum of `2` Active Diametral Cables (`∀ n ≥ 3`, Sharp at `n = 4`):** -/
theorem two_le_card_diamEdges_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 ≤ (diamEdges A).card := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Quantitative Circle-Sagitta Extreme-Point Lower Bound (`∀ n ≥ 3`, `h n < ⊤`):** -/
theorem card_extremePts_gt_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (Real.pi * minDiam n - 2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) -
        2 * Real.sqrt 3 / minDiam n) / (2 * Real.sqrt (2 * minDiam n - 1)) <
      ((BezdekFodor8.extremePts A).card : ℝ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Quantitative Circle-Sagitta Diametral-Cable Lower Bound (`∀ n ≥ 4`, `h n < ⊤`):** -/
theorem card_diamEdges_gt_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (Real.pi * minDiam n - 2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) -
        2 * Real.sqrt 3 / minDiam n) / (4 * Real.sqrt (2 * minDiam n - 1)) <
      ((diamEdges A).card : ℝ) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Exact Optimality of Lubachevsky–Graham `CurvedHex` at `k = 1` (`n = 7`):**
Brackets the `CurvedHex` survival window (`k = 1` optimal, `∀ k ≥ 6` refuted; `k ∈ {2, 3, 4, 5}` open). -/
theorem isMinimiser_curvedHex_one (perm : Fin 1 ≃ ZMod 1) :
    IsMinimiser 7 (curvedHex perm) := by
  sorry

end Paper3


namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Circumradius Collapse (`≤ D / 2`) Under Central Symmetry:** -/
theorem subset_closedBall_diam_div_two_of_isCentrallySymmetric {c₀ : Plane} {A : Finset Plane}
    (hsym : IsCentrallySymmetric c₀ A) :
    (A : Set Plane) ⊆ Metric.closedBall c₀ (Metric.diam (A : Set Plane) / 2) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Even-Cardinality `1 / 2`-Ball Central Cavity Under Central Symmetry:** -/
theorem dist_ge_half_of_isCentrallySymmetric_of_even_card {c₀ : Plane} {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hsym : IsCentrallySymmetric c₀ A)
    (heven : Even A.card) :
    c₀ ∉ A ∧ ∀ x ∈ A, (1 / 2 : ℝ) ≤ dist x c₀ := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Identical Annihilation of Centered Odd Support Harmonics & Concentric Hull Pinning (`∀ n ≥ 3`):**
Certified both existentially at `m = (extremePts A).card` and universally across all `HullPoly A m`. -/
theorem steinerCentroid_eq_and_centeredOdd_eq_zero_of_isCentrallySymmetric {n : ℕ} (hn : 3 ≤ n)
    {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A)
    (hsym : IsCentrallySymmetric c₀ A) :
    (∃ P : HullPoly A (BezdekFodor8.extremePts A).card,
      hullSteinerCentroid P = c₀ ∧
      (∀ θ : ℝ, hullCenteredOdd P θ = 0) ∧
      (∀ i : Fin (BezdekFodor8.extremePts A).card,
        minDiam n / 2 - (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) *
          minDiam n + 2 * Real.sqrt 3) ≤ dist (P.v i) c₀ ∧
        dist (P.v i) c₀ ≤ minDiam n / 2)) ∧
    (∀ m : ℕ, ∀ P : HullPoly A m,
      hullSteinerCentroid P = c₀ ∧
      (∀ θ : ℝ, hullCenteredOdd P θ = 0) ∧
      (∀ i : Fin m,
        minDiam n / 2 - (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) *
          minDiam n + 2 * Real.sqrt 3) ≤ dist (P.v i) c₀ ∧
        dist (P.v i) c₀ ≤ minDiam n / 2)) := by
  sorry

end Paper3


namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **`$C_6$` Modulo-`6` Quantization (`n % 6 ∈ {0, 1}`), Central Symmetry, and Unit Central Cavity:** -/
theorem isCentrallySymmetric_zero_and_mod_six_and_unitCavity_of_isC6Symmetric {A : Finset Plane}
    (hc6 : IsC6Symmetric A) :
    IsCentrallySymmetric 0 A ∧
    ((0 : Plane) ∈ A ↔ A.card % 6 = 1) ∧
    (A.card % 6 = 0 ∨ A.card % 6 = 1) ∧
    (IsSeparated' 1 (A : Set Plane) → ∀ x ∈ A, x ≠ 0 → (1 : ℝ) ≤ ‖x‖) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Non-Existence of `$D_6$`-Symmetric Configurations for `n % 6 ∈ {2, 3, 4, 5}`:** -/
theorem not_exists_isD6Symmetric_of_mod_six_notMem {n : ℕ}
    (hmod : n % 6 ≠ 0 ∧ n % 6 ≠ 1) :
    ¬ ∃ A : Finset Plane, A.card = n ∧ IsD6Symmetric A := by
  sorry

end Paper3

/-! ## Section III: Universal Unit-Graph Connectivity, Cayley Rotation, Cut/Bridge/Antipodal Arch Obstructions, Exact Triangle Conservation, Interior Degree-3 Forests, and Sharp Maxwell–Harborth Bounds (43 Theorems) -/

/-- **Single-Pair Distance Injectivity Release (`h n = ⊤`, Infinitely Many Pairwise Incongruent Minimisers):** -/
theorem h_eq_top_of_pair_dist_injOn {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : ℝ → Finset Plane)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) δ, IsMinimiser n (B t))
    (p q : ℝ → Plane)
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) δ, p t ∈ B t)
    (hq : ∀ t ∈ Set.Ioo (0 : ℝ) δ, q t ∈ B t)
    (hinj : Set.InjOn (fun t => dist (p t) (q t)) (Set.Ioo (0 : ℝ) δ)) :
    h n = ⊤ := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Rational `SO(2)` Cayley Hinge-Rotation Infinite-Multiplicity Release (`h n = ⊤`):** -/
theorem h_eq_top_of_cayley_rotation_release {n : ℕ} {A S : Finset Plane}
    (hA : IsMinimiser n A) (hSA : S ⊆ A) (c : Plane)
    (hp₀_ex : ∃ p₀ ∈ S, p₀ ≠ c)
    (hq₀_ex : ∃ q₀ ∈ A, q₀ ∉ S ∧ q₀ ≠ c)
    (hstrut : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
      0 < det2 (q - c) (p - c) ∨
        (det2 (q - c) (p - c) = 0 ∧ 0 ≤ inner ℝ (p - c) (q - c)))
    (hcable : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = Metric.diam (A : Set Plane) →
      det2 (q - c) (p - c) < 0 ∨
        (det2 (q - c) (p - c) = 0 ∧ inner ℝ (p - c) (q - c) ≤ 0)) :
    h n = ⊤ := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Continuous Alternating Chord-Crossing Theorem on `HullPoly` (Proved Without Algebraic Topology):** -/
theorem not_disjoint_continuous_paths_alternating_on_hullPoly
    {A : Finset Plane} {m : ℕ} (P : HullPoly A m)
    (i₀ : Fin m) {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < m)
    {γ₁ γ₂ : ℝ → Plane}
    (hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 1))
    (hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 1))
    (hγ₁_0 : γ₁ 0 = P.v i₀)
    (hγ₁_1 : γ₁ 1 = P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ P.hmPos⟩)
    (hγ₂_0 : γ₂ 0 = P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ P.hmPos⟩)
    (hγ₂_1 : γ₂ 1 = P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ P.hmPos⟩)
    (hγ₁_hull : Set.MapsTo γ₁ (Set.Icc 0 1)
      (convexHull ℝ (((A.erase (P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ P.hmPos⟩)).erase
        (P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ P.hmPos⟩) : Finset Plane) : Set Plane)))
    (hγ₂_hull : Set.MapsTo γ₂ (Set.Icc 0 1)
      (convexHull ℝ (((A.erase (P.v i₀)).erase
        (P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ P.hmPos⟩) : Finset Plane) : Set Plane))) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ₁ s = γ₂ t := by
  sorry

end Paper3


/-- **Disconnected Unit Graph Forces `h n = ⊤` (`∀ n : ℕ`, Pairwise Unit-Walk Reachability):** -/
theorem h_eq_top_of_not_isUnitGraphConnected {n : ℕ} {A : Finset Plane}
    (hA : IsMinimiser n A) (hdisconn : ¬ IsUnitGraphConnected A) :
    h n = ⊤ := by
  sorry

/-- **Universal Pairwise-Reachability Unit-Graph Connectivity Under Finite Multiplicity (`∀ n : ℕ`, `h n < ⊤`):** -/
theorem isConnected_unitGraph_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    IsUnitGraphConnected A := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Universal `se(2)` Bilateral Flex Lower Bound (`3 ≤ finrank V_flex` for `2 ≤ |A|`):** -/
theorem three_le_finrank_bilateralFlex {A : Finset Plane} (hA2 : 2 ≤ A.card) :
    3 ≤ Module.finrank ℝ (bilateralFlexSubspace A) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Exact `2|A| - 3` Infinitesimal Rigidity Active Edge-Type Sum Lower Bound (`|E_unit| + |E_diam|`, Double-Counting If `diam A = 1`):** -/
theorem two_mul_card_sub_three_le_activeEdges_of_finrank_bilateralFlex_le_three
    {A : Finset Plane} (hrig : Module.finrank ℝ (bilateralFlexSubspace A) ≤ 3) :
    2 * A.card - 3 ≤ (incidentUnitEdges A A).card + (diamEdges A).card := by
  sorry

end Paper3


/-- **Unconditional Extreme-Point Perimeter Upper Bound (`|ext(A)| ≤ π minDiam n`, `∀ n ≥ 3`):** -/
theorem card_extremePts_le_pi_mul_minDiam {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((BezdekFodor8.extremePts A).card : ℝ) ≤ Real.pi * minDiam n := by
  sorry

/-- **Sharp Extreme-Point Maxwell Unit-Strut Lower Bound (`2n - 2 |ext(A)| + 1 ≤ |E_unit|`, `h n < ⊤`):** -/
theorem two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * n - 2 * (BezdekFodor8.extremePts A).card + 1 ≤ (incidentUnitEdges A A).card := by
  sorry

/-- **`+3`-Sharpened Asymptotic Maxwell Unit-Strut Lower Bound (`2n - 2π D(n) + 1 ≤ |E_unit|`, `h n < ⊤`):** -/
theorem two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Sharp Two-Sided Maxwell–Harborth Unit-Strut Sandwich (`∀ n ≥ 3`, `h n < ⊤`):** -/
theorem card_unitEdges_sharp_sandwich_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) ∧
      ((incidentUnitEdges A A).card : ℝ) <
        3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unit Cut-Vertex Without Positive Cross-Diametral Torque Releases `h n = ⊤`:** -/
theorem h_eq_top_of_unitCut_without_pos_diamTorque {n : ℕ} {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1)
    (hno_pos_torque : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S,
      dist p q = Metric.diam (A : Set Plane) → det2 (q - c) (p - c) ≤ 0) :
    h n = ⊤ := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Opposite-Sign Cross-Diametral Torques & `≥ 2` Cross Cables at Every Unit Cut-Vertex (`h n < ⊤`):** -/
theorem exists_opposite_diamTorques_of_unitCut_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1) :
    (∃ p₁ ∈ S, ∃ q₁ ∈ (A.erase c) \ S,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < det2 (q₁ - c) (p₁ - c)) ∧
    (∃ p₂ ∈ S, ∃ q₂ ∈ (A.erase c) \ S,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ det2 (q₂ - c) (p₂ - c) < 0) ∧
    2 ≤ (crossDiamEdges A S ((A.erase c) \ S)).card := by
  sorry

end Paper3

/-- **Zero Purely-Interior Unit Peninsulas (`(S ∩ ext(A)).Nonempty` Under `h n < ⊤`):** -/
theorem nonempty_inter_extremePts_of_unitCut_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1) :
    (S ∩ BezdekFodor8.extremePts A).Nonempty := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Exterior-Ray Torque Obstruction Across Every Unit Bridge (`h n < ⊤`):** -/
theorem ray_torque_obstruction_of_unitBridge_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane} {lam : ℝ}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂)
    (hlam_nn : 0 ≤ lam) (hnondeg : 0 < lam ∨ 2 ≤ A₂.card) :
    let c := c₂ + lam • (c₂ - c₁)
    (∃ p₁ ∈ A₁, ∃ q₁ ∈ A₂, dist p₁ q₁ = Metric.diam (A : Set Plane) ∧
      (0 < det2 (q₁ - c) (p₁ - c) ∨
        (det2 (q₁ - c) (p₁ - c) = 0 ∧ 0 < inner ℝ (p₁ - c) (q₁ - c)))) ∧
    (∃ p₂ ∈ A₁, ∃ q₂ ∈ A₂, dist p₂ q₂ = Metric.diam (A : Set Plane) ∧
      (det2 (q₂ - c) (p₂ - c) < 0 ∨
        (det2 (q₂ - c) (p₂ - c) = 0 ∧ 0 < inner ℝ (p₂ - c) (q₂ - c)))) := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Strict Opposite-Sign Hinge Torques Across a Unit Bridge (`2 ≤ |A₂|`, `h n < ⊤`):** -/
theorem exists_opposite_diamTorques_of_unitBridge_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hA₂_two : 2 ≤ A₂.card) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂) :
    (∃ p₁ ∈ A₁, ∃ q₁ ∈ A₂,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < det2 (q₁ - c₂) (p₁ - c₂)) ∧
    (∃ p₂ ∈ A₁, ∃ q₂ ∈ A₂,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ det2 (q₂ - c₂) (p₂ - c₂) < 0) := by
  sorry

end Paper3

/-- **At Least `2` Cross Diametral Cables Across Every Unit Bridge (`∀ n ≥ 3`, `h n < ⊤`):** -/
theorem two_le_cross_diamEdges_of_unitBridge_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂) :
    2 ≤ (crossDiamEdges A A₁ A₂).card := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Degree-`1` Unit Leaves Are Extreme with Opposite-Side Diametral Partners (`∀ n ≥ 3`, `h n < ⊤`):** -/
theorem two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q : Plane} (hpA : p ∈ A) (hdeg1 : unitNeighbors A p = {q}) :
    p ∈ BezdekFodor8.extremePts A ∧
    (∃ r₁ ∈ diamPartners A p, ∃ r₂ ∈ diamPartners A p,
      det2 (r₂ - q) (p - q) < 0 ∧ 0 < det2 (r₁ - q) (p - q)) ∧
    2 ≤ (diamPartners A p).card := by
  sorry

end Paper3

/-- **Interior Degree-`≤ 4` Subset Sparsity & Boundary Exit Law (`∀ n ≥ 4`, `h n < ⊤`):** -/
theorem sparsity_and_boundary_of_subset_interiorDegLeFour {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A S : Finset Plane} (hA : IsMinimiser n A)
    (hSne : S.Nonempty) (hS : S ⊆ interiorDegLeFour A) :
    (incidentUnitEdges S S).card + (S ∩ interiorDegThree A).card + 1 ≤ 2 * S.card ∧
    (S ∩ interiorDegThree A).card + 2 ≤ ((incidentUnitEdges A S) \ (incidentUnitEdges S S)).card := by
  sorry

/-- **Strict Forest Sparsity of `interiorDegThree A` (`|E(S,S)| + 1 ≤ |S|` & `|S| + 2` Exit Struts):** -/
theorem forest_sparsity_of_subset_interiorDegThree {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A S : Finset Plane} (hA : IsMinimiser n A)
    (hSne : S.Nonempty) (hS : S ⊆ interiorDegThree A) :
    (incidentUnitEdges S S).card + 1 ≤ S.card ∧
    S.card + 2 ≤ ((incidentUnitEdges A S) \ (incidentUnitEdges S S)).card := by
  sorry

/-- **Peelable Leaf Existence Inside Every Nonempty Subset of `interiorDegThree A`:** -/
theorem exists_le_one_internal_deg_of_subset_interiorDegThree {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A S : Finset Plane} (hA : IsMinimiser n A)
    (hSne : S.Nonempty) (hS : S ⊆ interiorDegThree A) :
    ∃ p ∈ S, (unitNeighbors S p).card ≤ 1 ∧ 2 ≤ (unitNeighbors (A \ S) p).card := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Zero Injective Unit Cycles Inside `interiorDegThree A` (`∀ n ≥ 4`, `∀ m ≥ 3`, `h n < ⊤`):** -/
theorem no_injective_unitCycle_in_interiorDegThree {n m : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    (hm : 3 ≤ m) {A : Finset Plane} (hA : IsMinimiser n A)
    (γ : Fin m → Plane) (hinj : Function.Injective γ)
    (hstep : ∀ i : Fin m,
      dist (γ i) (γ ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)⟩) = 1) :
    ∃ i : Fin m, γ i ∉ interiorDegThree A := by
  sorry

end Paper3


/-- **Zero Unit Equilateral Triangles Contained in `interiorDegThree A` (`∀ n ≥ 4`, `h n < ⊤`):** -/
theorem no_unitTriangle_subset_interiorDegThree {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A T : Finset Plane} (hA : IsMinimiser n A) (hT : T ∈ unitTriangles A) :
    ¬ (T ⊆ interiorDegThree A) := by
  sorry

/-- **Global `interiorDegThree` Upper Bound via Boundary Degree Sum & High-Degree Sites (`h n < ⊤`):** -/
theorem card_interiorDegThree_add_two_le_sum_ext_add_highDeg_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (interiorDegThree A).card + 2 ≤
      (∑ v ∈ BezdekFodor8.extremePts A, (unitNeighbors A v).card) +
      (A.filter (fun p => (unitNeighbors A p).card = 5)).card +
      2 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card := by
  sorry

/-- **Global `interiorDegThree` Upper Bound (`|I₃| + 2 ≤ 3 |ext(A)| + |A₅| + 2 |A₆|`, `h n < ⊤`):** -/
theorem card_interiorDegThree_add_two_le_three_mul_ext_add_highDeg_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (interiorDegThree A).card + 2 ≤
      3 * (BezdekFodor8.extremePts A).card +
      (A.filter (fun p => (unitNeighbors A p).card = 5)).card +
      2 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card := by
  sorry

/-- **At Most `2` Unit Triangles Contain Any Fixed Unit Strut:** -/
theorem card_unitTriangles_containing_edge_le_two {A : Finset Plane} {e : Sym2 Plane}
    (he : e ∈ incidentUnitEdges A A) :
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card ≤ 2 := by
  sorry

/-- **Degree-`6` & Triangle-Vertex Incidence Lower Bound (`6 |A₆| + |V_Δ \ A₆| ≤ 3 |T₁|`):** -/
theorem six_mul_degSix_add_sdiff_le_three_mul_unitTriangles {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    6 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card +
      (triangleVertices A \ A.filter (fun p => (unitNeighbors A p).card = 6)).card ≤
      3 * (unitTriangles A).card := by
  sorry

/-- **Exact Unit-Triangle / Edge Incidence Conservation (`3 |T₁| + |E_b| + 2 |E₀| = 2 |E_unit|`):** -/
theorem three_mul_card_unitTriangles_eq_two_mul_unitEdges {A : Finset Plane} :
    3 * (unitTriangles A).card + (boundaryTriangleEdges A).card +
      2 * (nonTriangleUnitEdges A).card = 2 * (incidentUnitEdges A A).card := by
  sorry

/-- **Exact Unit-Triangle Degree-Deficit Conservation (`3 |T₁| + ∑ (6 - d₁) + |E_b| + 2 |E₀| = 6 |A|`):** -/
theorem unitTriangle_degree_conservation {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    3 * (unitTriangles A).card + (∑ p ∈ A, (6 - (unitNeighbors A p).card)) +
      (boundaryTriangleEdges A).card + 2 * (nonTriangleUnitEdges A).card = 6 * A.card := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Unconditional Harborth-Type Unit-Triangle Upper Bound (`∀ n ≥ 3`):** -/
theorem card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((unitTriangles A).card : ℝ) <
      2 * (n : ℝ) - (Real.pi / (3 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 2 / 3 := by
  sorry

end Paper3

/-- **Strict Open-Hemisphere Unit-Neighbor Obstruction on `A \ extremePts A` (`∀ n ≥ 4`, `h n < ⊤`):** -/
theorem exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p w : Plane} (hp : p ∈ A \ BezdekFodor8.extremePts A) (hw : w ≠ 0) :
    ∃ q ∈ unitNeighbors A p, 0 < inner ℝ (q - p) w := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Ban on Collinear Unit-Neighbor Pairs Inside `interiorDegThree A` (`∀ n ≥ 4`, `h n < ⊤`):** -/
theorem no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂) :
    det2 (q₁ - p) (q₂ - p) ≠ 0 := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Collinear Pair at `interiorDegThree A` Releases `h n = ⊤` (`∀ n ≥ 4`):** -/
theorem h_eq_top_of_interiorDegThree_collinear_pair {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂)
    (hdet : det2 (q₁ - p) (q₂ - p) = 0) :
    h n = ⊤ := by
  sorry

end Paper3

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Strict Opposite-Side Crossing Law at Antipodal `interiorDegFour A` (`∀ n ≥ 4`, `h n < ⊤`):** -/
theorem opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ q₃ q₄ : Plane} (hp : p ∈ interiorDegFour A)
    (hN : unitNeighbors A p = {q₁, q₂, q₃, q₄})
    (hdet : det2 (q₁ - p) (q₂ - p) = 0) :
    det2 (q₁ - p) (q₃ - p) * det2 (q₁ - p) (q₄ - p) < 0 := by
  sorry

end Paper3

/-- **Exact Equivalence `p ∈ extremePts A ↔ (diamPartners A p).Nonempty` (`∀ n ≥ 2`, `h n < ⊤`):** -/
theorem mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top {n : ℕ}
    (hn : 2 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p : Plane} (hpA : p ∈ A) :
    p ∈ BezdekFodor8.extremePts A ↔ (diamPartners A p).Nonempty := by
  sorry

/-- **Leaf-Sharpened Hopf–Pannwitz Lower Bound (`|ext(A)| + |A₁| ≤ 2 |E_diam(A)|`, `h n < ⊤`):** -/
theorem card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (BezdekFodor8.extremePts A).card +
      (A.filter (fun p => (unitNeighbors A p).card = 1)).card ≤ 2 * (diamEdges A).card := by
  sorry

/-- **Unconditional Squared-Diameter Slack `≤ D² - 1` & Cable Exclusion at Antipodal Strut Midpoints:** -/
theorem notMem_extremePts_and_dist_sq_le_diam_sq_sub_one_of_antipodal_unitNeighbors
    {A : Finset Plane} (hsep : IsSeparated' 1 (A : Set Plane))
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    p ∉ BezdekFodor8.extremePts A ∧
    (∀ x ∈ A, dist p x ^ 2 ≤ Metric.diam (A : Set Plane) ^ 2 - 1) ∧
    (∀ x ∈ A, s(p, x) ∉ diamEdges A) := by
  sorry

/-- **One-Sided Antipodal Unit-Star Infinite-Multiplicity Release (`h n = ⊤`, `∀ n : ℕ`):** -/
theorem h_eq_top_of_antipodal_unitNeighbors_one_sided {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ e_perp : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) (he : ‖e_perp‖ = 1)
    (hone : ∀ q ∈ unitNeighbors A p, inner ℝ (q - p) e_perp ≤ 0) :
    h n = ⊤ := by
  sorry

/-- **Collinear Unit-Star (`2 ≤ d₁(p)`) Infinite-Multiplicity Release (`h n = ⊤`, `∀ n : ℕ`):** -/
theorem h_eq_top_of_two_le_card_collinear_unitNeighbors {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
    (hcard : 2 ≤ (unitNeighbors A p).card)
    (hcol : Collinear ℝ (insert p (unitNeighbors A p : Set Plane))) :
    h n = ⊤ := by
  sorry

namespace Paper3

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Strict Two-Sided Unit Neighbors Across Every Antipodal Strut Pair (`h n < ⊤`):** -/
theorem exists_strict_both_sides_of_antipodal_unitNeighbors_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    (∃ r_pos ∈ unitNeighbors A p, 0 < det2 (q₁ - p) (r_pos - p)) ∧
    (∃ r_neg ∈ unitNeighbors A p, det2 (q₁ - p) (r_neg - p) < 0) := by
  sorry

end Paper3

/-- **Minimum Unit Degree `≥ 4` at Every Vertex with Antipodal Unit Neighbors (`h n < ⊤`):** -/
theorem four_le_card_unitNeighbors_of_antipodal_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    4 ≤ (unitNeighbors A p).card := by
  sorry

/-- **Universal Ban on Antipodal Unit Pairs at Degree `≤ 3` (`∀ n : ℕ`, `h n < ⊤`):** -/
theorem not_antipodal_of_card_unitNeighbors_le_three_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hle : (unitNeighbors A p).card ≤ 3)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) :
    q₁ + q₂ ≠ (2 : ℝ) • p := by
  sorry

/-- **Exclusion of Antipodal Unit Pairs from `frontier (convexHull ℝ A)` (`h n < ⊤`):** -/
theorem notMem_frontier_of_antipodal_unitNeighbors_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    p ∉ frontier (convexHull ℝ (A : Set Plane)) := by
  sorry

/-! ## Section IV: Fixed-Hull Interior Pocket-Switch Combinatorial Multiplicity and Infinite-Pocket Release (7 Theorems) -/

/-- **Planar Isometry Covariance of `extremePts`:** -/
theorem image_extremePts_of_isometry_image_eq {A₁ A₂ : Finset Plane} {f : Plane ≃ᵢ Plane}
    (hf : f '' (A₁ : Set Plane) = (A₂ : Set Plane)) :
    f '' ((BezdekFodor8.extremePts A₁ : Finset Plane) : Set Plane) =
      ((BezdekFodor8.extremePts A₂ : Finset Plane) : Set Plane) := by
  sorry

/-- **Minimiser & Extreme-Point Preservation Across Every `IsPocketSwitchFamily` Choice Tuple:** -/
theorem isMinimiser_and_extremePts_pocketConfig {n k : ℕ} {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (c : ∀ i : Fin k, F i) :
    IsMinimiser n (pocketConfig B c) ∧
      BezdekFodor8.extremePts (pocketConfig B c) = BezdekFodor8.extremePts A := by
  sorry

/-- **Exact Injectivity of `pocketConfig B` Across Choice Tuples:** -/
theorem pocketConfig_injective {k : ℕ} {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hFam : IsPocketSwitchFamily A B sz F) :
    Function.Injective (pocketConfig B : (∀ i : Fin k, F i) → Finset Plane) := by
  sorry

/-- **Product Multiplicity Lower Bound (`∏ |F_i| ≤ 2 |ext(A)| h(n)`, `∀ n ≥ 3`):** -/
theorem prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n := by
  sorry

/-- **Exponential Binary Pocket-Switch Lower Bound (`2^k ≤ 2 |ext(A)| h(n)`, `∀ n ≥ 3`):** -/
theorem two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbin : ∀ i : Fin k, 2 ≤ (F i).card) :
    (2 ^ k : ℕ∞) ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n := by
  sorry

/-- **Diameter-Normalized Exponential Pocket-Switch Bound (`2^k ≤ 2π D(n) (h n).toNat`, `h n < ⊤`):** -/
theorem two_pow_le_two_pi_minDiam_mul_h_of_pocketSwitchFamily {n k : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbin : ∀ i : Fin k, 2 ≤ (F i).card) :
    (2 ^ k : ℝ) ≤ 2 * Real.pi * minDiam n * ((h n).toNat : ℝ) := by
  sorry

/-- **Infinite Single-Pocket Multiplicity Release (`h n = ⊤`, Infinitely Many Pairwise Incongruent Minimisers, `∀ n ≥ 3`):** -/
theorem h_eq_top_of_infinite_interior_pocket {n sz : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {𝒞 : Set (Finset Plane)}
    (hA : IsMinimiser n A) (hEB : BezdekFodor8.extremePts A ⊆ B)
    (hB_hull : (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane))
    (hsepB : IsSeparated' 1 (B : Set Plane)) (hcard : B.card + sz = n)
    (h𝒞_inf : 𝒞.Infinite)
    (h𝒞_valid : ∀ P ∈ 𝒞,
      P.card = sz ∧
      IsSeparated' 1 (P : Set Plane) ∧
      (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
      ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) :
    h n = ⊤ := by
  sorry

end Erdos103
