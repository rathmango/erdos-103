module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem #103 (Paper 2) — Second-Order Packing Bounds, Macroscopic Steiner Circularity, Complete Curved-Hexagonal Classification (`k ≥ 6`), and Microscopic Tensegrity Rigidity

Self-contained Mathlib-only Challenge specification for the second standalone formalization package
of Project 103 (`github:rathmango/erdos-103`, anchored at audited Cycle 20 commit `71e6677`),
covering **54 machine-checked flagship theorems** across 17 `sorry`-free Lean 4 modules
(39,317 lines added since Paper 1) with **no repeated comparator targets** from Paper 1's 25
theorems (`PALOMAR-2026-11-30-000030`, `v1.2.0`; `minDiam_curvedHex_lt_of_six_le` and
`Paper2.not_isMinimiser_curvedHex_of_six_le` extend Paper 1's `k ≥ 8` refutation by invoking
`CurvedHex.minDiam_curvedHex_lt_of_eight_le` on `k ≥ 8` alongside new `k = 6, 7` certificates).

Core problem definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`,
`h`, `diamImage`, `minDiam`, `a2Vec`, `a2Lattice`, `IsTriangularLatticeSubset`, `planarLattice`,
`covolume`, `IsLatticeSubset`, `unitNeighbors`) are preserved verbatim from Paper 1
(`PALOMAR-2026-11-30-000030`) and `google-deepmind/formal-conjectures` (`103.lean`).
Throughout this specification, `h n : ℕ∞` is the supremum of cardinalities of finite families of
pairwise incongruent `n`-point diameter minimisers: `h n = ⊤` asserts **infinitely many pairwise
incongruent `n`-point diameter minimisers** (arbitrarily large finite families in `ℕ∞`, NOT a
cardinality statement about `𝔠`), and `h n < ⊤` asserts finitely many congruence classes.
Of the 54 compared theorems, 17 independently prove or adapt prior published results (Reinhardt
1922; Oler 1961 / Folkman–Graham 1969 / Groemer 1960; Schürmann 2002; Cauchy–Barbier / Hurwitz
1902 / Bonnesen–Fenchel 1934; Hopf–Pannwitz 1934; Connelly–Whiteley 1996; Donev et al. 2004) to
the Erdős #103 setting and 37 establish original quantitative, structural, and refutation results
of Paper 2. Erdős Problem #103 itself (`h(n) → ∞` as `n → ∞`, as well as `limsup h(n) ≥ 2` and
exact `D(n)` for `n ≥ 9`) remains unconditionally open.

## Four Unified Sections (54 Flagship Theorems)

1. **Section I — Explicit Two-Sided Second-Order Packing Bounds, Six-Sector Strip Packing, and
   Unconditional Uniform `Ω(√n)` Off-Lattice Defects (14 theorems; `SharpOler`, `SixSectorBounds`,
   `SecondOrderBounds`, `LatticeSecondOrder`, `HullDefectScaling`, `SharpOffLatticeAndStability`):**
   - `Erdos103.Paper2.exists_hullPoly_of_not_collinear`,
     `Erdos103.Paper2.exists_hullPoly_of_isMinimiser`: canonical CCW convex-hull enumeration
     existence (adapting the `2m`-arc Reinhardt perimeter bound `perim_le` inside the compared spec).
   - `Erdos103.Paper2.card_le_sharp_oler`: Oler (1961) / Folkman–Graham (1969) sharp packing
     inequality `|A| ≤ (2/√3) hullArea P + (1/2) hullPerim P + 1` (independently proved without
     triangulation via the `√3/4`-parallel-body Voronoi decomposition in `SharpOler`, carrying the
     `HullPoly` Reinhardt field `perim_le` discharged by `exists_hullPoly_of_not_collinear`).
   - `Erdos103.Paper2.secondOrderDefect_le_sqrt3_div_two_add_inv`,
     `Erdos103.Paper2.eventually_secondOrderDefect_lt_sqrt3_div_two_add`,
     `Erdos103.Paper2.zero_le_secondOrderDefect`,
     `Erdos103.Paper2.secondOrderDefect_le_eleven_tenths`: explicit `√3/2 + 3/(16 D(n))` ceiling,
     `limsup c_n ≤ √3/2`, and global `0 ≤ c_n ≤ 11/10` bracket.
   - `Erdos103.exists_sixSector_pack_gt_thue`,
     `Erdos103.Paper2.eventually_secondOrderDefect_ge_inv_250`: explicit 6-sector 5-band
     uphill-shifted armchair packing inside `closedBall 0 R` exceeding `(2π/√3) R²` by
     `(146/10000) R` (`R ≥ 200,000`), forcing `∀ᶠ n, 1/250 ≤ c_n` (`n ≥ 1.6 × 10¹¹`).
   - `Erdos103.Paper2.eventually_uniform_lattice_configSecondOrderDefect_lt`,
     `Erdos103.eventually_not_isLatticeSubset_of_isMinimiser`,
     `Erdos103.eventually_not_isTriangularLatticeSubset_of_isMinimiser`,
     `Erdos103.Paper2.eventually_uniform_offLattice_ge_sqrt_of_defect_ge`,
     `Erdos103.eventually_uniform_offLattice_ge_three_div_500_sqrt`: universal `O(n^{-1/6})`
     lattice second-order collapse across all non-degenerate unit-separated lattice bases,
     independent proof of Schürmann's (2002) all-lattice exclusion (`SecondOrderBounds`, single-sector
     `δ = 10⁻⁵` + collinear `covolume = 0` branch), and unconditional uniform `(3/2) δ √n` and
     `(3/500) √n` off-lattice defects across every unit-separated planar lattice (including
     `covolume = 0`).

2. **Section II — Unconditional Macroscopic Convex-Hull Stability & `O(D^{1/2})` Steiner Annular
   Circularity (9 theorems; `SharpOffLatticeAndStability`, `HullDefectScaling`,
   `CircularityAndWidthStability`):**
   - `Erdos103.Paper2.sharpOler_master_deficit_le`,
     `Erdos103.Paper2.linear_isodiametric_area_stability`,
     `Erdos103.Paper2.hull_cubic_edge_sum_le`,
     `Erdos103.Paper2.hull_max_edge_le_five_mul_diam_rpow`,
     `Erdos103.card_extremePts_fourth_power_ge`.
   - `Erdos103.Paper2.four_mul_hullArea_le_diam_mul_hullPerim`,
     `Erdos103.Paper2.barbier_perim_deficit_le_const`,
     `Erdos103.Paper2.directional_width_ge_of_isMinimiser`,
     `Erdos103.Paper2.steiner_annular_circularity_of_isMinimiser`: Cauchy–Barbier polygon
     `4 Area ≤ D Perim` inequality, unconditional `O(1)` Barbier deficit, `O(D^{1/2})` directional
     width stability, and simultaneous outer/inner `O(D^{1/2})` annular circularity around the
     intrinsic Steiner centroid `z₀` (`3π/8` and `C_in = 3`).

3. **Section III — Complete Classification Boundary of Curved-Hexagonal Polytypes (`∀ k ≥ 6`),
   Sharp Plateau Elimination, and `n = 11` Geometry (9 theorems; `CurvedHexComplete`,
   `PlateauElimination`, `Eleven`):**
   - `Erdos103.minDiam_127_lt_curvedHex_six`, `Erdos103.minDiam_169_lt_curvedHex_seven`,
     `Erdos103.minDiam_curvedHex_lt_of_six_le`,
     `Erdos103.Paper2.not_isMinimiser_curvedHex_of_six_le` (`k = 6, 7` Cramer fan-triangle hull
     certificates in `CurvedHexComplete` combined with `k = 8, 9` rational-centre `A₂` disk cuts
     and `k ≥ 10` `Bridge.pi_div_four_mul_minDiam_sq_le` lattice-averaging + trigonometric bounds
     in `CurvedHex`).
   - `Erdos103.h_eq_top_of_minDiam_eq_succ`, `Erdos103.minDiam_lt_succ_of_h_lt_top`,
     `Erdos103.plateau_sharp_at_two` (`n = 3` via `minDiam 3 = 1 < √2 = minDiam 4`; `n ≥ 4` via
     `PlateauCollapse` + `PlateauElimination` unit hull-edge reduction and middle-unit-neighbor
     collapse onto `z₀` contradicting `|unitNeighbors Y z₀| ≤ 6`).
   - `Erdos103.Eleven.minDiam_eleven_le`, `Erdos103.Eleven.card_extremePts_mem_Icc_of_minimiser`.

4. **Section IV — Microscopic Contact, Explicit Sagitta Hull Edges, Hopf–Pannwitz Cable Sandwich,
   Global Flex/Maxwell Rigidity, and Localized Second-Order Tensegrity (22 theorems;
   `GlobalRigidityAndHullSharp`, `UnifiedCaging`, `Tensegrity`, `Tensegrity2`, `Tensegrity2Local`):**
   - `Erdos103.card_diamEdges_le_card_extremePts`, `Erdos103.card_diamEdges_le_pi_mul_minDiam`,
     `Erdos103.card_diamEdges_sandwich_of_h_lt_top`, `Erdos103.card_diamEdges_fourth_power_ge`,
     `Erdos103.Paper2.hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top`.
   - `Erdos103.Paper2.finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top`,
     `Erdos103.two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top`,
     `Erdos103.two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top`.
   - `Erdos103.three_le_active_deg_of_h_lt_top`, `Erdos103.frontier_eq_extremePts_of_h_lt_top`,
     `Erdos103.unitNeighbor_card_le_three_of_extremePts`,
     `Erdos103.exists_equilibrium_stress_of_isMinimiser`,
     `Erdos103.pinned_interior_maxwell_bound`, `Erdos103.exists_pos_pinned_interior_stress`.
   - `Erdos103.collective_quadratic_release_h_eq_top`,
     `Erdos103.exists_second_order_blocking_stress_of_isMinimiser`,
     `Erdos103.isUnitSaturated_of_isMinimiser_of_h_lt_top`,
     `Erdos103.exists_supp_cable_blocking_stress_of_h_lt_top`,
     `Erdos103.no_single_vertex_unilateral_escape_of_h_lt_top`,
     `Erdos103.exists_pos_local_stress_every_vertex_of_h_lt_top`,
     `Erdos103.lift_rattlers_h_eq_top`,
     `Erdos103.not_isMinimiser_of_lift_rattlers_strict_diam_decrease`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### Core Problem Definitions (Preserved Verbatim from Paper 1 / `PALOMAR-2026-11-30-000030`) -/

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

def IsUnitSaturated (A : Finset Plane) : Prop :=
  ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1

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

/-! ### Convex Hull Extreme Points, Lubachevsky–Graham `6k`-Gons, Bilateral Flexes, and Rattler Peeling -/

namespace BezdekFodor8

noncomputable def extremePts (A : Finset Plane) : Finset Plane := by
  classical
  exact A.filter (fun v => v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane))

def cyclicNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

end BezdekFodor8

inductive IsRattlerPeelingSequence (D : ℝ) (S₁ : Finset Plane) :
    List (Finset Plane × (Plane → Plane)) → Finset Plane → Prop where
  | nil : IsRattlerPeelingSequence D S₁ [] S₁
  | cons {R : Finset Plane} {w : Plane → Plane} {rest : List (Finset Plane × (Plane → Plane))}
      {S_below : Finset Plane}
      (hrest : IsRattlerPeelingSequence D S₁ rest S_below)
      (hdisj : Disjoint R S_below)
      (hstrut : ∀ p ∈ R, ∀ q ∈ S_below ∪ R, p ≠ q → dist p q = 1 →
        (0 : ℝ) < inner ℝ (p - q) (w p))
      (hcable : ∀ p ∈ R, ∀ q ∈ S_below ∪ R, p ≠ q → dist p q = D →
        inner ℝ (p - q) (w p) < 0) :
      IsRattlerPeelingSequence D S₁ ((R, w) :: rest) (S_below ∪ R)

/-! ### Paper 2 Auxiliary Polygon & Support-Function Definitions (Zero `by` Blocks) -/

namespace Paper2

open BezdekFodor8

local instance (priority := 10000) instAtLeastTwo2 : Nat.AtLeastTwo 2 :=
  ⟨Nat.le_refl 2⟩

local instance (priority := 10000) instAtLeastTwo3 : Nat.AtLeastTwo 3 :=
  ⟨Nat.le_succ 2⟩

local instance (priority := 10000) instAtLeastTwo6 : Nat.AtLeastTwo 6 :=
  ⟨Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2)))⟩

/-- Two-dimensional determinant `u₀ v₁ - u₁ v₀` on `Plane`. -/
def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩

/-- Two-dimensional Euclidean dot product `u₀ v₀ + u₁ v₁` on `Plane`. -/
def dot2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩ + u ⟨1, Nat.one_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩

/-- Unit vector `(cos θ, sin θ)` in `Plane`. -/
noncomputable def uVec (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

/-- Second-order diameter defect `c_n = √((2√3 / π) * n) - minDiam n`. -/
noncomputable def secondOrderDefect (n : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n

/-- Counterclockwise enumeration of `extremePts A` as a convex `m`-gon (`3 ≤ m`), matching
`Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m` field-for-field without tactic proof terms.
Every non-collinear finite set `A` admits a `HullPoly A (extremePts A).card` by
`exists_hullPoly_of_not_collinear` below. -/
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

/-- Perimeter of `P : HullPoly A m`. -/
noncomputable def hullPerim {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : ℝ :=
  ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext P.hmPos i))

/-- Signed fan-triangulation area of `P : HullPoly A m`. -/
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

/-- Support function `h_P(θ) = max_i (v_i · uVec θ)`. -/
noncomputable def hullSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hmPos⟩, Finset.mem_univ _⟩
    (fun i : Fin m => dot2 (P.v i) (uVec θ))

/-- Directional width `w_P(θ) = h_P(θ) + h_P(θ + π)`. -/
noncomputable def hullWidth {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  hullSupport P θ + hullSupport P (θ + Real.pi)

/-- Odd part `g_P(θ) = (h_P(θ) - h_P(θ + π)) / 2` of the support function. -/
noncomputable def hullOddSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  (hullSupport P θ - hullSupport P (θ + Real.pi)) / 2

/-- Intrinsic Steiner centroid `z₀(P) = (2 / π) ∫_0^π g_P(θ) uVec θ dθ`. -/
noncomputable def hullSteinerCentroid {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.sin θ]

/-! ### Section I: Explicit Two-Sided Second-Order Packing Bounds, Six-Sector Strip Packing, and Unconditional Uniform `Ω(√n)` Off-Lattice Defects -/

/-- **Canonical Convex-Hull Polygon Existence (Non-Collinear Finite Sets):**
Every non-collinear finite set `A ⊂ ℝ²` admits a counterclockwise `HullPoly A (extremePts A).card`
(discharging `perim_le` via the integral-free `2m`-arc Reinhardt inequality). -/
theorem exists_hullPoly_of_not_collinear {A : Finset Plane}
    (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    Nonempty (HullPoly A (extremePts A).card) := by
  sorry

/-- **Canonical Convex-Hull Polygon Existence for Diameter Minimisers (`∀ n ≥ 3`):**
Every `n`-point diameter minimiser (`n ≥ 3`) is non-collinear and admits a counterclockwise
`HullPoly A (extremePts A).card`. -/
theorem exists_hullPoly_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    Nonempty (HullPoly A (extremePts A).card) := by
  sorry

/-- **Sharp Planar Packing Inequality (Oler 1961; Folkman–Graham 1969; cf. Groemer 1960):**
For every finite unit-separated planar set `A` with convex-hull enumeration `P : HullPoly A m`,
`|A| ≤ (2 / √3) * hullArea P + (1 / 2) * hullPerim P + 1`. -/
theorem card_le_sharp_oler {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (P : HullPoly A m) :
    (A.card : ℝ) ≤ (2 / Real.sqrt 3) * hullArea P + (1 / 2) * hullPerim P + 1 := by
  sorry

/-- **Explicit `O(1 / minDiam n)` Upper Bound (`∀ n ≥ 3`):**
`secondOrderDefect n ≤ √3 / 2 + 3 / (16 * minDiam n)`. -/
theorem secondOrderDefect_le_sqrt3_div_two_add_inv {n : ℕ} (hn : 3 ≤ n) :
    secondOrderDefect n ≤ Real.sqrt 3 / 2 + 3 / (16 * minDiam n) := by
  sorry

/-- **Explicit Asymptotic Upper Bound (`limsup secondOrderDefect n ≤ √3 / 2`):**
For every `ε > 0`, eventually `secondOrderDefect n < √3 / 2 + ε`. -/
theorem eventually_secondOrderDefect_lt_sqrt3_div_two_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Filter.atTop, secondOrderDefect n < Real.sqrt 3 / 2 + ε := by
  sorry

/-- Unconditional nonnegativity `0 ≤ secondOrderDefect n` for all `n`. -/
theorem zero_le_secondOrderDefect (n : ℕ) :
    0 ≤ secondOrderDefect n := by
  sorry

/-- Global uniform upper bound `secondOrderDefect n ≤ 11 / 10` for all `n`. -/
theorem secondOrderDefect_le_eleven_tenths (n : ℕ) :
    secondOrderDefect n ≤ 11 / 10 := by
  sorry

/-- **Uniform Asymptotic Second-Order Defect Lower Bound (`liminf c_n ≥ 1 / 250`):**
Constructive 6-sector 5-band uphill-shifted armchair boundary packing (`exists_sixSector_pack_gt_thue`,
`R ≥ 200,000`) establishes `1 / 250 ≤ secondOrderDefect n` for all sufficiently large `n`
(`n ≥ 1.6 × 10¹¹`). -/
theorem eventually_secondOrderDefect_ge_inv_250 :
    ∀ᶠ (n : ℕ) in Filter.atTop, (1 / 250 : ℝ) ≤ secondOrderDefect n := by
  sorry

/-- **Universal Second-Order Collapse for Non-Degenerate Unit-Separated Planar Lattice Bases:**
For every `ε > 0`, there is `N₀` (`max 2 (⌈(4500/ε)⁶⌉ + 1)`, independent of `(v₁, v₂)`) such that
every `n`-point subset (`n ≥ N₀`) of any lattice `planarLattice v₁ v₂` with unit-separated nonzero
integer combinations (`∀ (a, b) ≠ (0, 0), 1 ≤ ‖a • v₁ + b • v₂‖`, hence `covolume v₁ v₂ > 0`)
satisfies `√((2√3 / π) * |S|) - diam S < ε`. -/
theorem eventually_uniform_lattice_configSecondOrderDefect_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (v₁ v₂ : Plane),
      (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) →
      ∀ S : Finset Plane, S.card = n → (S : Set Plane) ⊆ planarLattice v₁ v₂ →
        (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (S.card : ℝ)) - Metric.diam (S : Set Plane)) < ε := by
  sorry

/-- **Parameterized Unconditional Uniform `Ω(√n)` Off-Lattice Defect Theorem:**
Whenever `∀ᶠ n, δ ≤ secondOrderDefect n` (`δ > 0`), for all sufficiently large `n` (threshold
uniform across all unit-separated planar lattices including `covolume = 0`, all isometries, and
all minimisers, with zero `h n < ⊤` hypothesis), every `n`-minimiser places at least
`(3 / 2) * δ * √n` points outside every isometric copy of `planarLattice v₁ v₂`. -/
theorem eventually_uniform_offLattice_ge_sqrt_of_defect_ge {δ : ℝ} (hδ : 0 < δ)
    (hdef : ∀ᶠ n in Filter.atTop, δ ≤ secondOrderDefect n) :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
      ∀ f : Plane ≃ᵢ Plane,
        (3 / 2 : ℝ) * δ * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  sorry

end Paper2

/-- **Explicit 6-Sector 5-Band Armchair Packing Exceeding Thue (`R ≥ 200,000`):**
For every `R ≥ 200000`, there exists a finite unit-separated set `S ⊆ closedBall 0 R`
(`∀ p ∈ S, ‖p‖ ≤ R`) with `(2π / √3) R² + (146 / 10000) R ≤ |S|`. -/
theorem exists_sixSector_pack_gt_thue {R : ℝ} (hR : 200000 ≤ R) :
    ∃ S : Finset Plane, IsSeparated' 1 (S : Set Plane) ∧
      (∀ p ∈ S, ‖p‖ ≤ R) ∧
      (2 * Real.pi / Real.sqrt 3) * R ^ 2 + (146 / 10000 : ℝ) * R ≤ (S.card : ℝ) := by
  sorry

/-- **Unconditional All-Large-`n` Exclusion of All Unit-Separated Planar Lattices
(Schürmann 2002; see also 2006; independently proved in `SecondOrderBounds.lean`):**
For all sufficiently large `n`, no `n`-point diameter minimiser is congruent to a subset of ANY
unit-separated planar lattice (no `h n < ⊤` hypothesis; proved via the single-sector armchair
defect floor `δ = 1 / 100000` + `LatticeSecondOrder` for `covolume > 0` and non-collinearity of
minimisers for degenerate `covolume = 0` bases). -/
theorem eventually_not_isLatticeSubset_of_isMinimiser :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
        ¬ IsLatticeSubset v₁ v₂ A := by
  sorry

/-- **Unconditional All-Large-`n` Exclusion of `A₂` Minimisers:**
For all sufficiently large `n`, no `n`-point diameter minimiser is a triangular-lattice subset. -/
theorem eventually_not_isTriangularLatticeSubset_of_isMinimiser :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ¬ IsTriangularLatticeSubset A := by
  sorry

/-- **Unconditional Uniform `(3 / 500) * √n` Off-Lattice Defect Across All Planar Lattices:**
For all sufficiently large `n` (uniformly over every unit-separated planar lattice including
degenerate `covolume = 0` bases, with zero `h n < ⊤` hypothesis), every `n`-minimiser places at
least `(3 / 500) * √n` points outside every isometric copy of `planarLattice v₁ v₂`. -/
theorem eventually_uniform_offLattice_ge_three_div_500_sqrt :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
      ∀ f : Plane ≃ᵢ Plane,
        (3 / 500 : ℝ) * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  sorry

/-! ### Section II: Unconditional Macroscopic Convex-Hull Stability & `O(D^{1/2})` Steiner Annular Circularity -/

namespace Paper2

open BezdekFodor8

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Master `SharpOler`–Isodiametric–Barbier Deficit Inequality (`∀ n ≥ 3`, Unconditional):** -/
theorem sharpOler_master_deficit_le {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    (2 / Real.sqrt 3) * ((Real.pi / 4) * minDiam n ^ 2 - hullArea P) +
      (1 / 2 : ℝ) * (Real.pi * minDiam n - hullPerim P) ≤
      (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n -
        (Real.pi / (2 * Real.sqrt 3)) * secondOrderDefect n ^ 2 + 1 := by
  sorry

/-- **Linear `O(D)` Isodiametric Area Stability (`∀ n ≥ 3`, Unconditional):** -/
theorem linear_isodiametric_area_stability {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    (Real.pi / 4) * minDiam n ^ 2 - hullArea P ≤
      (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 ∧
    (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 ≤
      (Real.pi * Real.sqrt 3 / 4) * minDiam n + Real.sqrt 3 / 2 := by
  sorry

/-- **Unconditional Cubic Hull-Edge Sum Bound (`∀ n ≥ 3`):** -/
theorem hull_cubic_edge_sum_le {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext P.hmPos i)) ^ 3 ≤
      24 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n ^ 2 +
        24 * Real.sqrt 3 * minDiam n := by
  sorry

/-- **Unconditional Sublinear Convex-Hull Edge Bound (`∀ n ≥ 3`, `ℓ_i ≤ 5 * D^{2/3}`):** -/
theorem hull_max_edge_le_five_mul_diam_rpow {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext P.hmPos i)) ≤ 5 * minDiam n ^ (2 / 3 : ℝ) := by
  sorry

/-- **Exact Convex-Polygon Area–Perimeter Inequality (`4 * Area ≤ D * Perim`):** -/
theorem four_mul_hullArea_le_diam_mul_hullPerim {A : Finset Plane} {m : ℕ} (P : HullPoly A m)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D) :
    4 * hullArea P ≤ D * hullPerim P := by
  sorry

/-- **Unconditional `O(1)` Barbier Perimeter Stability (`∀ n ≥ 3`):** -/
theorem barbier_perim_deficit_le_const {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    0 ≤ Real.pi * minDiam n - hullPerim P ∧
    Real.pi * minDiam n - hullPerim P ≤
      2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) + 2 * Real.sqrt 3 / minDiam n := by
  sorry

/-- **Unconditional `O(D^{1/2})` Directional Width Stability (`∀ n ≥ 3`):** -/
theorem directional_width_ge_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) (θ : ℝ) :
    minDiam n - Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
      2 * Real.sqrt 3) ≤ hullWidth P θ := by
  sorry

/-- **Simultaneous Outer and Inner `O(D^{1/2})` Annular Circularity Around the Steiner Centroid
(`∀ n ≥ 3`, Unconditional):**
Around the shared center `z₀ := hullSteinerCentroid P`:
1. `∀ x ∈ A, dist x z₀ ≤ D / 2 + (3π / 8) √((√3 / 2 - c_n) D + √3 / π)`;
2. `closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ A`;
3. `closedBall z₀ (D / 2 - 3 √D) ⊆ convexHull ℝ A` (`C_in = 3`: positive-radius inner disk for
   `D > 36`, singleton `{z₀} ⊆ convexHull ℝ A` at `D = 36`, and vacuously `∅` for `0 < D < 36`;
   sandwiches `convexHull ℝ A` between concentric disks so `frontier (convexHull ℝ A)` lies in an
   `O(D^{1/2})` annulus). -/
theorem steiner_annular_circularity_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    let z₀ := hullSteinerCentroid P
    let D := minDiam n
    let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    (∀ x ∈ A, dist x z₀ ≤ D / 2 + E_out) ∧
    (Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane)) ∧
    (Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane)) := by
  sorry

end Paper2

/-- **Unconditional `Ω(n^{1/4})` Extreme-Point Growth (`∀ n ≥ 3`):**
For every `n ≥ 3` and every `n`-minimiser `A`, `n ≤ 36 * |extremePts A|⁴`. -/
theorem card_extremePts_fourth_power_ge {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 36 * ((BezdekFodor8.extremePts A).card : ℝ) ^ 4 := by
  sorry

/-! ### Section III: Complete Curved-Hexagonal Classification (`∀ k ≥ 6`), Sharp Plateau Elimination, and `n = 11` Geometry -/

/-- **Explicit `k = 6` (`n = 127`) Refutation of Curved-Hex Optimality:**
`minDiam 127 < 1 / sin (π / 36)` (certified via Cramer fan-triangle hull inclusion, zero `native_decide`). -/
theorem minDiam_127_lt_curvedHex_six : minDiam 127 < 1 / Real.sin (Real.pi / 36) := by
  sorry

/-- **Explicit `k = 7` (`n = 169`) Refutation of Curved-Hex Optimality:**
`minDiam 169 < 1 / sin (π / 42)` (certified via Cramer fan-triangle hull inclusion, zero `native_decide`). -/
theorem minDiam_169_lt_curvedHex_seven : minDiam 169 < 1 / Real.sin (Real.pi / 42) := by
  sorry

/-- **Complete Formal Refutation of Lubachevsky–Graham `6k`-Gon Optimality (`∀ k ≥ 6`):**
Extends Paper 1's `k ≥ 8` refutation (`CurvedHex.minDiam_curvedHex_lt_of_eight_le` at
`CurvedHex.lean:2503`, invoked directly on `8 ≤ k` at `CurvedHexComplete.lean:817`) with rigorous
zero-`native_decide` integer Cramer fan-triangle minimum-diameter certificates at `k = 6` (`n = 127`)
and `k = 7` (`n = 169`) in `CurvedHexComplete.lean` (cf. earlier numerical circular-container
improvements for `127, 169, 217` disks in Lubachevsky–Graham 1997, pp. 179, 190–191). -/
theorem minDiam_curvedHex_lt_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
  sorry

namespace Paper2

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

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

/-- **Non-Optimality of Every Lubachevsky–Graham `6k`-Gon Polytype (`∀ k ≥ 6`):**
Follows from `CurvedHex.curvedHex_diam` (`diam = 1 / sin(π / (6k))`) and
`minDiam_curvedHex_lt_of_six_le` (`k = 6, 7` Cramer fan-triangle hull certificates, `k = 8, 9`
rational-centre `A₂` disk cuts, and `k ≥ 10` `A₂`-averaging + trigonometric bounds). -/
theorem not_isMinimiser_curvedHex_of_six_le {k : ℕ} (hk : 6 ≤ k) (perm : Fin k ≃ ZMod k) :
    ¬ IsMinimiser (1 + 3 * k * (k + 1)) (curvedHex perm) := by
  sorry

end Paper2

/-- **Sharp Plateau-Implies-Infinite-Multiplicity Theorem (`∀ n ≥ 3`):**
If `minDiam n = minDiam (n + 1)` with `n ≥ 3`, then `h n = ⊤` (infinitely many pairwise
incongruent `n`-point diameter minimisers in `ℕ∞`; proved at `n = 3` from
`minDiam 3 = 1 < √2 = minDiam 4` and for `n ≥ 4` by forcing unit hull edges via interior robust
positive span and collapsing all `m ≥ 7` middle unit neighbors onto a single vertex `z₀`,
contradicting `|unitNeighbors Y z₀| ≤ 6`). -/
theorem h_eq_top_of_minDiam_eq_succ {n : ℕ} (hn : 3 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) : h n = ⊤ := by
  sorry

/-- **Sharp Strict Diameter Monotonicity Under Finite Multiplicity (`∀ n ≥ 3`):**
Whenever `n ≥ 3` and `h n < ⊤`, `minDiam n < minDiam (n + 1)` strictly. -/
theorem minDiam_lt_succ_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) : minDiam n < minDiam (n + 1) := by
  sorry

/-- **Sharpness at `n = 2`:** `minDiam 2 = minDiam 3` while `h 2 = 1`. -/
theorem plateau_sharp_at_two : minDiam 2 = minDiam 3 ∧ h 2 = 1 := by
  sorry

namespace Eleven

/-- Unconditional upper bound `minDiam 11 ≤ 1147 / 400 = 2.8675`. -/
theorem minDiam_eleven_le : minDiam 11 ≤ (1147 : ℝ) / 400 := by
  sorry

/-- Unconditional extreme-point bracket `5 ≤ |extremePts A| ≤ 8` for every 11-minimiser `A`. -/
theorem card_extremePts_mem_Icc_of_minimiser {A : Finset Plane} (hA : IsMinimiser 11 A) :
    5 ≤ (BezdekFodor8.extremePts A).card ∧ (BezdekFodor8.extremePts A).card ≤ 8 := by
  sorry

end Eleven

/-! ### Section IV: Microscopic Contact, Explicit Sagitta Hull Edges, Hopf–Pannwitz Cable Sandwich, Global Flex/Maxwell Rigidity, and Localized Second-Order Tensegrity -/

/-- **Unconditional Hopf–Pannwitz Diametral Cable Upper Bound (`∀ n ≥ 3`):**
`(diamEdges A).card ≤ (extremePts A).card`. -/
theorem card_diamEdges_le_card_extremePts {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (diamEdges A).card ≤ (BezdekFodor8.extremePts A).card := by
  sorry

/-- **Unconditional `O(D)` Active Diametral Cable Upper Bound (`∀ n ≥ 3`):**
`((diamEdges A).card : ℝ) ≤ π * minDiam n`. -/
theorem card_diamEdges_le_pi_mul_minDiam {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((diamEdges A).card : ℝ) ≤ Real.pi * minDiam n := by
  sorry

/-- **Two-Sided Extreme-Point / Diametral-Cable Sandwich (`∀ n ≥ 4`, `h n < ⊤`):**
`(extremePts A).card ≤ 2 * (diamEdges A).card ∧ (diamEdges A).card ≤ (extremePts A).card`. -/
theorem card_diamEdges_sandwich_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (BezdekFodor8.extremePts A).card ≤ 2 * (diamEdges A).card ∧
      (diamEdges A).card ≤ (BezdekFodor8.extremePts A).card := by
  sorry

/-- **Conditional `Ω(n^{1/4})` Active Diametral-Cable Growth (`∀ n ≥ 4`, `h n < ⊤`):**
`n ≤ 576 * |diamEdges A|⁴`. -/
theorem card_diamEdges_fourth_power_ge {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 576 * ((diamEdges A).card : ℝ) ^ 4 := by
  sorry

namespace Paper2

open BezdekFodor8

attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3 instAtLeastTwo6

/-- **Explicit `O(D^{1/2})` Circle-Sagitta Convex-Hull Edge Bound (`∀ n ≥ 3`, `h n < ⊤`):**
Upgrades unconditional `5 * D^{2/3}` to `< 2 * √(2 * minDiam n - 1)` under `h n < ⊤`. -/
theorem hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top {n m : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    (P : HullPoly A m) (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext P.hmPos i)) < 2 * Real.sqrt (2 * minDiam n - 1) := by
  sorry

/-- Subspace of global bilateral infinitesimal flexes `v : A → Plane` orthogonal to all active
unit struts and diametral cables (defined via `dot2` with tactic-free proof terms). -/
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

/-- **Global Bilateral Flex Nullity Upper Bound (`∀ n ≥ 1`, `h n < ⊤`):**
`Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2` (sharp at `n = 2`). -/
theorem finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top {n : ℕ}
    (hn : 1 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2 := by
  sorry

end Paper2

/-- **Global Maxwell Unit-Strut Lower Bound (`∀ n ≥ 1`, `h n < ⊤`):**
`2 * n ≤ (incidentUnitEdges A A).card + 2 * (diamEdges A).card + 2`. -/
theorem two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top {n : ℕ}
    (hn : 1 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * n ≤ (incidentUnitEdges A A).card + 2 * (diamEdges A).card + 2 := by
  sorry

/-- **Asymptotic Unit-Strut Lower Bound (`∀ n ≥ 3`, `h n < ⊤`):**
`2 * n - 2 * π * minDiam n - 2 ≤ |unitEdges A|`. -/
theorem two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n - 2 ≤ ((incidentUnitEdges A A).card : ℝ) := by
  sorry

/-- **All-Vertex Active Degree `≥ 3` (`∀ n ≥ 4, h n < ⊤`):** -/
theorem three_le_active_deg_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A) :
    3 ≤ (unitNeighbors A p).card + (diamPartners A p).card := by
  sorry

/-- **Frontier Equals Extreme Points (`∀ n ≥ 4, h n < ⊤`):** -/
theorem frontier_eq_extremePts_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    A.filter (fun p => p ∈ frontier (convexHull ℝ (A : Set Plane))) =
      BezdekFodor8.extremePts A := by
  sorry

/-- **Unconditional Extreme-Vertex Unit Degree `≤ 3`:** -/
theorem unitNeighbor_card_le_three_of_extremePts {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {v : Plane}
    (hv : v ∈ BezdekFodor8.extremePts A) :
    (unitNeighbors A v).card ≤ 3 := by
  sorry

/-- **Unconditional First-Order Equilibrium Self-Stress & Virial Tensor Identity (`∀ n ≥ 2`):** -/
theorem exists_equilibrium_stress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane)) ∧
      (∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q = 2 * Metric.diam (A : Set Plane) ^ 2) ∧
      (∀ u : Plane,
        ∑ p ∈ A, ∑ q ∈ A, s p q * inner ℝ (p - q) u ^ 2 =
        ∑ p ∈ A, ∑ q ∈ A, c p q * inner ℝ (p - q) u ^ 2) := by
  sorry

/-- **Pinned-Interior Maxwell Bound (`∀ n ≥ 4, h n < ⊤`):** -/
theorem pinned_interior_maxwell_bound {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hSne : S.Nonempty) (hS : S ⊆ A \ BezdekFodor8.extremePts A) :
    2 * S.card + 1 ≤ (incidentUnitEdges A S).card := by
  sorry

/-- **Strictly Positive Pinned-Interior Stress (`∀ n ≥ 4, h n < ⊤`):** -/
theorem exists_pos_pinned_interior_stress {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hSne : S.Nonempty) (hS : S ⊆ A \ BezdekFodor8.extremePts A) :
    ∃ lam : Plane → Plane → ℝ,
      (∀ p q, lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) → 0 < lam p q) ∧
      (∀ p ∈ S, ∑ q ∈ unitNeighbors A p, lam p q • (p - q) = 0) := by
  sorry

/-- **Second-Order Collective Quadratic-Arc Infinite-Multiplicity Release (`h n = ⊤`):**
Any non-constant collective quadratic-arc release `(v, a)` on an `n`-minimiser `A` forces
infinitely many pairwise incongruent `n`-point diameter minimisers (`h n = ⊤` in `ℕ∞`). -/
theorem collective_quadratic_release_h_eq_top {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A) (v a : Plane → Plane)
    (hnontriv : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q ∨ a p ≠ a q)
    (hstrut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0) ∨
      (v p = v q ∧ a p = a q)) :
    h n = ⊤ := by
  sorry

/-- **Unconditional Global `v`-Dependent Second-Order Blocking-Stress Duality (`∀ n ≥ 2`):**
Adapts Connelly–Whiteley (1996) second-order duality to unconstrained `n`-minimisers (`(s, c)`
depends on the unilateral flex `v`, rather than providing a `v`-independent universal prestress). -/
theorem exists_second_order_blocking_stress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (v : Plane → Plane)
    (hv_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hv_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 ∧
        inner ℝ (p - q) (v p - v q) = 0) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane) ∧
        inner ℝ (p - q) (v p - v q) = 0) ∧
      (∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q = 2 * Metric.diam (A : Set Plane) ^ 2) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q * ‖v p - v q‖ ^ 2 ≤
        ∑ p ∈ A, ∑ q ∈ A, c p q * ‖v p - v q‖ ^ 2) := by
  sorry

/-- **Unit Saturation Under Finite Multiplicity (`∀ n ≥ 3`):** -/
theorem isUnitSaturated_of_isMinimiser_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    IsUnitSaturated A := by
  sorry

/-- **Support-Localized Second-Order Cable-Blocking Stress (`h n < ⊤`):** -/
theorem exists_supp_cable_blocking_stress_of_h_lt_top {n : ℕ}
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) (v : Plane → Plane)
    (hv_nc : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q)
    (hv_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hv_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    let S : Finset Plane := A.filter (fun p => v p ≠ 0)
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧
        dist p q = 1 ∧ inner ℝ (p - q) (v p - v q) = 0) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧
        dist p q = Metric.diam (A : Set Plane) ∧ inner ℝ (p - q) (v p - v q) = 0) ∧
      (∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∧
      (∀ p ∈ S, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q * ‖v p - v q‖ ^ 2 ≤
        ∑ p ∈ A, ∑ q ∈ A, c p q * ‖v p - v q‖ ^ 2) := by
  sorry

/-- **All-Vertex Unilateral Non-Escape (`∀ n ≥ 3, h n < ⊤`):** -/
theorem no_single_vertex_unilateral_escape_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p₀ : Plane} (hp₀ : p₀ ∈ A) (v₀ : Plane)
    (hv_strut : ∀ q ∈ unitNeighbors A p₀, (0 : ℝ) ≤ inner ℝ (p₀ - q) v₀)
    (hv_cable : ∀ q ∈ diamPartners A p₀, inner ℝ (p₀ - q) v₀ ≤ 0) :
    v₀ = 0 := by
  sorry

/-- **Strictly Positive Local Equilibrium Stress at Every Vertex (`∀ n ≥ 3, h n < ⊤`):** -/
theorem exists_pos_local_stress_every_vertex_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p₀ : Plane} (hp₀ : p₀ ∈ A) :
    (unitNeighbors A p₀).Nonempty ∧
    ∃ (s c : Plane → ℝ),
      (∀ q ∈ unitNeighbors A p₀, 0 < s q) ∧
      (∀ q ∈ diamPartners A p₀, 0 < c q) ∧
      (∑ q ∈ unitNeighbors A p₀, s q • (p₀ - q) =
        ∑ q ∈ diamPartners A p₀, c q • (p₀ - q)) := by
  sorry

/-- **Hierarchical Rattler-Lifted Infinite-Multiplicity Release (`h n = ⊤`):**
Any nontrivial core quadratic-arc release `(v, a)` on `S₁` lifts along `IsRattlerPeelingSequence`
to force infinitely many pairwise incongruent `n`-point diameter minimisers (`h n = ⊤` in `ℕ∞`). -/
theorem lift_rattlers_h_eq_top {n : ℕ} {S₁ A : Finset Plane} (hA : IsMinimiser n A)
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) S₁ rounds A)
    (v a : Plane → Plane)
    (hnontriv : (∃ p ∈ S₁, ∃ q ∈ S₁, v p ≠ v q ∨ a p ≠ a q) ∨
      (∃ p ∈ S₁, a p ≠ 0 ∧ ∃ q ∈ A, q ∉ S₁))
    (hstrut_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0) ∨
      (v p = v q ∧ a p = a q)) :
    h n = ⊤ := by
  sorry

/-- **Hierarchical Rattler-Lifted Non-Optimality Certificate (`¬ IsMinimiser A.card A`):** -/
theorem not_isMinimiser_of_lift_rattlers_strict_diam_decrease {S₁ A : Finset Plane}
    (hcard : 2 ≤ A.card) (hsep : IsSeparated' 1 (A : Set Plane))
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) S₁ rounds A)
    (v a : Plane → Plane)
    (hstrut_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0)) :
    ¬ IsMinimiser A.card A := by
  sorry

end Erdos103
