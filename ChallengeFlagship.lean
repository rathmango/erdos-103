module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem #103 — Flagship Post-Paper-1 Formalization (16 Culminating Theorems)

Self-contained pure-Mathlib specification of 16 post-Paper-1 theorems (disjoint from Paper 1's
`PALOMAR-2026-11-30-000030` v1 `151464d8` & v2 `8b0e4191` / `v1.2.0`; consolidating 6 targets from
`paper2-v2.0.1`, 6 from `paper3-v3.0.0`, and 4 new Cycles 26–27 targets). Erdős #103 remains open.
- **Shared `FormalConjectures` core** (`103.lean` & `Metric.IsSeparated'`): `Plane`, `IsSeparated'`,
  `separatedSets`, `IsMinimiser`, `Congruent`, `h`.
- **Project 103 definitions:** `diamImage`, `minDiam`, `a2Vec`, `a2Lattice`, `IsTriangularLatticeSubset`,
  `planarLattice`, `diamHull`, `BezdekFodor8.{extremePts,cyclicNext}`, `Flagship.{secondOrderDefect,HullPoly}`
  (support/Steiner/Fourier), contact/`K₃`, sub-tensegrity/rattler, `hullIsoCard`, `IsPocketSwitchFamily`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Core Erdős #103 Definitions (`FormalConjectures` core + Project 103 diameter & lattices) -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)
def separatedSets (n : ℕ) : Set (Finset Plane) := {B | B.card = n ∧ IsSeparated' 1 (B : Set Plane)}
def IsMinimiser (n : ℕ) (A : Finset Plane) : Prop :=
  A ∈ separatedSets n ∧ IsMinOn (fun B : Finset Plane => Metric.diam (B : Set Plane)) (separatedSets n) A
def Congruent (A B : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) = (B : Set Plane)
noncomputable def h (n : ℕ) : ℕ∞ :=
  ⨆ (S : Finset (Finset Plane)) (_ : (∀ A ∈ S, IsMinimiser n A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B), (S.card : ℕ∞)

-- Project 103 diameter, lattice, and diametral-hull definitions
noncomputable def diamImage (n : ℕ) : Set ℝ :=
  (fun B : Finset Plane => Metric.diam (B : Set Plane)) '' separatedSets n
noncomputable def minDiam (n : ℕ) : ℝ := sInf (diamImage n)
noncomputable def a2Vec (p : ℤ × ℤ) : Plane :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2)]
noncomputable def a2Lattice : Set Plane := Set.range a2Vec
def IsTriangularLatticeSubset (A : Finset Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) ⊆ a2Lattice
def planarLattice (v₁ v₂ : Plane) : Set Plane :=
  Set.range fun p : ℤ × ℤ => (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂
def diamHull (A : Finset Plane) : Set Plane :=
  {z : Plane | ∀ x ∈ A, dist z x ≤ Metric.diam (A : Set Plane)}

/-! ### 2. Convex-Hull Polygon, Support Function, Steiner Centroid & Fourier Definitions -/
namespace BezdekFodor8
noncomputable def extremePts (A : Finset Plane) : Finset Plane := by
  classical
  exact A.filter (fun v => v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane))
def cyclicNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
end BezdekFodor8

namespace Flagship
open BezdekFodor8
local instance (priority := 10000) instAtLeastTwo2 : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
local instance (priority := 10000) instAtLeastTwo3 : Nat.AtLeastTwo 3 := ⟨Nat.le_succ 2⟩
def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩
def dot2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩ + u ⟨1, Nat.one_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩
noncomputable def uVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]
noncomputable def secondOrderDefect (n : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n

/-- Counterclockwise convex-hull polygon of `extremePts A` (`m ≥ 3`); its perimeter, support
function, Steiner centroid, and Fourier coefficients are canonical invariants of `conv(A)`. -/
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

theorem HullPoly.hmPos {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : 0 < m :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) P.hm
noncomputable def hullPerim {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : ℝ :=
  ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext P.hmPos i))
noncomputable def hullSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hmPos⟩, Finset.mem_univ _⟩ (fun i : Fin m => dot2 (P.v i) (uVec θ))
noncomputable def hullOddSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  (hullSupport P θ - hullSupport P (θ + Real.pi)) / 2
noncomputable def hullSteinerCentroid {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.sin θ]
theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
noncomputable def hullSupportFourierCoeff {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (k : ℤ) : ℂ :=
  fourierCoeffOn two_pi_pos (fun θ : ℝ => (hullSupport P θ : ℂ)) k
end Flagship

/-! ### 3. Contact-Graph, `K₃`-Domain, Sub-Tensegrity, Symmetry & Pocket-Switch Definitions -/
noncomputable def nearNeighbors (A : Finset Plane) (η : ℝ) (p : Plane) : Finset Plane :=
  A.filter (fun q => q ≠ p ∧ dist p q ≤ 1 + η)
noncomputable def nearDegSix (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => (nearNeighbors A η p).card = 6)
noncomputable def nearUnitEdges (A : Finset Plane) (η : ℝ) : Finset (Sym2 Plane) :=
  (((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ≤ 1 + η))).image (fun e => s(e.1, e.2))
noncomputable def unitTriangles (A : Finset Plane) : Finset (Finset Plane) :=
  (A.powersetCard 3).filter (fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1)
def K3Adj (A : Finset Plane) (T₁ T₂ : Finset Plane) : Prop :=
  T₁ ∈ unitTriangles A ∧ T₂ ∈ unitTriangles A ∧ 2 ≤ (T₁ ∩ T₂).card
noncomputable def k3Component (A : Finset Plane) (T₀ : Finset Plane) : Finset (Finset Plane) :=
  (unitTriangles A).filter (Relation.ReflTransGen (K3Adj A) T₀)
noncomputable def k3Domain (A : Finset Plane) (T₀ : Finset Plane) : Finset Plane :=
  (k3Component A T₀).biUnion id
def UnitAdj (A : Finset Plane) (p q : Plane) : Prop := p ∈ A ∧ q ∈ A ∧ dist p q = 1
def IsUnitGraphConnected (A : Finset Plane) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, Relation.ReflTransGen (UnitAdj A) p q
noncomputable def incidentUnitEdges (A S : Finset Plane) : Finset (Sym2 Plane) := by
  classical
  exact ((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1 ∧ (e.1 ∈ S ∨ e.2 ∈ S))).image
    (fun e => s(e.1, e.2))
def IsValidSubTensegrity (V : Finset Plane) (S C : Finset (Plane × Plane)) : Prop :=
  S ⊆ V ×ˢ V ∧ C ⊆ V ×ˢ V ∧ Disjoint S C ∧
  (∀ e ∈ S, e.1 ≠ e.2 ∧ (e.2, e.1) ∈ S) ∧ (∀ e ∈ C, e.1 ≠ e.2 ∧ (e.2, e.1) ∈ C)
def IsSubEquilibriumStress (V : Finset Plane) (S C : Finset (Plane × Plane))
    (s c : Plane → Plane → ℝ) : Prop :=
  (∀ x y, s x y = s y x) ∧ (∀ x y, c x y = c y x) ∧
  (∀ x y, (x, y) ∉ S → s x y = 0) ∧ (∀ x y, (x, y) ∉ C → c x y = 0) ∧
  (∀ p ∈ V, ∑ q ∈ V, (s p q - c p q) • (p - q) = 0)
noncomputable def subPrestressForm (V : Finset Plane) (s c : Plane → Plane → ℝ) (v : V → Plane) : ℝ :=
  (∑ p : V, ∑ q : V, c p.1 q.1 * ‖v p - v q‖ ^ 2) - (∑ p : V, ∑ q : V, s p.1 q.1 * ‖v p - v q‖ ^ 2)
inductive IsRattlerPeelingSequence (D : ℝ) (S₁ : Finset Plane) :
    List (Finset Plane × (Plane → Plane)) → Finset Plane → Prop where
  | nil : IsRattlerPeelingSequence D S₁ [] S₁
  | cons {R : Finset Plane} {w : Plane → Plane} {rest : List (Finset Plane × (Plane → Plane))}
      {S_below : Finset Plane} (hrest : IsRattlerPeelingSequence D S₁ rest S_below)
      (hdisj : Disjoint R S_below)
      (hstrut : ∀ p ∈ R, ∀ q ∈ S_below ∪ R, p ≠ q → dist p q = 1 → (0 : ℝ) < inner ℝ (p - q) (w p))
      (hcable : ∀ p ∈ R, ∀ q ∈ S_below ∪ R, p ≠ q → dist p q = D → inner ℝ (p - q) (w p) < 0) :
      IsRattlerPeelingSequence D S₁ ((R, w) :: rest) (S_below ∪ R)
noncomputable def hullIsoCard (E : Finset Plane) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm E =>
    ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1)).card
def IsPocketSwitchFamily (A B : Finset Plane) {k : ℕ}
    (sz : Fin k → ℕ) (F : Fin k → Finset (Finset Plane)) : Prop :=
  BezdekFodor8.extremePts A ⊆ B ∧
  (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
  IsSeparated' 1 (B : Set Plane) ∧ B.card + ∑ i : Fin k, sz i = A.card ∧
  (∀ i : Fin k, ∀ P ∈ F i, P.card = sz i ∧ IsSeparated' 1 (P : Set Plane) ∧
    (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
    ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) ∧
  (∀ i j : Fin k, i ≠ j → ∀ P ∈ F i, ∀ Q ∈ F j, ∀ x ∈ P, ∀ y ∈ Q, 1 ≤ dist x y)

/-! ### Arc I: Macroscopic Asymptotics, Second-Order Defect & Harmonic Circularity (6 Theorems) -/
namespace Flagship
attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3
/-- **I.1 (Unconditional):** `liminf_{n → ∞} secondOrderDefect n ≥ 1 / 250`. -/
theorem eventually_secondOrderDefect_ge_inv_250 :
    ∀ᶠ n in Filter.atTop, (1 / 250 : ℝ) ≤ secondOrderDefect n := by sorry
/-- **I.2 (Unconditional, noncollinear):** Simultaneous Barbier & Hurwitz–Blaschke Sobolev bound. -/
theorem defect_le_sub_barbier_and_tsum_supportFourier {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : A ∈ separatedSets n) (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    ∃ P : HullPoly A (BezdekFodor8.extremePts A).card,
      let D := Metric.diam (A : Set Plane); let ΔB := D - hullPerim P / Real.pi
      Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D ≤
        Real.sqrt 3 / 2 - (1 - ΔB / (2 * D)) * ΔB -
          (4 / D) * (∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
            ‖hullSupportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2) +
          Real.sqrt 3 / (Real.pi * D) := by sorry
/-- **I.3 (Unconditional):** Simultaneous outer & inner `O(D^{1/2})` Steiner annular circularity. -/
theorem steiner_annular_circularity_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∃ P : HullPoly A (BezdekFodor8.extremePts A).card,
      let z₀ := hullSteinerCentroid P; let D := minDiam n; let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      (∀ x ∈ A, dist x z₀ ≤ D / 2 + E_out) ∧
      (Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane)) ∧
      (Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane)) := by sorry
end Flagship
/-- **I.4 (Unconditional):** Extreme-point scaling `n ≤ 36 * |extremePts A|⁴` (`∀ n ≥ 3`). -/
theorem card_extremePts_fourth_power_ge {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 36 * ((BezdekFodor8.extremePts A).card : ℝ) ^ 4 := by sorry
/-- **I.5 (Unconditional):** Uniform `(3 / 500) √n` defect off all unit-separated planar lattices. -/
theorem eventually_uniform_offLattice_ge_three_div_500_sqrt :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) → ∀ f : Plane ≃ᵢ Plane,
        (3 / 500 : ℝ) * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by sorry
/-- **I.6 (Unconditional):** Complete point-set diameter refutation of curved-hex `6k`-gons (`∀ k ≥ 6`). -/
theorem minDiam_curvedHex_lt_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by sorry

/-! ### Arc II: Bulk Hexagonal Crystallinity, Covering & Unit-Graph Connectivity (5 Theorems) -/
/-- **II.1 (Unconditional):** Mandatory `(3 / 500) √n` off-`K₃`-domain defect at large `n`. -/
theorem eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ T₀ : Finset Plane, (3 / 500 : ℝ) * Real.sqrt (n : ℝ) ≤ ((A \ k3Domain A T₀).card : ℝ) := by sorry
namespace Flagship
attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3
/-- **II.2 (Unconditional):** Two-sided `Θ(√n)` non-hexagonal defect sandwich (`η ∈ {1/10, 1/7}`). -/
theorem card_sdiff_nearDegSix_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ∧ ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n) ∧
    ((Real.pi / 14 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ∧ ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n) := by sorry
/-- **II.3 (Unconditional):** Two-sided `3n - Θ(√n)` micro-gap-immune near-unit edge sandwich. -/
theorem card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * (n : ℝ) - 1425 * minDiam n ≤ ((nearUnitEdges A (1 / 10)).card : ℝ) ∧
    ((nearUnitEdges A (1 / 10)).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
        (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := by sorry
/-- **II.4 (Unconditional, under `hfit`):** Explicit defect-sensitive `O(√D)` covering upper bound. -/
theorem exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (hfit :
      let D := minDiam n; let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
      E_w + E_out + ρ ≤ D / 2) :
    let D := minDiam n; let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1 + 2 * (E_w + E_out + ρ) := by sorry
end Flagship
/-- **II.5 (`h n < ⊤`):** Universal connectivity of the exact unit-distance contact graph. -/
theorem isConnected_unitGraph_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) : IsUnitGraphConnected A := by sorry

/-! ### Arc III: Plateaus, Tensegrity Rigidity, Symmetry & Pocket Reductions (5 Theorems) -/
/-- **III.1 (Unconditional):** Sharp elimination of finite-multiplicity diameter plateaus (`∀ n ≥ 3`). -/
theorem h_eq_top_of_minDiam_eq_succ {n : ℕ} (hn : 3 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) : h n = ⊤ := by sorry
namespace Flagship
attribute [local instance 10000] instAtLeastTwo2 instAtLeastTwo3
/-- **III.2 (`h n < ⊤`):** `+3`-upgraded two-sided Maxwell–Harborth exact unit-edge sandwich. -/
theorem card_unitEdges_sharp_sandwich_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) ∧
      ((incidentUnitEdges A A).card : ℝ) <
        3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := by sorry
end Flagship
/-- **III.3 (Unconditional):** Sub-tensegrity Connelly prestress duality over rattler-peeled cores. -/
theorem exists_sub_blocking_prestress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {V A : Finset Plane} {S C : Finset (Plane × Plane)}
    (hA : IsMinimiser n A) (hvalid : IsValidSubTensegrity V S C)
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) V rounds A) (v : V → Plane)
    (hS_cover : ∀ p ∈ V, ∀ (hp : p ∈ V), ∀ q ∈ V, ∀ (hq : q ∈ V), p ≠ q → dist p q = 1 →
      (p, q) ∈ S ∨ (0 : ℝ) < inner ℝ (p - q) (v ⟨p, hp⟩ - v ⟨q, hq⟩))
    (hC_cover : ∀ p ∈ V, ∀ (hp : p ∈ V), ∀ q ∈ V, ∀ (hq : q ∈ V), p ≠ q →
      dist p q = Metric.diam (A : Set Plane) →
      (p, q) ∈ C ∨ inner ℝ (p - q) (v ⟨p, hp⟩ - v ⟨q, hq⟩) < 0)
    (hv_S : ∀ e ∈ S, ∀ (h1 : e.1 ∈ V) (h2 : e.2 ∈ V),
      0 ≤ inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩))
    (hv_C : ∀ e ∈ C, ∀ (h1 : e.1 ∈ V) (h2 : e.2 ∈ V),
      inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) ≤ 0) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ x y, 0 ≤ s x y) ∧ (∀ x y, 0 ≤ c x y) ∧ IsSubEquilibriumStress V S C s c ∧
      (∀ x y, s x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V), inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0) ∧
      (∀ x y, c x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V), inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0) ∧
      (∑ p ∈ V, ∑ q ∈ V, c p q = 2) ∧ 0 ≤ subPrestressForm V s c v := by sorry
/-- **III.4 (`h n < ⊤`):** Universal constant ambient stabilizer bound `hullIsoCard A ≤ 22`. -/
theorem hullIsoCard_minimiser_le_twenty_two_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) : hullIsoCard A ≤ 22 := by sorry
/-- **III.5 (Conditional on `IsPocketSwitchFamily` & shell defect):** Relative `12g` quotient. -/
theorem prod_pocket_card_le_twelve_mul_grains_of_shell_defect {n k g : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    {K : Fin g → Finset Plane} (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (hK_sub : ∀ j : Fin g, K j ⊆ B) (hK_a2 : ∀ j : Fin g, IsTriangularLatticeSubset (K j))
    (hdefect : (unitTriangles B \ Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))).card +
        6 * ∑ i : Fin k, sz i < (unitTriangles K₀).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ ((12 * g : ℕ) : ℕ∞) * h n := by sorry

end Erdos103
