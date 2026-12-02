module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.MetricSeparated

/-!
# Erdős Problem #103 (Paper 2) — Sharp Second-Order Diameter Defect Bounds, Unconditional Planar Lattice Exclusion, Sharp Plateau Elimination, and Localized Second-Order Tensegrity

Self-contained Mathlib-only Challenge specification for the second standalone formalization package
of Project 103 (`github:rathmango/erdos-103`, frozen at Cycle 18 / `release/paper2-c18`), covering
**31 new machine-checked flagship theorems** across 12 `sorry`-free Lean 4 modules (32,218 lines)
with **zero overlap** with Paper 1's 25 theorems (`PALOMAR-2026-11-30-000030`, `v1.2.0`).

Core problem definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`,
`h`, `diamImage`, `minDiam`, `a2Vec`, `a2Lattice`, `IsTriangularLatticeSubset`, `planarLattice`,
`covolume`, `IsLatticeSubset`, `unitNeighbors`) are preserved verbatim from Paper 1
(`PALOMAR-2026-11-30-000030`) and `google-deepmind/formal-conjectures` (`103.lean`).
Erdős Problem #103 itself (`h(n) → ∞` as `n → ∞`) remains open.

## Four Pillars (31 Flagship Theorems)

1. **Pillar 1 — Sharp Oler (1961) Packing, Two-Sided Second-Order Defect Bounds, and Unconditional
   Planar Lattice Exclusion (`SharpOler`, `SecondOrderBounds`, `LatticeSecondOrder`,
   `HullDefectScaling`; 9 theorems):**
   - `Erdos103.Paper2.card_le_sharp_oler`: Oler (1961) / Folkman–Graham (1969) sharp packing
     inequality `|A| ≤ (2/√3) Area(v) + (1/2) Perim(v) + 1` (proved via `Q_{√3/4}(K)` without
     point-set triangulation; the compared statement carries the always-satisfiable Reinhardt
     perimeter hypothesis `perim_le` inherited from `CyclicPoly` and discharged for the canonical
     convex-hull enumeration by `Erdos103.BezdekFodor8.exists_cyclicPoly`).
   - `Erdos103.Paper2.secondOrderDefect_le_sqrt3_div_two_add_inv`,
     `Erdos103.Paper2.eventually_secondOrderDefect_lt_sqrt3_div_two_add`:
     `∀ n ≥ 3, secondOrderDefect n ≤ √3/2 + 3/(16 * minDiam n)` and `limsup secondOrderDefect n ≤ √3/2`.
   - `Erdos103.Paper2.zero_le_secondOrderDefect`, `Erdos103.Paper2.secondOrderDefect_le_eleven_tenths`:
     global two-sided bounds `0 ≤ secondOrderDefect n ≤ 11/10` for all `n`.
   - `Erdos103.Paper2.eventually_secondOrderDefect_ge`: explicit uniform asymptotic lower bound
     `∀ᶠ n, 10⁻⁵ ≤ secondOrderDefect n` (closed-form mod-4 armchair boundary construction).
   - `Erdos103.Paper2.eventually_uniform_lattice_configSecondOrderDefect_lt`: universal lattice
     second-order collapse (`configSecondOrderDefect S < ε` uniformly across all planar lattices).
   - `Erdos103.eventually_not_isLatticeSubset_of_isMinimiser`,
     `Erdos103.eventually_not_isTriangularLatticeSubset_of_isMinimiser`: **unconditional**
     all-large-`n` exclusion of every unit-separated planar lattice (no `h n < ⊤` hypothesis,
     including degenerate `covolume = 0` bases; uniform Lean formalization of Schürmann 2002/2006).

2. **Pillar 2 — Sharp Plateau Elimination, Quantitative Hull/Defect Scaling, and `n = 11` Geometry
   (`PlateauElimination`, `HullDefectScaling`, `Eleven`; 8 theorems):**
   - `Erdos103.h_eq_top_of_minDiam_eq_succ`, `Erdos103.minDiam_lt_succ_of_h_lt_top`,
     `Erdos103.plateau_sharp_at_two`: sharp plateau elimination `∀ n ≥ 3, h n < ⊤ → D(n) < D(n+1)`,
     sharp at `n = 2` (`D(2) = D(3) ∧ h 2 = 1`).
   - `Erdos103.card_extremePts_fourth_power_ge`: unconditional `n ≤ 36 |E|⁴` (`∀ n ≥ 3`).
   - `Erdos103.card_diamEdges_fourth_power_ge`: conditional `n ≤ 576 |E_diam|⁴` (`∀ n ≥ 4, h n < ⊤`).
   - `Erdos103.eventually_lattice_defect_gt_pow_five`: `|f(A) \ Λ|^m > n` (`∀ m ≥ 5, h n < ⊤`),
     sharpening Paper 1's `m ≥ 9` bound.
   - `Erdos103.Eleven.minDiam_eleven_le`, `Erdos103.Eleven.card_extremePts_mem_Icc_of_minimiser`:
     unconditional `minDiam 11 ≤ 1147/400` and `5 ≤ |E| ≤ 8` for every 11-minimiser.

3. **Pillar 3 — Unified Caging, First-Order Equilibrium Stress, Virial Identities, and
   Pinned-Interior Maxwell Rigidity (`UnifiedCaging`, `Tensegrity`; 6 theorems):**
   - `Erdos103.three_le_active_deg_of_h_lt_top`, `Erdos103.frontier_eq_extremePts_of_h_lt_top`,
     `Erdos103.unitNeighbor_card_le_three_of_extremePts`.
   - `Erdos103.exists_equilibrium_stress_of_isMinimiser` (unconditional `∀ n ≥ 2`, with `∑ c = 2`,
     `∑ s = 2 D²`, and full directional virial tensor identity).
   - `Erdos103.pinned_interior_maxwell_bound`, `Erdos103.exists_pos_pinned_interior_stress`.

4. **Pillar 4 — Second-Order Tensegrity, Localized Cable-Blocking Duality, Local Jamming, and
   Hierarchical Rattler Lifting (`Tensegrity2`, `Tensegrity2Local`; 8 theorems):**
   - `Erdos103.collective_quadratic_release_h_eq_top`,
     `Erdos103.exists_second_order_blocking_stress_of_isMinimiser`,
     `Erdos103.isUnitSaturated_of_isMinimiser_of_h_lt_top`.
   - `Erdos103.exists_supp_cable_blocking_stress_of_h_lt_top` (support-localized blocking stress
     with unconditional `∑ c = 2`).
   - `Erdos103.no_single_vertex_unilateral_escape_of_h_lt_top`,
     `Erdos103.exists_pos_local_stress_every_vertex_of_h_lt_top` (`∀ n ≥ 3`, cable-augmented local
     jamming).
   - `Erdos103.lift_rattlers_h_eq_top`,
     `Erdos103.not_isMinimiser_of_lift_rattlers_strict_diam_decrease` (multi-round hierarchical
     rattler-peeling lift via `IsRattlerPeelingSequence`).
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


/-! ### Convex Hull Polygon & Parallel-Body Auxiliary Definitions -/

namespace BezdekFodor8

noncomputable def extremePts (A : Finset Plane) : Finset Plane := by
  classical
  exact A.filter (fun v => v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane))

def cyclicNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

end BezdekFodor8

/-! ### Hierarchical Rattler-Peeling Sequence Definition -/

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

/-! ### Pillar 1: Sharp Oler (1961), Two-Sided Second-Order Defect Bounds, and Unconditional Lattice Exclusion -/

namespace Paper2

open BezdekFodor8

/-- Two-dimensional determinant `u₀ v₁ - u₁ v₀` on `Plane`. -/
def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩

/-- **Sharp Planar Packing Inequality (Oler 1961; Folkman–Graham 1969; cf. Groemer 1960):**
For every finite unit-separated planar set `A` whose extreme points are enumerated in CCW convex
order `v : Fin m → Plane` (`3 ≤ m`),
`|A| ≤ (2 / √3) * Area(v) + (1 / 2) * Perim(v) + 1`. -/
theorem card_le_sharp_oler {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hm : 3 ≤ m) (v : Fin m → Plane)
    (v_mem : ∀ i, v i ∈ extremePts A)
    (v_inj : Function.Injective v)
    (v_surj : ∀ x ∈ extremePts A, ∃ i, v i = x)
    (det_edge_pos : ∀ i : Fin m,
      0 < det2 (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i) - v i)
               (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm)
                    (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i)) -
                v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i)))
    (support_nonneg : ∀ i : Fin m, ∀ p ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      0 ≤ det2 (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i) - v i) (p - v i))
    (perim_le : ∀ D : ℝ, 0 ≤ D → (∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D) →
      ∑ i : Fin m, dist (v i) (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i)) ≤
        2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ)))) :
    (A.card : ℝ) ≤
      (2 / Real.sqrt 3) *
        (∑ k : Fin (m - 2),
          det2 (v ⟨k.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 1)
                  (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) (m - 2))
                    (Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hm)).le)⟩ -
                v ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩)
               (v ⟨k.1 + 2, Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 2)
                  (Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hm)).le⟩ -
                v ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hm⟩) / 2) +
      (1 / 2) *
        (∑ i : Fin m, dist (v i) (v (cyclicNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm) i))) + 1 := by
  sorry

/-- **Sharp Explicit `O(1 / minDiam n)` Upper Bound (`∀ n ≥ 3`):**
`√((2√3 / π) * n) - minDiam n ≤ √3 / 2 + 3 / (16 * minDiam n)`. -/
theorem secondOrderDefect_le_sqrt3_div_two_add_inv {n : ℕ} (hn : 3 ≤ n) :
    (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) ≤
      Real.sqrt 3 / 2 + 3 / (16 * minDiam n) := by
  sorry

/-- **Sharp Asymptotic Upper Bound (`limsup secondOrderDefect n ≤ √3 / 2`):**
For every `ε > 0`, eventually `√((2√3 / π) * n) - minDiam n < √3 / 2 + ε`. -/
theorem eventually_secondOrderDefect_lt_sqrt3_div_two_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) < Real.sqrt 3 / 2 + ε := by
  sorry

/-- Unconditional nonnegativity `0 ≤ √((2√3 / π) * n) - minDiam n` for all `n`. -/
theorem zero_le_secondOrderDefect (n : ℕ) :
    0 ≤ (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) := by
  sorry

/-- Global uniform upper bound `√((2√3 / π) * n) - minDiam n ≤ 11 / 10` for all `n`. -/
theorem secondOrderDefect_le_eleven_tenths (n : ℕ) :
    (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) ≤ 11 / 10 := by
  sorry

/-- **Explicit Uniform Positive Asymptotic Lower Bound (`liminf secondOrderDefect n ≥ 10⁻⁵`):**
Closed-form mod-4 armchair boundary modification of `A₂` establishes `1/100000 ≤ secondOrderDefect n`
for all sufficiently large `n`. -/
theorem eventually_secondOrderDefect_ge :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (1 / 100000 : ℝ) ≤ (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n) := by
  sorry

/-- **Universal Second-Order Collapse for All Unit-Separated Planar Lattices:**
For every `ε > 0`, there is `N₀` (independent of lattice basis `(v₁, v₂)`) such that every
`n`-point subset (`n ≥ N₀`) of any unit-separated planar lattice satisfies
`√((2√3 / π) * |S|) - diam S < ε`. -/
theorem eventually_uniform_lattice_configSecondOrderDefect_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (v₁ v₂ : Plane),
      (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) →
      ∀ S : Finset Plane, S.card = n → (S : Set Plane) ⊆ planarLattice v₁ v₂ →
        (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (S.card : ℝ)) - Metric.diam (S : Set Plane)) < ε := by
  sorry

end Paper2

/-- **Unconditional All-Large-`n` Exclusion of All Unit-Separated Planar Lattices
(cf. Schürmann 2002, 2006):**
For all sufficiently large `n`, no `n`-point diameter minimiser is congruent to a subset of ANY
unit-separated planar lattice (no `h n < ⊤` hypothesis; includes degenerate `covolume = 0` bases). -/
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

/-! ### Pillar 2: Sharp Plateau Elimination, Quantitative Hull/Defect Scaling, and `n = 11` Geometry -/

/-- **Sharp Plateau-Implies-Continuum Theorem (`∀ n ≥ 3`):**
If `minDiam n = minDiam (n + 1)` with `n ≥ 3`, then `h n = ⊤`. -/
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

/-- **Unconditional `Ω(n^{1/4})` Extreme-Point Growth (`∀ n ≥ 3`):**
For every `n ≥ 3` and every `n`-minimiser `A`, `n ≤ 36 * |extremePts A|⁴`. -/
theorem card_extremePts_fourth_power_ge {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 36 * ((BezdekFodor8.extremePts A).card : ℝ) ^ 4 := by
  sorry

/-- **Conditional `Ω(n^{1/4})` Active Diametral-Cable Growth (`∀ n ≥ 4`):**
Whenever `h n < ⊤`, every `n`-minimiser `A` satisfies `n ≤ 576 * |diamEdges A|⁴`. -/
theorem card_diamEdges_fourth_power_ge {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 576 * ((diamEdges A).card : ℝ) ^ 4 := by
  sorry

/-- **Sharpened Quantitative Off-Lattice Defect (`∀ m ≥ 5`):**
Upgrades Paper 1's `m ≥ 9` bound to every `m ≥ 5`: for all sufficiently large `n` with `h n < ⊤`,
every `n`-minimiser places strictly more than `n^{1/m}` points outside every isometric copy of `Λ`. -/
theorem eventually_lattice_defect_gt_pow_five (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    (m : ℕ) (hm : 5 ≤ m) :
    ∀ᶠ n in Filter.atTop,
      h n < ⊤ →
        ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
          n < ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card ^ m := by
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

/-! ### Pillar 3: Unified Caging, First-Order Equilibrium Stress, Virial Identities, and Pinned-Interior Rigidity -/

/-- **All-Vertex Active Degree `≥ 3` (`∀ n ≥ 4, h n < ⊤`):**
Every vertex of an `n`-minimiser (`n ≥ 4, h n < ⊤`) has at least 3 active (unit or diametral) neighbors. -/
theorem three_le_active_deg_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A) :
    3 ≤ (unitNeighbors A p).card + (diamPartners A p).card := by
  sorry

/-- **Frontier Equals Extreme Points (`∀ n ≥ 4, h n < ⊤`):**
No point of an `n`-minimiser (`n ≥ 4, h n < ⊤`) lies strictly inside a convex-hull edge. -/
theorem frontier_eq_extremePts_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    A.filter (fun p => p ∈ frontier (convexHull ℝ (A : Set Plane))) =
      BezdekFodor8.extremePts A := by
  sorry

/-- **Unconditional Extreme-Vertex Unit Degree `≤ 3`:**
Every extreme vertex of any finite unit-separated planar set has at most 3 unit-distance neighbors. -/
theorem unitNeighbor_card_le_three_of_extremePts {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {v : Plane}
    (hv : v ∈ BezdekFodor8.extremePts A) :
    (unitNeighbors A v).card ≤ 3 := by
  sorry

/-- **Unconditional First-Order Equilibrium Self-Stress & Virial Tensor Identity (`∀ n ≥ 2`):**
Every `n`-minimiser (`n ≥ 2`) admits a symmetric nonnegative strut-cable equilibrium self-stress
`(s, c)` satisfying `∑ c = 2`, `∑ s = 2 D²`, and the exact directional virial identity. -/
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

/-- **Pinned-Interior Maxwell Bound (`∀ n ≥ 4, h n < ⊤`):**
Every nonempty interior subset `S ⊆ A \ extremePts A` has at least `2 |S| + 1` incident unit edges. -/
theorem pinned_interior_maxwell_bound {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hSne : S.Nonempty) (hS : S ⊆ A \ BezdekFodor8.extremePts A) :
    2 * S.card + 1 ≤ (incidentUnitEdges A S).card := by
  sorry

/-- **Strictly Positive Pinned-Interior Stress (`∀ n ≥ 4, h n < ⊤`):**
Every nonempty interior subset `S ⊆ A \ extremePts A` admits a strictly positive unit-strut
equilibrium stress on all incident unit edges. -/
theorem exists_pos_pinned_interior_stress {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hSne : S.Nonempty) (hS : S ⊆ A \ BezdekFodor8.extremePts A) :
    ∃ lam : Plane → Plane → ℝ,
      (∀ p q, lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) → 0 < lam p q) ∧
      (∀ p ∈ S, ∑ q ∈ unitNeighbors A p, lam p q • (p - q) = 0) := by
  sorry

/-! ### Pillar 4: Second-Order Tensegrity, Localized Cable-Blocking, Local Jamming, and Hierarchical Rattler Lifting -/

/-- **Second-Order Collective Quadratic-Arc Release (`h n = ⊤`):**
Any non-constant quadratic-arc collective release `(v, a)` on an `n`-minimiser forces `h n = ⊤`. -/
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

/-- **Unconditional Global Second-Order Blocking-Stress Duality (`∀ n ≥ 2`):**
For every `n`-minimiser (`n ≥ 2`) and every unilateral first-order flex `v`, there exists a
symmetric nonnegative `v`-tight equilibrium self-stress `(s, c)` blocking `v` at second order
(`∑ s ‖Δv‖² ≤ ∑ c ‖Δv‖²`, `∑ c = 2`, `∑ s = 2 D²`). -/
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

/-- **Unit Saturation Under Finite Multiplicity (`∀ n ≥ 3`):**
Every `n`-minimiser with `n ≥ 3` and `h n < ⊤` unit-saturates its diametral hull. -/
theorem isUnitSaturated_of_isMinimiser_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    IsUnitSaturated A := by
  sorry

/-- **Support-Localized Second-Order Cable-Blocking Stress (`h n < ⊤`):**
Every non-constant unilateral first-order flex `v` on an `n`-minimiser with `h n < ⊤` admits a
second-order blocking stress supported strictly on `v`-tight active edges incident to
`S = {p ∈ A | v p ≠ 0}`, with unconditional `∑ c = 2`. -/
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

/-- **All-Vertex Unilateral Non-Escape (`∀ n ≥ 3, h n < ⊤`):**
No single vertex `p₀ ∈ A` of an `n`-minimiser (`n ≥ 3, h n < ⊤`) admits a nonzero weak unilateral
escape against its unit neighbors and diametral partners. -/
theorem no_single_vertex_unilateral_escape_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p₀ : Plane} (hp₀ : p₀ ∈ A) (v₀ : Plane)
    (hv_strut : ∀ q ∈ unitNeighbors A p₀, (0 : ℝ) ≤ inner ℝ (p₀ - q) v₀)
    (hv_cable : ∀ q ∈ diamPartners A p₀, inner ℝ (p₀ - q) v₀ ≤ 0) :
    v₀ = 0 := by
  sorry

/-- **Strictly Positive Local Equilibrium Stress at Every Vertex (`∀ n ≥ 3, h n < ⊤`):**
Every vertex `p₀ ∈ A` of an `n`-minimiser (`n ≥ 3, h n < ⊤`) has nonempty unit neighbors and
strictly positive local equilibrium weights on all incident unit neighbors and diametral partners. -/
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

/-- **Hierarchical Rattler-Lifted Continuum Release (`h n = ⊤`):**
Any nontrivial core quadratic-arc release `(v, a)` on `S₁` lifts across an arbitrary multi-round
rattler-peeling sequence `IsRattlerPeelingSequence (diam A) S₁ rounds A` on an `n`-minimiser to
establish `h n = ⊤`. -/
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

/-- **Hierarchical Rattler-Lifted Non-Optimality Certificate (`¬ IsMinimiser A.card A`):**
Any core strict quadratic-arc diameter contraction on `S₁` lifts across a multi-round
rattler-peeling sequence to a strictly smaller-diameter unit-separated set of cardinality `A.card`,
refuting `IsMinimiser A.card A`. -/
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
