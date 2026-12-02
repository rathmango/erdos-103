# Cycle 26 Track 26-1 — Locked Lean 4 Formalization Blueprint

**Branch:** `research/cycle26`  
**Frozen Boundary Rule:** Zero edits to any of the `49` already-verified `Erdos103/*.lean` modules or `Solution.lean`. Append strictly `+3` `public import` lines to `Erdos103.lean`.  
**Axiom & Hygiene Rules:** Standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings under `lake build Erdos103 Solution`.  
**Total Locked Surface:** **3 new modules, 6 definitions + 14 theorems (`20` declarations)**.

---

## Module 26-1A: `Erdos103/SupportFourierAndConstantWidthObstruction.lean` (`1` def + `6` theorems)

**Public Imports:** `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.BezdekFodor8`, `Erdos103.VoronoiPacking`, `Erdos103.SharpOler`, `Erdos103.HullDefectScaling`, `Erdos103.SharpOffLatticeAndStability` (plus Mathlib Fourier/integral/tactic private imports).

```lean
namespace Erdos103

/-- Canonical `k`-th complex Fourier coefficient (`k : ℤ`) of `supportFun P` on `[0, 2π]`:
`ĉ_P(k) = (1 / (2π)) ∫_0^{2π} exp(-i k θ) h_P(θ) dθ`. -/
noncomputable def supportFourierCoeff {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) (k : ℤ) : ℂ :=
  fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
    (fun θ : ℝ => (supportFun P θ : ℂ)) k

/-- **Cauchy Perimeter Identity (`k = 0` Support Mode):**
`∫_0^{2π} supportFun P θ dθ = polyPerim P` and `supportFourierCoeff P 0 = polyPerim P / (2π)`. -/
theorem integral_supportFun_eq_polyPerim {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun P θ) = polyPerim P ∧
      supportFourierCoeff P 0 = ((polyPerim P / (2 * Real.pi) : ℝ) : ℂ)

/-- **Direct Single-Partition Hurwitz–Blaschke Identity (`∀ k ≥ 2`, Even & Odd Modes Simultaneously):**
For every convex polygon `P : CyclicPoly E m`,
`polyPerim P ^ 2 / (4 * π) - polyArea P = 2 * π * ∑'_{k : ℕ} (((k + 2 : ℕ) : ℝ)^2 - 1) * ‖ĉ_P(k + 2)‖^2`. -/
theorem hurwitz_blaschke_support_identity {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) :
    HasSum
      (fun k : ℕ => (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P ((k + 2 : ℕ) : ℤ)‖ ^ 2)
      ((polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi))

/-- **Full `H^1` Support-Fourier Sobolev Stability for Minimisers (`∀ n ≥ 3`, All `k ≥ 2`):** -/
theorem tsum_supportFourier_sob_le_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    (∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P ((k + 2 : ℕ) : ℤ)‖ ^ 2) ≤
      (1 / 4 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (4 * Real.pi)

/-- **Universal Proportional Odd-Harmonic Obstruction (`∀ n ≥ 3`, Unconditional on `IsMinimiser`):**
For EVERY unit-separated `n`-point set `A ∈ separatedSets n` (`3 ≤ n`) with convex-hull polygon `P`
and diameter `D = Metric.diam (A : Set Plane)`:
`√(2√3 / π * n) - D ≤ √3 / 2 - 32 * ‖ĉ_P(3)‖^2 / D + √3 / (π * D)`. -/
theorem defect_le_sub_sq_third_harmonic {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : A ∈ separatedSets n)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - Metric.diam (A : Set Plane) ≤
      Real.sqrt 3 / 2 -
        32 * ‖supportFourierCoeff P 3‖ ^ 2 / Metric.diam (A : Set Plane) +
        Real.sqrt 3 / (Real.pi * Metric.diam (A : Set Plane))

/-- **Sublinear `O(√D)` Bound on Third Support Harmonic of Minimisers (`∀ n ≥ 3`):**
`‖ĉ_P(3)‖^2 ≤ (√3 / 64) * minDiam n + √3 / (32 * π)`. -/
theorem norm_supportFourier_three_le_sqrt_diam {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    ‖supportFourierCoeff P 3‖ ^ 2 ≤
      (Real.sqrt 3 / 64) * minDiam n + Real.sqrt 3 / (32 * Real.pi)

/-- **Linear Fejér–Barbier Even-Harmonic Bound (Exact Constant `2`):**
For every `k : ℤ` with `k ≠ 0` and every `D ≥ 0` bounding pairwise distances on `E`:
`2 * ‖supportFourierCoeff P (2 * k)‖ ≤ D - polyPerim P / π`. -/
theorem two_mul_norm_supportFourier_even_le_barbier_deficit {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) {k : ℤ} (hk : k ≠ 0) :
    2 * ‖supportFourierCoeff P (2 * k)‖ ≤ D - polyPerim P / Real.pi

end Erdos103
```

---

## Module 26-1B: `Erdos103/HullStabilizerAndCrystalQuotient.lean` (`1` def + `5` theorems)

**Public Imports:** `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.BezdekFodor8`, `Erdos103.Plateau`, `Erdos103.VoronoiPacking`, `Erdos103.HullDefectScaling`, `Erdos103.UnitContactAndDegreeBounds`, `Erdos103.TriangleConservationAndStraightChains`, `Erdos103.K3DomainsAndCrystallinity`, `Erdos103.PocketSwitchMultiplicity`.

*(Reuses `Defs.IsTriangularLatticeSubset` directly rather than defining a duplicate lattice-embeddability predicate.)*

```lean
namespace Erdos103

/-- Cardinality of the ambient planar-isometry permutation group induced on a finite point set `E`,
represented via `Equiv.Perm E` (`1 ≤ hullIsoCard E` always; equals the ambient stabilizer order
whenever `E` is non-collinear). -/
noncomputable def hullIsoCard (E : Finset Plane) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm E =>
    ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1)).card

/-- **Unconditional Unit-Triangle Upper Bound (`∀ D`, `IsSeparated' 1 D`, `3 ≤ D.card`):**
`(unitTriangles D).card + 3 ≤ 2 * D.card` (hence `(unitTriangles D).card < 2 * D.card`). -/
theorem card_unitTriangles_add_three_le_two_mul_card {D : Finset Plane}
    (hsep : IsSeparated' 1 (D : Set Plane)) (hcard : 3 ≤ D.card) :
    (unitTriangles D).card + 3 ≤ 2 * D.card

/-- **Dihedral Upper Bound on Convex-Hull Symmetry (`∀` convex `m`-gon `P : CyclicPoly E m`):**
`1 ≤ hullIsoCard E ∧ hullIsoCard E ≤ 2 * E.card`. -/
theorem hullIsoCard_bounds_of_cyclicPoly {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) :
    1 ≤ hullIsoCard E ∧ hullIsoCard E ≤ 2 * E.card

/-- **Exact Hull-Stabilizer Pocket Quotient (`∀ n ≥ 3`):**
Upgrades `PocketSwitchMultiplicity`'s `2 * |extremePts A|` denominator to the exact ambient
hull stabilizer order `hullIsoCard (extremePts A)` (`= 1` for asymmetric hulls). -/
theorem prod_pocket_card_le_hullIsoCard_mul_h {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤
      (hullIsoCard (BezdekFodor8.extremePts A) : ℕ∞) * h n

/-- **`12 * g`-Fold Polycrystalline Quotient Theorem (`∀ n ≥ 3`, Zero `c_E ∈ L` Assumption):**
If the frozen shell `B` contains an `A_2`-embeddable grain `K₀ ⊆ B` and `g` `A_2`-embeddable
grains `K : Fin g → Finset Plane` (`∀ j, K j ⊆ B`) satisfying
`2 * n - 2 ≤ (unitTriangles K₀).card + (Finset.univ.biUnion (fun j => unitTriangles (K j))).card`,
then at most `12 * g` pocket configurations can lie in any single congruence class:
`∏ i, (F i).card ≤ (12 * g) * h n`. -/
theorem prod_pocket_card_le_twelve_mul_grains_mul_h {n k g : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    {K : Fin g → Finset Plane}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (hK_sub : ∀ j : Fin g, K j ⊆ B) (hK_a2 : ∀ j : Fin g, IsTriangularLatticeSubset (K j))
    (hcover : 2 * n - 2 ≤ (unitTriangles K₀).card +
      (Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ ((12 * g : ℕ) : ℕ∞) * h n

/-- **`12`-Fold Single-Crystal Quotient Corollary (`g = 1`, `n - 1 ≤ |T_1(K₀)|`):** -/
theorem prod_pocket_card_le_twelve_mul_h {n k : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (htri : n - 1 ≤ (unitTriangles K₀).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (12 : ℕ∞) * h n

end Erdos103
```

---

## Module 26-1C: `Erdos103/DegreeTwoContractionAndStressDuality.lean` (`4` defs + `3` theorems)

**Public Imports:** `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.Tensegrity`, `Erdos103.GlobalRigidityAndHullSharp`, `Erdos103.InfinitesimalRigidityAndSharpMaxwell`.

```lean
namespace Erdos103

/-- Validity predicate for a general planar tensegrity `(V, S, C)` with symmetric irreflexive
disjoint strut and cable edge sets inside `V ×ˢ V`. -/
def IsValidSubTensegrity (V : Finset Plane) (S C : Finset (Plane × Plane)) : Prop :=
  S ⊆ V ×ˢ V ∧ C ⊆ V ×ˢ V ∧ Disjoint S C ∧
  (∀ e ∈ S, e.1 ≠ e.2 ∧ (e.2, e.1) ∈ S) ∧
  (∀ e ∈ C, e.1 ≠ e.2 ∧ (e.2, e.1) ∈ C)

/-- Bilateral infinitesimal flex subspace `v : V → Plane` of a general tensegrity `(V, S, C)`. -/
noncomputable def subBilateralFlex (V : Finset Plane) (S C : Finset (Plane × Plane)) :
    Submodule ℝ (V → Plane) where
  carrier := {v | ∀ e ∈ S ∪ C, ∀ (h1 : e.1 ∈ V) (h2 : e.2 ∈ V),
    inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) = 0}
  zero_mem' := ...
  add_mem' := ...
  smul_mem' := ...

/-- Symmetric equilibrium self-stress `(s, c)` supported strictly on `(S, C)` (with `s, c = 0` outside
`S, C` respectively and `∑ q ∈ V, (s p q - c p q) • (p - q) = 0` at every `p ∈ V`). -/
def IsSubEquilibriumStress (V : Finset Plane) (S C : Finset (Plane × Plane))
    (s c : Plane → Plane → ℝ) : Prop :=
  (∀ x y, s x y = s y x) ∧ (∀ x y, c x y = c y x) ∧
  (∀ x y, (x, y) ∉ S → s x y = 0) ∧ (∀ x y, (x, y) ∉ C → c x y = 0) ∧
  (∀ p ∈ V, ∑ q ∈ V, (s p q - c p q) • (p - q) = 0)

/-- Active neighbors of `p` in `S ∪ C` inside `V.erase p`. -/
noncomputable def subActiveNeighbors (V : Finset Plane) (S C : Finset (Plane × Plane))
    (p : Plane) : Finset Plane :=
  (V.erase p).filter (fun q => (p, q) ∈ S ∪ C ∨ (q, p) ∈ S ∪ C)

/-- **Rigid `se(2)` Lower Bound for General Sub-Tensegrities (`2 ≤ V.card`):** -/
theorem three_le_finrank_subBilateralFlex {V : Finset Plane} {S C : Finset (Plane × Plane)}
    (hV : 2 ≤ V.card) :
    3 ≤ Module.finrank ℝ (subBilateralFlex V S C)

/-- **Exact Low-Degree Stress/Flex Dichotomy (`Trap 1`, `3 ≤ V.card`):**
For any valid tensegrity `(V, S, C)` (`3 ≤ V.card`) and `p ∈ V` with `(subActiveNeighbors V S C p).card ≤ 2`:
1. If `Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane)` (`deg = 0`, `deg = 1`, or
   collinear `deg = 2` including `180°` midpoints), then `4 ≤ Module.finrank ℝ (subBilateralFlex V S C)`.
2. If `¬ Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane)` (non-collinear `deg = 2`),
   then EVERY equilibrium stress `(s, c)` vanishes identically on all edges incident to `p`. -/
theorem low_degree_flex_or_zero_stress_dichotomy {V : Finset Plane}
    {S C : Finset (Plane × Plane)} (hvalid : IsValidSubTensegrity V S C) (hV : 3 ≤ V.card)
    {p : Plane} (hp : p ∈ V) (hdeg : (subActiveNeighbors V S C p).card ≤ 2) :
    (Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane) ∧
        4 ≤ Module.finrank ℝ (subBilateralFlex V S C)) ∨
      (¬ Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane) ∧
        ∀ s c : Plane → Plane → ℝ, IsSubEquilibriumStress V S C s c →
          ∀ q ∈ V, s p q = 0 ∧ s q p = 0 ∧ c p q = 0 ∧ c q p = 0)

/-- **Virtual Length-2 Strut Midpoint Contraction (`q₁ + q₂ = 2 • p`, `N_S(p) = {q₁, q₂}`, `N_C(p) = ∅`):**
1. Strict positive equilibrium stresses biject with `(V.erase p, S_virt, C)` via `s_virt q₁ q₂ = s p q₁ / 2`;
2. `Module.finrank ℝ (subBilateralFlex V S C) = Module.finrank ℝ (subBilateralFlex (V.erase p) S_virt C) + 1`;
3. Strict Stiemke condition (`E_+ = ∅`, every unilateral flex is bilateral on all edges) holds on
   `(V, S, C)` **if and only if** it holds on `(V.erase p, S_virt, C)`. -/
theorem midpoint_strut_contraction_equiv {V : Finset Plane}
    {S C : Finset (Plane × Plane)} {p q₁ q₂ : Plane}
    (hvalid : IsValidSubTensegrity V S C)
    (hp : p ∈ V) (hq₁ : q₁ ∈ V.erase p) (hq₂ : q₂ ∈ V.erase p) (hq12 : q₁ ≠ q₂)
    (hmid : q₁ + q₂ = (2 : ℝ) • p)
    (hNS : ∀ x ∈ V, (p, x) ∈ S ↔ (x = q₁ ∨ x = q₂))
    (hNC : ∀ x ∈ V, (p, x) ∉ C)
    (hno12 : (q₁, q₂) ∉ S ∧ (q₁, q₂) ∉ C) :
    let S_erase := S.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
    let S_virt := S_erase ∪ {(q₁, q₂), (q₂, q₁)}
    ((∃ s c, IsSubEquilibriumStress V S C s c ∧
        (∀ e ∈ S, 0 < s e.1 e.2) ∧ (∀ e ∈ C, 0 < c e.1 e.2)) ↔
      (∃ s' c', IsSubEquilibriumStress (V.erase p) S_virt C s' c' ∧
        (∀ e ∈ S_virt, 0 < s' e.1 e.2) ∧ (∀ e ∈ C, 0 < c' e.1 e.2))) ∧
    Module.finrank ℝ (subBilateralFlex V S C) =
      Module.finrank ℝ (subBilateralFlex (V.erase p) S_virt C) + 1 ∧
    ((∀ v : V → Plane,
        (∀ e ∈ S, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
          0 ≤ inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩)) →
        (∀ e ∈ C, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
          inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) ≤ 0) →
        v ∈ subBilateralFlex V S C) ↔
      (∀ v' : V.erase p → Plane,
        (∀ e ∈ S_virt, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
          0 ≤ inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩)) →
        (∀ e ∈ C, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
          inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩) ≤ 0) →
        v' ∈ subBilateralFlex (V.erase p) S_virt C))

end Erdos103
```
