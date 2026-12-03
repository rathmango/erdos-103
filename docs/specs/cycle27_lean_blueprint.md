# Cycle 27 Track 27-1 — Formal Lean 4 Blueprint (`research/cycle27`, v2)

**Base Frozen Commit:** `179491f3828ab3668994a08aaeb0c3dc2c1d84af` (`52` `sorry`-free modules in `Erdos103/`, `Solution.lean` frozen)  
**Frozen-Boundary Rule:** Zero modifications to any existing file in `Erdos103/` or to `Solution.lean`. Only the 4 brand-new modules below are added, plus 4 `public import` lines appended to `Erdos103.lean`.  
**Namespace & Dependency Convention:** All project declarations reside in namespace `Erdos103` (with `SharpOler.card_le_sharp_oler` and `BezdekFodor8.CyclicPoly` as compiled). Private helpers in frozen `Erdos103/HullStabilizerAndCrystalQuotient.lean` (`a2BasisPairs`, `card_a2BasisPairs`, `linear_maps_e1_e2_to_a2BasisPairs`, basis-uniqueness/centroid helpers, `unitTriangles_mono`, `image_unitTriangle_mem`, `prod_pocket_card_le_of_class_bound`) are **never** imported from the frozen file; instead, Module 1 provides self-contained shared lattice/quotient helpers and Module 2 imports Module 1 one-way (`public import Erdos103.RelativeCrystalQuotientAndPocketLocalization`).  
**Axiom & Build Policy:** Strictly `0` `sorry`, `0` warnings on `lake build Erdos103 Solution`, `0` `native_decide`, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` for all 17 new public theorems.

---

## Module 1: `Erdos103/RelativeCrystalQuotientAndPocketLocalization.lean`

- **Estimated size:** ~600 lines (including shared self-contained `A₂` basis/quotient helpers exported cleanly for Module 2)
- **Imports:**
  `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.BezdekFodor8`, `Erdos103.Plateau`, `Erdos103.PlateauCollapse`, `Erdos103.Tensegrity2`, `Erdos103.K3DomainsAndCrystallinity`, `Erdos103.PocketSwitchMultiplicity`, `Erdos103.HullStabilizerAndCrystalQuotient`, `Mathlib.Tactic`.
- **Shared Helper Plan (Replacing Frozen Private Helpers of `HullStabilizerAndCrystalQuotient.lean`):**
  Define self-contained helpers inside Module 1 (with `rcq` suffix / clean internal names) for: `a2BasisPairs_rcq` (`card = 12`), `linear_maps_e1_e2_to_a2BasisPairs_rcq`, `isometry_eq_of_linear_and_fixed_point_rcq`, `isometry_fixes_centroid_rcq`, `unitTriangles_mono_rcq`, `image_unitTriangle_mem_rcq`, and `prod_pocket_card_le_of_class_bound_rcq`. Module 2 imports Module 1 one-way to reuse `a2BasisPairs_rcq`, `linear_maps_e1_e2_to_a2BasisPairs_rcq`, `isometry_eq_of_linear_and_fixed_point_rcq`, `isometry_fixes_centroid_rcq`, and `image_unitTriangle_mem_rcq` with zero edits to any frozen module.
- **Public Declarations (5 theorems):**
  1. `card_unitTriangles_sdiff_le_six_mul_sdiff`:
     ```lean
     theorem card_unitTriangles_sdiff_le_six_mul_sdiff {B D : Finset Plane}
         (hsep : IsSeparated' 1 (D : Set Plane)) :
         (unitTriangles D \ unitTriangles B).card ≤ 6 * (D \ B).card
     ```
     *Proof strategy:* Every `T ∈ unitTriangles D \ unitTriangles B` meets `D \ B`. For any `p ∈ D`, `N := unitNeighbors D p` has `N.card ≤ 6` (`Erdos103.unitNeighbor_card_le_six hsep`, from `Erdos103.PlateauCollapse`). For each `q ∈ N`, any `r ∈ (N.erase q).filter (dist q · = 1)` satisfies `⟪r - p, q - p⟫ = 1/2` and `⟪r - p, (q - p)⊥⟫² = 3/4`, so `decide (0 ≤ ⟪r - p, (q - p)⊥⟫)` injects into `Bool` (`card ≤ 2`), yielding `≤ 12` ordered unit pairs in `N ×ˢ N` and hence `≤ 6` unit triangles containing `p` (zero trigonometry).
  2. `prod_pocket_card_le_twelve_mul_grains_of_shell_defect`:
     ```lean
     theorem prod_pocket_card_le_twelve_mul_grains_of_shell_defect {n k g : ℕ} (hn : 3 ≤ n)
         {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
         {K : Fin g → Finset Plane}
         (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
         (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
         (hK_sub : ∀ j : Fin g, K j ⊆ B)
         (hK_a2 : ∀ j : Fin g, IsTriangularLatticeSubset (K j))
         (hdefect : (unitTriangles B \ Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))).card +
             6 * ∑ i : Fin k, sz i < (unitTriangles K₀).card) :
         (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ ((12 * g : ℕ) : ℕ∞) * h n
     ```
     *Proof strategy:* For each assembled `D ∈ clsC`, `B ⊆ D` and `(D \ B).card = ∑ i, sz i`. Bounding `(unitTriangles D \ U).card ≤ (unitTriangles D \ unitTriangles B).card + (unitTriangles B \ U).card ≤ 6 * ∑ sz_i + (unitTriangles B \ U).card < (unitTriangles K₀).card` forces `(imgT₀ ∩ U).Nonempty` (exact factor-of-1), injecting `clsC` into `Fin g × a2BasisPairs_rcq` (`card = 12 * g`) via the shared extreme-point centroid.
  3. `prod_pocket_card_le_twelve_of_shell_defect`:
     ```lean
     theorem prod_pocket_card_le_twelve_of_shell_defect {n k : ℕ} (hn : 3 ≤ n)
         {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
         (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
         (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
         (hdefect : (unitTriangles B \ unitTriangles K₀).card +
             6 * ∑ i : Fin k, sz i < (unitTriangles K₀).card) :
         (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (12 : ℕ∞) * h n
     ```
     *Proof strategy:* Direct `g = 1` specialization (`K := fun _ => K₀`).
  4. `dist_lt_one_of_single_vertex_relocation_of_h_lt_top`:
     ```lean
     theorem dist_lt_one_of_single_vertex_relocation_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
         (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
         {p z : Plane} (hp : p ∈ A) (hz : z ∈ diamHull A)
         (hsep_z : ∀ q ∈ A.erase p, (1 : ℝ) ≤ dist z q) :
         dist z p < 1
     ```
     *Proof strategy:* Contradicts `Erdos103.isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA` if `1 ≤ dist z p`.
  5. `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top`:
     ```lean
     theorem no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
         (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
         {p z : Plane} (hp : p ∈ A) (hdeg : 5 ≤ (unitNeighbors A p).card)
         (hz : z ∈ diamHull A) (hne : z ≠ p)
         (hsep_z : ∀ q ∈ A.erase p, (1 : ℝ) ≤ dist z q) :
         False
     ```
     *Proof strategy:* By Theorem 4, `0 < t := dist z p < 1`. If all unit neighbors had `⟪q - p, u⟫ < 1/2` (`u := t⁻¹ • (z - p)`), they would lie in the open `240°` arc `(π/3, 5π/3)`, which partitions into four `60°` half-open bins each holding at most one `1`-separated unit neighbor — contradicting `5 ≤ (unitNeighbors A p).card`. Hence some `q ∈ unitNeighbors A p` satisfies `1/2 ≤ ⟪q - p, u⟫`, giving `dist z q ^ 2 = 1 + t² - 2 t ⟪q - p, u⟫ ≤ 1 + t² - t < 1`, contradiction.

---

## Module 2: `Erdos103/RotationalCrystallographicObstructions.lean`

- **Estimated size:** ~680 lines
- **Imports:**
  `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.Plateau`, `Erdos103.PlateauCollapse`, `Erdos103.HullDefectScaling`, `Erdos103.Tensegrity2`, `Erdos103.WeylEquidistributionAndCavities`, `Erdos103.K3DomainsAndCrystallinity`, `Erdos103.ChiralWidthAndSymmetryObstruction`, `Erdos103.HullStabilizerAndCrystalQuotient`, `Erdos103.RelativeCrystalQuotientAndPocketLocalization`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Tactic`.
- **Rotation-Algebra Reuse Plan:**
  Define `rotVec` explicitly equal to `PlateauCollapse.rot2` (or via a `rfl`/component identification lemma `rotVec_eq_rot2`) so all rotation additivity, norm-preservation, and chord-length lemmas from `Erdos103.PlateauCollapse` apply cleanly without duplicating trig algebra. Reuse Module 1's `a2BasisPairs_rcq`, `linear_maps_e1_e2_to_a2BasisPairs_rcq`, `isometry_eq_of_linear_and_fixed_point_rcq`, `isometry_fixes_centroid_rcq`, and `image_unitTriangle_mem_rcq` via one-way import.
- **Public Declarations (2 defs + 6 theorems):**
  1. `noncomputable def rotVec (θ : ℝ) (u : Plane) : Plane`:
     `!₂[Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1]`
  2. `def IsCmSymmetric (m : ℕ) (c₀ : Plane) (A : Finset Plane) : Prop`:
     `∀ x ∈ A, c₀ + rotVec (2 * Real.pi / (m : ℝ)) (x - c₀) ∈ A`
  3. `mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric`:
     ```lean
     theorem mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric {m : ℕ} (hm : 2 ≤ m)
         {c₀ : Plane} {A : Finset Plane} (hsym : IsCmSymmetric m c₀ A) :
         (c₀ ∈ A ↔ A.card % m = 1) ∧ (A.card % m = 0 ∨ A.card % m = 1)
     ```
  4. `not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top`:
     ```lean
     theorem not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top {n m : ℕ}
         (hn : 3 ≤ n) (hm : 6 ≤ m) (hmod : n % m ≠ 1) (hh : h n < ⊤)
         {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) :
         ¬ IsCmSymmetric m c₀ A
     ```
  5. `not_isC6Symmetric_of_dvd_six_of_h_lt_top`:
     ```lean
     theorem not_isC6Symmetric_of_dvd_six_of_h_lt_top {n : ℕ} (hn : 6 ≤ n)
         (hdvd : 6 ∣ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
         ¬ IsC6Symmetric A
     ```
  6. `not_isCmSymmetric_of_twelve_le_of_h_lt_top`:
     ```lean
     theorem not_isCmSymmetric_of_twelve_le_of_h_lt_top {n m : ℕ}
         (hn : 3 ≤ n) (hm : 12 ≤ m) (hh : h n < ⊤)
         {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) :
         ¬ IsCmSymmetric m c₀ A
     ```
     *Proof strategy:* Hollow case (`n % m ≠ 1`) by Theorem 4. Filled case (`c₀ ∈ A`): for `m ≥ 13`, `2 sin(π/m) ≤ 2π/13 < 1/2` forces `2 < ‖y - c₀‖` on `A.erase c₀`, yielding a unit-radius segment witness in `convexHull ℝ A ⊆ diamHull A`. For sharp `m = 12`, `c := cos(π/12)`, `r₀ := 1/(2 sin(π/12)) = 2c = √(2+√3) > 1.93`. If least radius `r ≥ 2`, use the segment witness; if `r₀ ≤ r < 2`, any other orbit point with radius `s < 2` rotates within `π/12` of `y₀` with `dist² ≤ (2 - r₀)² + 8(1 - c) < 0.285 < 1` (contradicting separation), so all outside points have radius `≥ 2`, and the unit bisector witness `z = (1 - 2α)•c₀ + α•y₀ + α•R_{π/6}(y₀) ∈ convexHull ℝ A ⊆ diamHull A` (`α = 1/(2rc)`) has `dist z c₀ = 1`, `dist z y_k ^ 2 ≥ 1 + r(r - r₀) ≥ 1` on `O₁` (`fin_cases k`), and `dist z y ≥ 2 - 1 = 1` outside `insert c₀ O₁`, contradicting `IsUnitSaturated A`.
  7. `hullIsoCard_minimiser_le_twenty_two_of_h_lt_top`:
     ```lean
     theorem hullIsoCard_minimiser_le_twenty_two_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
         (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
         hullIsoCard A ≤ 22
     ```
     *Scope note:* Bounds the ambient stabilizer `hullIsoCard A` of the **full minimiser `A`** (not `hullIsoCard (extremePts A)`).
  8. `hullIsoCard_le_twelve_of_gt_half_unitTriangles`:
     ```lean
     theorem hullIsoCard_le_twelve_of_gt_half_unitTriangles {A K₀ : Finset Plane}
         (hncol : ¬ Collinear ℝ (A : Set Plane))
         (hK₀_sub : K₀ ⊆ A) (hK₀_a2 : IsTriangularLatticeSubset K₀)
         (hgt : (unitTriangles A).card < 2 * (unitTriangles K₀).card) :
         hullIsoCard A ≤ 12
     ```
     *Proof strategy:* Uses Module 1's shared `A₂` helpers (`a2BasisPairs_rcq`, `linear_maps_e1_e2_to_a2BasisPairs_rcq`, `isometry_eq_of_linear_and_fixed_point_rcq`, `isometry_fixes_centroid_rcq`, `image_unitTriangle_mem_rcq`) via pigeonhole on `unitTriangles A` (`|T₁(A)| < 2|T₁(K₀)|`).

---

## Module 3: `Erdos103/ConnellyPrestressAndBucklingEscape.lean`

- **Estimated size:** ~650 lines
- **Imports:**
  `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.Tensegrity2Local`, `Erdos103.DegreeTwoContractionAndStressDuality`, `Mathlib.Analysis.LocallyConvex.Separation`, `Mathlib.Analysis.Convex.Topology`, `Mathlib.Tactic`.
- **Public Declarations (1 def + 3 theorems):**
  1. `noncomputable def subPrestressForm`:
     ```lean
     noncomputable def subPrestressForm (V : Finset Plane) (s c : Plane → Plane → ℝ)
         (v : V → Plane) : ℝ :=
       (∑ p : V, ∑ q : V, c p.1 q.1 * ‖v p - v q‖ ^ 2) -
         (∑ p : V, ∑ q : V, s p.1 q.1 * ‖v p - v q‖ ^ 2)
     ```
  2. `no_nonzero_nonneg_pure_strut_subEquilibriumStress`:
     ```lean
     theorem no_nonzero_nonneg_pure_strut_subEquilibriumStress
         {V : Finset Plane} {S C : Finset (Plane × Plane)}
         (hvalid : IsValidSubTensegrity V S C)
         {s : Plane → Plane → ℝ}
         (hnn : ∀ x y, 0 ≤ s x y)
         (heq : IsSubEquilibriumStress V S C s (fun _ _ => 0)) :
         ∀ x y, s x y = 0
     ```
     *Proof strategy:* 3-line scalar Virial identity `0 = ∑_{p∈V} ⟪p, ∑_{q∈V} s(p,q)•(p-q)⟫ = (1/2) ∑_{p∈V} ∑_{q∈V} s(p,q) ‖p-q‖²`; non-negativity + loopless `S` forces `s ≡ 0`.
  3. `not_isMinimiser_of_sub_buckling_escape`:
     ```lean
     theorem not_isMinimiser_of_sub_buckling_escape
         {V A : Finset Plane} {S C : Finset (Plane × Plane)}
         (hcard : 2 ≤ A.card) (hsep : IsSeparated' 1 (A : Set Plane))
         {rounds : List (Finset Plane × (Plane → Plane))}
         (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) V rounds A)
         (v a : Plane → Plane)
         (hS_cover : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → dist p q = 1 →
           (p, q) ∈ S ∨ (0 : ℝ) < inner ℝ (p - q) (v p - v q))
         (hC_cover : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
           (p, q) ∈ C ∨ inner ℝ (p - q) (v p - v q) < 0)
         (hstrut : ∀ e ∈ S,
           (0 : ℝ) < inner ℝ (e.1 - e.2) (v e.1 - v e.2) ∨
           (inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0 ∧
             (0 : ℝ) < ‖v e.1 - v e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a e.1 - a e.2)) ∨
           (v e.1 = v e.2 ∧ a e.1 = a e.2))
         (hcable : ∀ e ∈ C,
           inner ℝ (e.1 - e.2) (v e.1 - v e.2) < 0 ∨
           (inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0 ∧
             ‖v e.1 - v e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a e.1 - a e.2) < 0)) :
         ¬ IsMinimiser A.card A
     ```
  4. `exists_sub_blocking_prestress_of_isMinimiser`:
     ```lean
     theorem exists_sub_blocking_prestress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
         {V A : Finset Plane} {S C : Finset (Plane × Plane)}
         (hA : IsMinimiser n A) (hvalid : IsValidSubTensegrity V S C)
         {rounds : List (Finset Plane × (Plane → Plane))}
         (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) V rounds A)
         (v : V → Plane)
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
           (∀ x y, 0 ≤ s x y) ∧ (∀ x y, 0 ≤ c x y) ∧
           IsSubEquilibriumStress V S C s c ∧
           (∀ x y, s x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V),
             inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0) ∧
           (∀ x y, c x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V),
             inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0) ∧
           (∑ p ∈ V, ∑ q ∈ V, c p q = 2) ∧
           0 ≤ subPrestressForm V s c v
     ```
     *Repaired Complete Proof Plan (`[V]`):* Extend `v : V → Plane` to a total-plane velocity `v_tot : Plane → Plane` (`fun x => if hx : x ∈ V then v ⟨x, hx⟩ else 0`). Let `S_tight ⊆ S` and `C_tight ⊆ C` be the `v`-tight edge sets (`inner ℝ (e.1 - e.2) (v_tot e.1 - v_tot e.2) = 0`).
     - **Case 1 (`C_tight = ∅`):** Every `e ∈ C` has strict first-order contraction `inner (e.1 - e.2) (Δv) < 0`. Set `a_tot := fun x => M • x` for `M := 1` (or `0` if `S_tight = ∅`), since `‖Δv‖² + inner (p - q) (M • (p - q)) = ‖Δv‖² + M * ‖p - q‖² > 0` for all `e ∈ S_tight` (`e.1 ≠ e.2` by `hvalid`). Applying Theorem 3 (`not_isMinimiser_of_sub_buckling_escape`) immediately contradicts `hA`.
     - **Case 2 (`C_tight ≠ ∅`):** In the finite-dimensional inner-product space `E := (V → Plane) × ℝ`, define for each tight edge `e ∈ S_tight ⊕ C_tight` the generator `(g_e, b_e) ∈ E`:
       * for `e = (p, q) ∈ S_tight`: `g_e := (fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then -(p - q) else 0))`, `b_e := ‖v_tot p - v_tot q‖²` (so `⟪(a, μ), (g_e, b_e)⟫ = ⟪p - q, a p - a q⟫ + μ * ‖Δv‖²`),
       * for `e = (p, q) ∈ C_tight`: `g_e := -((fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then -(p - q) else 0)))`, `b_e := -‖v_tot p - v_tot q‖²` (so `⟪(a, μ), (g_e, b_e)⟫ = -(⟪p - q, a p - a q⟫ + μ * ‖Δv‖²)`).
       Form the **closed convex cone-sum** `K_ray := convexHull ℝ (Set.range gen) + {w : E | w.1 = 0 ∧ 0 ≤ w.2}` (closed in finite dimension because the finite convex hull `K_0` is compact (`Set.Finite.isCompact_convexHull`) and the vertical ray `R_+` is closed, so `K_0.add_closed R_+` is closed!).
       - Suppose `(0, 0) ∉ K_ray`. By `geometric_hahn_banach_point_closed`, there exists a continuous linear functional represented via Riesz as `(a, μ) ∈ E` and `δ > 0` such that `∀ z ∈ K_ray, δ ≤ ⟪(a, μ), z⟫`.
         * Because `(g₀, b₀ + t) ∈ K_ray` for all `t ≥ 0`, letting `t → +∞` forces **`0 ≤ μ`** unconditionally!
         * **Subcase `μ = 0`:** Then `δ ≤ ⟪a, g_e⟫` for every finitely many `e ∈ S_tight ⊕ C_tight`. Choosing `M > (max_e |b_e| + 1) / δ` and `a_tot := extend (M • a)` yields `⟪p - q, Δa_tot⟫ + ‖Δv‖² > 0` on all `S_tight` and `< 0` on all `C_tight`, contradicting `hA` via Theorem 3!
         * **Subcase `0 < μ`:** Setting `a_tot := extend (μ⁻¹ • a)` yields `⟪p - q, Δa_tot⟫ + ‖Δv‖² ≥ δ / μ > 0` on all `S_tight` and `≤ -δ / μ < 0` on all `C_tight`, contradicting `hA` via Theorem 3!
       - Therefore **`(0, 0) ∈ K_ray`**, yielding non-negative convex weights `λ_e ≥ 0` (`∑ λ_e = 1`) and `t ≥ 0` such that `∑ λ_e • g_e = 0` (vertex equilibrium of `s - c`!) and `∑ λ_e * b_e + t = 0`, i.e., `∑_{S_tight} λ_e ‖Δv‖² - ∑_{C_tight} λ_e ‖Δv‖² = -t ≤ 0`!
       - Symmetrizing directed weights (`s_sym p q := (s_raw p q + s_raw q p) / 2`, `c_sym p q := (c_raw p q + c_raw q p) / 2`) preserves non-negativity, `v`-tight support, `IsSubEquilibriumStress V S C s_sym c_sym`, and `0 ≤ subPrestressForm V s_sym c_sym v`.
       - Finally, `C_tot := ∑ p ∈ V, ∑ q ∈ V, c_sym p q > 0`: if `C_tot = 0`, then `c_sym ≡ 0`, so Theorem 2 (`no_nonzero_nonneg_pure_strut_subEquilibriumStress`) forces `s_sym ≡ 0`, contradicting `∑ λ_e = 1`. Rescaling `(s_sym, c_sym)` by `2 / C_tot > 0` yields `∑ p ∈ V, ∑ q ∈ V, c p q = 2` and `0 ≤ subPrestressForm V s c v`.

---

## Module 4: `Erdos103/EvenHarmonicCapAndBarbierSobolev.lean`

- **Estimated size:** ~320 lines
- **Imports:**
  `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.BezdekFodor8`, `Erdos103.VoronoiPacking`, `Erdos103.SharpOler`, `Erdos103.HullDefectScaling`, `Erdos103.CircularityAndWidthStability`, `Erdos103.SupportFourierAndConstantWidthObstruction`, `Mathlib.Tactic`.
- **Public Declarations (3 theorems):**
  1. `norm_supportFourier_even_le_const_of_isMinimiser`:
     ```lean
     theorem norm_supportFourier_even_le_const_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
         {A : Finset Plane} (hA : IsMinimiser n A)
         (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m)
         {k : ℤ} (hk : k ≠ 0) :
         ‖supportFourierCoeff P (2 * k)‖ ≤
           (Real.sqrt 3 / 2 - secondOrderDefect n) + Real.sqrt 3 / (Real.pi * minDiam n)
     ```
  2. `defect_le_sub_barbier_and_tsum_supportFourier`:
     ```lean
     theorem defect_le_sub_barbier_and_tsum_supportFourier {n m : ℕ} (hn : 3 ≤ n)
         {A : Finset Plane} (hA : A ∈ separatedSets n)
         (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
         let D := Metric.diam (A : Set Plane)
         let ΔB := D - polyPerim P / Real.pi
         Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D ≤
           Real.sqrt 3 / 2 - (1 - ΔB / (2 * D)) * ΔB -
             (4 / D) * (∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
               ‖supportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2) +
             Real.sqrt 3 / (Real.pi * D)
     ```
  3. `defect_le_sub_even_and_third_harmonic`:
     ```lean
     theorem defect_le_sub_even_and_third_harmonic {n m : ℕ} (hn : 3 ≤ n)
         {A : Finset Plane} (hA : A ∈ separatedSets n)
         (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m)
         {k : ℤ} (hk : k ≠ 0) :
         let D := Metric.diam (A : Set Plane)
         Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D ≤
           Real.sqrt 3 / 2 - (4 / Real.pi) * ‖supportFourierCoeff P (2 * k)‖ -
             32 * ‖supportFourierCoeff P 3‖ ^ 2 / D +
             Real.sqrt 3 / (Real.pi * D)
     ```
