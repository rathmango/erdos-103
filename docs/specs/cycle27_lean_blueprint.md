# Cycle 27 Track 27-1 — Formal Lean 4 Blueprint (`research/cycle27`)

**Base Frozen Commit:** `179491f3828ab3668994a08aaeb0c3dc2c1d84af` (`52` `sorry`-free modules in `Erdos103/`, `Solution.lean` frozen)  
**Frozen-Boundary Rule:** Zero modifications to any existing file in `Erdos103/` or to `Solution.lean`. Only the 4 brand-new modules below are added, plus 4 `public import` lines appended to `Erdos103.lean`.  
**Axiom & Build Policy:** Strictly `0` `sorry`, `0` warnings on `lake build Erdos103 Solution`, `0` `native_decide`, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` for all 17 new public theorems.

---

## Module 1: `Erdos103/RelativeCrystalQuotientAndPocketLocalization.lean`

- **Estimated size:** ~520 lines
- **Imports:**
  `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.BezdekFodor8`, `Erdos103.Plateau`, `Erdos103.PlateauCollapse`, `Erdos103.Tensegrity2`, `Erdos103.K3DomainsAndCrystallinity`, `Erdos103.PocketSwitchMultiplicity`, `Erdos103.HullStabilizerAndCrystalQuotient`, `Mathlib.Tactic`.
- **Public Declarations (5 theorems):**
  1. `card_unitTriangles_sdiff_le_six_mul_sdiff`:
     ```lean
     theorem card_unitTriangles_sdiff_le_six_mul_sdiff {B D : Finset Plane}
         (hsep : IsSeparated' 1 (D : Set Plane)) :
         (unitTriangles D \ unitTriangles B).card ≤ 6 * (D \ B).card
     ```
     *Proof strategy:* Every `T ∈ unitTriangles D \ unitTriangles B` meets `D \ B`. For any `p ∈ D`, `N := unitNeighbors D p` has `N.card ≤ 6` (`PlateauCollapse.unitNeighbor_card_le_six`). For each `q ∈ N`, any `r ∈ (N.erase q).filter (dist q · = 1)` satisfies `⟪r - p, q - p⟫ = 1/2` and `⟪r - p, (q - p)⊥⟫² = 3/4`, so the sign of `⟪r - p, (q - p)⊥⟫` injects into `Bool` (`card ≤ 2`), yielding `≤ 12` ordered unit pairs in `N ×ˢ N` and hence `≤ 6` unit triangles containing `p` (zero trigonometry).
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
     *Proof strategy:* Replaces `HullStabilizerAndCrystalQuotient`'s global `2n - 3` cap on `unitTriangles D` with `(unitTriangles D \ U).card ≤ (unitTriangles D \ unitTriangles B).card + (unitTriangles B \ U).card ≤ 6 * ∑ sz_i + (unitTriangles B \ U).card < (unitTriangles K₀).card`, forcing `(imgT₀ ∩ U).Nonempty` (exact factor-of-1) and injecting every `D ∈ clsC` into `Fin g × a2BasisPairs` (`card = 12 * g`).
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
     *Proof strategy:* If `1 ≤ dist z p`, then `∀ q ∈ A, 1 ≤ dist z q`, contradicting `Tensegrity2.isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA`.
  5. `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top`:
     ```lean
     theorem no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
         (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
         {p z : Plane} (hp : p ∈ A) (hdeg : 5 ≤ (unitNeighbors A p).card)
         (hz : z ∈ diamHull A) (hne : z ≠ p)
         (hsep_z : ∀ q ∈ A.erase p, (1 : ℝ) ≤ dist z q) :
         False
     ```
     *Proof strategy:* By Theorem 4, `0 < t := dist z p < 1`. Partitioning the complementary `240°` arc of `S¹` opposite `u := t⁻¹ • (z - p)` into four `60°` closed/half-open buckets (each holding at most one `1`-separated unit neighbor, mirroring `UnitContactAndDegreeBounds`) forces at least one `q ∈ unitNeighbors A p` to satisfy `1 / 2 ≤ ⟪q - p, u⟫`, giving `dist z q ^ 2 = 1 + t² - 2 t ⟪q - p, u⟫ ≤ 1 + t² - t < 1`, contradicting `hsep_z q`.

---

## Module 2: `Erdos103/RotationalCrystallographicObstructions.lean`

- **Estimated size:** ~720 lines
- **Imports:**
  `Erdos103.Defs`, `Erdos103.Minimiser`, `Erdos103.Plateau`, `Erdos103.HullDefectScaling`, `Erdos103.Tensegrity2`, `Erdos103.WeylEquidistributionAndCavities`, `Erdos103.K3DomainsAndCrystallinity`, `Erdos103.ChiralWidthAndSymmetryObstruction`, `Erdos103.HullStabilizerAndCrystalQuotient`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Tactic`.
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
     *Proof strategy:* Exact free `ℤ / mℤ` orbit partition of `A.erase c₀` (`dist (R^k x) x = 2 ‖x - c₀‖ sin(π k / m) > 0` for `0 < k < m`, `x ≠ c₀`), yielding `m ∣ (A.erase c₀).card`.
  4. `not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top`:
     ```lean
     theorem not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top {n m : ℕ}
         (hn : 3 ≤ n) (hm : 6 ≤ m) (hmod : n % m ≠ 1) (hh : h n < ⊤)
         {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) :
         ¬ IsCmSymmetric m c₀ A
     ```
     *Proof strategy:* `n % m ≠ 1` forces `c₀ ∉ A`. Rotation invariance fixes the centroid `c_A`, so `c₀ = c_A ∈ convexHull ℝ A ⊆ diamHull A` (`WeylEquidistributionAndCavities.convexHull_subset_diamHull`). For `m ≥ 6`, `2 sin(π/m) ≤ 1` gives `1 ≤ dist y (R y) ≤ ‖y - c₀‖` for all `y ∈ A`, contradicting `IsUnitSaturated A`.
  5. `not_isC6Symmetric_of_dvd_six_of_h_lt_top`:
     ```lean
     theorem not_isC6Symmetric_of_dvd_six_of_h_lt_top {n : ℕ} (hn : 6 ≤ n)
         (hdvd : 6 ∣ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
         ¬ IsC6Symmetric A
     ```
     *Proof strategy:* Direct specialization of Theorem 4 (`m = 6, c₀ = 0`), identifying `rot60Vec = rotVec (2 * π / 6)` via `cos(π/3) = 1/2`, `sin(π/3) = √3/2`. Upgrades `ChiralWidthAndSymmetryObstruction` from `4/6` to `5/6` of all positive integers under `h n < ⊤`.
  6. `not_isCmSymmetric_of_twelve_le_of_h_lt_top`:
     ```lean
     theorem not_isCmSymmetric_of_twelve_le_of_h_lt_top {n m : ℕ}
         (hn : 3 ≤ n) (hm : 12 ≤ m) (hh : h n < ⊤)
         {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) :
         ¬ IsCmSymmetric m c₀ A
     ```
     *Proof strategy:* If `n % m ≠ 1`, apply Theorem 4. If `c₀ ∈ A`: for `m ≥ 13`, `2 sin(π/m) < 2π/13 < 1/2` forces `∀ y ∈ A.erase c₀, 2 < ‖y - c₀‖`, so `z = c₀ + r⁻¹ • (y₀ - c₀) ∈ [c₀, y₀] ⊆ diamHull A` violates `IsUnitSaturated A`. For sharp `m = 12`, let `y₀ ∈ A.erase c₀` minimize `r = ‖y₀ - c₀‖ ≥ r₀ = 1/(2 sin(π/12)) = 2 cos(π/12) = √(2 + √3)`. If `2 ≤ r`, same segment witness works; if `r₀ ≤ r < 2`, every `y ∈ A \ (insert c₀ O₁)` has `2 ≤ ‖y - c₀‖` (else rotating within `π/12` of `y₀` yields `dist² < (2 - r₀)² + 8(1 - cos(π/12)) < 0.285 < 1`), so `z = (1 - 2α) • c₀ + α • y₀ + α • R_{π/6}(y₀) ∈ convexHull ℝ A ⊆ diamHull A` (`α = 1 / (2 r cos(π/12))`) satisfies `dist z c₀ = 1`, `dist z y_k ^ 2 ≥ 1 + r(r - r₀) ≥ 1` on `O₁` (`fin_cases k`), and `dist z y ≥ 2 - 1 = 1` outside `insert c₀ O₁`, contradicting `IsUnitSaturated A`.
  7. `hullIsoCard_minimiser_le_twenty_two_of_h_lt_top`:
     ```lean
     theorem hullIsoCard_minimiser_le_twenty_two_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
         (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
         hullIsoCard A ≤ 22
     ```
     *Scope note:* Bounds the full point-set ambient stabilizer `hullIsoCard A` (NOT `hullIsoCard (extremePts A)`).  
     *Proof strategy:* `HullDefectScaling.not_collinear_of_isMinimiser_three` yields non-collinearity; every stabilizing isometry fixes centroid `c_A`; partitioning into orientation-preserving `G₊` and orientation-reversing `G₋` gives `|G| ≤ 2|G₊|`; minimal positive rotation angle `θ₀ ∈ (0, 2π)` shows `G₊` is generated by rotation by `2π / |G₊|`, giving `IsCmSymmetric |G₊| c_A A`, so Theorem 6 forces `|G₊| ≤ 11` and `hullIsoCard A ≤ 22`.
  8. `hullIsoCard_le_twelve_of_gt_half_unitTriangles`:
     ```lean
     theorem hullIsoCard_le_twelve_of_gt_half_unitTriangles {A K₀ : Finset Plane}
         (hncol : ¬ Collinear ℝ (A : Set Plane))
         (hK₀_sub : K₀ ⊆ A) (hK₀_a2 : IsTriangularLatticeSubset K₀)
         (hgt : (unitTriangles A).card < 2 * (unitTriangles K₀).card) :
         hullIsoCard A ≤ 12
     ```
     *Proof strategy:* Unconditional (zero `h n < ⊤` hypothesis): every `f ∈ Aut(A)` sends `unitTriangles K₀` into `unitTriangles A`, forcing `(f(unitTriangles K₀) ∩ unitTriangles K₀).Nonempty` by pigeonhole (`2|T₁(K₀)| > |T₁(A)|`), pinning `L_f` to the `12` elements of `a2BasisPairs` and `f` via non-collinearity + centroid preservation.

---

## Module 3: `Erdos103/ConnellyPrestressAndBucklingEscape.lean`

- **Estimated size:** ~600 lines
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
     *Proof strategy:* 3-line scalar Virial identity `0 = ∑_{p∈V} ⟪p, ∑_{q∈V} s(p,q)•(p-q)⟫ = (1/2) ∑_{p∈V} ∑_{q∈V} s(p,q) ‖p-q‖²`; non-negativity + `e.1 ≠ e.2` on `S` forces `s x y = 0` everywhere.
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
     *Proof strategy:* Direct bridge to `Tensegrity2Local.not_isMinimiser_of_lift_rattlers_strict_diam_decrease` (`v e.1 = v e.2 ∧ a e.1 = a e.2` gives `b₁ = b₂ = b₃ = 0` cleanly, eliminating all `O(t³)` obstructions).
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
     *Proof strategy:* Form the finite generator hull `K = convexHull ℝ (gen(S_tight ⊕ C_tight))` in `(V → Plane) × ℝ` with signed coordinates `(±(δ_p - δ_q) ⊗ (p - q), ∓‖v p - v q‖²)`. If `(0, 0) ∉ K`, `geometric_hahn_banach_point_closed` produces `(a, μ)` separating `(0, 0)` from `K`; checking `μ > 0` (via `no_nonzero_nonneg_pure_strut_subEquilibriumStress` if `C_tight` were empty, or rescaling `a / μ`) produces strict `b₂ > 0` on all `S_tight` and strict `b₂ < 0` on all `C_tight`, contradicting `hA` via Theorem 3! Hence `(0, 0) ∈ K`, giving non-negative convex weights `(s, c)` supported on `v`-tight edges with `IsSubEquilibriumStress V S C s c` and `0 ≤ subPrestressForm V s c v`; Theorem 2 rules out `∑ c = 0`, so rescaling by `2 / ∑ c` gives `∑ c = 2` cleanly (zero `h n < ⊤` hypothesis!).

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
     *Proof strategy:* Chains `two_mul_norm_supportFourier_even_le_barbier_deficit` (`2 ‖ĉ_P(2k)‖ ≤ D - L/π`) with `CircularityAndWidthStability.barbier_perim_deficit_le_const` (`π D - L ≤ 2π(√3/2 - c_n) + 2√3/D`), dividing by `2π`.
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
     *Proof strategy:* Exact algebraic combination of `SharpOler.card_le_sharp_oler`, `hurwitz_blaschke_support_identity P` (`L²/(4π) - Area(P) = 2π ∑_{j≥0} ((j+2)² - 1) ‖ĉ(j+2)‖²`), and `L²/(4π) = (π/4) D² - (π/2) D ΔB + (π/4) ΔB²`, divided by `(π/2) D` using `√((2√3/π) n) - D ≤ (2√3/π · n - D²) / (2 D)`.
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
     *Proof strategy:* From Theorem 2, extract the `j = 1` (`m = 3`) term `32 ‖ĉ(3)‖² / D` and bound `(1 - ΔB / (2 D)) * ΔB ≥ (2 / π) * ΔB ≥ (4 / π) * ‖ĉ(2k)‖` using `2 D ≤ polyPerim P ≤ π D` (`1 - ΔB / (2D) = 1/2 + L / (2π D) ≥ 1/2 + 1/π > 2/π` since `π > 2`).
