module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Eleven
public import Erdos103.UnifiedCaging
public import Erdos103.HullDefectScaling
public import Erdos103.Tensegrity
public import Erdos103.Tensegrity2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Sharp `O(D^{1/2})` Hull-Edge Sagitta Bound, Hopf–Pannwitz Cable Sandwich, and Global Bilateral Flex Nullity / Maxwell Lower Bound (`GlobalRigidityAndHullSharp`)

Self-contained `sorry`-free formalization building strictly on already-compiled public modules
(zero edits to any frozen module):

1. **Sharp `O(D^{1/2})` Convex-Hull Edge Bound (`∀ n ≥ 3`, `h n < ⊤`):**
   - `hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top`: Every consecutive edge of
     `CyclicPoly (extremePts A) m` satisfies `dist (P.v i) (P.v (next i)) < 2 * √(2 * minDiam n - 1)`,
     upgrading Cycle 19's unconditional `5 * (minDiam n)^{2/3}` (`SharpOffLatticeAndStability`) to
     the sharp circle-sagitta exponent `1 / 2` under `h n < ⊤`.
2. **Unconditional Hopf–Pannwitz (1934) / Sutherland (1935) / Erdős (1946) Diametral Cable Upper Bound
   (`∀ n ≥ 3`) & Two-Sided Sandwich:**
   - `card_diamEdges_le_card_extremePts`: `(diamEdges A).card ≤ (extremePts A).card`, proved via
     `UnifiedCaging.mem_extremePts_of_diamPartner_nonempty` and a minimal-step surjection into
     `Eleven.diam_chords_alternate_of_disjoint` (zero edge cases).
   - `card_diamEdges_le_pi_mul_minDiam`: `((diamEdges A).card : ℝ) ≤ Real.pi * minDiam n`.
   - `card_diamEdges_sandwich_of_h_lt_top`: For `4 ≤ n` and `h n < ⊤`,
     `(extremePts A).card ≤ 2 * (diamEdges A).card ∧ (diamEdges A).card ≤ (extremePts A).card`.
3. **Global Bilateral Flex Nullity & Maxwell (1864) / Roth–Whiteley (1981) Unit-Strut Lower Bound
   (`∀ n ≥ 1`, `h n < ⊤`):**
   - `bilateralFlexSubspace A`: the real subspace of velocity fields `v : A → Plane` orthogonal to
     every active unit strut (`incidentUnitEdges A A`) and every active diametral cable (`diamEdges A`).
   - `finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top`:
     `Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2` (algebraically sharp:
     equality `3 = 1 + 2` holds at `n = 2`).
   - `two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top`:
     `2 * n ≤ (incidentUnitEdges A A).card + 2 * (diamEdges A).card + 2`.
   - `two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top`: For `3 ≤ n` and `h n < ⊤`,
     `2 * (n : ℝ) - 2 * Real.pi * minDiam n - 2 ≤ ((incidentUnitEdges A A).card : ℝ)`.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8

/-! ### 1. Sharp `O(D^{1/2})` Convex-Hull Edge Sagitta Bound (`∀ n ≥ 3`, `h n < ⊤`) -/

/-- Exact 2D Euclidean inner product expanded in coordinates. -/
private lemma inner_plane_coords (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Outward normal dot-product identity: `⟪w, !₂[e 1, -e 0]⟫ = -det2 e w`. -/
private lemma inner_rotNeg90_eq_neg_det2 (e w : Plane) :
    inner ℝ w (!₂[e 1, -e 0]) = -det2 e w := by
  rw [inner_plane_coords]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, det2]
  ring

/-- Unit norm of the outward unit normal `!₂[e 1, -e 0]` when `‖e‖ = 1`. -/
private lemma norm_rotNeg90_eq_norm (e : Plane) :
    ‖(!₂[e 1, -e 0] : Plane)‖ = ‖e‖ := by
  have hsq : ‖(!₂[e 1, -e 0] : Plane)‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg (!₂[e 1, -e 0] : Plane), norm_nonneg e]

/-- Parallelogram identity for the midpoint `(a + b) / 2` in `Plane`. -/
private lemma dist_sq_midpoint_plane (x a b : Plane) :
    dist x ((1 / 2 : ℝ) • (a + b)) ^ 2 =
      (1 / 2 : ℝ) * dist x a ^ 2 + (1 / 2 : ℝ) * dist x b ^ 2 - (1 / 4 : ℝ) * dist a b ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- For `2 ≤ n` and any `n`-minimiser `A`, `1 ≤ minDiam n`. -/
private lemma one_le_minDiam_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (1 : ℝ) ≤ minDiam n := by
  have h2 : 1 < A.card := by rw [hA.1.1]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2 hx hy hxy
  have hle := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  rw [← hA.diam_eq]
  exact hsep.trans hle

/-- **Sharp `O(D^{1/2})` Convex-Hull Edge Sagitta Theorem (`∀ n ≥ 3`, `h n < ⊤`):**
Whenever `3 ≤ n` and `h n < ⊤`, every consecutive edge of `CyclicPoly (extremePts A) m` on an
`n`-minimiser `A` has length strictly less than `2 * √(2 * minDiam n - 1)`. -/
theorem hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top {n m : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) <
      2 * Real.sqrt (2 * minDiam n - 1) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set nxt := cyclicNext hm0 i
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hD_ge1 : 1 ≤ D := by rw [hD_eq]; exact one_le_minDiam_of_two_le (by omega) hA
  set L : ℝ := dist (P.v i) (P.v nxt)
  have hne : i ≠ nxt := (cyclicNext_ne_self (by omega) i).symm
  have hv_ne : P.v i ≠ P.v nxt := fun h => hne (P.v_inj h)
  have hL_pos : 0 < L := dist_pos.2 hv_ne
  have hvi_A : P.v i ∈ A := extremePts_subset A (P.v_mem i)
  have hvn_A : P.v nxt ∈ A := extremePts_subset A (P.v_mem nxt)
  have hL_le_D : L ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hvi_A hvn_A
  -- Midpoint `m_i` and outward unit normal `n_out`
  set mi : Plane := (1 / 2 : ℝ) • (P.v i + P.v nxt)
  set edge : Plane := P.v nxt - P.v i
  have hedge_norm : ‖edge‖ = L := by dsimp only [edge, L]; rw [dist_comm, dist_eq_norm]
  set u : Plane := L⁻¹ • edge
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL_pos), hedge_norm,
        inv_mul_cancel₀ hL_pos.ne']
  set nOut : Plane := !₂[u 1, -u 0]
  have hnOut_norm : ‖nOut‖ = 1 := by rw [norm_rotNeg90_eq_norm, hu_norm]
  -- Sagitta shift `s = D - √(D² - L²/4)` and witness `z_* = m_i + s • nOut`
  have hrad_nn : 0 ≤ D ^ 2 - L ^ 2 / 4 := by nlinarith only [hL_le_D, hL_pos, hD_ge1]
  have hrad_le : Real.sqrt (D ^ 2 - L ^ 2 / 4) ≤ D := by
    have hsq : Real.sqrt (D ^ 2 - L ^ 2 / 4) ^ 2 = D ^ 2 - L ^ 2 / 4 := Real.sq_sqrt hrad_nn
    nlinarith [Real.sqrt_nonneg (D ^ 2 - L ^ 2 / 4), hD_ge1, sq_nonneg L]
  set s : ℝ := D - Real.sqrt (D ^ 2 - L ^ 2 / 4)
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  set zStar : Plane := mi + s • nOut
  -- Step 1: `zStar ∈ diamHull A` via parallelogram law + triangle inequality
  have hz_mem : zStar ∈ diamHull A := by
    intro x hx
    have hxa : dist x (P.v i) ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hvi_A
    have hxb : dist x (P.v nxt) ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hvn_A
    have hmi_sq : dist x mi ^ 2 ≤ D ^ 2 - L ^ 2 / 4 := by
      have hpar := dist_sq_midpoint_plane x (P.v i) (P.v nxt)
      have h1 : dist x (P.v i) ^ 2 ≤ D ^ 2 := by nlinarith [dist_nonneg (x := x) (y := P.v i)]
      have h2 : dist x (P.v nxt) ^ 2 ≤ D ^ 2 := by nlinarith [dist_nonneg (x := x) (y := P.v nxt)]
      linarith
    have hmi_le : dist x mi ≤ Real.sqrt (D ^ 2 - L ^ 2 / 4) := by
      have hsq : Real.sqrt (D ^ 2 - L ^ 2 / 4) ^ 2 = D ^ 2 - L ^ 2 / 4 := Real.sq_sqrt hrad_nn
      nlinarith [dist_nonneg (x := x) (y := mi), Real.sqrt_nonneg (D ^ 2 - L ^ 2 / 4)]
    have hdist_mz : dist mi zStar = s := by
      rw [dist_eq_norm]
      have hsub : mi - zStar = -(s • nOut) := by dsimp [zStar]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nn, hnOut_norm, mul_one]
    have htri := dist_triangle x mi zStar
    rw [dist_comm]
    linarith
  -- Step 2: Supporting half-plane `⟪q - m_i, nOut⟫ ≤ 0` for all `q ∈ A`
  have hhalf : ∀ q ∈ A, inner ℝ (q - mi) nOut ≤ 0 := by
    intro q hq
    have hq_hull : q ∈ convexHull ℝ (extremePts A : Set Plane) := by
      rw [← convexHull_extremePts A]
      exact subset_convexHull ℝ (A : Set Plane) hq
    have hdet_nn : 0 ≤ det2 edge (q - P.v i) := P.support_nonneg i q hq_hull
    have hdet_mi : det2 edge (q - mi) = det2 edge (q - P.v i) := by
      dsimp only [det2, edge, mi]
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hdet_u : det2 u (q - mi) = L⁻¹ * det2 edge (q - mi) := by
      dsimp only [det2, u]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [inner_rotNeg90_eq_neg_det2, hdet_u, hdet_mi]
    have : 0 ≤ L⁻¹ * det2 edge (q - P.v i) := mul_nonneg (inv_nonneg.2 hL_pos.le) hdet_nn
    linarith
  -- Step 3: For every `q ∈ A`, `s ≤ dist zStar q`
  have hs_le_dist : ∀ q ∈ A, s ≤ dist zStar q := by
    intro q hq
    have h1 : s ≤ inner ℝ (zStar - q) nOut := by
      have hsub : zStar - q = s • nOut - (q - mi) := by dsimp [zStar]; abel
      rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnOut_norm]
      have := hhalf q hq
      linarith
    have hcs : inner ℝ (zStar - q) nOut ≤ dist zStar q := by
      have h := real_inner_le_norm (zStar - q) nOut
      rw [hnOut_norm, mul_one, ← dist_eq_norm] at h
      exact h
    exact h1.trans hcs
  -- Step 4: Unit-saturation under `h n < ⊤` forces `s < 1`, hence `L < 2 * √(2 * D - 1)`!
  have hsat : IsUnitSaturated A := isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA
  obtain ⟨q, hqA, hq_lt⟩ := hsat zStar hz_mem
  have hs_lt1 : s < 1 := lt_of_le_of_lt (hs_le_dist q hqA) hq_lt
  have hsqrt_gt : D - 1 < Real.sqrt (D ^ 2 - L ^ 2 / 4) := by dsimp [s] at hs_lt1; linarith
  have hL2_lt : L ^ 2 < 4 * (2 * D - 1) := by
    have hsq1 : (D - 1) ^ 2 < Real.sqrt (D ^ 2 - L ^ 2 / 4) ^ 2 := by
      nlinarith [hD_ge1, hsqrt_gt]
    rw [Real.sq_sqrt hrad_nn] at hsq1
    linarith
  rw [← hD_eq]
  have h2D1_pos : 0 < 2 * D - 1 := by linarith
  have hsq_rhs : (2 * Real.sqrt (2 * D - 1)) ^ 2 = 4 * (2 * D - 1) := by
    rw [mul_pow, Real.sq_sqrt h2D1_pos.le]; ring
  nlinarith [hL_pos, Real.sqrt_nonneg (2 * D - 1)]

/-! ### 2. Unconditional Hopf–Pannwitz Cable Upper Bound & Two-Sided Sandwich (`∀ n ≥ 3`) -/

private lemma mem_diamEdges_iff {A : Finset Plane} {p q : Plane} :
    s(p, q) ∈ diamEdges A ↔
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane) := by
  classical
  simp only [diamEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hd⟩, heq⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab, hd⟩
    · exact ⟨hb, ha, hab.symm, by rwa [dist_comm]⟩
  · rintro ⟨hp, hq, hpq, hd⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq, hd⟩, rfl⟩

/-- **Unconditional Hopf–Pannwitz Diametral Cable Upper Bound (`∀ n ≥ 3`):**
For every `n`-minimiser `A` (`n ≥ 3`), the number of unordered active diametral cables is at most
the number of extreme points: `(diamEdges A).card ≤ (extremePts A).card`. -/
theorem card_diamEdges_le_card_extremePts {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (diamEdges A).card ≤ (extremePts A).card := by
  classical
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  set m : ℕ := (extremePts A).card
  have hm0 : 0 < m := by omega
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  set D : ℝ := Metric.diam (A : Set Plane)
  have hdiam_E : ∀ u ∈ extremePts A, ∀ v ∈ extremePts A, dist u v ≤ D := fun u hu v hv =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hu) (extremePts_subset A hv)
  -- Cyclic forward step `step u y = (y.1 + m - u.1) % m` on `Fin m`
  let step : Fin m → Fin m → ℕ := fun u y => (y.1 + m - u.1) % m
  have hstep_lt : ∀ u y : Fin m, step u y < m := fun u y => Nat.mod_lt _ hm0
  have hstep_inj : ∀ u y₁ y₂ : Fin m, step u y₁ = step u y₂ → y₁ = y₂ := by
    intro u y₁ y₂ heq
    apply Fin.ext
    dsimp only [step] at heq
    have h1 : y₁.1 < m := y₁.2; have h2 : y₂.1 < m := y₂.2; have hu : u.1 < m := u.2
    by_cases hy1 : u.1 ≤ y₁.1 <;> by_cases hy2 : u.1 ≤ y₂.1
    · have a1 : (y₁.1 + m - u.1) % m = y₁.1 - u.1 := by
        rw [show y₁.1 + m - u.1 = (y₁.1 - u.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have a2 : (y₂.1 + m - u.1) % m = y₂.1 - u.1 := by
        rw [show y₂.1 + m - u.1 = (y₂.1 - u.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [a1, a2] at heq; omega
    · have a1 : (y₁.1 + m - u.1) % m = y₁.1 - u.1 := by
        rw [show y₁.1 + m - u.1 = (y₁.1 - u.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have a2 : (y₂.1 + m - u.1) % m = y₂.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
      rw [a1, a2] at heq; omega
    · have a1 : (y₁.1 + m - u.1) % m = y₁.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
      have a2 : (y₂.1 + m - u.1) % m = y₂.1 - u.1 := by
        rw [show y₂.1 + m - u.1 = (y₂.1 - u.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [a1, a2] at heq; omega
    · have a1 : (y₁.1 + m - u.1) % m = y₁.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
      have a2 : (y₂.1 + m - u.1) % m = y₂.1 + m - u.1 := Nat.mod_eq_of_lt (by omega)
      rw [a1, a2] at heq; omega
  have hstep_pos : ∀ {u y : Fin m}, u ≠ y → 0 < step u y := by
    intro u y hne
    by_contra h0
    have hz : step u y = 0 := by omega
    have hself : step u u = 0 := by
      dsimp only [step]
      have : u.1 + m - u.1 = m := by have := u.2; omega
      rw [this, Nat.mod_self]
    exact hne (hstep_inj u u y (hself.trans hz.symm))
  have hstep_symm : ∀ {u v : Fin m}, u ≠ v → step u v + step v u = m := by
    intro u v hne
    have h1 : u.1 < m := u.2; have h2 : v.1 < m := v.2
    have hvne : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    dsimp only [step]
    by_cases hlt : u.1 < v.1
    · rw [show v.1 + m - u.1 = (v.1 - u.1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega),
          show u.1 + m - v.1 = (u.1 - v.1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have hstep_add : ∀ {u v w : Fin m}, step u v + step v w < m → step u w = step u v + step v w := by
    intro u v w hlt
    have hu : u.1 < m := u.2; have hv : v.1 < m := v.2; have hw : w.1 < m := w.2
    have hmod : step u w = (step u v + step v w) % m := by
      dsimp only [step]
      rw [← Nat.add_mod]
      have heq : (v.1 + m - u.1) + (w.1 + m - v.1) = (w.1 + m - u.1) + m := by omega
      rw [heq, Nat.add_mod_right]
    rw [hmod, Nat.mod_eq_of_lt hlt]
  -- For each `u : Fin m`, define the finset of its diametral partners in `Fin m`
  let partners : Fin m → Finset (Fin m) := fun u =>
    Finset.univ.filter (fun y => u ≠ y ∧ dist (P.v u) (P.v y) = D)
  let active : Finset (Fin m) := Finset.univ.filter (fun u => (partners u).Nonempty)
  -- Pick the unique partner `φ u` minimizing `step u y` for `u ∈ active`
  have hmin_exists : ∀ u : Fin m, (partners u).Nonempty →
      ∃ y ∈ partners u, ∀ z ∈ partners u, step u y ≤ step u z := fun u hne =>
    Finset.exists_min_image (partners u) (step u) hne
  let phi : Fin m → Sym2 Plane := fun u =>
    if hu : (partners u).Nonempty then
      s(P.v u, P.v (Classical.choose (hmin_exists u hu)))
    else s(P.v u, P.v u)
  -- Show `diamEdges A ⊆ active.image phi`
  have hsurj : diamEdges A ⊆ active.image phi := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
    rcases mem_diamEdges_iff.1 he with ⟨hpA, hqA, hpq, hd⟩
    have hpE : p ∈ extremePts A := mem_extremePts_of_diamPartner_nonempty hpA hqA hd
    have hqE : q ∈ extremePts A := mem_extremePts_of_diamPartner_nonempty hqA hpA (by rwa [dist_comm])
    obtain ⟨u, rfl⟩ := P.v_surj p hpE
    obtain ⟨v, rfl⟩ := P.v_surj q hqE
    have huv : u ≠ v := fun h => hpq (congrArg P.v h)
    have hv_part : v ∈ partners u := Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hd⟩
    have hu_part : u ∈ partners v := Finset.mem_filter.2 ⟨Finset.mem_univ _, huv.symm, by rwa [dist_comm]⟩
    have hu_act : (partners u).Nonempty := ⟨v, hv_part⟩
    have hv_act : (partners v).Nonempty := ⟨u, hu_part⟩
    set u' : Fin m := Classical.choose (hmin_exists u hu_act)
    have hu'_spec := Classical.choose_spec (hmin_exists u hu_act)
    set v' : Fin m := Classical.choose (hmin_exists v hv_act)
    have hv'_spec := Classical.choose_spec (hmin_exists v hv_act)
    -- Either `u' = v` or `v' = u`!
    have hhit : u' = v ∨ v' = u := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hu'ne, hv'ne⟩
      have hu'_mem := (Finset.mem_filter.1 hu'_spec.1).2
      have hv'_mem := (Finset.mem_filter.1 hv'_spec.1).2
      have ha_le : step u u' ≤ step u v := hu'_spec.2 v hv_part
      have ha_ne : step u u' ≠ step u v := fun h => hu'ne (hstep_inj u u' v h)
      have ha_lt : step u u' < step u v := lt_of_le_of_ne ha_le ha_ne
      have hd_le : step v v' ≤ step v u := hv'_spec.2 u hu_part
      have hd_ne : step v v' ≠ step v u := fun h => hv'ne (hstep_inj v v' u h)
      have hd_lt : step v v' < step v u := lt_of_le_of_ne hd_le hd_ne
      have hsum_uv : step u v + step v u = m := hstep_symm huv
      have hsum_lt : step u v + step v v' < m := by omega
      have hc_eq : step u v' = step u v + step v v' := hstep_add hsum_lt
      have ha_pos : 0 < step u u' := hstep_pos hu'_mem.1
      have hd_pos : 0 < step v v' := hstep_pos hv'_mem.1
      -- Strict chain `0 < step u u' < step u v < step u v' < m` gives 4 distinct indices!
      have h13 : u ≠ v' := fun h => by
        have hself : step u u = 0 := by
          dsimp only [step]; rw [show u.1 + m - u.1 = m by have := u.2; omega, Nat.mod_self]
        rw [← h, hself] at hc_eq; omega
      have h23 : u' ≠ v' := fun h => by
        have := congrArg (step u) h; omega
      have halt := Eleven.diam_chords_alternate_of_disjoint P hdiam_E
        hu'_mem.2 hv'_mem.2 hu'_mem.1 hv'_mem.1 huv h13 hu'ne h23
      dsimp only at halt
      change (step u v < step u u' ∧ step u u' < step u v') ∨
             (step u v' < step u u' ∧ step u u' < step u v) at halt
      omega
    rw [Finset.mem_image]
    rcases hhit with rfl | rfl
    · refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu_act⟩, ?_⟩
      simp only [phi, hu_act, ↓reduceDIte]; rfl
    · refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_act⟩, ?_⟩
      simp only [phi, hv_act, ↓reduceDIte]
      exact Sym2.eq_swap
  calc (diamEdges A).card
      ≤ (active.image phi).card := Finset.card_le_card hsurj
    _ ≤ active.card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = m := by simp

/-- **Unconditional `O(D)` Active Diametral Cable Upper Bound (`∀ n ≥ 3`):**
For every `n`-minimiser `A` (`n ≥ 3`), `((diamEdges A).card : ℝ) ≤ Real.pi * minDiam n`. -/
theorem card_diamEdges_le_pi_mul_minDiam {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((diamEdges A).card : ℝ) ≤ Real.pi * minDiam n := by
  have hle : ((diamEdges A).card : ℝ) ≤ ((extremePts A).card : ℝ) := by
    exact_mod_cast card_diamEdges_le_card_extremePts hn hA
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hm0 : 0 < (extremePts A).card := by omega
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hcard_le_perim : ((extremePts A).card : ℝ) ≤
      ∑ i : Fin (extremePts A).card, dist (P.v i) (P.v (cyclicNext hm0 i)) := by
    have h1 : ∀ i : Fin (extremePts A).card,
        (1 : ℝ) ≤ dist (P.v i) (P.v (cyclicNext hm0 i)) := fun i =>
      hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
        (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
    calc ((extremePts A).card : ℝ)
        = ∑ _i : Fin (extremePts A).card, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin (extremePts A).card, dist (P.v i) (P.v (cyclicNext hm0 i)) :=
          Finset.sum_le_sum fun i _ => h1 i
  have hperim_le : (∑ i : Fin (extremePts A).card, dist (P.v i) (P.v (cyclicNext hm0 i))) ≤
      Real.pi * minDiam n := by
    rw [← hA.diam_eq]
    exact polyPerim_le_pi_mul_diam P Metric.diam_nonneg fun x hx y hy =>
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hx) (extremePts_subset A hy)
  exact hle.trans (hcard_le_perim.trans hperim_le)

/-- **Two-Sided Extreme-Point / Diametral-Cable Sandwich (`∀ n ≥ 4`, `h n < ⊤`):**
Combines `HullDefectScaling.card_diamEdges_ge_half_extremePts` and
`card_diamEdges_le_card_extremePts`. -/
theorem card_diamEdges_sandwich_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (extremePts A).card ≤ 2 * (diamEdges A).card ∧ (diamEdges A).card ≤ (extremePts A).card :=
  ⟨card_diamEdges_ge_half_extremePts hn hfin hA, card_diamEdges_le_card_extremePts (by omega) hA⟩

/-! ### 3. Global Bilateral Flex Nullity & Maxwell Unit-Strut Lower Bound (`∀ n ≥ 1`, `h n < ⊤`) -/

/-- The real subspace of global bilateral infinitesimal flexes `v : A → Plane` orthogonal to
every active unit-distance strut and every active diametral cable of `A`. -/
noncomputable def bilateralFlexSubspace (A : Finset Plane) : Submodule ℝ (A → Plane) where
  carrier := {v |
    (∀ p : A, ∀ q : A, p ≠ q → dist p.1 q.1 = 1 → inner ℝ (p.1 - q.1) (v p - v q) = 0) ∧
    (∀ p : A, ∀ q : A, p ≠ q → dist p.1 q.1 = Metric.diam (A : Set Plane) →
      inner ℝ (p.1 - q.1) (v p - v q) = 0)}
  add_mem' := by
    intro u w hu hw
    refine ⟨fun p q hpq hd => ?_, fun p q hpq hd => ?_⟩
    · have hsub : (u + w) p - (u + w) q = (u p - u q) + (w p - w q) := by
        simp only [Pi.add_apply]; abel
      rw [hsub, inner_add_right, hu.1 p q hpq hd, hw.1 p q hpq hd, add_zero]
    · have hsub : (u + w) p - (u + w) q = (u p - u q) + (w p - w q) := by
        simp only [Pi.add_apply]; abel
      rw [hsub, inner_add_right, hu.2 p q hpq hd, hw.2 p q hpq hd, add_zero]
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  smul_mem' := by
    intro r u hu
    refine ⟨fun p q hpq hd => ?_, fun p q hpq hd => ?_⟩
    · have hsub : (r • u) p - (r • u) q = r • (u p - u q) := by
        simp only [Pi.smul_apply, smul_sub]
      rw [hsub, real_inner_smul_right, hu.1 p q hpq hd, mul_zero]
    · have hsub : (r • u) p - (r • u) q = r • (u p - u q) := by
        simp only [Pi.smul_apply, smul_sub]
      rw [hsub, real_inner_smul_right, hu.2 p q hpq hd, mul_zero]

/-- If `d ≠ 0` in `Plane` and both `⟪d, w⟫ = 0` and `det2 d w = 0`, then `w = 0`. -/
private lemma eq_zero_of_inner_eq_zero_of_det2_eq_zero {d w : Plane}
    (hd : d ≠ 0) (hin : inner ℝ d w = 0) (hdet : det2 d w = 0) : w = 0 := by
  rw [inner_plane_coords] at hin
  unfold det2 at hdet
  have hnorm_pos : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra hle
    have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    exact hd (by ext i; fin_cases i <;> simp [h0, h1])
  have hw0 : (d 0 ^ 2 + d 1 ^ 2) * w 0 = 0 := by
    calc (d 0 ^ 2 + d 1 ^ 2) * w 0
        = d 0 * (d 0 * w 0 + d 1 * w 1) - d 1 * (d 0 * w 1 - d 1 * w 0) := by ring
      _ = d 0 * 0 - d 1 * 0 := by rw [hin, hdet]
      _ = 0 := by ring
  have hw1 : (d 0 ^ 2 + d 1 ^ 2) * w 1 = 0 := by
    calc (d 0 ^ 2 + d 1 ^ 2) * w 1
        = d 1 * (d 0 * w 0 + d 1 * w 1) + d 0 * (d 0 * w 1 - d 1 * w 0) := by ring
      _ = d 1 * 0 + d 0 * 0 := by rw [hin, hdet]
      _ = 0 := by ring
  have h0 : w 0 = 0 := (mul_eq_zero.1 hw0).resolve_left hnorm_pos.ne'
  have h1 : w 1 = 0 := (mul_eq_zero.1 hw1).resolve_left hnorm_pos.ne'
  ext i; fin_cases i <;> simp [h0, h1]

/-- **Global Bilateral Flex Nullity Upper Bound (`∀ n ≥ 1`, `h n < ⊤`):**
For every `n`-minimiser `A` (`n ≥ 1`) with `h n < ⊤`,
`Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2`.
(Algebraically sharp: equality `3 = 1 + 2` holds at `n = 2`.) -/
theorem finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top {n : ℕ}
    (hn : 1 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2 := by
  classical
  set Ec : Finset (Sym2 Plane) := diamEdges A
  -- Choose one canonical ordered representative `(p_e, q_e)` for each unordered cable `e ∈ Ec`
  have hrep : ∀ e : Ec, ∃ pq : A × A,
      pq.1 ≠ pq.2 ∧ dist pq.1.1 pq.2.1 = Metric.diam (A : Set Plane) ∧ s(pq.1.1, pq.2.1) = e.1 := by
    intro e
    obtain ⟨pq, hmem, heq⟩ := Finset.mem_image.1 e.2
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd⟩
    rcases Finset.mem_product.1 hprod with ⟨hp, hq⟩
    exact ⟨(⟨pq.1, hp⟩, ⟨pq.2, hq⟩), fun h => hne (congrArg Subtype.val h), hd, heq⟩
  choose rep hrep_ne hrep_d hrep_eq using hrep
  -- Linear map `Ψ : bilateralFlexSubspace A →ₗ[ℝ] (Ec → ℝ)` recording transverse cable velocity
  let Ψ : bilateralFlexSubspace A →ₗ[ℝ] (Ec → ℝ) :=
    { toFun := fun v e => det2 ((rep e).1.1 - (rep e).2.1) (v.1 (rep e).1 - v.1 (rep e).2)
      map_add' := fun u w => by
        ext e
        simp only [Submodule.coe_add, Pi.add_apply, det2, PiLp.add_apply, PiLp.sub_apply]
        ring
      map_smul' := fun r u => by
        ext e
        simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          det2, PiLp.smul_apply, PiLp.sub_apply]
        ring }
  -- Every `v ∈ ker Ψ` is constant on `A` (by `Tensegrity.collective_linear_release_h_eq_top`)!
  have hker_const : ∀ v ∈ LinearMap.ker Ψ, ∀ p q : A, v.1 p = v.1 q := by
    intro v hv
    by_contra hnc
    push Not at hnc
    obtain ⟨p₀, q₀, hpq₀⟩ := hnc
    let vf : Plane → Plane := fun x => if hx : x ∈ A then v.1 ⟨x, hx⟩ else 0
    have hnonconst : ∃ p ∈ A, ∃ q ∈ A, vf p ≠ vf q :=
      ⟨p₀.1, p₀.2, q₀.1, q₀.2, by simpa [vf, p₀.2, q₀.2] using hpq₀⟩
    have hstrut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
        (0 : ℝ) ≤ inner ℝ (p - q) (vf p - vf q) := by
      intro p hp q hq hpq hd1
      simp only [vf, hp, hq, ↓reduceDIte]
      exact (v.2.1 ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hpq (congrArg Subtype.val h)) hd1).ge
    have hcable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
        inner ℝ (p - q) (vf p - vf q) < 0 ∨ vf p = vf q := by
      intro p hp q hq hpq hd
      right
      simp only [vf, hp, hq, ↓reduceDIte]
      have heEc : s(p, q) ∈ Ec := mem_diamEdges_iff.2 ⟨hp, hq, hpq, hd⟩
      let e : Ec := ⟨s(p, q), heEc⟩
      have hdet0 : det2 ((rep e).1.1 - (rep e).2.1) (v.1 (rep e).1 - v.1 (rep e).2) = 0 := by
        have := congrFun (LinearMap.mem_ker.1 hv) e
        simpa [Ψ] using this
      have hin0 : inner ℝ ((rep e).1.1 - (rep e).2.1) (v.1 (rep e).1 - v.1 (rep e).2) = 0 :=
        v.2.2 (rep e).1 (rep e).2 (hrep_ne e) (hrep_d e)
      have hd_ne : (rep e).1.1 - (rep e).2.1 ≠ 0 :=
        sub_ne_zero.2 fun h => hrep_ne e (Subtype.ext h)
      have hv_eq_rep : v.1 (rep e).1 = v.1 (rep e).2 :=
        sub_eq_zero.1 (eq_zero_of_inner_eq_zero_of_det2_eq_zero hd_ne hin0 hdet0)
      rcases Sym2.eq_iff.1 (hrep_eq e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : (rep e).1 = ⟨p, hp⟩ := Subtype.ext h1
        have e2 : (rep e).2 = ⟨q, hq⟩ := Subtype.ext h2
        rw [← e1, ← e2]; exact hv_eq_rep
      · have e1 : (rep e).1 = ⟨q, hq⟩ := Subtype.ext h1
        have e2 : (rep e).2 = ⟨p, hp⟩ := Subtype.ext h2
        rw [← e1, ← e2]; exact hv_eq_rep.symm
    have htop := collective_linear_release_h_eq_top hA vf hnonconst hstrut hcable
    exact absurd htop (ne_of_lt hh)
  -- Pick one base point `p0 ∈ A`: `ker Ψ` injects linearly into `Plane` via evaluation at `p0`
  have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
  obtain ⟨p0_val, hp0⟩ := hAne
  let p0 : A := ⟨p0_val, hp0⟩
  let eval0 : LinearMap.ker Ψ →ₗ[ℝ] Plane :=
    { toFun := fun v => v.1.1 p0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heval0_inj : Function.Injective eval0 := by
    intro u w huw
    apply Subtype.ext; apply Subtype.ext; ext q
    have h1 := hker_const u.1 u.2 q p0
    have h2 := hker_const w.1 w.2 q p0
    change u.1.1 p0 = w.1.1 p0 at huw
    rw [h1, h2, huw]
  have hker_dim : Module.finrank ℝ (LinearMap.ker Ψ) ≤ 2 := by
    have h1 : Module.finrank ℝ (LinearMap.ker Ψ) ≤ Module.finrank ℝ Plane :=
      LinearMap.finrank_le_finrank_of_injective heval0_inj
    have h2 : Module.finrank ℝ Plane = 2 := by simp [Plane]
    omega
  have hrng_dim : Module.finrank ℝ (LinearMap.range Ψ) ≤ Ec.card := by
    have h1 : Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ (Ec → ℝ) :=
      Submodule.finrank_le (LinearMap.range Ψ)
    have h2 : Module.finrank ℝ (Ec → ℝ) = Ec.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  omega

/-- **Global Maxwell Unit-Strut Lower Bound (`∀ n ≥ 1`, `h n < ⊤`):**
For every `n`-minimiser `A` (`n ≥ 1`) with `h n < ⊤`,
`2 * n ≤ (incidentUnitEdges A A).card + 2 * (diamEdges A).card + 2`. -/
theorem two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top {n : ℕ}
    (hn : 1 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * n ≤ (incidentUnitEdges A A).card + 2 * (diamEdges A).card + 2 := by
  classical
  set Es : Finset (Sym2 Plane) := incidentUnitEdges A A
  set Ec : Finset (Sym2 Plane) := diamEdges A
  -- Choose canonical ordered representatives for `Es` and `Ec`
  have hrepS : ∀ e : Es, ∃ pq : A × A,
      pq.1 ≠ pq.2 ∧ dist pq.1.1 pq.2.1 = 1 ∧ s(pq.1.1, pq.2.1) = e.1 := by
    intro e
    obtain ⟨pq, hmem, heq⟩ := Finset.mem_image.1 e.2
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd1, _⟩
    rcases Finset.mem_product.1 hprod with ⟨hp, hq⟩
    exact ⟨(⟨pq.1, hp⟩, ⟨pq.2, hq⟩), fun h => hne (congrArg Subtype.val h), hd1, heq⟩
  choose repS hrepS_ne hrepS_d hrepS_eq using hrepS
  have hrepC : ∀ e : Ec, ∃ pq : A × A,
      pq.1 ≠ pq.2 ∧ dist pq.1.1 pq.2.1 = Metric.diam (A : Set Plane) ∧ s(pq.1.1, pq.2.1) = e.1 := by
    intro e
    obtain ⟨pq, hmem, heq⟩ := Finset.mem_image.1 e.2
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd⟩
    rcases Finset.mem_product.1 hprod with ⟨hp, hq⟩
    exact ⟨(⟨pq.1, hp⟩, ⟨pq.2, hq⟩), fun h => hne (congrArg Subtype.val h), hd, heq⟩
  choose repC hrepC_ne hrepC_d hrepC_eq using hrepC
  -- Bilateral rigidity matrix `R : (A → Plane) →ₗ[ℝ] ((Es → ℝ) × (Ec → ℝ))`
  let R : (A → Plane) →ₗ[ℝ] ((Es → ℝ) × (Ec → ℝ)) :=
    { toFun := fun v =>
        (fun e => inner ℝ ((repS e).1.1 - (repS e).2.1) (v (repS e).1 - v (repS e).2),
         fun e => inner ℝ ((repC e).1.1 - (repC e).2.1) (v (repC e).1 - v (repC e).2))
      map_add' := fun u w => by
        ext e <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        · have hsub : u (repS e).1 + w (repS e).1 - (u (repS e).2 + w (repS e).2) =
              (u (repS e).1 - u (repS e).2) + (w (repS e).1 - w (repS e).2) := by abel
          rw [hsub, inner_add_right]
        · have hsub : u (repC e).1 + w (repC e).1 - (u (repC e).2 + w (repC e).2) =
              (u (repC e).1 - u (repC e).2) + (w (repC e).1 - w (repC e).2) := by abel
          rw [hsub, inner_add_right]
      map_smul' := fun r u => by
        ext e <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        · rw [← smul_sub, real_inner_smul_right]
        · rw [← smul_sub, real_inner_smul_right] }
  -- `ker R ≤ bilateralFlexSubspace A` (in fact equal!)
  have hker_le : LinearMap.ker R ≤ bilateralFlexSubspace A := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hvS : ∀ e : Es, inner ℝ ((repS e).1.1 - (repS e).2.1) (v (repS e).1 - v (repS e).2) = 0 :=
      fun e => congrFun (congrArg Prod.fst hv) e
    have hvC : ∀ e : Ec, inner ℝ ((repC e).1.1 - (repC e).2.1) (v (repC e).1 - v (repC e).2) = 0 :=
      fun e => congrFun (congrArg Prod.snd hv) e
    refine ⟨fun p q hpq hd1 => ?_, fun p q hpq hd => ?_⟩
    · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have he : s(p.1, q.1) ∈ Es := mem_incidentUnitEdges_iff.2 ⟨p.2, q.2, hpq', hd1, Or.inl p.2⟩
      let e : Es := ⟨s(p.1, q.1), he⟩
      have h0 := hvS e
      rcases Sym2.eq_iff.1 (hrepS_eq e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : (repS e).1 = p := Subtype.ext h1
        have e2 : (repS e).2 = q := Subtype.ext h2
        rwa [e1, e2] at h0
      · have e1 : (repS e).1 = q := Subtype.ext h1
        have e2 : (repS e).2 = p := Subtype.ext h2
        rw [e1, e2] at h0
        have hsym : inner ℝ (p.1 - q.1) (v p - v q) = inner ℝ (q.1 - p.1) (v q - v p) := by
          rw [← neg_sub q.1 p.1, ← neg_sub (v q) (v p), inner_neg_left, inner_neg_right, neg_neg]
        rw [hsym, h0]
    · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have he : s(p.1, q.1) ∈ Ec := mem_diamEdges_iff.2 ⟨p.2, q.2, hpq', hd⟩
      let e : Ec := ⟨s(p.1, q.1), he⟩
      have h0 := hvC e
      rcases Sym2.eq_iff.1 (hrepC_eq e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : (repC e).1 = p := Subtype.ext h1
        have e2 : (repC e).2 = q := Subtype.ext h2
        rwa [e1, e2] at h0
      · have e1 : (repC e).1 = q := Subtype.ext h1
        have e2 : (repC e).2 = p := Subtype.ext h2
        rw [e1, e2] at h0
        have hsym : inner ℝ (p.1 - q.1) (v p - v q) = inner ℝ (q.1 - p.1) (v q - v p) := by
          rw [← neg_sub q.1 p.1, ← neg_sub (v q) (v p), inner_neg_left, inner_neg_right, neg_neg]
        rw [hsym, h0]
  have hker_dim : Module.finrank ℝ (LinearMap.ker R) ≤ Ec.card + 2 :=
    (Submodule.finrank_mono hker_le).trans
      (finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top hn hh hA)
  have hrng_dim : Module.finrank ℝ (LinearMap.range R) ≤ Es.card + Ec.card := by
    have h1 := Submodule.finrank_le (LinearMap.range R)
    have h2 : Module.finrank ℝ ((Es → ℝ) × (Ec → ℝ)) = Es.card + Ec.card := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe]
    omega
  have hdom_dim : Module.finrank ℝ (A → Plane) = 2 * n := by
    rw [Module.finrank_pi_fintype, Fintype.sum_congr _ _ (fun _ => show Module.finrank ℝ Plane = 2 by
      simp [Plane])]
    simp [hA.1.1, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  omega

/-- **Asymptotic Average-Degree Corollary (`∀ n ≥ 3`, `h n < ⊤`):**
Every finite-multiplicity `n`-minimiser (`n ≥ 3`) has at least `2 * n - 2 * π * minDiam n - 2`
unordered unit-distance struts (average unit-degree `≥ 4 - O(n^{-1/2})`). -/
theorem two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n - 2 ≤ ((incidentUnitEdges A A).card : ℝ) := by
  have hmax : 2 * (n : ℝ) ≤ ((incidentUnitEdges A A).card : ℝ) + 2 * ((diamEdges A).card : ℝ) + 2 := by
    exact_mod_cast two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top (by omega) hh hA
  have hcab := card_diamEdges_le_pi_mul_minDiam hn hA
  linarith

end Erdos103
