/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.SharpOler
public import Erdos103.HullDefectScaling
public import Erdos103.CircularityAndWidthStability
public import Erdos103.SupportFourierAndConstantWidthObstruction
import Mathlib.Tactic

/-!
# Uniform `O(1)` Even-Harmonic Cap & Unified Barbier–Sobolev Defect Bounds (`EvenHarmonicCapAndBarbierSobolev`)

Self-contained `sorry`-free formalization (Cycle 27 Track 27-1D; zero edits to frozen modules,
zero `native_decide`; coupling Barbier 1860, Hurwitz 1902, Oler 1961, and Groemer 1996 — cf.
Maggi–Ponsiglione–Pratelli 2014 for general-dimension isodiametric stability):

1. `norm_supportFourier_even_le_const_of_isMinimiser`: Uniform `O(1)` cap on EVERY non-zero even
   support harmonic of an `n`-minimiser (`3 ≤ n`):
   `‖ĉ_P(2k)‖ ≤ (√3 / 2 - secondOrderDefect n) + √3 / (π * minDiam n)`.
2. `defect_le_sub_barbier_and_tsum_supportFourier`: Unconditional simultaneous Barbier-deficit
   and full Hurwitz–Blaschke Sobolev upper bound on the second-order diameter defect for every
   `A ∈ separatedSets n` (`3 ≤ n`).
3. `defect_le_sub_even_and_third_harmonic`: Clean simultaneous linear even-harmonic and quadratic
   third-harmonic defect penalty (`-(4 / π) * ‖ĉ_P(2k)‖ - 32 * ‖ĉ_P(3)‖^2 / D`).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

/-! ### 1. Private Perimeter Lower Bound (`2 * diam(A) ≤ polyPerim P`) -/

private lemma dist_cyclic_walk_le_sum {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) (i₀ : Fin m) :
    ∀ k : ℕ,
      dist (P.v i₀) (P.v (⟨(i₀.1 + k) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)) ≤
        ∑ r ∈ Finset.range k,
          dist (P.v ⟨(i₀.1 + r) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)
               (P.v (cyclicNext (by have := P.hm; omega)
                 ⟨(i₀.1 + r) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)) := by
  have hm0 : 0 < m := by have := P.hm; omega
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.mod_eq_of_lt i₀.2, Fin.eta, dist_self, Finset.range_zero,
      Finset.sum_empty, le_refl]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hnext : (⟨(i₀.1 + (k + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        cyclicNext hm0 ⟨(i₀.1 + k) % m, Nat.mod_lt _ hm0⟩ := by
      apply Fin.ext
      change (i₀.1 + (k + 1)) % m = ((i₀.1 + k) % m + 1) % m
      rw [← Nat.add_assoc, Nat.mod_add_mod]
    rw [hnext]
    have htri := dist_triangle (P.v i₀) (P.v ⟨(i₀.1 + k) % m, Nat.mod_lt _ hm0⟩)
      (P.v (cyclicNext hm0 ⟨(i₀.1 + k) % m, Nat.mod_lt _ hm0⟩))
    linarith

private lemma two_mul_dist_vertex_le_polyPerim {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) (i j : Fin m) :
    2 * dist (P.v i) (P.v j) ≤ polyPerim P := by
  have hm0 : 0 < m := by have := P.hm; omega
  let stepLen : Fin m → ℝ := fun r => dist (P.v r) (P.v (cyclicNext hm0 r))
  -- Re-index `polyPerim P` around starting index `i`.
  let rot : Fin m → Fin m := fun r => ⟨(i.1 + r.1) % m, Nat.mod_lt _ hm0⟩
  have hrot_bij : Function.Bijective rot := by
    refine (Fintype.bijective_iff_injective_and_card rot).2 ⟨?_, rfl⟩
    intro a b hab
    have hv : (i.1 + a.1) % m = (i.1 + b.1) % m := congrArg Fin.val hab
    apply Fin.ext
    have h1 : (i.1 + a.1) % m = if i.1 + a.1 < m then i.1 + a.1 else i.1 + a.1 - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.1 + b.1) % m = if i.1 + b.1 < m then i.1 + b.1 else i.1 + b.1 - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv
    split_ifs at hv <;> omega
  have hperim_rot : polyPerim P = ∑ r ∈ Finset.range m, stepLen ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩ := by
    have h1 : polyPerim P = ∑ r : Fin m, stepLen (rot r) := by
      change ∑ r : Fin m, stepLen r = ∑ r : Fin m, stepLen (rot r)
      exact (Fintype.sum_bijective rot hrot_bij _ _ (fun _ => rfl)).symm
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun r => stepLen ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩)]
  set d : ℕ := (j.1 + m - i.1) % m
  have hd_lt : d < m := Nat.mod_lt _ hm0
  have hid_eq : (⟨(i.1 + d) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [d]
    rw [Nat.add_mod_mod]
    have hsum : i.1 + (j.1 + m - i.1) = j.1 + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hwalk1 : dist (P.v i) (P.v j) ≤
      ∑ r ∈ Finset.range d, stepLen ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩ := by
    have h := dist_cyclic_walk_le_sum P i d
    rwa [hid_eq] at h
  have hwalk2 : dist (P.v j) (P.v i) ≤
      ∑ r ∈ Finset.range (m - d), stepLen ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ := by
    have h := dist_cyclic_walk_le_sum P j (m - d)
    have hji_eq : (⟨(j.1 + (m - d)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i := by
      apply Fin.ext
      have hjmod : (i.1 + d) % m = j.1 := congrArg Fin.val hid_eq
      have hsum : (j.1 + (m - d)) % m = (i.1 + d + (m - d)) % m := by
        rw [← hjmod, Nat.mod_add_mod]
      change (j.1 + (m - d)) % m = i.1
      rw [hsum]
      have hcancel : i.1 + d + (m - d) = i.1 + m := by omega
      rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rwa [hji_eq] at h
  have hwalk2_shift : ∑ r ∈ Finset.range (m - d), stepLen ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩ =
      ∑ r ∈ Finset.range (m - d), stepLen ⟨(i.1 + (d + r)) % m, Nat.mod_lt _ hm0⟩ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    apply Fin.ext
    change (j.1 + r) % m = (i.1 + (d + r)) % m
    have hjmod : (i.1 + d) % m = j.1 := congrArg Fin.val hid_eq
    rw [← hjmod, Nat.mod_add_mod, Nat.add_assoc]
  have hsplit : ∑ r ∈ Finset.range m, stepLen ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩ =
      (∑ r ∈ Finset.range d, stepLen ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩) +
      (∑ r ∈ Finset.range (m - d), stepLen ⟨(i.1 + (d + r)) % m, Nat.mod_lt _ hm0⟩) := by
    have hmd : d + (m - d) = m := Nat.add_sub_of_le hd_lt.le
    have hsr := Finset.sum_range_add (fun r => stepLen ⟨(i.1 + r) % m, Nat.mod_lt _ hm0⟩) d (m - d)
    rwa [hmd] at hsr
  rw [dist_comm] at hwalk2
  linarith [hperim_rot, hwalk1, hwalk2, hwalk2_shift, hsplit]

private lemma two_mul_diam_le_polyPerim {A : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    2 * Metric.diam (A : Set Plane) ≤ polyPerim P := by
  have hperim_nn : 0 ≤ polyPerim P := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hE_dist : ∀ u ∈ BezdekFodor8.extremePts A, ∀ v ∈ BezdekFodor8.extremePts A,
      dist u v ≤ polyPerim P / 2 := by
    intro u hu v hv
    obtain ⟨i, rfl⟩ := P.v_surj u hu
    obtain ⟨j, rfl⟩ := P.v_surj v hv
    linarith [two_mul_dist_vertex_le_polyPerim P i j]
  have hA_dist : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ polyPerim P / 2 := by
    intro x hx y hy
    have hsub_hull : (A : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
      rw [← BezdekFodor8.convexHull_extremePts A]
      exact subset_convexHull ℝ (A : Set Plane)
    have hball_E : ∀ u ∈ BezdekFodor8.extremePts A,
        convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ⊆
          Metric.closedBall u (polyPerim P / 2) := fun u hu =>
      convexHull_min (fun v hv => by
        rw [Metric.mem_closedBall, dist_comm]
        exact hE_dist u hu v hv) (convex_closedBall u _)
    have hx_ball : ∀ u ∈ BezdekFodor8.extremePts A, dist x u ≤ polyPerim P / 2 := fun u hu => by
      have := hball_E u hu (hsub_hull hx)
      rwa [Metric.mem_closedBall] at this
    have hy_ball : convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ⊆
        Metric.closedBall x (polyPerim P / 2) :=
      convexHull_min (fun u hu => by
        rw [Metric.mem_closedBall, dist_comm]
        exact hx_ball u hu) (convex_closedBall x _)
    have hy_mem := hy_ball (hsub_hull hy)
    rw [Metric.mem_closedBall, dist_comm] at hy_mem
    exact hy_mem
  have hdiam_le : Metric.diam (A : Set Plane) ≤ polyPerim P / 2 :=
    Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => hA_dist x hx y hy
  linarith

/-! ### 2. Public Theorems (`Track 27-1D`) -/

/-- **Uniform `O(1)` Even-Harmonic Cap on Diameter Minimisers (`∀ n ≥ 3`, `∀ k ≠ 0`):**
Chaining `two_mul_norm_supportFourier_even_le_barbier_deficit` with `barbier_perim_deficit_le_const`
gives `‖ĉ_P(2k)‖ ≤ (√3 / 2 - secondOrderDefect n) + √3 / (π * minDiam n)` independent of `k` and
uniformly `O(1)` in `D = minDiam n`. -/
theorem norm_supportFourier_even_le_const_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m)
    {k : ℤ} (hk : k ≠ 0) :
    ‖supportFourierCoeff P (2 * k)‖ ≤
      (Real.sqrt 3 / 2 - secondOrderDefect n) + Real.sqrt 3 / (Real.pi * minDiam n) := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiam_E : ∀ x ∈ BezdekFodor8.extremePts A, ∀ y ∈ BezdekFodor8.extremePts A,
      dist x y ≤ minDiam n := fun x hx y hy => by
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (BezdekFodor8.extremePts_subset A hx) (BezdekFodor8.extremePts_subset A hy)
  have heven := two_mul_norm_supportFourier_even_le_barbier_deficit P hD_pos.le hdiam_E hk
  have hbarb := (barbier_perim_deficit_le_const hn hA P).2
  have hmul : 2 * Real.pi * ‖supportFourierCoeff P (2 * k)‖ ≤
      Real.pi * minDiam n - polyPerim P := by
    have h1 := mul_le_mul_of_nonneg_left heven hpi_pos.le
    have h2 : Real.pi * (minDiam n - polyPerim P / Real.pi) = Real.pi * minDiam n - polyPerim P := by
      field_simp [hpi_ne]
    linarith
  have hcomb : 2 * Real.pi * ‖supportFourierCoeff P (2 * k)‖ ≤
      2 * Real.pi * ((Real.sqrt 3 / 2 - secondOrderDefect n) + Real.sqrt 3 / (Real.pi * minDiam n)) := by
    have hrhs : 2 * Real.pi * ((Real.sqrt 3 / 2 - secondOrderDefect n) + Real.sqrt 3 / (Real.pi * minDiam n)) =
        2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) + 2 * Real.sqrt 3 / minDiam n := by
      field_simp [hpi_ne, hD_pos.ne']
    linarith
  exact le_of_mul_le_mul_left hcomb (by positivity : 0 < 2 * Real.pi)

/-- **Unified Barbier-Deficit + Full Hurwitz–Blaschke Sobolev Defect Upper Bound (`∀ n ≥ 3`):**
For every `A ∈ separatedSets n` (`3 ≤ n`) with convex-hull polygon `P`, letting
`D := Metric.diam (A : Set Plane)` and `ΔB := D - polyPerim P / π`:
`√((2√3 / π) n) - D ≤ √3 / 2 - (1 - ΔB / (2 D)) ΔB - (4 / D) ∑' j, ((j+2)^2 - 1) ‖ĉ_P(j+2)‖^2 + √3 / (π D)`. -/
theorem defect_le_sub_barbier_and_tsum_supportFourier {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : A ∈ separatedSets n)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    let D := Metric.diam (A : Set Plane)
    let ΔB := D - polyPerim P / Real.pi
    Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D ≤
      Real.sqrt 3 / 2 - (1 - ΔB / (2 * D)) * ΔB -
        (4 / D) * (∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
          ‖supportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2) +
        Real.sqrt 3 / (Real.pi * D) := by
  intro D ΔB
  set c : ℝ := Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D
  set S : ℝ := ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
    ‖supportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2
  have hcard : A.card = n := hA.1
  have hsep : IsSeparated' 1 (A : Set Plane) := hA.2
  have hD_ge1 : 1 ≤ D := by
    have h1lt : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1lt
    have hd1 : (1 : ℝ) ≤ dist x y := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hx hy hxy
    exact hd1.trans (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hdiam_E : ∀ x ∈ BezdekFodor8.extremePts A, ∀ y ∈ BezdekFodor8.extremePts A,
      dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (BezdekFodor8.extremePts_subset A hx) (BezdekFodor8.extremePts_subset A hy)
  have hperim_le : polyPerim P ≤ Real.pi * D := polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  -- Exact Hurwitz–Blaschke area identity via `.tsum_eq`.
  have hhb_eq : S = (polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi) :=
    (hurwitz_blaschke_support_identity P).tsum_eq
  have harea_eq : polyArea P = polyPerim P ^ 2 / (4 * Real.pi) - 2 * Real.pi * S := by
    have h1 : 2 * Real.pi * S = polyPerim P ^ 2 / (4 * Real.pi) - polyArea P := by
      rw [hhb_eq]; field_simp [hpi_ne]
    linarith
  have hL_eq : polyPerim P = Real.pi * (D - ΔB) := by
    dsimp only [ΔB]; field_simp [hpi_ne]; ring
  have hL_sq : polyPerim P ^ 2 / (4 * Real.pi) =
      (Real.pi / 4) * D ^ 2 - (Real.pi / 2) * D * ΔB + (Real.pi / 4) * ΔB ^ 2 := by
    rw [hL_eq]; field_simp [hpi_ne]; ring
  -- Sharp Oler scaled by `√3 / 2`.
  have holer : (n : ℝ) ≤ (2 / Real.sqrt 3) * polyArea P + (1 / 2 : ℝ) * polyPerim P + 1 := by
    have h := SharpOler.card_le_sharp_oler hsep P
    rwa [hcard] at h
  have holer_scaled : (Real.sqrt 3 / 2) * (n : ℝ) ≤
      polyArea P + (Real.sqrt 3 / 4) * polyPerim P + Real.sqrt 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left holer (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
    have hsimp : (Real.sqrt 3 / 2) * ((2 / Real.sqrt 3) * polyArea P + (1 / 2 : ℝ) * polyPerim P + 1) =
        polyArea P + (Real.sqrt 3 / 4) * polyPerim P + Real.sqrt 3 / 2 := by
      field_simp [hrt3_pos.ne']; ring
    linarith
  have hperim_scaled : (Real.sqrt 3 / 4) * polyPerim P ≤ (Real.pi * Real.sqrt 3 / 4) * D := by
    have := mul_le_mul_of_nonneg_left hperim_le (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 4)
    linarith
  -- `(π / 4) D^2 + (π / 2) c D ≤ (π / 4) (D + c)^2 = (√3 / 2) n`.
  have hDc_sq : (Real.pi / 4) * (D + c) ^ 2 = (Real.sqrt 3 / 2) * (n : ℝ) := by
    have hsum : D + c = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by dsimp only [c]; ring
    rw [hsum, Real.sq_sqrt (by positivity)]
    field_simp [hpi_ne]; ring
  have hmain : (Real.pi / 4) * D ^ 2 + (Real.pi / 2) * c * D ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
    nlinarith [hDc_sq, sq_nonneg c, hpi_pos]
  have hcomb : (Real.pi / 2) * c * D ≤
      (Real.pi * Real.sqrt 3 / 4) * D - (Real.pi / 2) * D * ΔB + (Real.pi / 4) * ΔB ^ 2 -
        2 * Real.pi * S + Real.sqrt 3 / 2 := by
    linarith [hmain, holer_scaled, harea_eq, hL_sq, hperim_scaled]
  have hpiD_pos : 0 < (Real.pi / 2) * D := by positivity
  have hdiv : c ≤
      ((Real.pi * Real.sqrt 3 / 4) * D - (Real.pi / 2) * D * ΔB + (Real.pi / 4) * ΔB ^ 2 -
        2 * Real.pi * S + Real.sqrt 3 / 2) / ((Real.pi / 2) * D) := by
    rw [le_div_iff₀ hpiD_pos]; linarith
  have hrhs_eq :
      ((Real.pi * Real.sqrt 3 / 4) * D - (Real.pi / 2) * D * ΔB + (Real.pi / 4) * ΔB ^ 2 -
        2 * Real.pi * S + Real.sqrt 3 / 2) / ((Real.pi / 2) * D) =
      Real.sqrt 3 / 2 - (1 - ΔB / (2 * D)) * ΔB - (4 / D) * S + Real.sqrt 3 / (Real.pi * D) := by
    field_simp [hpi_ne, hD_pos.ne']; ring
  linarith

/-- **Simultaneous Linear Even-Harmonic & Quadratic Third-Harmonic Defect Penalty (`∀ n ≥ 3`, `∀ k ≠ 0`):**
`√((2√3 / π) n) - D ≤ √3 / 2 - (4 / π) * ‖ĉ_P(2k)‖ - 32 * ‖ĉ_P(3)‖^2 / D + √3 / (π * D)`. -/
theorem defect_le_sub_even_and_third_harmonic {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : A ∈ separatedSets n)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m)
    {k : ℤ} (hk : k ≠ 0) :
    let D := Metric.diam (A : Set Plane)
    Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D ≤
      Real.sqrt 3 / 2 - (4 / Real.pi) * ‖supportFourierCoeff P (2 * k)‖ -
        32 * ‖supportFourierCoeff P 3‖ ^ 2 / D +
        Real.sqrt 3 / (Real.pi * D) := by
  intro D
  set ΔB : ℝ := D - polyPerim P / Real.pi
  have hsep : IsSeparated' 1 (A : Set Plane) := hA.2
  have hcard : A.card = n := hA.1
  have hD_ge1 : 1 ≤ D := by
    have h1lt : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1lt
    have hd1 : (1 : ℝ) ≤ dist x y := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hx hy hxy
    exact hd1.trans (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hdiam_E : ∀ x ∈ BezdekFodor8.extremePts A, ∀ y ∈ BezdekFodor8.extremePts A,
      dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (BezdekFodor8.extremePts_subset A hx) (BezdekFodor8.extremePts_subset A hy)
  have hmaster := defect_le_sub_barbier_and_tsum_supportFourier hn hA P
  -- Bound the full Sobolev series from below by its `j = 1` (`m = 3`) term `8 * ‖ĉ_P(3)‖^2`.
  have hhb := hurwitz_blaschke_support_identity P
  have hterm3 : (8 : ℝ) * ‖supportFourierCoeff P 3‖ ^ 2 ≤
      ∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
        ‖supportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2 := by
    have hsingle := Summable.le_tsum hhb.summable (1 : ℕ) fun j _ => by
      have hge4 : (4 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
        nlinarith
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hcoeff : (((1 + 2 : ℕ) : ℝ) ^ 2 - 1) = 8 := by norm_num
    rwa [hcoeff] at hsingle
  have hsob_pen : 32 * ‖supportFourierCoeff P 3‖ ^ 2 / D ≤
      (4 / D) * (∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
        ‖supportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hterm3 (by positivity : (0 : ℝ) ≤ 4 / D)
    have hrew : (4 / D) * (8 * ‖supportFourierCoeff P 3‖ ^ 2) =
        32 * ‖supportFourierCoeff P 3‖ ^ 2 / D := by ring
    linarith
  -- Bound `(1 - ΔB / (2 D)) * ΔB ≥ (2 / π) * ΔB ≥ (4 / π) * ‖ĉ_P(2k)‖` via `2 D ≤ L ≤ π D`.
  have h2D_le_L : 2 * D ≤ polyPerim P := two_mul_diam_le_polyPerim P
  have hΔB_nn : 0 ≤ ΔB := by
    have hperim_le : polyPerim P ≤ Real.pi * D := polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
    dsimp only [ΔB]
    have : polyPerim P / Real.pi ≤ D := (div_le_iff₀ hpi_pos).2 (by linarith)
    linarith
  have hcoeff_ge : 2 / Real.pi ≤ 1 - ΔB / (2 * D) := by
    have hrew : 1 - ΔB / (2 * D) = 1 / 2 + polyPerim P / (2 * Real.pi * D) := by
      dsimp only [ΔB]; field_simp [hpi_ne, hD_pos.ne']; ring
    rw [hrew]
    have hL_div : 1 / Real.pi ≤ polyPerim P / (2 * Real.pi * D) := by
      rw [div_le_div_iff₀ hpi_pos (by positivity : 0 < 2 * Real.pi * D)]
      nlinarith [hpi_pos, h2D_le_L]
    have hhalf_ge : 1 / Real.pi ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpi_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsum : 1 / Real.pi + 1 / Real.pi = 2 / Real.pi := by ring
    linarith
  have heven : 2 * ‖supportFourierCoeff P (2 * k)‖ ≤ ΔB :=
    two_mul_norm_supportFourier_even_le_barbier_deficit P hD_pos.le hdiam_E hk
  have hbarb_pen : (4 / Real.pi) * ‖supportFourierCoeff P (2 * k)‖ ≤ (1 - ΔB / (2 * D)) * ΔB := by
    have h1 : (2 / Real.pi) * ΔB ≤ (1 - ΔB / (2 * D)) * ΔB :=
      mul_le_mul_of_nonneg_right hcoeff_ge hΔB_nn
    have h2 : (4 / Real.pi) * ‖supportFourierCoeff P (2 * k)‖ ≤ (2 / Real.pi) * ΔB := by
      have hm := mul_le_mul_of_nonneg_left heven (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      have heq : (4 / Real.pi) * ‖supportFourierCoeff P (2 * k)‖ =
          (2 / Real.pi) * (2 * ‖supportFourierCoeff P (2 * k)‖) := by ring
      linarith
    exact h2.trans h1
  linarith [hmaster, hsob_pen, hbarb_pen]

end Erdos103
