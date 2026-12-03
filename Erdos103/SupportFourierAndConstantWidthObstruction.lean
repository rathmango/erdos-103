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
public import Erdos103.SharpOffLatticeAndStability
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# Direct Single-Partition Hurwitz–Blaschke Support Fourier Identity & Constant-Width Obstructions (`SupportFourierAndConstantWidthObstruction`)

Self-contained `sorry`-free formalization (Cycle 26 Track 26-1A; zero edits to any frozen module;
formalizing classical support-function Fourier identities of Cauchy 1841, Barbier 1860,
Hurwitz 1902, Blaschke 1916, and Groemer 1996, Ch. 4, and coupling them with Oler's packing bound —
cf. Maggi–Ponsiglione–Pratelli 2014 for general-dimension isodiametric stability):

1. `supportFourierCoeff P k`: canonical `k`-th complex Fourier coefficient of `supportFun P` on `[0, 2π]`.
2. `integral_supportFun_eq_polyPerim`: exact Cauchy (1841) / Barbier (1860) perimeter identity
   (`∫_0^{2π} h_P = polyPerim P`) and `k = 0` Fourier mode `ĉ_P(0) = polyPerim P / (2π)`.
3. `hurwitz_blaschke_support_identity`: exact single-partition Hurwitz (1902) / Blaschke (1916)
   identity for ALL `k ≥ 2` (even & odd modes simultaneously, zero Steiner-centroid centering needed
   since `(±1)^2 - 1 = 0`):
   `HasSum (fun k : ℕ => ((k + 2 : ℝ)^2 - 1) * ‖ĉ_P(k + 2)‖^2) ((polyPerim P ^ 2 / (4π) - polyArea P) / (2π))`.
4. `tsum_supportFourier_sob_le_of_isMinimiser`: unconditional `H^1` support-Fourier Sobolev bound
   `∑' k, ((k + 2)^2 - 1) * ‖ĉ_P(k + 2)‖^2 ≤ (1/4)(√3/2 - c_n) D(n) + √3/(4π)` (`∀ n ≥ 3`).
5. `defect_le_sub_sq_third_harmonic`: unconditional proportional third-harmonic obstruction on EVERY
   unit-separated `n`-point set `A ∈ separatedSets n` (`∀ n ≥ 3`, valid even when `c(A) < 0`):
   `√(2√3/π * n) - D ≤ √3/2 - 32 * ‖ĉ_P(3)‖^2 / D + √3/(π D)`.
6. `norm_supportFourier_three_le_sqrt_diam`: `‖ĉ_P(3)‖^2 ≤ (√3/64) D(n) + √3/(32π)` (`∀ n ≥ 3`).
7. `two_mul_norm_supportFourier_even_le_barbier_deficit`: elementary classical `L^1` Barbier
   width-deficit bound on `D - widthFun P θ ≥ 0` (cf. Groemer 1996, Ch. 4):
   `2 * ‖ĉ_P(2k)‖ ≤ D - polyPerim P / π` (`∀ k ≠ 0`, exact constant `2`, `Complex.arg`-free).
-/

open scoped BigOperators Classical
open MeasureTheory Set Filter

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

/-! ### 0. Public Definition -/

/-- Canonical `k`-th complex Fourier coefficient (`k : ℤ`) of `supportFun P` on `[0, 2π]`:
`ĉ_P(k) = (1 / (2π)) ∫_0^{2π} exp(-i k θ) h_P(θ) dθ`. -/
noncomputable def supportFourierCoeff {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) (k : ℤ) : ℂ :=
  fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
    (fun θ : ℝ => (supportFun P θ : ℂ)) k

/-! ### 1. Private Geometry, Periodic Integral & Telescoping Helpers -/

private lemma inner_plane_sf (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma inner_uVec_sf (v : Plane) (θ : ℝ) :
    inner ℝ v (uVec θ) = v 0 * Real.cos θ + v 1 * Real.sin θ := by
  rw [inner_plane_sf]; simp [uVec]

private lemma inner_tVec_sf (v : Plane) (θ : ℝ) :
    inner ℝ v (tVec θ) = v 0 * (-Real.sin θ) + v 1 * Real.cos θ := by
  rw [inner_plane_sf]; simp [tVec]

private lemma norm_tVec_sf (θ : ℝ) : ‖tVec θ‖ = 1 := by
  have hsq : ‖tVec θ‖ ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq (tVec θ)
    rw [inner_plane_sf] at h
    have h0 : (tVec θ) 0 = -Real.sin θ := rfl
    have h1 : (tVec θ) 1 = Real.cos θ := rfl
    rw [h0, h1] at h
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (tVec θ)]

private lemma norm_uVec_sf (θ : ℝ) : ‖uVec θ‖ = 1 := by
  have hsq : ‖uVec θ‖ ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq (uVec θ)
    rw [inner_plane_sf] at h
    have h0 : (uVec θ) 0 = Real.cos θ := rfl
    have h1 : (uVec θ) 1 = Real.sin θ := rfl
    rw [h0, h1] at h
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (uVec θ)]

private lemma det2_tVec_eq_inner_uVec_sf (v : Plane) (θ : ℝ) :
    det2 v (tVec θ) = inner ℝ v (uVec θ) := by
  rw [inner_uVec_sf]
  simp only [det2, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma inner_tVec_uVec_sf (θ : ℝ) : inner ℝ (tVec θ) (uVec θ) = 0 := by
  rw [inner_plane_sf]; simp [tVec, uVec]; ring

private lemma inner_tVec_self_sf (θ : ℝ) : inner ℝ (tVec θ) (tVec θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_tVec_sf]; norm_num

private lemma continuous_inner_uVec_sf (v : Plane) :
    Continuous (fun θ : ℝ => inner ℝ v (uVec θ)) := by
  have h : (fun θ : ℝ => inner ℝ v (uVec θ)) = fun θ => v 0 * Real.cos θ + v 1 * Real.sin θ := by
    ext θ; exact inner_uVec_sf v θ
  rw [h]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

private lemma continuous_inner_tVec_sf (v : Plane) :
    Continuous (fun θ : ℝ => inner ℝ v (tVec θ)) := by
  have h : (fun θ : ℝ => inner ℝ v (tVec θ)) = fun θ => v 0 * (-Real.sin θ) + v 1 * Real.cos θ := by
    ext θ; exact inner_tVec_sf v θ
  rw [h]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)

private lemma integral_inner_uVec_sf (v : Plane) (a b : ℝ) :
    ∫ θ in a..b, inner ℝ v (uVec θ) = inner ℝ v (tVec a) - inner ℝ v (tVec b) := by
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun τ : ℝ => -inner ℝ v (tVec τ)) (inner ℝ v (uVec θ)) θ := fun θ _ => by
    have h := (hasDerivAt_inner_tVec v θ).neg
    rwa [neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_inner_uVec_sf v).intervalIntegrable a b)]
  ring

private lemma intervalIntegrable_chain_sf {r : ℕ} (β : Fin (r + 1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin r, IntervalIntegrable f volume (β k.castSucc) (β k.succ)) :
    IntervalIntegrable f volume (β 0) (β (Fin.last r)) := by
  induction r with
  | zero =>
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0]
  | succ n ih =>
    have hstep : ∀ k : Fin n, k.castSucc.succ = k.succ.castSucc := fun k => Fin.ext rfl
    have hprev := ih (fun i => β i.castSucc) (fun k => by
      have hk := hf k.castSucc
      rwa [hstep k] at hk)
    exact hprev.trans (hf (Fin.last n))

private lemma sum_integral_fin_sf {r : ℕ} (β : Fin (r + 1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin r, IntervalIntegrable f volume (β k.castSucc) (β k.succ)) :
    ∑ k : Fin r, ∫ θ in β k.castSucc..β k.succ, f θ = ∫ θ in β 0..β (Fin.last r), f θ := by
  induction r with
  | zero =>
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, Finset.univ_eq_empty, Finset.sum_empty, intervalIntegral.integral_same]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun i => Fin.ext rfl
    simp_rw [hstep]
    have hprev := ih (fun i => β i.castSucc) (fun k => by
      have hk := hf k.castSucc
      rwa [hstep k] at hk)
    have hcast0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [hprev, hcast0]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chain_sf (fun i => β i.castSucc) f (fun k => by
        have hk := hf k.castSucc
        rwa [hstep k] at hk))
      (hf (Fin.last n))

private lemma cyclic_sum_shift_sf {m : ℕ} (hm0 : 0 < m) (g : Fin m → ℝ) :
    ∑ i : Fin m, g (cyclicNext hm0 i) = ∑ i : Fin m, g i := by
  refine Finset.sum_bij (fun i _ => cyclicNext hm0 i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ heq
    have hi := i.2; have hj := j.2
    have hmod : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val heq
    apply Fin.ext
    by_cases hi1 : i.1 + 1 < m
    · by_cases hj1 : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
      · have hj_eq : j.1 + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hmod; omega
    · have hi_eq : i.1 + 1 = m := by omega
      by_cases hj1 : j.1 + 1 < m
      · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
      · have hj_eq : j.1 + 1 = m := by omega
        omega
  · intro j _
    by_cases hj0 : j.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [cyclicNext, show m - 1 + 1 = m by omega, hj0]
    · refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [cyclicNext, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]

private lemma fourierCoeffOn_shift_eq_sf {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) {a b : ℝ} (hab : a < b) (hba : b - a = 2 * Real.pi) (k : ℤ) :
    fourierCoeffOn hab (fun θ : ℝ => (supportFun P θ : ℂ)) k = supportFourierCoeff P k := by
  unfold supportFourierCoeff
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  have hsub2 : (2 * Real.pi) - 0 = 2 * Real.pi := by ring
  rw [hba, hsub2]
  congr 1
  have hper : Function.Periodic
      (fun θ : ℝ => fourier (-k) (θ : AddCircle (2 * Real.pi)) • (supportFun P θ : ℂ))
      (2 * Real.pi) := by
    intro θ
    dsimp only
    have hf : ((θ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)) := by
      simp
    rw [hf, supportFun_add_two_pi]
  have hb_eq : b = a + 2 * Real.pi := by linarith
  rw [hb_eq]
  simpa [zero_add] using hper.intervalIntegral_add_eq a 0

private lemma norm_supportFourierCoeff_neg {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) (k : ℤ) :
    ‖supportFourierCoeff P (-k)‖ = ‖supportFourierCoeff P k‖ := by
  unfold supportFourierCoeff
  have hconj : (starRingEnd ℂ) (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
      (fun θ : ℝ => (supportFun P θ : ℂ)) k) =
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
      (fun θ : ℝ => (supportFun P θ : ℂ)) (-k) := by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    have hsub : (2 * Real.pi : ℝ) - 0 = 2 * Real.pi := by ring
    rw [hsub, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    have hcont_f : Continuous (fun θ : ℝ => fourier (-k) (θ : AddCircle (2 * Real.pi)) • (supportFun P θ : ℂ)) :=
      ((fourier (-k)).continuous.comp (continuous_quotient_mk' : Continuous (fun θ : ℝ => (θ : AddCircle (2 * Real.pi))))).smul
        (Complex.continuous_ofReal.comp (continuous_supportFun P))
    have hconj_int : (starRingEnd ℂ) (∫ θ in (0 : ℝ)..(2 * Real.pi),
        fourier (-k) (θ : AddCircle (2 * Real.pi)) • (supportFun P θ : ℂ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ) (fourier (-k) (θ : AddCircle (2 * Real.pi)) • (supportFun P θ : ℂ)) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hcont_f.intervalIntegrable _ _)).symm
    rw [hconj_int]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, fourier_coe_apply, fourier_coe_apply]
    have harg : (starRingEnd ℂ) (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑θ / ↑(2 * Real.pi))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(- -k) * ↑θ / ↑(2 * Real.pi)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Int.cast_neg, map_neg, map_intCast, neg_neg]
      ring
    rw [harg]
  have hn := congrArg norm hconj
  rw [Complex.norm_conj] at hn
  exact hn.symm

/-! ### 2. Cauchy Perimeter Identity (`k = 0` Support Mode) -/

/-- **Cauchy Perimeter Identity (`k = 0` Support Mode):**
`∫_0^{2π} supportFun P θ dθ = polyPerim P` and `supportFourierCoeff P 0 = polyPerim P / (2π)`. -/
theorem integral_supportFun_eq_polyPerim {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun P θ) = polyPerim P ∧
      supportFourierCoeff P 0 = ((polyPerim P / (2 * Real.pi) : ℝ) : ℂ) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
  have hper_h : Function.Periodic (supportFun P) (2 * Real.pi) := supportFun_add_two_pi P
  have hint_shift : (∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun P θ) =
      ∫ θ in α 0..α (Fin.last m), supportFun P θ := by
    rw [hα_wrap]
    simpa [zero_add] using (hper_h.intervalIntegral_add_eq (α 0) 0).symm
  have hsum_int : ∫ θ in α 0..α (Fin.last m), supportFun P θ =
      ∑ i : Fin m, ∫ θ in α i.castSucc..α i.succ, supportFun P θ :=
    (sum_integral_fin_sf α (supportFun P) (fun i => (continuous_supportFun P).intervalIntegrable _ _)).symm
  have harc : ∀ i : Fin m,
      ∫ θ in α i.castSucc..α i.succ, supportFun P θ =
        inner ℝ (P.v (cyclicNext hm0 i)) (tVec (α i.castSucc)) -
        inner ℝ (P.v (cyclicNext hm0 i)) (tVec (α i.succ)) := by
    intro i
    have hle : α i.castSucc ≤ α i.succ := hα_strict.monotone (Fin.castSucc_le_succ i)
    have heq : ∫ θ in α i.castSucc..α i.succ, supportFun P θ =
        ∫ θ in α i.castSucc..α i.succ, inner ℝ (P.v (cyclicNext hm0 i)) (uVec θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le hle] at hθ
      exact supportFun_eq_on_arc P hα_step hα_strict hα_wrap ht_edge i hθ.1 hθ.2
    rw [heq, integral_inner_uVec_sf]
  have hα_next : ∀ i : Fin m, tVec (α i.succ) = tVec (α (cyclicNext hm0 i).castSucc) := by
    intro i
    by_cases hi : i.1 + 1 < m
    · congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hi]
    · have him : i.1 + 1 = m := by omega
      have h1 : i.succ = Fin.last m := Fin.ext (by simp [him])
      have h2 : (cyclicNext hm0 i).castSucc = 0 := Fin.ext (by simp [cyclicNext, him])
      rw [h1, h2, hα_wrap, tVec_add_two_pi]
  have hperim_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun P θ) = polyPerim P := by
    rw [hint_shift, hsum_int]
    simp_rw [harc, Finset.sum_sub_distrib, hα_next]
    have hshift := cyclic_sum_shift_sf hm0 (fun j : Fin m => inner ℝ (P.v j) (tVec (α j.castSucc)))
    rw [hshift, ← Finset.sum_sub_distrib]
    unfold polyPerim
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_sub_left, ht_edge i, real_inner_smul_left, inner_tVec_self_sf, mul_one]
  refine ⟨hperim_eq, ?_⟩
  unfold supportFourierCoeff
  rw [fourierCoeffOn_eq_integral]
  have hsub : (2 * Real.pi : ℝ) - 0 = 2 * Real.pi := by ring
  rw [hsub]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal, hperim_eq, Complex.real_smul]
  push_cast
  ring

/-! ### 3. Direct Single-Partition Hurwitz–Blaschke Identity (`∀ k ≥ 2`) -/

/-- **Direct Single-Partition Hurwitz–Blaschke Identity (`∀ k ≥ 2`, Even & Odd Modes Simultaneously):**
For every convex polygon `P : CyclicPoly E m`,
`polyPerim P ^ 2 / (4 * π) - polyArea P = 2 * π * ∑'_{k : ℕ} (((k + 2 : ℕ) : ℝ)^2 - 1) * ‖ĉ_P(k + 2)‖^2`. -/
theorem hurwitz_blaschke_support_identity {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) :
    HasSum
      (fun k : ℕ => (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P ((k + 2 : ℕ) : ℤ)‖ ^ 2)
      ((polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi)) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
  let a : ℝ := α 0
  let b : ℝ := α (Fin.last m)
  have hba : b - a = 2 * Real.pi := by dsimp only [a, b]; rw [hα_wrap]; ring
  have hab : a < b := by linarith [Real.pi_pos]
  -- Define right-continuous derivative `h'` piecewise on `[α_i, α_{i+1})`.
  let h' : ℝ → ℝ := fun θ =>
    ∑ i : Fin m, Set.indicator (Set.Ico (α i.castSucc) (α i.succ))
      (fun τ => inner ℝ (P.v (cyclicNext hm0 i)) (tVec τ)) θ
  have hh'_eq_on : ∀ (i : Fin m) {θ : ℝ}, θ ∈ Set.Ico (α i.castSucc) (α i.succ) →
      h' θ = inner ℝ (P.v (cyclicNext hm0 i)) (tVec θ) := by
    intro i θ hθ
    dsimp only [h']
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hθ _
    · intro j _ hji
      apply Set.indicator_of_notMem
      intro hj
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hle : α j.succ ≤ α i.castSucc :=
          hα_strict.monotone (show j.1 + 1 ≤ i.1 by exact Fin.lt_def.1 hlt)
        linarith [hθ.1, hj.2]
      · have hle : α i.succ ≤ α j.castSucc :=
          hα_strict.monotone (show i.1 + 1 ≤ j.1 by exact Fin.lt_def.1 hgt)
        linarith [hθ.2, hj.1]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hex_arc : ∀ {x : ℝ}, a ≤ x → x < b → ∃ i : Fin m, x ∈ Set.Ico (α i.castSucc) (α i.succ) := by
    intro x hax hxb
    have haux : ∀ n : ℕ, (hn : n ≤ m) → α 0 ≤ x → x < α ⟨n, by omega⟩ →
        ∃ i : Fin m, i.1 < n ∧ x ∈ Set.Ico (α i.castSucc) (α i.succ) := by
      intro n
      induction n with
      | zero => intro _ h1 h2; exact (not_lt_of_ge h1 h2).elim
      | succ n ih =>
        intro hn h1 h2
        by_cases hlt : x < α ⟨n, by omega⟩
        · obtain ⟨i, hin, himem⟩ := ih (by omega) h1 hlt
          exact ⟨i, by omega, himem⟩
        · push Not at hlt
          exact ⟨⟨n, by omega⟩, by dsimp; omega, hlt, h2⟩
    have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    obtain ⟨i, _, himem⟩ := haux m le_rfl hax (by rwa [hlast])
    exact ⟨i, himem⟩
  have hh'_hasDeriv_right : ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (supportFun P) (h' x) (Set.Ioi x) x := by
    intro x hx
    obtain ⟨i, hi⟩ := hex_arc hx.1.le hx.2
    rw [hh'_eq_on i hi]
    have hbase : HasDerivWithinAt (fun τ => inner ℝ (P.v (cyclicNext hm0 i)) (uVec τ))
        (inner ℝ (P.v (cyclicNext hm0 i)) (tVec x)) (Set.Ioi x) x :=
      (hasDerivAt_inner_uVec (P.v (cyclicNext hm0 i)) x).hasDerivWithinAt
    refine hbase.congr_of_eventuallyEq ?_
      (supportFun_eq_on_arc P hα_step hα_strict hα_wrap ht_edge i hi.1 hi.2.le)
    filter_upwards [Ioo_mem_nhdsGT hi.2] with τ hτ
    exact supportFun_eq_on_arc P hα_step hα_strict hα_wrap ht_edge i (hi.1.trans hτ.1.le) hτ.2.le
  -- Measurability & boundedness of `h'`
  have hh'_meas : Measurable h' := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (continuous_inner_tVec_sf (P.v (cyclicNext hm0 i))).measurable.indicator measurableSet_Ico
  set B_h' : ℝ := ∑ i : Fin m, ‖P.v (cyclicNext hm0 i)‖
  have hh'_bound : ∀ x : ℝ, ‖h' x‖ ≤ B_h' := fun x => by
    calc ‖h' x‖
        ≤ ∑ i : Fin m, ‖Set.indicator (Set.Ico (α i.castSucc) (α i.succ))
            (fun y => inner ℝ (P.v (cyclicNext hm0 i)) (tVec y)) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ‖P.v (cyclicNext hm0 i)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hx : x ∈ Set.Ico (α i.castSucc) (α i.succ)
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
          calc |inner ℝ (P.v (cyclicNext hm0 i)) (tVec x)|
              ≤ ‖P.v (cyclicNext hm0 i)‖ * ‖tVec x‖ := abs_real_inner_le_norm _ _
            _ = ‖P.v (cyclicNext hm0 i)‖ := by rw [norm_tVec_sf, mul_one]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  have hh'_int : ∀ u v : ℝ, IntervalIntegrable h' volume u v := fun u v => by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hh'_meas.aestronglyMeasurable B_h'
      (ae_of_all _ hh'_bound)
  have hh'_sq_int : ∀ u v : ℝ, IntervalIntegrable (fun x => h' x ^ 2) volume u v := fun u v => by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hh'_meas.pow_const 2).aestronglyMeasurable (B_h' ^ 2)
      (ae_of_all _ fun x => ?_)
    have hb : |h' x| ≤ B_h' := by simpa [Real.norm_eq_abs] using hh'_bound x
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  -- Complex lifts `hC`, `h'C`
  let hC : ℝ → ℂ := fun x => (supportFun P x : ℂ)
  let h'C : ℝ → ℂ := fun x => (h' x : ℂ)
  have hhC_cont : Continuous hC := Complex.continuous_ofReal.comp (continuous_supportFun P)
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hhC_L2 : MemLp hC 2 (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨M_hC, hM_hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hhC_cont.continuousOn (s := Set.Icc a b))
    exact MemLp.of_bound hhC_cont.aestronglyMeasurable M_hC
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hM_hC x (Set.Ioc_subset_Icc_self hx))
  have hh'C_L2 : MemLp h'C 2 (volume.restrict (Set.Ioc a b)) := by
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hh'_meas).aestronglyMeasurable B_h'
      (ae_of_all _ fun x => ?_)
    simpa [h'C, Complex.norm_real] using hh'_bound x
  have hh'C_int : IntervalIntegrable h'C volume a b := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (Complex.continuous_ofReal.measurable.comp hh'_meas).aestronglyMeasurable B_h'
      (ae_of_all _ fun x => ?_)
    simpa [h'C, Complex.norm_real] using hh'_bound x
  have hhC_hasDeriv : ∀ x ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt hC (h'C x) (Set.Ioi x) x := fun x hx => by
    rw [min_eq_left hab.le, max_eq_right hab.le] at hx
    exact (hh'_hasDeriv_right x hx).ofReal_comp
  -- `fourierCoeffOn hab h'C 0 = 0` via telescoping `∫ h' = h(b) - h(a) = 0`.
  have hh'_zero_int : ∫ x in a..b, h' x = 0 := by
    rw [← sum_integral_fin_sf α h' (fun i => hh'_int _ _)]
    have harc_h' : ∀ i : Fin m,
        ∫ x in α i.castSucc..α i.succ, h' x = supportFun P (α i.succ) - supportFun P (α i.castSucc) := by
      intro i
      have hle : α i.castSucc ≤ α i.succ := hα_strict.monotone (Fin.castSucc_le_succ i)
      have heq : ∫ x in α i.castSucc..α i.succ, h' x =
          ∫ x in α i.castSucc..α i.succ, inner ℝ (P.v (cyclicNext hm0 i)) (tVec x) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ x ∂volume, x ≠ α i.succ := by rw [ae_iff]; simp
        filter_upwards [hae] with x hxne hxmem
        rw [Set.uIoc_of_le hle] at hxmem
        exact hh'_eq_on i ⟨hxmem.1.le, lt_of_le_of_ne hxmem.2 hxne⟩
      rw [heq]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := α i.castSucc) (b := α i.succ)
        (fun τ _ => hasDerivAt_inner_uVec (P.v (cyclicNext hm0 i)) τ)
        ((continuous_inner_tVec_sf (P.v (cyclicNext hm0 i))).intervalIntegrable _ _)
      rw [hftc,
        ← supportFun_eq_on_arc P hα_step hα_strict hα_wrap ht_edge i hle le_rfl,
        ← supportFun_eq_on_arc P hα_step hα_strict hα_wrap ht_edge i le_rfl hle]
    simp_rw [harc_h']
    have htel : ∀ r : ℕ, ∀ (β : Fin (r + 1) → ℝ),
        ∑ i : Fin r, (supportFun P (β i.succ) - supportFun P (β i.castSucc)) =
          supportFun P (β (Fin.last r)) - supportFun P (β 0) := by
      intro r
      induction r with
      | zero => intro β; simp [show (Fin.last 0 : Fin 1) = 0 from rfl]
      | succ n ih =>
        intro β
        rw [Fin.sum_univ_castSucc]
        have hstep : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun i => Fin.ext rfl
        simp_rw [hstep]
        rw [ih (fun i => β i.castSucc)]
        have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
        have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [h0, hlast_succ]; ring
    rw [htel m α, hα_wrap, supportFun_add_two_pi, sub_self]
  have hfcoeff_h'_0 : fourierCoeffOn hab h'C 0 = 0 := by
    rw [fourierCoeffOn_eq_integral, hba]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_ofReal, hh'_zero_int]
    simp
  -- Fourier derivative relation for ALL `n : ℤ` (`‖ĉ'(n)‖² = n² * ‖ĉ(n)‖²`)
  have hfcoeff_deriv : ∀ n : ℤ,
      ‖fourierCoeffOn hab h'C n‖ ^ 2 = (n : ℝ) ^ 2 * ‖fourierCoeffOn hab hC n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; rw [hfcoeff_h'_0]; simp
    · have hrel := fourierCoeffOn_of_hasDeriv_right hab hn hhC_cont.continuousOn hhC_hasDeriv hh'C_int
      have hper : hC b - hC a = 0 := by
        dsimp only [hC, a, b]; rw [hα_wrap, supportFun_add_two_pi, sub_self]
      have hbaC : (b : ℂ) - (a : ℂ) = 2 * (Real.pi : ℂ) := by
        have : ((b - a : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := congrArg Complex.ofReal hba
        push_cast at this; exact this
      rw [hper, mul_zero, zero_sub, hbaC] at hrel
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
      have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      have hmul_eq : (Complex.I * (n : ℂ)) * fourierCoeffOn hab hC n = fourierCoeffOn hab h'C n := by
        rw [hrel]; field_simp [hpi_ne, hn_ne, hI_ne]
      rw [← hmul_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  -- Exact Minkowski area identity `∫_a^b (h² - h'²) = 2 * polyArea P`.
  have hmink : ∫ x in a..b, (supportFun P x ^ 2 - h' x ^ 2) = 2 * polyArea P := by
    have hcont_hsq : Continuous (fun x => supportFun P x ^ 2) := (continuous_supportFun P).pow 2
    rw [← sum_integral_fin_sf α (fun x => supportFun P x ^ 2 - h' x ^ 2)
      (fun i => (hcont_hsq.intervalIntegrable _ _).sub (hh'_sq_int _ _))]
    have harc_sq : ∀ i : Fin m,
        ∫ x in α i.castSucc..α i.succ, (supportFun P x ^ 2 - h' x ^ 2) =
          inner ℝ (P.v (cyclicNext hm0 i)) (uVec (α i.castSucc)) *
            inner ℝ (P.v (cyclicNext hm0 i)) (tVec (α i.castSucc)) -
          inner ℝ (P.v (cyclicNext hm0 i)) (uVec (α i.succ)) *
            inner ℝ (P.v (cyclicNext hm0 i)) (tVec (α i.succ)) := by
      intro i
      have hle : α i.castSucc ≤ α i.succ := hα_strict.monotone (Fin.castSucc_le_succ i)
      have heq : ∫ x in α i.castSucc..α i.succ, (supportFun P x ^ 2 - h' x ^ 2) =
          ∫ x in α i.castSucc..α i.succ,
            (inner ℝ (P.v (cyclicNext hm0 i)) (uVec x) ^ 2 -
              inner ℝ (P.v (cyclicNext hm0 i)) (tVec x) ^ 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ x ∂volume, x ≠ α i.succ := by rw [ae_iff]; simp
        filter_upwards [hae] with x hxne hxmem
        rw [Set.uIoc_of_le hle] at hxmem
        rw [supportFun_eq_on_arc P hα_step hα_strict hα_wrap ht_edge i hxmem.1.le hxmem.2,
          hh'_eq_on i ⟨hxmem.1.le, lt_of_le_of_ne hxmem.2 hxne⟩]
      rw [heq, integral_inner_uVec_sq_sub_tVec_sq]
    have hα_next_u : ∀ i : Fin m, uVec (α i.succ) = uVec (α (cyclicNext hm0 i).castSucc) := by
      intro i
      by_cases hi : i.1 + 1 < m
      · congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hi]
      · have him : i.1 + 1 = m := by omega
        have h1 : i.succ = Fin.last m := Fin.ext (by simp [him])
        have h2 : (cyclicNext hm0 i).castSucc = 0 := Fin.ext (by simp [cyclicNext, him])
        rw [h1, h2, hα_wrap, uVec_add_two_pi]
    have hα_next_t : ∀ i : Fin m, tVec (α i.succ) = tVec (α (cyclicNext hm0 i).castSucc) := by
      intro i
      by_cases hi : i.1 + 1 < m
      · congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hi]
      · have him : i.1 + 1 = m := by omega
        have h1 : i.succ = Fin.last m := Fin.ext (by simp [him])
        have h2 : (cyclicNext hm0 i).castSucc = 0 := Fin.ext (by simp [cyclicNext, him])
        rw [h1, h2, hα_wrap, tVec_add_two_pi]
    simp_rw [harc_sq, Finset.sum_sub_distrib, hα_next_u, hα_next_t]
    have hshift := cyclic_sum_shift_sf hm0
      (fun j : Fin m => inner ℝ (P.v j) (uVec (α j.castSucc)) * inner ℝ (P.v j) (tVec (α j.castSucc)))
    rw [hshift, ← Finset.sum_sub_distrib, two_mul_polyArea_eq_shoelace P]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsame_u : inner ℝ (P.v (cyclicNext hm0 i)) (uVec (α i.castSucc)) =
        inner ℝ (P.v i) (uVec (α i.castSucc)) := by
      have hdiff : inner ℝ (P.v (cyclicNext hm0 i) - P.v i) (uVec (α i.castSucc)) = 0 := by
        rw [ht_edge i, real_inner_smul_left, inner_tVec_uVec_sf, mul_zero]
      rw [inner_sub_left] at hdiff; linarith
    have hdiff_t : inner ℝ (P.v (cyclicNext hm0 i)) (tVec (α i.castSucc)) -
        inner ℝ (P.v i) (tVec (α i.castSucc)) = dist (P.v i) (P.v (cyclicNext hm0 i)) := by
      rw [← inner_sub_left, ht_edge i, real_inner_smul_left, inner_tVec_self_sf, mul_one]
    have hdet_eq : det2 (P.v i) (P.v (cyclicNext hm0 i)) =
        dist (P.v i) (P.v (cyclicNext hm0 i)) * inner ℝ (P.v i) (uVec (α i.castSucc)) := by
      have h1 : P.v (cyclicNext hm0 i) = P.v i + (P.v (cyclicNext hm0 i) - P.v i) := by abel
      conv_lhs => rw [h1, det2_add_right, det2_self, zero_add, ht_edge i, det2_smul_right]
      rw [det2_tVec_eq_inner_uVec_sf]
    rw [hsame_u, ← mul_sub, hdiff_t, hdet_eq]; ring
  -- Combine Parseval for `h'C` and `hC`: `HasSum (fun n : ℤ => (n² - 1) ‖ĉ(n)‖²) (-polyArea P / π)`
  have hsum_h := hasSum_sq_fourierCoeffOn hab hhC_L2
  have hsum_h' := hasSum_sq_fourierCoeffOn hab hh'C_L2
  have hsub_Z : HasSum (fun n : ℤ => ((n : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P n‖ ^ 2)
      (-(polyArea P / Real.pi)) := by
    have hsub0 := hsum_h'.sub hsum_h
    have hfn_eq : (fun n : ℤ => ‖fourierCoeffOn hab h'C n‖ ^ 2 - ‖fourierCoeffOn hab hC n‖ ^ 2) =
        fun n : ℤ => ((n : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P n‖ ^ 2 := by
      ext n
      rw [hfcoeff_deriv n, fourierCoeffOn_shift_eq_sf P hab hba n]
      ring
    have hrhs_eq : ((b - a)⁻¹ • ∫ x in a..b, ‖h'C x‖ ^ 2) - ((b - a)⁻¹ • ∫ x in a..b, ‖hC x‖ ^ 2) =
        -(polyArea P / Real.pi) := by
      have h1 : (fun x => ‖h'C x‖ ^ 2) = fun x => h' x ^ 2 := by
        ext x; simp [h'C, Complex.norm_real, sq_abs]
      have h2 : (fun x => ‖hC x‖ ^ 2) = fun x => supportFun P x ^ 2 := by
        ext x; simp [hC, Complex.norm_real, sq_abs]
      have hhsq_int : IntervalIntegrable (fun x => supportFun P x ^ 2) volume a b :=
        ((continuous_supportFun P).pow 2).intervalIntegrable a b
      rw [h1, h2, hba, smul_eq_mul, smul_eq_mul, ← mul_sub,
        ← intervalIntegral.integral_sub (hh'_sq_int a b) hhsq_int]
      have hneg : ∫ x in a..b, (h' x ^ 2 - supportFun P x ^ 2) = -(2 * polyArea P) := by
        have hrew : (fun x => h' x ^ 2 - supportFun P x ^ 2) = fun x => -(supportFun P x ^ 2 - h' x ^ 2) := by
          ext x; ring
        rw [hrew, intervalIntegral.integral_neg, hmink]
      rw [hneg]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
    rw [hfn_eq, hrhs_eq] at hsub0
    exact hsub0
  -- Split `ℤ` into `{0}` and `±(k+2)` (`±1` vanish identically since `(±1)^2 - 1 = 0`!).
  set fZ : ℤ → ℝ := fun n => ((n : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P n‖ ^ 2
  have hfZ_even : ∀ n : ℤ, fZ (-n) = fZ n := fun n => by
    dsimp only [fZ]; rw [norm_supportFourierCoeff_neg, Int.cast_neg, neg_sq]
  have hfZ_pm1 : fZ 1 = 0 ∧ fZ (-1) = 0 := by
    dsimp only [fZ]; constructor <;> norm_num
  have hfZ_0 : fZ 0 = -(polyPerim P ^ 2 / (4 * Real.pi ^ 2)) := by
    dsimp only [fZ]
    rw [(integral_supportFun_eq_polyPerim P).2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]; ring
  have hsum_nat : HasSum (fun k : ℕ => fZ ((k + 2 : ℕ) : ℤ))
      ((polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi)) := by
    -- Pull `n = 0` out of `hsub_Z`, then fold `n = +(k+2)` and `n = -(k+2)` using `hasSum_int_iff_hasSum_nat_and_neg`.
    have hsumm : Summable fZ := hsub_Z.summable
    have hsum_pos : Summable (fun n : ℕ => fZ (n : ℤ)) :=
      hsumm.comp_injective Int.ofNat_injective
    have hsum_pos2 : Summable (fun k : ℕ => fZ ((k + 2 : ℕ) : ℤ)) :=
      hsum_pos.comp_injective (fun a b h => by omega)
    -- Show `∑' n : ℤ, fZ n = fZ 0 + 2 * ∑' k : ℕ, fZ (k + 2)`.
    have htsum_Z : ∑' n : ℤ, fZ n = fZ 0 + 2 * ∑' k : ℕ, fZ ((k + 2 : ℕ) : ℤ) := by
      have hsplit1 : ∑' n : ℤ, fZ n = fZ 0 + ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ) +
          ∑' n : ℕ, fZ (-((n : ℤ) + 1)) := by
        have hpos1 : Summable (fun n : ℕ => fZ ((n + 1 : ℕ) : ℤ)) :=
          hsum_pos.comp_injective (fun a b h => by omega)
        have hneg_fn : (fun n : ℕ => fZ (-((n : ℤ) + 1))) = fun n : ℕ => fZ ((n + 1 : ℕ) : ℤ) := by
          ext n; rw [hfZ_even]; push_cast; rfl
        have hneg1 : Summable (fun n : ℕ => fZ (-((n : ℤ) + 1))) := by
          rw [hneg_fn]; exact hpos1
        have heq_pos : ∑' n : ℕ, fZ ((n : ℤ)) = fZ 0 + ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ) := by
          rw [hsum_pos.tsum_eq_zero_add]; rfl
        have hZ_split := tsum_of_nat_of_neg_add_one hsum_pos hneg1
        rw [hZ_split, heq_pos]
      have hneg_eq : ∑' n : ℕ, fZ (-((n : ℤ) + 1)) = ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ) := by
        congr 1; ext n; rw [hfZ_even]; push_cast; rfl
      have hpos1 : Summable (fun n : ℕ => fZ ((n + 1 : ℕ) : ℤ)) :=
        hsum_pos.comp_injective (fun a b h => by omega)
      have hdrop1 : ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ) = ∑' k : ℕ, fZ ((k + 2 : ℕ) : ℤ) := by
        rw [hpos1.tsum_eq_zero_add]
        simp only [zero_add, Nat.cast_one, hfZ_pm1.1]
      rw [hsplit1, hneg_eq, hdrop1]; ring
    have htsum_val : ∑' n : ℤ, fZ n = -(polyArea P / Real.pi) := hsub_Z.tsum_eq
    have htarget : ∑' k : ℕ, fZ ((k + 2 : ℕ) : ℤ) =
        (polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1 : fZ 0 + 2 * ∑' k : ℕ, fZ ((k + 2 : ℕ) : ℤ) = -(polyArea P / Real.pi) := by
        rw [← htsum_Z, htsum_val]
      rw [hfZ_0] at h1
      have h2 : 2 * ∑' k : ℕ, fZ ((k + 2 : ℕ) : ℤ) =
          polyPerim P ^ 2 / (4 * Real.pi ^ 2) - polyArea P / Real.pi := by linarith
      have h3 : (polyPerim P ^ 2 / (4 * Real.pi ^ 2) - polyArea P / Real.pi) / 2 =
          (polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi) := by
        field_simp [hpi_ne]
      linarith
    rw [← htarget]
    exact hsum_pos2.hasSum
  exact hsum_nat

/-! ### 4. Minimiser `H^1` Sobolev Stability & Proportional Constant-Width Obstructions -/

/-- **Full `H^1` Support-Fourier Sobolev Stability for Minimisers (`∀ n ≥ 3`, All `k ≥ 2`):** -/
theorem tsum_supportFourier_sob_le_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    (∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * ‖supportFourierCoeff P ((k + 2 : ℕ) : ℤ)‖ ^ 2) ≤
      (1 / 4 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (4 * Real.pi) := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := fun x hx y hy => by
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim_le : polyPerim P ≤ Real.pi * minDiam n :=
    polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  have hperim_nn : 0 ≤ polyPerim P := by
    unfold polyPerim
    exact Finset.sum_nonneg fun _ _ => dist_nonneg
  have hperim_sq : polyPerim P ^ 2 / (4 * Real.pi) ≤ (Real.pi / 4) * minDiam n ^ 2 := by
    have hsq : polyPerim P ^ 2 ≤ (Real.pi * minDiam n) ^ 2 :=
      pow_le_pow_left₀ hperim_nn hperim_le 2
    have hpi : 0 < 4 * Real.pi := by positivity
    rw [div_le_iff₀ hpi]
    nlinarith [Real.pi_pos]
  have harea := (linear_isodiametric_area_stability hn hA P).1
  rw [(hurwitz_blaschke_support_identity P).tsum_eq]
  have hpi2 : 0 < 2 * Real.pi := by positivity
  rw [div_le_iff₀ hpi2]
  have hrhs_eq :
      ((1 / 4 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (4 * Real.pi)) * (2 * Real.pi) =
      (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]; ring
  rw [hrhs_eq]
  linarith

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
        Real.sqrt 3 / (Real.pi * Metric.diam (A : Set Plane)) := by
  set D : ℝ := Metric.diam (A : Set Plane)
  set c : ℝ := Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D
  have hcard : A.card = n := hA.1
  have hsep : IsSeparated' 1 (A : Set Plane) := hA.2
  have hD_ge1 : 1 ≤ D := by
    have h1lt : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1lt
    have hd1 : (1 : ℝ) ≤ dist x y := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hx hy hxy
    exact hd1.trans (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim_le : polyPerim P ≤ Real.pi * D := polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  have hperim_nn : 0 ≤ polyPerim P := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hperim_sq : polyPerim P ^ 2 / (4 * Real.pi) ≤ (Real.pi / 4) * D ^ 2 := by
    have hsq : polyPerim P ^ 2 ≤ (Real.pi * D) ^ 2 := pow_le_pow_left₀ hperim_nn hperim_le 2
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)]
    nlinarith [Real.pi_pos]
  -- Extract the `k = 1` (`k + 2 = 3`) term from `hurwitz_blaschke_support_identity`.
  have hhb := hurwitz_blaschke_support_identity P
  have hterm3 : (8 : ℝ) * ‖supportFourierCoeff P 3‖ ^ 2 ≤
      (polyPerim P ^ 2 / (4 * Real.pi) - polyArea P) / (2 * Real.pi) := by
    have hsingle := Summable.le_tsum hhb.summable (1 : ℕ) fun j _ => by
      have hge4 : (4 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
        nlinarith
      exact mul_nonneg (by linarith) (sq_nonneg _)
    rw [hhb.tsum_eq] at hsingle
    have hcoeff : (((1 + 2 : ℕ) : ℝ) ^ 2 - 1) = 8 := by norm_num
    rw [hcoeff] at hsingle
    exact hsingle
  have harea_le : polyArea P ≤ (Real.pi / 4) * D ^ 2 - 16 * Real.pi * ‖supportFourierCoeff P 3‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at hterm3
    linarith
  -- Apply Sharp Oler: `n ≤ (2 / √3) * polyArea P + (1 / 2) * polyPerim P + 1`.
  have holer : (n : ℝ) ≤ (2 / Real.sqrt 3) * polyArea P + (1 / 2 : ℝ) * polyPerim P + 1 := by
    have h := SharpOler.card_le_sharp_oler hsep P
    rwa [hcard] at h
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Express `(√3 / 2) * n = (π / 4) * (D + c)^2 ≥ (π / 4) * D^2 + (π / 2) * c * D` (valid for ALL `c ∈ ℝ`!).
  have hDc_sq : (Real.pi / 4) * (D + c) ^ 2 = (Real.sqrt 3 / 2) * (n : ℝ) := by
    have hsum : D + c = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by dsimp only [c]; ring
    rw [hsum, Real.sq_sqrt (by positivity)]
    field_simp [hpi_ne]; ring
  have hmain : (Real.pi / 4) * D ^ 2 + (Real.pi / 2) * c * D ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
    nlinarith [hDc_sq, sq_nonneg c, Real.pi_pos]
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
  have hcomb : (Real.pi / 2) * c * D ≤
      (Real.pi * Real.sqrt 3 / 4) * D - 16 * Real.pi * ‖supportFourierCoeff P 3‖ ^ 2 + Real.sqrt 3 / 2 := by
    linarith [hmain, holer_scaled, harea_le, hperim_scaled]
  have hpiD_pos : 0 < (Real.pi / 2) * D := by positivity
  have hdiv : c ≤ ((Real.pi * Real.sqrt 3 / 4) * D -
      16 * Real.pi * ‖supportFourierCoeff P 3‖ ^ 2 + Real.sqrt 3 / 2) / ((Real.pi / 2) * D) := by
    rw [le_div_iff₀ hpiD_pos]; linarith
  have hrhs_eq :
      ((Real.pi * Real.sqrt 3 / 4) * D -
        16 * Real.pi * ‖supportFourierCoeff P 3‖ ^ 2 + Real.sqrt 3 / 2) / ((Real.pi / 2) * D) =
      Real.sqrt 3 / 2 - 32 * ‖supportFourierCoeff P 3‖ ^ 2 / D + Real.sqrt 3 / (Real.pi * D) := by
    field_simp [hpi_ne, hD_pos.ne']; ring
  linarith

/-- **Sublinear `O(√D)` Bound on Third Support Harmonic of Minimisers (`∀ n ≥ 3`):**
`‖ĉ_P(3)‖^2 ≤ (√3 / 64) * minDiam n + √3 / (32 * π)`. -/
theorem norm_supportFourier_three_le_sqrt_diam {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    ‖supportFourierCoeff P 3‖ ^ 2 ≤
      (Real.sqrt 3 / 64) * minDiam n + Real.sqrt 3 / (32 * Real.pi) := by
  have hsob := tsum_supportFourier_sob_le_of_isMinimiser hn hA P
  have hhb := hurwitz_blaschke_support_identity P
  have hsingle := Summable.le_tsum hhb.summable (1 : ℕ) fun j _ => by
    have hge4 : (4 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
      nlinarith
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have h8 : (8 : ℝ) * ‖supportFourierCoeff P 3‖ ^ 2 ≤
      (1 / 4 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (4 * Real.pi) := by
    have hcoeff : (((1 + 2 : ℕ) : ℝ) ^ 2 - 1) = 8 := by norm_num
    rw [hcoeff] at hsingle
    exact hsingle.trans hsob
  have hc_nn : 0 ≤ secondOrderDefect n := zero_le_secondOrderDefect n
  have hD_nn : 0 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; linarith
  have hprod_nn : 0 ≤ secondOrderDefect n * minDiam n := mul_nonneg hc_nn hD_nn
  have h8' : (8 : ℝ) * ‖supportFourierCoeff P 3‖ ^ 2 ≤
      (Real.sqrt 3 / 8) * minDiam n + Real.sqrt 3 / (4 * Real.pi) := by
    have hrew : (1 / 4 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n =
        (Real.sqrt 3 / 8) * minDiam n - (1 / 4 : ℝ) * (secondOrderDefect n * minDiam n) := by ring
    linarith
  have hdiv : (Real.sqrt 3 / 8) * minDiam n + Real.sqrt 3 / (4 * Real.pi) =
      8 * ((Real.sqrt 3 / 64) * minDiam n + Real.sqrt 3 / (32 * Real.pi)) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]; ring
  linarith

/-! ### 5. Elementary `L¹` Barbier Width-Deficit Even-Harmonic Bound (`Complex.arg`-Free) -/

/-- **Elementary `L¹` Barbier Width-Deficit Even-Harmonic Bound (Exact Constant `2`;
cf. Barbier 1860, Groemer 1996, Ch. 4):**
For every `k : ℤ` with `k ≠ 0` and every `D ≥ 0` bounding pairwise distances on `E`:
`2 * ‖supportFourierCoeff P (2 * k)‖ ≤ D - polyPerim P / π`. -/
theorem two_mul_norm_supportFourier_even_le_barbier_deficit {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) {k : ℤ} (hk : k ≠ 0) :
    2 * ‖supportFourierCoeff P (2 * k)‖ ≤ D - polyPerim P / Real.pi := by
  have _ := hD
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Choose unit complex multiplier `z` with `Re(z * ĉ(2k)) = ‖ĉ(2k)‖` (zero `Complex.arg`!).
  set c2k : ℂ := supportFourierCoeff P (2 * k)
  let z : ℂ := if c2k = 0 then 1 else (starRingEnd ℂ c2k) / (‖c2k‖ : ℂ)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    by_cases h0 : c2k = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (norm_pos_iff.2 h0)]
      exact div_self (norm_ne_zero_iff.2 h0)
  have hz_re : (z * c2k).re = ‖c2k‖ := by
    dsimp only [z]
    by_cases h0 : c2k = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hmul : (starRingEnd ℂ c2k) * c2k = ((‖c2k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hdiv : (starRingEnd ℂ c2k) / (‖c2k‖ : ℂ) * c2k = ((‖c2k‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, hmul]
        have hn0 : (‖c2k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
        push_cast; field_simp [hn0]
      rw [hdiv, Complex.ofReal_re]
  -- Non-negative kernel `K(θ) = 1 + Re(z * exp(-2 i k θ)) ≥ 0` and `(D - widthFun P θ) * K(θ) ≥ 0`.
  let e2k : ℝ → ℂ := fun θ => Complex.exp (-(2 * (k : ℂ) * Complex.I * (θ : ℂ)))
  let K : ℝ → ℝ := fun θ => 1 + (z * e2k θ).re
  have he2k_norm : ∀ θ : ℝ, ‖e2k θ‖ = 1 := fun θ => by
    dsimp only [e2k]
    have harg : -(2 * (k : ℂ) * Complex.I * (θ : ℂ)) = (((-2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hK_nn : ∀ θ : ℝ, 0 ≤ K θ := fun θ => by
    dsimp only [K]
    have habs : |(z * e2k θ).re| ≤ 1 := by
      calc |(z * e2k θ).re| ≤ ‖z * e2k θ‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ * ‖e2k θ‖ := norm_mul _ _
        _ = 1 := by rw [hz_norm, he2k_norm, mul_one]
    linarith [(abs_le.1 habs).1]
  have hwidth_le : ∀ θ : ℝ, widthFun P θ ≤ D := fun θ => by
    unfold widthFun supportFun
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by have := P.hm; omega⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun a : Fin m => inner ℝ (P.v a) (uVec θ))
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun a : Fin m => inner ℝ (P.v a) (uVec (θ + Real.pi)))
    rw [hi, hj, uVec_add_pi, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    calc inner ℝ (P.v i - P.v j) (uVec θ)
        ≤ ‖P.v i - P.v j‖ * ‖uVec θ‖ := real_inner_le_norm _ _
      _ = dist (P.v i) (P.v j) := by
          rw [norm_uVec_sf, mul_one, dist_eq_norm]
      _ ≤ D := hdiam _ (P.v_mem i) _ (P.v_mem j)
  have hcont_e2k : Continuous e2k :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  have hcont_K : Continuous K :=
    continuous_const.add (Complex.continuous_re.comp (continuous_const.mul hcont_e2k))
  have hcont_w : Continuous (widthFun P) :=
    (continuous_supportFun P).add ((continuous_supportFun P).comp (continuous_id.add continuous_const))
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (D - widthFun P θ) * K θ := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    exact mul_nonneg (by linarith [hwidth_le θ]) (hK_nn θ)
  -- Evaluate `∫_0^{2π} e2k = 0`, `∫_0^{2π} widthFun P = 2 * polyPerim P`, and
  -- `∫_0^{2π} widthFun P θ * (z * e2k θ) = 4π * z * ĉ(2k)`.
  have hint_e2k : ∫ θ in (0 : ℝ)..(2 * Real.pi), e2k θ = 0 := by
    have hk_ne : -(2 * (k : ℂ) * Complex.I) ≠ 0 := by
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (by norm_num) hkC) Complex.I_ne_zero)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun τ : ℝ => e2k τ / (-(2 * (k : ℂ) * Complex.I))) (e2k θ) θ := fun θ _ => by
      have hlin : HasDerivAt (fun τ : ℝ => -(2 * (k : ℂ) * Complex.I * (τ : ℂ)))
          (-(2 * (k : ℂ) * Complex.I)) θ := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-(2 * (k : ℂ) * Complex.I)))
        convert h1 using 1
        · ext τ; simp [Complex.ofRealCLM_apply]
        · simp [Complex.ofRealCLM_apply]
      have hexp := hlin.cexp
      have hdiv := hexp.div_const (-(2 * (k : ℂ) * Complex.I))
      convert hdiv using 1
      dsimp only [e2k]
      field_simp [hk_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_e2k.intervalIntegrable _ _)]
    have he2pi : e2k (2 * Real.pi) = 1 := by
      dsimp only [e2k]
      have harg : -(2 * (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
          ((-2 * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have he0 : e2k 0 = 1 := by simp [e2k]
    rw [he2pi, he0, sub_self]
  have hint_Re_e2k : ∫ θ in (0 : ℝ)..(2 * Real.pi), (z * e2k θ).re = 0 := by
    have hci : IntervalIntegrable (fun θ : ℝ => z * e2k θ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul hcont_e2k).intervalIntegrable _ _
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (z * e2k θ).re =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), z * e2k θ).re :=
      Complex.reCLM.intervalIntegral_comp_comm hci
    rw [h1, intervalIntegral.integral_const_mul, hint_e2k, mul_zero, Complex.zero_re]
  have hint_w : ∫ θ in (0 : ℝ)..(2 * Real.pi), widthFun P θ = 2 * polyPerim P := by
    unfold widthFun
    have hi1 : IntervalIntegrable (fun θ : ℝ => supportFun P θ) volume 0 (2 * Real.pi) :=
      (continuous_supportFun P).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => supportFun P (θ + Real.pi)) volume 0 (2 * Real.pi) :=
      ((continuous_supportFun P).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun P (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun P θ := by
      have h1 := intervalIntegral.integral_comp_add_right (supportFun P) Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h1
      have hper_s : Function.Periodic (supportFun P) (2 * Real.pi) := supportFun_add_two_pi P
      have h2 := hper_s.intervalIntegral_add_eq Real.pi 0
      simpa [zero_add] using h1.trans h2
    rw [hshift, (integral_supportFun_eq_polyPerim P).1]; ring
  have he2k_eq_fourier : ∀ θ : ℝ, e2k θ = fourier (-(2 * k)) (θ : AddCircle (2 * Real.pi)) := fun θ => by
    dsimp only [e2k]
    rw [fourier_coe_apply]
    congr 1
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi_ne
    push_cast; field_simp [hpiC]
  have hint_h_e2k : ∫ θ in (0 : ℝ)..(2 * Real.pi), (supportFun P θ : ℂ) * e2k θ =
      (2 * Real.pi : ℂ) * c2k := by
    have hfc : c2k = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (supportFun P θ : ℂ) * e2k θ := by
      dsimp only [c2k, supportFourierCoeff]
      rw [fourierCoeffOn_eq_integral]
      have hsub : (2 * Real.pi : ℝ) - 0 = 2 * Real.pi := by ring
      rw [hsub, Complex.real_smul, one_div]
      push_cast
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [smul_eq_mul, ← he2k_eq_fourier θ, mul_comm]
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    rw [hfc]; push_cast; field_simp [h2pi_ne]
  have hint_w_e2k : ∫ θ in (0 : ℝ)..(2 * Real.pi), (widthFun P θ : ℂ) * (z * e2k θ) =
      (4 * Real.pi : ℂ) * (z * c2k) := by
    have hrew : (fun θ : ℝ => (widthFun P θ : ℂ) * (z * e2k θ)) =
        fun θ => z * ((supportFun P θ : ℂ) * e2k θ) + z * ((supportFun P (θ + Real.pi) : ℂ) * e2k θ) := by
      ext θ; unfold widthFun; push_cast; ring
    have hc1 : IntervalIntegrable (fun θ : ℝ => z * ((supportFun P θ : ℂ) * e2k θ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_supportFun P)).mul hcont_e2k)).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ => z * ((supportFun P (θ + Real.pi) : ℂ) * e2k θ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp
        ((continuous_supportFun P).comp (continuous_id.add continuous_const))).mul hcont_e2k)).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have he2k_pi : ∀ θ : ℝ, e2k (θ + Real.pi) = e2k θ := fun θ => by
      dsimp only [e2k]
      have harg : -(2 * (k : ℂ) * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
          -(2 * (k : ℂ) * Complex.I * (θ : ℂ)) + ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hshift2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (supportFun P (θ + Real.pi) : ℂ) * e2k θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (supportFun P θ : ℂ) * e2k θ := by
      have heq_fn : (fun θ : ℝ => (supportFun P (θ + Real.pi) : ℂ) * e2k θ) =
          fun θ => (supportFun P (θ + Real.pi) : ℂ) * e2k (θ + Real.pi) := by
        ext θ; rw [he2k_pi]
      rw [heq_fn]
      have h1 := intervalIntegral.integral_comp_add_right
        (fun τ : ℝ => (supportFun P τ : ℂ) * e2k τ) Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h1
      have hper : Function.Periodic (fun τ : ℝ => (supportFun P τ : ℂ) * e2k τ) (2 * Real.pi) := fun τ => by
        dsimp only
        rw [supportFun_add_two_pi, show τ + 2 * Real.pi = (τ + Real.pi) + Real.pi by ring,
          he2k_pi, he2k_pi]
      simpa [zero_add] using h1.trans (hper.intervalIntegral_add_eq Real.pi 0)
    rw [hshift2, hint_h_e2k]; ring
  have hint_w_Re : ∫ θ in (0 : ℝ)..(2 * Real.pi), widthFun P θ * (z * e2k θ).re =
      4 * Real.pi * ‖c2k‖ := by
    have hrew : (fun θ : ℝ => widthFun P θ * (z * e2k θ).re) =
        fun θ => ((widthFun P θ : ℂ) * (z * e2k θ)).re := by
      ext θ; simp [Complex.mul_re]
    have hciw : IntervalIntegrable (fun θ : ℝ => (widthFun P θ : ℂ) * (z * e2k θ)) volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp hcont_w).mul (continuous_const.mul hcont_e2k)).intervalIntegrable _ _
    have hcomm : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((widthFun P θ : ℂ) * (z * e2k θ)).re =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (widthFun P θ : ℂ) * (z * e2k θ)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hciw
    rw [hrew, hcomm, hint_w_e2k]
    have h4pi : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h4pi, Complex.re_ofReal_mul, hz_re]
  -- Expand `0 ≤ ∫_0^{2π} (D - widthFun P θ) * (1 + Re(z * e2k θ))`
  have hexp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (D - widthFun P θ) * K θ =
      2 * Real.pi * D - 2 * polyPerim P - 4 * Real.pi * ‖c2k‖ := by
    have hrew : (fun θ : ℝ => (D - widthFun P θ) * K θ) =
        fun θ => (D - widthFun P θ) + (D * (z * e2k θ).re - widthFun P θ * (z * e2k θ).re) := by
      ext θ; dsimp only [K]; ring
    have hiA : IntervalIntegrable (fun θ : ℝ => D - widthFun P θ) volume 0 (2 * Real.pi) :=
      (continuous_const.sub hcont_w).intervalIntegrable _ _
    have hiB1 : IntervalIntegrable (fun θ : ℝ => D * (z * e2k θ).re) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hcont_e2k))).intervalIntegrable _ _
    have hiB2 : IntervalIntegrable (fun θ : ℝ => widthFun P θ * (z * e2k θ).re) volume 0 (2 * Real.pi) :=
      (hcont_w.mul (Complex.continuous_re.comp (continuous_const.mul hcont_e2k))).intervalIntegrable _ _
    have hiW : IntervalIntegrable (fun θ : ℝ => widthFun P θ) volume 0 (2 * Real.pi) :=
      hcont_w.intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add hiA (hiB1.sub hiB2),
      intervalIntegral.integral_sub intervalIntegrable_const hiW,
      intervalIntegral.integral_sub hiB1 hiB2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, hint_Re_e2k, mul_zero, hint_w, hint_w_Re]
    ring
  rw [hexp] at hint_nn
  have hmul : 2 * Real.pi * (2 * ‖c2k‖) ≤ 2 * Real.pi * (D - polyPerim P / Real.pi) := by
    have h2 : 2 * Real.pi * (D - polyPerim P / Real.pi) = 2 * Real.pi * D - 2 * polyPerim P := by
      field_simp [hpi_ne]
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity : 0 < 2 * Real.pi)

end Erdos103
