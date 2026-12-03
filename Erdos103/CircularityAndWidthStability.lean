module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.HullDefectScaling
public import Erdos103.SharpOffLatticeAndStability
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Unconditional `O(1)` Barbier Stability, Directional Width Stability, and `O(D^{1/2})` Steiner Annular Circularity

Self-contained, `sorry`-free formalization of unconditional (`∀ n ≥ 3`, no `h n < ⊤` assumption)
macroscopic hull stability for every `n`-point diameter minimiser `A` with convex-hull polygon
`P : CyclicPoly (extremePts A) m`:

1. **Cauchy Perimeter Identity & Area–Perimeter Inequality:**
   - `sum_widthPartition_eq_polyPerim`: `∑ k, ∫_{β_k}^{β_{k+1}} ⟨v_{iPos k} - v_{iNeg k}, uVec θ⟩ = polyPerim P`
     (Cauchy 1841; Barbier 1860; Bonnesen–Fenchel 1934; Schneider 2014).
   - `four_mul_polyArea_le_diam_mul_polyPerim`: `4 * polyArea P ≤ D * polyPerim P`
     (classical; cf. Bonnesen–Fenchel 1934, Schneider 2014).
2. **Unconditional `O(1)` Barbier Perimeter Stability (`∀ n ≥ 3`):**
   - `barbier_perim_deficit_le_const`:
     `0 ≤ π * D - polyPerim P ≤ 2 * π * (√3 / 2 - c_n) + 2 * √3 / D`.
3. **Direct `D`-Lipschitz Width & `O(D^{1/2})` Directional Width Stability:**
   - `widthFun_lipschitz_diam`: `|widthFun P θ₁ - widthFun P θ₂| ≤ D * |θ₁ - θ₂|`.
   - `directional_width_ge_diam_sub_sqrt`: `D - √((π * D - polyPerim P) * D) ≤ widthFun P θ`.
   - `directional_width_ge_of_isMinimiser`:
     `D - √(2 * π * (√3 / 2 - c_n) * D + 2 * √3) ≤ widthFun P θ`.
4. **Steiner Centroid, Parseval Wirtinger (`|k| ≥ 3`), and Simultaneous Outer/Inner `O(D^{1/2})` Annular Circularity:**
   - `steinerCentroid P`: intrinsic Steiner point `(2 / π) ∫_0^π oddSupportFun P θ • uVec θ dθ`
     (Steiner 1840; Groemer 1996, Ch. 4; Schneider 2014).
   - `exists_antiperiodic_eq_zero`: IVT zero for any continuous `π`-antiperiodic function.
   - `steiner_annular_circularity_of_isMinimiser`: Around the **same explicit center**
     `z₀ = steinerCentroid P`, every `n`-minimiser (`n ≥ 3`) satisfies simultaneously:
     * **Outer disk:** `∀ x ∈ A, dist x z₀ ≤ D / 2 + (3 * π / 8) * √((√3 / 2 - c_n) * D + √3 / π)`;
     * **Sharp inner inscribed disk:**
       `Metric.closedBall z₀ (D / 2 - (1 / 2) * √(2 * π * (√3 / 2 - c_n) * D + 2 * √3) - (3 * π / 8) * √((√3 / 2 - c_n) * D + √3 / π)) ⊆ convexHull ℝ (A : Set Plane)`;
     * **Clean absolute-constant inner disk (`C_in = 3 > 2.8947`):**
       `Metric.closedBall z₀ (D / 2 - 3 * √D) ⊆ convexHull ℝ (A : Set Plane)`
       (non-vacuous for `D > 36`, i.e., `n ≳ 1200`; vacuously true via `Metric.closedBall = ∅` when `D / 2 < 3 * √D`).

## Scholarly Attribution & Delta
Quantitative isodiametric stability in `ℝ^d` via the isoperimetric inequality was proved in
general dimension by Maggi–Ponsiglione–Pratelli (2014, *Trans. Amer. Math. Soc.* 366(3),
1141–1160, Theorem 2 and Remark 3, bounding Fraenkel `L^1` asymmetry), and 2D Fourier support-
function stability around the Steiner point is developed systematically in Groemer (1996,
*Geometric Applications of Fourier Series and Spherical Harmonics*, Ch. 4; cf. Bonnesen–Fenchel
1934, Schneider 2014). Here we couple Cauchy–Barbier and Parseval–Wirtinger directly with Oler's
packing bound to obtain explicit-constant simultaneous outer and inner Hausdorff annular
circularity around `steinerCentroid P` specifically for Erdős #103 diameter minimisers.
-/

open scoped BigOperators Classical
open MeasureTheory Set Filter

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

/-! ### 0. Local Geometry & Integration Helpers -/

private lemma inner_plane_coords (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma inner_uVec_coords (v : Plane) (θ : ℝ) :
    inner ℝ v (uVec θ) = v 0 * Real.cos θ + v 1 * Real.sin θ := by
  rw [inner_plane_coords]; simp [uVec]

private lemma inner_tVec_coords (v : Plane) (θ : ℝ) :
    inner ℝ v (tVec θ) = v 0 * (-Real.sin θ) + v 1 * Real.cos θ := by
  rw [inner_plane_coords]; simp [tVec]

private lemma continuous_inner_uVec (v : Plane) :
    Continuous (fun θ : ℝ => inner ℝ v (uVec θ)) := by
  have : (fun θ : ℝ => inner ℝ v (uVec θ)) = fun θ => v 0 * Real.cos θ + v 1 * Real.sin θ := by
    ext θ; exact inner_uVec_coords v θ
  rw [this]
  exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

private lemma continuous_inner_tVec (v : Plane) :
    Continuous (fun θ : ℝ => inner ℝ v (tVec θ)) := by
  have : (fun θ : ℝ => inner ℝ v (tVec θ)) = fun θ => v 0 * (-Real.sin θ) + v 1 * Real.cos θ := by
    ext θ; exact inner_tVec_coords v θ
  rw [this]
  exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)

private lemma integral_inner_uVec (v : Plane) (a b : ℝ) :
    ∫ θ in a..b, inner ℝ v (uVec θ) = inner ℝ v (tVec a) - inner ℝ v (tVec b) := by
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun τ : ℝ => -inner ℝ v (tVec τ)) (inner ℝ v (uVec θ)) θ := fun θ _ => by
    have h := (hasDerivAt_inner_tVec v θ).neg
    rwa [neg_neg] at h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_inner_uVec v).intervalIntegrable a b)
  linarith

private lemma fin_sum_sub_local {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun k : Fin (n + 1) => f k.castSucc)]
    have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have h3 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [h2, h3]; ring

private lemma intervalIntegrable_fin_endpoints {n : ℕ} (p : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin n, IntervalIntegrable f volume (p k.castSucc) (p k.succ)) :
    IntervalIntegrable f volume (p 0) (p (Fin.last n)) := by
  induction n with
  | zero => exact IntervalIntegrable.refl
  | succ n ih =>
    have h1 := ih (fun k : Fin (n + 1) => p k.castSucc) (fun k => hf k.castSucc)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h0] at h1
    rw [← hlast]
    exact h1.trans (hf (Fin.last n))

private lemma sum_integral_fin {n : ℕ} (p : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin n, IntervalIntegrable f volume (p k.castSucc) (p k.succ)) :
    ∑ k : Fin n, ∫ θ in p k.castSucc..p k.succ, f θ = ∫ θ in p 0..p (Fin.last n), f θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun k : Fin (n + 1) => p k.castSucc) (fun k => hf k.castSucc)]
    have h1 := intervalIntegrable_fin_endpoints (fun k : Fin (n + 1) => p k.castSucc) f
      (fun k => hf k.castSucc)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h0] at h1 ⊢
    rw [← hlast]
    exact intervalIntegral.integral_add_adjacent_intervals h1 (hf (Fin.last n))

private lemma exists_uVec_of_norm_one {v : Plane} (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, uVec θ = v := by
  set z : ℂ := ⟨v 0, v 1⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hv, one_pow] at h1
    dsimp only [z]; linarith
  have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hzne : z ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · change Real.cos z.arg = v 0
    rw [Complex.cos_arg hzne, hnorm, div_one]
  · change Real.sin z.arg = v 1
    rw [Complex.sin_arg, hnorm, div_one]

/-- Any continuous `π`-antiperiodic function vanishes on every closed interval of length `π`. -/
theorem exists_antiperiodic_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : ∀ θ : ℝ, f (θ + Real.pi) = -f θ) (a : ℝ) :
    ∃ θ₀ ∈ Set.Icc a (a + Real.pi), f θ₀ = 0 := by
  have hle : a ≤ a + Real.pi := by linarith [Real.pi_pos]
  have hflip : f (a + Real.pi) = -f a := hanti a
  by_cases h0 : f a ≤ 0
  · exact intermediate_value_Icc hle hf.continuousOn ⟨h0, by linarith⟩
  · push Not at h0
    exact intermediate_value_Icc' hle hf.continuousOn ⟨by linarith, h0.le⟩

/-! ### 1. Cauchy Perimeter Identity, `4 * polyArea P ≤ D * polyPerim P`, and `O(1)` Barbier Stability -/

private lemma sum_edgeArc_support_eq_polyPerim {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    ∑ i : Fin m,
      ∫ θ in W.α i.castSucc..W.α i.succ,
        inner ℝ (P.v (cyclicNext (by have := P.hm; omega) i)) (uVec θ) =
      polyPerim P := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  simp_rw [integral_inner_uVec]
  have hshift :
      ∑ i : Fin m, inner ℝ (P.v (cyclicNext hm0 i)) (tVec (W.α i.succ)) =
      ∑ i : Fin m, inner ℝ (P.v i) (tVec (W.α i.castSucc)) := by
    refine Fintype.sum_equiv (Equiv.ofBijective (cyclicNext hm0) (cyclicNext_bijective hm0)) _ _ fun i => ?_
    dsimp only [Equiv.ofBijective_apply]
    by_cases hi : i.1 + 1 < m
    · have hidx : (cyclicNext hm0 i).castSucc = i.succ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [hidx]
    · have him : i.1 + 1 = m := by omega
      have hidx1 : (cyclicNext hm0 i).castSucc = 0 := Fin.ext (by simp [cyclicNext, him])
      have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
      rw [hidx1, hidx2, W.hα_wrap, tVec_add_two_pi]
  rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
  unfold polyPerim
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_sub_left, W.ht_edge i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_tVec, one_pow, mul_one]

private lemma integral_supportFun_eq_polyPerim {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    ∫ θ in W.α 0..(W.α 0 + 2 * Real.pi), supportFun P θ = polyPerim P := by
  have hsum := sum_integral_fin W.α (supportFun P)
    (fun i => (continuous_supportFun P).intervalIntegrable _ _)
  rw [W.hα_wrap] at hsum
  rw [← hsum, ← sum_edgeArc_support_eq_polyPerim P W]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : W.α i.castSucc ≤ W.α i.succ := W.hα_strict.monotone (Fin.castSucc_le_succ i)
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le hle] at hθ
  exact supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge i hθ.1 hθ.2

private lemma integral_widthFun_eq_polyPerim {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    ∫ θ in W.β 0..(W.β 0 + Real.pi), widthFun P θ = polyPerim P := by
  have hcont := continuous_supportFun P
  have hcont_shift : Continuous (fun θ : ℝ => supportFun P (θ + Real.pi)) :=
    hcont.comp (continuous_id.add continuous_const)
  unfold widthFun
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hcont_shift.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_add_right (supportFun P) Real.pi]
  have h2pi : W.β 0 + Real.pi + Real.pi = W.β 0 + 2 * Real.pi := by ring
  rw [h2pi, intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), W.hβ0]
  exact integral_supportFun_eq_polyPerim P W

private lemma widthFun_eq_on_widthPartition {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) (k : Fin W.r) {θ : ℝ}
    (h1 : W.β k.castSucc ≤ θ) (h2 : θ ≤ W.β k.succ) :
    widthFun P θ =
      inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) -
        P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) (uVec θ) := by
  have hp := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iPos k)
    ((W.hiPos_sub k).1.trans h1) (h2.trans (W.hiPos_sub k).2)
  have hn := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iNeg k)
    ((W.hiNeg_sub k).1.trans (by linarith))
    ((by linarith : θ + Real.pi ≤ W.β k.succ + Real.pi).trans (W.hiNeg_sub k).2)
  unfold widthFun
  rw [hp, hn, uVec_add_pi, inner_neg_right, inner_sub_left]
  ring

/-- **Cauchy Perimeter Identity on a `WidthPartition`:**
`∑ k : Fin W.r, ∫ θ in W.β k..W.β (k+1), ⟨v_{iPos k} - v_{iNeg k}, uVec θ⟩ = polyPerim P`. -/
theorem sum_widthPartition_eq_polyPerim {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) -
          P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) (uVec θ) =
      polyPerim P := by
  have hcont_w : Continuous (widthFun P) :=
    (continuous_supportFun P).add ((continuous_supportFun P).comp (continuous_id.add continuous_const))
  have hsum := sum_integral_fin W.β (widthFun P) (fun k => hcont_w.intervalIntegrable _ _)
  rw [W.hβlast, ← W.hβ0, integral_widthFun_eq_polyPerim P W] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : W.β k.castSucc ≤ W.β k.succ := W.hβ_strict.monotone (Fin.castSucc_le_succ k)
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le hle] at hθ
  exact (widthFun_eq_on_widthPartition P W k hθ.1 hθ.2).symm

private lemma widthFun_nonneg {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    0 ≤ widthFun P θ := by
  have hm := P.hm
  let i0 : Fin m := ⟨0, by omega⟩
  have h1 : inner ℝ (P.v i0) (uVec θ) ≤ supportFun P θ :=
    Finset.le_sup' (fun j : Fin m => inner ℝ (P.v j) (uVec θ)) (Finset.mem_univ i0)
  have h2 : inner ℝ (P.v i0) (uVec (θ + Real.pi)) ≤ supportFun P (θ + Real.pi) :=
    Finset.le_sup' (fun j : Fin m => inner ℝ (P.v j) (uVec (θ + Real.pi))) (Finset.mem_univ i0)
  rw [uVec_add_pi, inner_neg_right] at h2
  unfold widthFun; linarith

/-- **Exact Convex-Polygon Area–Perimeter Inequality (`4 A ≤ D L`):**
For every convex `m`-gon `P : CyclicPoly E m` of diameter `≤ D`, `4 * polyArea P ≤ D * polyPerim P`. -/
theorem four_mul_polyArea_le_diam_mul_polyPerim {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (_hD : 0 ≤ D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    4 * polyArea P ≤ D * polyPerim P := by
  obtain ⟨W⟩ := exists_widthPartition P
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have h2A := two_mul_polyArea_le_half_sum_width_integral P W
  have hL := sum_widthPartition_eq_polyPerim P W
  have hpiece : ∀ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
         inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) ≤
      D * ∫ θ in W.β k.castSucc..W.β k.succ,
        inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) := by
    intro k
    set d := P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))
    have hd_le : ‖d‖ ≤ D := by
      dsimp only [d]; rw [← dist_eq_norm]
      exact hdiam _ (P.v_mem _) _ (P.v_mem _)
    have hle_b : W.β k.castSucc ≤ W.β k.succ := W.hβ_strict.monotone (Fin.castSucc_le_succ k)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle_b
      (((continuous_inner_uVec d).pow 2).sub ((continuous_inner_tVec d).pow 2) |>.intervalIntegrable _ _)
      (((continuous_inner_uVec d).const_mul D).intervalIntegrable _ _)
      fun θ hθ => ?_
    have hw_nn : 0 ≤ inner ℝ d (uVec θ) := by
      rw [← widthFun_eq_on_widthPartition P W k hθ.1 hθ.2]
      exact widthFun_nonneg P θ
    have hw_le : inner ℝ d (uVec θ) ≤ D := by
      calc inner ℝ d (uVec θ)
          ≤ ‖d‖ * ‖uVec θ‖ := real_inner_le_norm d (uVec θ)
        _ = ‖d‖ := by rw [norm_uVec, mul_one]
        _ ≤ D := hd_le
    nlinarith [sq_nonneg (inner ℝ d (tVec θ))]
  have hsum :
      ∑ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ,
          (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) ≤
      D * polyPerim P := by
    rw [← hL, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpiece k
  linarith

/-- **Unconditional `O(1)` Barbier Perimeter Stability (`∀ n ≥ 3`):**
For every `n ≥ 3`, every `n`-point diameter minimiser `A`, and any convex-hull polygon
`P : CyclicPoly (extremePts A) m`:
```
  0 ≤ π * minDiam n - polyPerim P ≤ 2 * π * (√3 / 2 - secondOrderDefect n) + 2 * √3 / minDiam n.
``` -/
theorem barbier_perim_deficit_le_const {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) :
    0 ≤ Real.pi * minDiam n - polyPerim P ∧
    Real.pi * minDiam n - polyPerim P ≤
      2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) + 2 * Real.sqrt 3 / minDiam n := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := fun x hx y hy => by
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim_le : polyPerim P ≤ Real.pi * minDiam n := polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  have h4A : 4 * polyArea P ≤ minDiam n * polyPerim P :=
    four_mul_polyArea_le_diam_mul_polyPerim P hD_pos.le hdiam_E
  have harea := (linear_isodiametric_area_stability hn hA P).1
  refine ⟨by linarith, ?_⟩
  have hmul : minDiam n * (Real.pi * minDiam n - polyPerim P) ≤
      minDiam n * (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) +
        2 * Real.sqrt 3 / minDiam n) := by
    have hrhs : minDiam n * (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) +
        2 * Real.sqrt 3 / minDiam n) =
        2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + 2 * Real.sqrt 3 := by
      field_simp [hD_pos.ne']
    rw [hrhs]
    nlinarith
  exact le_of_mul_le_mul_left hmul hD_pos

/-! ### 2. Direct `D`-Lipschitz Width & `O(D^{1/2})` Directional Width Stability -/

private lemma widthFun_eq_sup_pair {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    widthFun P θ =
      (Finset.univ ×ˢ Finset.univ).sup'
        ⟨(⟨0, by have := P.hm; omega⟩, ⟨0, by have := P.hm; omega⟩), by simp⟩
        (fun p : Fin m × Fin m => inner ℝ (P.v p.1 - P.v p.2) (uVec θ)) := by
  have hm := P.hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin m => inner ℝ (P.v k) (uVec θ))
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin m => inner ℝ (P.v k) (uVec (θ + Real.pi)))
    unfold widthFun supportFun
    rw [hi, hj, uVec_add_pi, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    exact Finset.le_sup' (f := fun p : Fin m × Fin m => inner ℝ (P.v p.1 - P.v p.2) (uVec θ))
      (b := (i, j)) (Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · refine Finset.sup'_le _ _ fun p _ => ?_
    have h1 : inner ℝ (P.v p.1) (uVec θ) ≤ supportFun P θ :=
      Finset.le_sup' (fun k : Fin m => inner ℝ (P.v k) (uVec θ)) (Finset.mem_univ p.1)
    have h2 : inner ℝ (P.v p.2) (uVec (θ + Real.pi)) ≤ supportFun P (θ + Real.pi) :=
      Finset.le_sup' (fun k : Fin m => inner ℝ (P.v k) (uVec (θ + Real.pi))) (Finset.mem_univ p.2)
    rw [uVec_add_pi, inner_neg_right] at h2
    rw [inner_sub_left]
    unfold widthFun; linarith

private lemma widthFun_le_diam {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) (θ : ℝ) :
    widthFun P θ ≤ D := by
  rw [widthFun_eq_sup_pair]
  refine Finset.sup'_le _ _ fun p _ => ?_
  calc inner ℝ (P.v p.1 - P.v p.2) (uVec θ)
      ≤ ‖P.v p.1 - P.v p.2‖ * ‖uVec θ‖ := real_inner_le_norm _ _
    _ = dist (P.v p.1) (P.v p.2) := by rw [norm_uVec, mul_one, dist_eq_norm]
    _ ≤ D := hdiam _ (P.v_mem p.1) _ (P.v_mem p.2)

/-- **Direct `D`-Lipschitz Bound on `widthFun`:**
Without relying on `supportFun_lipschitz` (which scales with `∑ ‖v_i‖`), the directional width
`widthFun P θ = max_{i,j} ⟨v_i - v_j, uVec θ⟩` is strictly `D`-Lipschitz. -/
theorem widthFun_lipschitz_diam {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) (θ₁ θ₂ : ℝ) :
    |widthFun P θ₁ - widthFun P θ₂| ≤ D * |θ₁ - θ₂| := by
  have hone : ∀ a b : ℝ, widthFun P a - widthFun P b ≤ D * |a - b| := by
    intro a b
    rw [sub_le_iff_le_add, widthFun_eq_sup_pair P a]
    refine Finset.sup'_le _ _ fun p _ => ?_
    have hle_b : inner ℝ (P.v p.1 - P.v p.2) (uVec b) ≤ widthFun P b := by
      rw [widthFun_eq_sup_pair P b]
      exact Finset.le_sup' (fun q : Fin m × Fin m => inner ℝ (P.v q.1 - P.v q.2) (uVec b))
        (Finset.mem_product.2 ⟨Finset.mem_univ p.1, Finset.mem_univ p.2⟩)
    have hdiff : inner ℝ (P.v p.1 - P.v p.2) (uVec a) - inner ℝ (P.v p.1 - P.v p.2) (uVec b) ≤
        D * |a - b| := by
      rw [← inner_sub_right]
      calc inner ℝ (P.v p.1 - P.v p.2) (uVec a - uVec b)
          ≤ ‖P.v p.1 - P.v p.2‖ * ‖uVec a - uVec b‖ := real_inner_le_norm _ _
        _ ≤ D * |a - b| := by
          have hd : ‖P.v p.1 - P.v p.2‖ ≤ D := by
            rw [← dist_eq_norm]; exact hdiam _ (P.v_mem p.1) _ (P.v_mem p.2)
          exact mul_le_mul hd (norm_uVec_sub_le a b) (norm_nonneg _)
            (le_trans (norm_nonneg _) hd)
    linarith
  exact abs_le.2 ⟨by have := hone θ₂ θ₁; rw [abs_sub_comm] at this; linarith, hone θ₁ θ₂⟩

/-- **Directional Width Stability (General Polygon Tent Bound):**
For every convex `m`-gon `P : CyclicPoly E m` of diameter `≤ D` (`0 < D`) and every direction `θ`:
`D - √((π * D - polyPerim P) * D) ≤ widthFun P θ`. -/
theorem directional_width_ge_diam_sub_sqrt {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) (θ : ℝ) :
    D - Real.sqrt ((Real.pi * D - polyPerim P) * D) ≤ widthFun P θ := by
  obtain ⟨W⟩ := exists_widthPartition P
  set g : ℝ → ℝ := fun τ => D - widthFun P τ
  have hg_cont : Continuous g := continuous_const.sub
    ((continuous_supportFun P).add ((continuous_supportFun P).comp (continuous_id.add continuous_const)))
  have hg_nn : ∀ τ : ℝ, 0 ≤ g τ := fun τ => sub_nonneg.2 (widthFun_le_diam P hdiam τ)
  have hg_leD : ∀ τ : ℝ, g τ ≤ D := fun τ => by
    dsimp only [g]; linarith [widthFun_nonneg P τ]
  have hg_per : Function.Periodic g Real.pi := fun τ => by
    dsimp only [g]; rw [widthFun_add_pi]
  have hcont_w : Continuous (widthFun P) :=
    (continuous_supportFun P).add ((continuous_supportFun P).comp (continuous_id.add continuous_const))
  have hint_full : ∫ τ in (θ - Real.pi / 2)..(θ + Real.pi / 2), g τ = Real.pi * D - polyPerim P := by
    have hshift : θ + Real.pi / 2 = (θ - Real.pi / 2) + Real.pi := by ring
    rw [hshift, hg_per.intervalIntegral_add_eq (θ - Real.pi / 2) (W.β 0)]
    dsimp only [g]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_w.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      integral_widthFun_eq_polyPerim P W]
    ring
  set M : ℝ := g θ
  have hM_nn : 0 ≤ M := hg_nn θ
  have hM_le : M ≤ D := hg_leD θ
  set δ : ℝ := M / D
  have hδ_nn : 0 ≤ δ := div_nonneg hM_nn hD.le
  have hδ_le1 : δ ≤ 1 := (div_le_one hD).2 hM_le
  have hδ_lt_half_pi : δ ≤ Real.pi / 2 := hδ_le1.trans (by linarith [Real.pi_gt_three])
  have htent_left : M ^ 2 / (2 * D) ≤ ∫ τ in (θ - δ)..θ, g τ := by
    have hval : ∫ τ in (θ - δ)..θ, (M - D * (θ - τ)) = M ^ 2 / (2 * D) := by
      have hder : ∀ τ ∈ Set.uIcc (θ - δ) θ,
          HasDerivAt (fun x : ℝ => M * x + (D / 2) * (θ - x) ^ 2) (M - D * (θ - τ)) τ := fun τ _ => by
        have h1 : HasDerivAt (fun x : ℝ => θ - x) (-1) τ := by
          have := (hasDerivAt_id' τ).const_sub θ
          simpa using this
        have h2 : HasDerivAt (fun x : ℝ => (θ - x) ^ 2) (2 * (θ - τ) ^ (2 - 1) * (-1)) τ :=
          h1.pow 2
        have h3 : HasDerivAt (fun x : ℝ => M * x + (D / 2) * (θ - x) ^ 2)
            (M * 1 + (D / 2) * (2 * (θ - τ) ^ (2 - 1) * (-1))) τ :=
          ((hasDerivAt_id' τ).const_mul M).add (h2.const_mul (D / 2))
        convert h3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
      dsimp only [δ]; field_simp [hD.ne']; ring
    rw [← hval]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun τ hτ => ?_
    have hlip := widthFun_lipschitz_diam P hdiam τ θ
    have habs : |τ - θ| = θ - τ := by rw [abs_of_nonpos (by linarith [hτ.2])]; ring
    rw [habs] at hlip
    have h1 := (abs_le.1 hlip).2
    dsimp only [M, g]; linarith
  have htent_right : M ^ 2 / (2 * D) ≤ ∫ τ in θ..(θ + δ), g τ := by
    have hval : ∫ τ in θ..(θ + δ), (M - D * (τ - θ)) = M ^ 2 / (2 * D) := by
      have hder : ∀ τ ∈ Set.uIcc θ (θ + δ),
          HasDerivAt (fun x : ℝ => M * x - (D / 2) * (x - θ) ^ 2) (M - D * (τ - θ)) τ := fun τ _ => by
        have h1 : HasDerivAt (fun x : ℝ => x - θ) 1 τ := (hasDerivAt_id' τ).sub_const θ
        have h2 : HasDerivAt (fun x : ℝ => (x - θ) ^ 2) (2 * (τ - θ) ^ (2 - 1) * 1) τ :=
          h1.pow 2
        have h3 : HasDerivAt (fun x : ℝ => M * x - (D / 2) * (x - θ) ^ 2)
            (M * 1 - (D / 2) * (2 * (τ - θ) ^ (2 - 1) * 1)) τ :=
          ((hasDerivAt_id' τ).const_mul M).sub (h2.const_mul (D / 2))
        convert h3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
      dsimp only [δ]; field_simp [hD.ne']; ring
    rw [← hval]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun τ hτ => ?_
    have hlip := widthFun_lipschitz_diam P hdiam τ θ
    have habs : |τ - θ| = τ - θ := abs_of_nonneg (by linarith [hτ.1])
    rw [habs] at hlip
    have h1 := (abs_le.1 hlip).2
    dsimp only [M, g]; linarith
  have hmid : M ^ 2 / D ≤ ∫ τ in (θ - δ)..(θ + δ), g τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (θ - δ) θ) (hg_cont.intervalIntegrable θ (θ + δ))]
    have hhalf : M ^ 2 / D = M ^ 2 / (2 * D) + M ^ 2 / (2 * D) := by field_simp [hD.ne']; ring
    linarith
  have houter1 : 0 ≤ ∫ τ in (θ - Real.pi / 2)..(θ - δ), g τ :=
    intervalIntegral.integral_nonneg (by linarith) (fun τ _ => hg_nn τ)
  have houter2 : 0 ≤ ∫ τ in (θ + δ)..(θ + Real.pi / 2), g τ :=
    intervalIntegral.integral_nonneg (by linarith) (fun τ _ => hg_nn τ)
  have hsplit : ∫ τ in (θ - Real.pi / 2)..(θ + Real.pi / 2), g τ =
      (∫ τ in (θ - Real.pi / 2)..(θ - δ), g τ) +
      (∫ τ in (θ - δ)..(θ + δ), g τ) +
      (∫ τ in (θ + δ)..(θ + Real.pi / 2), g τ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hM2_div : M ^ 2 / D ≤ Real.pi * D - polyPerim P := by linarith
  have hM2 : M ^ 2 ≤ (Real.pi * D - polyPerim P) * D := by
    have := mul_le_mul_of_nonneg_right hM2_div hD.le
    rwa [div_mul_cancel₀ _ hD.ne'] at this
  have hM_le_sqrt : M ≤ Real.sqrt ((Real.pi * D - polyPerim P) * D) := by
    have := Real.le_sqrt_of_sq_le hM2
    exact this
  dsimp only [M, g] at hM_le_sqrt
  linarith

/-- **Unconditional `O(D^{1/2})` Directional Width Stability for Minimisers (`∀ n ≥ 3`):**
Every direction `θ` of any `n`-minimiser (`n ≥ 3`) satisfies
`minDiam n - √(2 * π * (√3 / 2 - c_n) * minDiam n + 2 * √3) ≤ widthFun P θ`. -/
theorem directional_width_ge_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) (θ : ℝ) :
    minDiam n - Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
      2 * Real.sqrt 3) ≤ widthFun P θ := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := fun x hx y hy => by
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hbase := directional_width_ge_diam_sub_sqrt P hD_pos hdiam_E θ
  have hbarb := (barbier_perim_deficit_le_const hn hA P).2
  have hmul : (Real.pi * minDiam n - polyPerim P) * minDiam n ≤
      2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + 2 * Real.sqrt 3 := by
    have h1 := mul_le_mul_of_nonneg_right hbarb hD_pos.le
    have h2 : (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) +
        2 * Real.sqrt 3 / minDiam n) * minDiam n =
        2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + 2 * Real.sqrt 3 := by
      field_simp [hD_pos.ne']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hmul
  linarith

/-! ### 3. Steiner Centroid, Factor-1 Odd Deficit, Parseval `∫ g̃'² ≥ 9 ∫ g̃²`, and Annular Circularity -/

/-- Intrinsic odd-support Steiner centroid of a convex `m`-gon `P`:
`z₀(P) = (2 / π) ∫_0^π oddSupportFun P θ • uVec θ dθ`. -/
noncomputable def steinerCentroid {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, oddSupportFun P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, oddSupportFun P θ * Real.sin θ]

/-- Odd support function recentered at `steinerCentroid P`:
`centeredOdd P θ = oddSupportFun P θ - ⟨steinerCentroid P, uVec θ⟩`. -/
noncomputable def centeredOdd {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) : ℝ :=
  oddSupportFun P θ - inner ℝ (steinerCentroid P) (uVec θ)

private lemma continuous_centeredOdd {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    Continuous (centeredOdd P) :=
  (continuous_oddSupportFun P).sub (continuous_inner_uVec (steinerCentroid P))

private lemma centeredOdd_add_pi {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    centeredOdd P (θ + Real.pi) = -centeredOdd P θ := by
  unfold centeredOdd
  rw [oddSupportFun_add_pi, uVec_add_pi, inner_neg_right]; ring

private lemma centeredOdd_add_two_pi {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    centeredOdd P (θ + 2 * Real.pi) = centeredOdd P θ := by
  rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring,
    centeredOdd_add_pi, centeredOdd_add_pi, neg_neg]

private lemma integral_cos_sq_two_pi (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hder : ∀ θ ∈ Set.uIcc a (a + 2 * Real.pi),
      HasDerivAt (fun x : ℝ => x / 2 + Real.sin x * Real.cos x / 2) (Real.cos θ ^ 2) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    convert h1.add h2 using 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]; ring

private lemma integral_sin_sq_two_pi (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have hder : ∀ θ ∈ Set.uIcc a (a + 2 * Real.pi),
      HasDerivAt (fun x : ℝ => x / 2 - Real.sin x * Real.cos x / 2) (Real.sin θ ^ 2) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    convert h1.sub h2 using 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi]; ring

private lemma integral_sin_mul_cos_two_pi (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
  have hder : ∀ θ ∈ Set.uIcc a (a + 2 * Real.pi),
      HasDerivAt (fun x : ℝ => Real.sin x ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := fun θ _ => by
    have h := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
  rw [Real.sin_add_two_pi]; ring

private lemma integral_centeredOdd_mul_cos {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), centeredOdd P θ * Real.cos θ = 0 := by
  set z₀ := steinerCentroid P
  have hper : Function.Periodic (fun θ : ℝ => oddSupportFun P θ * Real.cos θ) Real.pi := fun θ => by
    simp only [oddSupportFun_add_pi, Real.cos_add_pi]; ring
  have hcont_g : Continuous (fun θ : ℝ => oddSupportFun P θ * Real.cos θ) :=
    (continuous_oddSupportFun P).mul Real.continuous_cos
  have hodd_2pi : ∫ θ in a..(a + 2 * Real.pi), oddSupportFun P θ * Real.cos θ = Real.pi * z₀ 0 := by
    have hsplit : ∫ θ in a..(a + 2 * Real.pi), oddSupportFun P θ * Real.cos θ =
        (∫ θ in a..(a + Real.pi), oddSupportFun P θ * Real.cos θ) +
        (∫ θ in (a + Real.pi)..(a + 2 * Real.pi), oddSupportFun P θ * Real.cos θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)).symm
    rw [hsplit, show a + 2 * Real.pi = (a + Real.pi) + Real.pi by ring,
      hper.intervalIntegral_add_eq a 0, hper.intervalIntegral_add_eq (a + Real.pi) 0]
    simp only [zero_add, z₀, steinerCentroid, Matrix.cons_val_zero]
    field_simp [Real.pi_pos.ne']; ring
  have hrew : (fun θ : ℝ => centeredOdd P θ * Real.cos θ) =
      fun θ => oddSupportFun P θ * Real.cos θ -
        (z₀ 0 * Real.cos θ ^ 2 + z₀ 1 * (Real.sin θ * Real.cos θ)) := by
    ext θ; unfold centeredOdd; rw [inner_uVec_coords]; ring
  have hc1 : Continuous (fun θ : ℝ => z₀ 0 * Real.cos θ ^ 2) :=
    continuous_const.mul (Real.continuous_cos.pow 2)
  have hc2 : Continuous (fun θ : ℝ => z₀ 1 * (Real.sin θ * Real.cos θ)) :=
    continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)
  have hc12 : Continuous (fun θ : ℝ => z₀ 0 * Real.cos θ ^ 2 + z₀ 1 * (Real.sin θ * Real.cos θ)) :=
    hc1.add hc2
  rw [hrew, intervalIntegral.integral_sub (hcont_g.intervalIntegrable _ _) (hc12.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hodd_2pi, integral_cos_sq_two_pi, integral_sin_mul_cos_two_pi]
  ring

private lemma integral_centeredOdd_mul_sin {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), centeredOdd P θ * Real.sin θ = 0 := by
  set z₀ := steinerCentroid P
  have hper : Function.Periodic (fun θ : ℝ => oddSupportFun P θ * Real.sin θ) Real.pi := fun θ => by
    simp only [oddSupportFun_add_pi, Real.sin_add_pi]; ring
  have hcont_g : Continuous (fun θ : ℝ => oddSupportFun P θ * Real.sin θ) :=
    (continuous_oddSupportFun P).mul Real.continuous_sin
  have hodd_2pi : ∫ θ in a..(a + 2 * Real.pi), oddSupportFun P θ * Real.sin θ = Real.pi * z₀ 1 := by
    have hsplit : ∫ θ in a..(a + 2 * Real.pi), oddSupportFun P θ * Real.sin θ =
        (∫ θ in a..(a + Real.pi), oddSupportFun P θ * Real.sin θ) +
        (∫ θ in (a + Real.pi)..(a + 2 * Real.pi), oddSupportFun P θ * Real.sin θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)).symm
    rw [hsplit, show a + 2 * Real.pi = (a + Real.pi) + Real.pi by ring,
      hper.intervalIntegral_add_eq a 0, hper.intervalIntegral_add_eq (a + Real.pi) 0]
    simp only [zero_add, z₀, steinerCentroid, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [Real.pi_pos.ne']; ring
  have hrew : (fun θ : ℝ => centeredOdd P θ * Real.sin θ) =
      fun θ => oddSupportFun P θ * Real.sin θ -
        (z₀ 0 * (Real.sin θ * Real.cos θ) + z₀ 1 * Real.sin θ ^ 2) := by
    ext θ; unfold centeredOdd; rw [inner_uVec_coords]; ring
  have hc1 : Continuous (fun θ : ℝ => z₀ 0 * (Real.sin θ * Real.cos θ)) :=
    continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)
  have hc2 : Continuous (fun θ : ℝ => z₀ 1 * Real.sin θ ^ 2) :=
    continuous_const.mul (Real.continuous_sin.pow 2)
  have hc12 : Continuous (fun θ : ℝ => z₀ 0 * (Real.sin θ * Real.cos θ) + z₀ 1 * Real.sin θ ^ 2) :=
    hc1.add hc2
  rw [hrew, intervalIntegral.integral_sub (hcont_g.intervalIntegrable _ _) (hc12.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hodd_2pi, integral_sin_mul_cos_two_pi, integral_sin_sq_two_pi]
  ring

/-- **Factor-1 Odd-Support Quadratic Deficit (`∑_k ∫ (g_k'² - g_k²) ≤ π D² / 4 - polyArea P`):**
Direct consequence of `sum_widthPartition_support_eq_two_mul_polyArea` and the parallelogram split. -/
private lemma sum_widthPartition_odd_deficit_le {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) {D : ℝ} (_hD : 0 ≤ D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k)))) (tVec θ) ^ 2 -
         inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k)))) (uVec θ) ^ 2) ≤
      (Real.pi / 4) * D ^ 2 - polyArea P := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have harea := sum_widthPartition_support_eq_two_mul_polyArea P W
  have hpt : ∀ k : Fin W.r,
      (∫ θ in W.β k.castSucc..W.β k.succ,
        ((inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ) ^ 2 -
          inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ) ^ 2) +
         (inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec (θ + Real.pi)) ^ 2 -
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec (θ + Real.pi)) ^ 2))) =
      (1 / 2 : ℝ) * (∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
         inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2)) -
      2 * (∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext hm0 (W.iPos k)) + P.v (cyclicNext hm0 (W.iNeg k)))) (tVec θ) ^ 2 -
         inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext hm0 (W.iPos k)) + P.v (cyclicNext hm0 (W.iNeg k)))) (uVec θ) ^ 2)) := by
    intro k
    set d := P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))
    set c := (1 / 2 : ℝ) • (P.v (cyclicNext hm0 (W.iPos k)) + P.v (cyclicNext hm0 (W.iNeg k)))
    have hcd : Continuous (fun θ => inner ℝ d (uVec θ) ^ 2 - inner ℝ d (tVec θ) ^ 2) :=
      ((continuous_inner_uVec d).pow 2).sub ((continuous_inner_tVec d).pow 2)
    have hcc : Continuous (fun θ => inner ℝ c (tVec θ) ^ 2 - inner ℝ c (uVec θ) ^ 2) :=
      ((continuous_inner_tVec c).pow 2).sub ((continuous_inner_uVec c).pow 2)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((hcd.const_mul (1 / 2 : ℝ)).intervalIntegrable _ _)
        ((hcc.const_mul (2 : ℝ)).intervalIntegrable _ _)]
    congr 1; ext θ
    rw [uVec_add_pi, tVec_add_pi, inner_neg_right, inner_neg_right, neg_sq, neg_sq]
    dsimp only [d, c]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, inner_add_left]
    ring
  have hw_le : ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
         inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) ≤
      Real.pi * D ^ 2 := by
    have hpiece : ∀ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ,
          (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) ≤
        D ^ 2 * (W.β k.succ - W.β k.castSucc) := by
      intro k
      set d := P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))
      have hd_le : ‖d‖ ≤ D := by
        dsimp only [d]; rw [← dist_eq_norm]
        exact hdiam _ (P.v_mem _) _ (P.v_mem _)
      have hle_b : W.β k.castSucc ≤ W.β k.succ := W.hβ_strict.monotone (Fin.castSucc_le_succ k)
      calc ∫ θ in W.β k.castSucc..W.β k.succ, (inner ℝ d (uVec θ) ^ 2 - inner ℝ d (tVec θ) ^ 2)
          ≤ ∫ _ in W.β k.castSucc..W.β k.succ, D ^ 2 := by
            refine intervalIntegral.integral_mono_on hle_b
              ((((continuous_inner_uVec d).pow 2).sub ((continuous_inner_tVec d).pow 2)).intervalIntegrable _ _)
              intervalIntegrable_const fun θ _ => ?_
            have habs : |inner ℝ d (uVec θ)| ≤ D := by
              calc |inner ℝ d (uVec θ)|
                  ≤ ‖d‖ * ‖uVec θ‖ := abs_real_inner_le_norm d (uVec θ)
                _ = ‖d‖ := by rw [norm_uVec, mul_one]
                _ ≤ D := hd_le
            have hsq : inner ℝ d (uVec θ) ^ 2 ≤ D ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            linarith [sq_nonneg (inner ℝ d (tVec θ))]
        _ = D ^ 2 * (W.β k.succ - W.β k.castSucc) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc _ ≤ ∑ k : Fin W.r, D ^ 2 * (W.β k.succ - W.β k.castSucc) :=
            Finset.sum_le_sum fun k _ => hpiece k
      _ = D ^ 2 * ∑ k : Fin W.r, (W.β k.succ - W.β k.castSucc) := by rw [Finset.mul_sum]
      _ = D ^ 2 * (W.β (Fin.last W.r) - W.β 0) := by rw [fin_sum_sub_local]
      _ = Real.pi * D ^ 2 := by rw [W.hβlast, W.hβ0]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum] at harea
  linarith

/-- Translation invariance of the odd-support quadratic deficit `∑_k ∫ (g_k'² - g_k²)`. -/
private lemma sum_widthPartition_centered_odd_deficit_eq {E : Finset Plane} {m : ℕ}
    (P : CyclicPoly E m) (W : WidthPartition P) (z : Plane) :
    ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) - z) (tVec θ) ^ 2 -
         inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) - z) (uVec θ) ^ 2) =
    ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k)))) (tVec θ) ^ 2 -
         inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k)))) (uVec θ) ^ 2) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let c : Fin W.r → Plane := fun k =>
    (1 / 2 : ℝ) • (P.v (cyclicNext hm0 (W.iPos k)) + P.v (cyclicNext hm0 (W.iNeg k)))
  have hodd_eq : ∀ (k : Fin W.r) {θ : ℝ}, W.β k.castSucc ≤ θ → θ ≤ W.β k.succ →
      oddSupportFun P θ = inner ℝ (c k) (uVec θ) := by
    intro k θ h1 h2
    have hp := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iPos k)
      ((W.hiPos_sub k).1.trans h1) (h2.trans (W.hiPos_sub k).2)
    have hn := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iNeg k)
      ((W.hiNeg_sub k).1.trans (by linarith))
      ((by linarith : θ + Real.pi ≤ W.β k.succ + Real.pi).trans (W.hiNeg_sub k).2)
    dsimp only [oddSupportFun, c]
    rw [hp, hn, uVec_add_pi, inner_neg_right, real_inner_smul_left, inner_add_left]; ring
  have hcross : ∀ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (c k) (tVec θ) * inner ℝ z (tVec θ) - inner ℝ (c k) (uVec θ) * inner ℝ z (uVec θ)) =
      oddSupportFun P (W.β k.succ) * inner ℝ z (tVec (W.β k.succ)) -
      oddSupportFun P (W.β k.castSucc) * inner ℝ z (tVec (W.β k.castSucc)) := by
    intro k
    have hder : ∀ θ ∈ Set.uIcc (W.β k.castSucc) (W.β k.succ),
        HasDerivAt (fun τ : ℝ => inner ℝ (c k) (uVec τ) * inner ℝ z (tVec τ))
          (inner ℝ (c k) (tVec θ) * inner ℝ z (tVec θ) - inner ℝ (c k) (uVec θ) * inner ℝ z (uVec θ)) θ :=
      fun θ _ => by
        have h := (hasDerivAt_inner_uVec (c k) θ).mul (hasDerivAt_inner_tVec z θ)
        convert h using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((((continuous_inner_tVec (c k)).mul (continuous_inner_tVec z)).sub
        ((continuous_inner_uVec (c k)).mul (continuous_inner_uVec z))).intervalIntegrable _ _)
    have hle : W.β k.castSucc ≤ W.β k.succ := W.hβ_strict.monotone (Fin.castSucc_le_succ k)
    rw [hodd_eq k hle (le_refl _), hodd_eq k (le_refl _) hle]
    exact hftc
  have hself : ∀ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ, (inner ℝ z (tVec θ) ^ 2 - inner ℝ z (uVec θ) ^ 2) =
      inner ℝ z (uVec (W.β k.succ)) * inner ℝ z (tVec (W.β k.succ)) -
      inner ℝ z (uVec (W.β k.castSucc)) * inner ℝ z (tVec (W.β k.castSucc)) := by
    intro k
    have hder : ∀ θ ∈ Set.uIcc (W.β k.castSucc) (W.β k.succ),
        HasDerivAt (fun τ : ℝ => inner ℝ z (uVec τ) * inner ℝ z (tVec τ))
          (inner ℝ z (tVec θ) ^ 2 - inner ℝ z (uVec θ) ^ 2) θ :=
      fun θ _ => by
        have h := (hasDerivAt_inner_uVec z θ).mul (hasDerivAt_inner_tVec z θ)
        convert h using 1; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((((continuous_inner_tVec z).pow 2).sub ((continuous_inner_uVec z).pow 2)).intervalIntegrable _ _)
  have hexpand : ∀ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (c k - z) (tVec θ) ^ 2 - inner ℝ (c k - z) (uVec θ) ^ 2) =
      (∫ θ in W.β k.castSucc..W.β k.succ, (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2)) -
      2 * (∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (c k) (tVec θ) * inner ℝ z (tVec θ) - inner ℝ (c k) (uVec θ) * inner ℝ z (uVec θ))) +
      (∫ θ in W.β k.castSucc..W.β k.succ, (inner ℝ z (tVec θ) ^ 2 - inner ℝ z (uVec θ) ^ 2)) := by
    intro k
    have h1 : Continuous (fun θ => inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2) :=
      ((continuous_inner_tVec (c k)).pow 2).sub ((continuous_inner_uVec (c k)).pow 2)
    have h2 : Continuous (fun θ => inner ℝ (c k) (tVec θ) * inner ℝ z (tVec θ) -
        inner ℝ (c k) (uVec θ) * inner ℝ z (uVec θ)) :=
      ((continuous_inner_tVec (c k)).mul (continuous_inner_tVec z)).sub
        ((continuous_inner_uVec (c k)).mul (continuous_inner_uVec z))
    have h3 : Continuous (fun θ => inner ℝ z (tVec θ) ^ 2 - inner ℝ z (uVec θ) ^ 2) :=
      ((continuous_inner_tVec z).pow 2).sub ((continuous_inner_uVec z).pow 2)
    have h12 : Continuous (fun θ => (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2) -
        2 * (inner ℝ (c k) (tVec θ) * inner ℝ z (tVec θ) - inner ℝ (c k) (uVec θ) * inner ℝ z (uVec θ))) :=
      h1.sub (h2.const_mul 2)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) ((h2.const_mul 2).intervalIntegrable _ _),
      ← intervalIntegral.integral_add (h12.intervalIntegrable _ _) (h3.intervalIntegrable _ _)]
    congr 1; ext θ
    rw [inner_sub_left, inner_sub_left]; ring
  change ∑ k : Fin W.r, ∫ θ in W.β k.castSucc..W.β k.succ,
      (inner ℝ (c k - z) (tVec θ) ^ 2 - inner ℝ (c k - z) (uVec θ) ^ 2) =
    ∑ k : Fin W.r, ∫ θ in W.β k.castSucc..W.β k.succ,
      (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2)
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, hself]
  have htel1 : ∑ k : Fin W.r,
      (oddSupportFun P (W.β k.succ) * inner ℝ z (tVec (W.β k.succ)) -
       oddSupportFun P (W.β k.castSucc) * inner ℝ z (tVec (W.β k.castSucc))) = 0 := by
    rw [fin_sum_sub_local (fun k : Fin (W.r + 1) => oddSupportFun P (W.β k) * inner ℝ z (tVec (W.β k)))]
    rw [W.hβlast, ← W.hβ0, oddSupportFun_add_pi, tVec_add_pi, inner_neg_right]; ring
  have htel2 : ∑ k : Fin W.r,
      (inner ℝ z (uVec (W.β k.succ)) * inner ℝ z (tVec (W.β k.succ)) -
       inner ℝ z (uVec (W.β k.castSucc)) * inner ℝ z (tVec (W.β k.castSucc))) = 0 := by
    rw [fin_sum_sub_local (fun k : Fin (W.r + 1) => inner ℝ z (uVec (W.β k)) * inner ℝ z (tVec (W.β k)))]
    rw [W.hβlast, ← W.hβ0, uVec_add_pi, tVec_add_pi, inner_neg_right, inner_neg_right]; ring
  rw [htel1, htel2]; ring

/-- **1D Real Cauchy–Schwarz on an Interval (`(∫_u^v |f|)² ≤ (v - u) * ∫_u^v f²`):**
Short elementary proof via non-negativity of `∫ (|f| - t)²`. -/
private lemma sq_integral_abs_le_mul_integral_sq {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : IntervalIntegrable f volume u v) (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume u v) :
    (∫ x in u..v, |f x|) ^ 2 ≤ (v - u) * ∫ x in u..v, f x ^ 2 := by
  have habs_int : IntervalIntegrable (fun x => |f x|) volume u v := hf.abs
  set A : ℝ := ∫ x in u..v, f x ^ 2
  set B : ℝ := ∫ x in u..v, |f x|
  set L : ℝ := v - u
  have hL : 0 ≤ L := sub_nonneg.2 huv
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * L := by
    intro t
    have hnn : 0 ≤ ∫ x in u..v, (|f x| - t) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun x _ => sq_nonneg _
    have hexp : (fun x => (|f x| - t) ^ 2) = fun x => f x ^ 2 - 2 * t * |f x| + t ^ 2 := by
      ext x; rw [sub_sq, sq_abs]; ring
    rw [hexp, intervalIntegral.integral_add
        (hf2.sub (habs_int.const_mul (2 * t))) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (habs_int.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    dsimp only [A, B, L]; linarith
  by_cases hL0 : L = 0
  · have heq : u = v := by dsimp only [L] at hL0; linarith
    dsimp only [A, B, L]; rw [heq]; simp
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have h := hquad (B / L)
    have hmul := mul_le_mul_of_nonneg_right h hLpos.le
    have hsimp : (A - 2 * (B / L) * B + (B / L) ^ 2 * L) * L = A * L - B ^ 2 := by
      field_simp [hL0]; ring
    linarith

/-- **Parseval High-Frequency Wirtinger + Pointwise Bound on `centeredOdd P`:**
For every `P : CyclicPoly E m` with `∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D` (`0 ≤ D`),
`|centeredOdd P θ| ≤ √((9 * π / 32) * ((π / 4) * D² - polyArea P))` for every `θ : ℝ`. -/
private lemma abs_centeredOdd_le_sqrt {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) (θ : ℝ) :
    |centeredOdd P θ| ≤ Real.sqrt ((9 * Real.pi / 32) * ((Real.pi / 4) * D ^ 2 - polyArea P)) := by
  obtain ⟨W⟩ := exists_widthPartition P
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set z₀ := steinerCentroid P
  set a : ℝ := W.β 0
  set b : ℝ := a + 2 * Real.pi
  have hab : a < b := by dsimp only [b]; linarith [Real.pi_pos]
  have hba : b - a = 2 * Real.pi := by dsimp only [b]; ring
  -- Center vectors `ct k` on `[W.β k, W.β (k+1)]` and doubled partition `γ` on `[a, a + 2π]`
  let ct : Fin W.r → Plane := fun k =>
    (1 / 2 : ℝ) • (P.v (cyclicNext hm0 (W.iPos k)) + P.v (cyclicNext hm0 (W.iNeg k))) - z₀
  let γ : Fin (2 * W.r + 1) → ℝ := fun k =>
    if hk : k.1 < W.r then W.β ⟨k.1, by omega⟩
    else W.β ⟨k.1 - W.r, by omega⟩ + Real.pi
  let ct2 : Fin (2 * W.r) → Plane := fun k =>
    if hk : k.1 < W.r then ct ⟨k.1, hk⟩ else ct ⟨k.1 - W.r, by omega⟩
  have hγ_strict : StrictMono γ := by
    intro i j hij
    by_cases hi : i.1 < W.r <;> by_cases hj : j.1 < W.r
    · simp only [γ, hi, hj, ↓reduceDIte]
      exact W.hβ_strict (show (⟨i.1, by omega⟩ : Fin (W.r + 1)) < ⟨j.1, by omega⟩ from hij)
    · simp only [γ, hi, hj, ↓reduceDIte]
      have h1 : W.β ⟨i.1, by omega⟩ < W.β (Fin.last W.r) :=
        W.hβ_strict (by change i.1 < W.r; exact hi)
      have h2 : W.β 0 ≤ W.β ⟨j.1 - W.r, by omega⟩ := W.hβ_strict.monotone (Fin.zero_le _)
      linarith [W.hβ0, W.hβlast]
    · omega
    · simp only [γ, hi, hj, ↓reduceDIte]
      have hlt : W.β ⟨i.1 - W.r, by omega⟩ < W.β ⟨j.1 - W.r, by omega⟩ :=
        W.hβ_strict (show (⟨i.1 - W.r, by omega⟩ : Fin (W.r + 1)) < ⟨j.1 - W.r, by omega⟩ by
          change i.1 - W.r < j.1 - W.r; omega)
      linarith
  have hγ0 : γ 0 = a := by have := W.hr_ge2; simp [γ, a, show 0 < W.r by omega]
  have hγlast : γ (Fin.last (2 * W.r)) = b := by
    have hnot : ¬ (2 * W.r < W.r) := by have := W.hr_ge2; omega
    simp only [γ, Fin.val_last, hnot, ↓reduceDIte, show 2 * W.r - W.r = W.r by omega]
    have h1 : (⟨W.r, by omega⟩ : Fin (W.r + 1)) = Fin.last W.r := rfl
    rw [h1, W.hβlast, ← W.hβ0]; dsimp only [a, b]; ring
  have hct_eq : ∀ (k : Fin W.r) {τ : ℝ}, W.β k.castSucc ≤ τ → τ ≤ W.β k.succ →
      centeredOdd P τ = inner ℝ (ct k) (uVec τ) := by
    intro k τ h1 h2
    have hp := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iPos k)
      ((W.hiPos_sub k).1.trans h1) (h2.trans (W.hiPos_sub k).2)
    have hn := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iNeg k)
      ((W.hiNeg_sub k).1.trans (by linarith))
      ((by linarith : τ + Real.pi ≤ W.β k.succ + Real.pi).trans (W.hiNeg_sub k).2)
    dsimp only [centeredOdd, oddSupportFun, ct]
    rw [hp, hn, uVec_add_pi, inner_neg_right, inner_sub_left, real_inner_smul_left, inner_add_left]
    ring
  have hct2_eq : ∀ (k : Fin (2 * W.r)) {τ : ℝ}, γ k.castSucc ≤ τ → τ ≤ γ k.succ →
      centeredOdd P τ = inner ℝ (ct2 k) (uVec τ) := by
    intro k τ h1 h2
    by_cases hk : k.1 < W.r
    · simp only [ct2, hk, ↓reduceDIte]
      have hc : γ k.castSucc = W.β (⟨k.1, hk⟩ : Fin W.r).castSucc := by
        simp only [γ, Fin.val_castSucc, hk, ↓reduceDIte]; rfl
      have hs : γ k.succ = W.β (⟨k.1, hk⟩ : Fin W.r).succ := by
        by_cases hk' : k.1 + 1 < W.r
        · simp only [γ, Fin.val_succ, hk', ↓reduceDIte]; rfl
        · have heq : k.1 + 1 = W.r := by omega
          simp only [γ, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
          have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
          have hlast : (⟨k.1, hk⟩ : Fin W.r).succ = Fin.last W.r := Fin.ext (by simp [heq])
          rw [h0, hlast, W.hβ0, W.hβlast]
      rw [hc] at h1; rw [hs] at h2
      exact hct_eq ⟨k.1, hk⟩ h1 h2
    · simp only [ct2, hk, ↓reduceDIte]
      have hc : γ k.castSucc = W.β (⟨k.1 - W.r, by omega⟩ : Fin W.r).castSucc + Real.pi := by simp [γ, hk]
      have hs : γ k.succ = W.β (⟨k.1 - W.r, by omega⟩ : Fin W.r).succ + Real.pi := by
        have hk2 : ¬ (k.1 + 1 < W.r) := by omega
        simp only [γ, Fin.val_succ, hk2, ↓reduceDIte]; congr 2; apply Fin.ext; simp; omega
      rw [hc] at h1; rw [hs] at h2
      have hsh := hct_eq ⟨k.1 - W.r, by omega⟩ (τ := τ - Real.pi) (by linarith) (by linarith)
      have hper : centeredOdd P τ = -centeredOdd P (τ - Real.pi) := by
        have := centeredOdd_add_pi P (τ - Real.pi); rwa [sub_add_cancel] at this
      have hu : uVec (τ - Real.pi) = -uVec τ := by
        have := uVec_add_pi (τ - Real.pi); rw [sub_add_cancel] at this
        exact neg_eq_iff_eq_neg.1 this.symm
      rw [hper, hsh, hu, inner_neg_right, neg_neg]
  -- Right-continuous step derivative `g'` defined cleanly as a sum of disjoint `Ico` indicators!
  let g' : ℝ → ℝ := fun τ =>
    ∑ k : Fin (2 * W.r), Set.indicator (Set.Ico (γ k.castSucc) (γ k.succ))
      (fun x => inner ℝ (ct2 k) (tVec x)) τ
  have hIco_disj : ∀ (k j : Fin (2 * W.r)) (x : ℝ),
      x ∈ Set.Ico (γ k.castSucc) (γ k.succ) → x ∈ Set.Ico (γ j.castSucc) (γ j.succ) → k = j := by
    intro k j x hk hj
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : γ k.succ ≤ γ j.castSucc := hγ_strict.monotone (by change k.1 + 1 ≤ j.1; omega)
      linarith [hk.2, hj.1]
    · have hle : γ j.succ ≤ γ k.castSucc := hγ_strict.monotone (by change j.1 + 1 ≤ k.1; omega)
      linarith [hj.2, hk.1]
  have hg'_eq_on : ∀ (k : Fin (2 * W.r)) {x : ℝ}, x ∈ Set.Ico (γ k.castSucc) (γ k.succ) →
      g' x = inner ℝ (ct2 k) (tVec x) := by
    intro k x hx
    dsimp only [g']
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hx _
    · intro j _ hjk
      exact Set.indicator_of_notMem (fun hjx => hjk (hIco_disj j k x hjx hx)) _
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim
  have hex_arc : ∀ {x : ℝ}, a ≤ x → x < b →
      ∃ k : Fin (2 * W.r), x ∈ Set.Ico (γ k.castSucc) (γ k.succ) := by
    intro x hax hxb
    have haux : ∀ n : ℕ, (hn : n ≤ 2 * W.r) → γ 0 ≤ x → x < γ ⟨n, by omega⟩ →
        ∃ k : Fin (2 * W.r), k.1 < n ∧ x ∈ Set.Ico (γ k.castSucc) (γ k.succ) := by
      intro n
      induction n with
      | zero => intro _ h1 h2; exact (not_lt_of_ge h1 h2).elim
      | succ n ih =>
        intro hn h1 h2
        by_cases hlt : x < γ ⟨n, by omega⟩
        · obtain ⟨k, hkn, hkmem⟩ := ih (by omega) h1 hlt
          exact ⟨k, by omega, hkmem⟩
        · push Not at hlt
          refine ⟨⟨n, by omega⟩, by dsimp; omega, hlt, h2⟩
    have hlast_idx : (⟨2 * W.r, by omega⟩ : Fin (2 * W.r + 1)) = Fin.last (2 * W.r) := rfl
    obtain ⟨k, _, hkmem⟩ := haux (2 * W.r) (le_refl _) (by rwa [hγ0]) (by rwa [hlast_idx, hγlast])
    exact ⟨k, hkmem⟩
  have hg'_hasDeriv_right : ∀ x ∈ Set.Ioo a b,
      HasDerivWithinAt (centeredOdd P) (g' x) (Set.Ioi x) x := by
    intro x hx
    obtain ⟨k, hk⟩ := hex_arc hx.1.le hx.2
    rw [hg'_eq_on k hk]
    have hbase : HasDerivWithinAt (fun τ => inner ℝ (ct2 k) (uVec τ))
        (inner ℝ (ct2 k) (tVec x)) (Set.Ioi x) x :=
      (hasDerivAt_inner_uVec (ct2 k) x).hasDerivWithinAt
    refine hbase.congr_of_eventuallyEq ?_ (hct2_eq k hk.1 hk.2.le)
    filter_upwards [Ioo_mem_nhdsGT hk.2] with τ hτ
    exact hct2_eq k (hk.1.trans hτ.1.le) hτ.2.le
  -- Measurability & boundedness of `g'` (hence `MemLp` & `IntervalIntegrable` on any subinterval)
  have hg'_meas : Measurable g' := by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (continuous_inner_tVec (ct2 k)).measurable.indicator measurableSet_Ico
  set B_g' : ℝ := ∑ k : Fin (2 * W.r), ‖ct2 k‖
  have hg'_bound : ∀ x : ℝ, ‖g' x‖ ≤ B_g' := fun x => by
    calc ‖g' x‖
        ≤ ∑ k : Fin (2 * W.r), ‖Set.indicator (Set.Ico (γ k.castSucc) (γ k.succ))
            (fun y => inner ℝ (ct2 k) (tVec y)) x‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin (2 * W.r), ‖ct2 k‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hx : x ∈ Set.Ico (γ k.castSucc) (γ k.succ)
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
          calc |inner ℝ (ct2 k) (tVec x)|
              ≤ ‖ct2 k‖ * ‖tVec x‖ := abs_real_inner_le_norm _ _
            _ = ‖ct2 k‖ := by rw [norm_tVec, mul_one]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  have hg'_int : ∀ u v : ℝ, IntervalIntegrable g' volume u v := fun u v => by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hg'_meas.aestronglyMeasurable B_g'
      (ae_of_all _ hg'_bound)
  have hg'_sq_int : ∀ u v : ℝ, IntervalIntegrable (fun x => g' x ^ 2) volume u v := fun u v => by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hg'_meas.pow_const 2).aestronglyMeasurable (B_g' ^ 2)
      (ae_of_all _ fun x => ?_)
    have hb : |g' x| ≤ B_g' := by simpa [Real.norm_eq_abs] using hg'_bound x
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  -- Complex lifts `gC`, `g'C` for `AddCircle.tsum_sq_fourierCoeffOn` & `fourierCoeffOn_of_hasDeriv_right`
  let gC : ℝ → ℂ := fun x => (centeredOdd P x : ℂ)
  let g'C : ℝ → ℂ := fun x => (g' x : ℂ)
  have hgC_cont : Continuous gC := Complex.continuous_ofReal.comp (continuous_centeredOdd P)
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hgC_L2 : MemLp gC 2 (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨M_gC, hM_gC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgC_cont.continuousOn (s := Set.Icc a b))
    exact MemLp.of_bound hgC_cont.aestronglyMeasurable M_gC
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hM_gC x (Set.Ioc_subset_Icc_self hx))
  have hg'C_L2 : MemLp g'C 2 (volume.restrict (Set.Ioc a b)) := by
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hg'_meas).aestronglyMeasurable B_g'
      (ae_of_all _ fun x => ?_)
    simpa [g'C, Complex.norm_real] using hg'_bound x
  have hg'C_int : IntervalIntegrable g'C volume a b := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (Complex.continuous_ofReal.measurable.comp hg'_meas).aestronglyMeasurable B_g'
      (ae_of_all _ fun x => ?_)
    simpa [g'C, Complex.norm_real] using hg'_bound x
  have hgC_hasDeriv : ∀ x ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt gC (g'C x) (Set.Ioi x) x := fun x hx => by
    rw [min_eq_left hab.le, max_eq_right hab.le] at hx
    exact (hg'_hasDeriv_right x hx).ofReal_comp
  -- Fourier derivative relation: `‖ĉ'(n)‖² = n² * ‖ĉ(n)‖²` for `n ≠ 0`
  have hfcoeff_deriv : ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeffOn hab g'C n‖ ^ 2 = (n : ℝ) ^ 2 * ‖fourierCoeffOn hab gC n‖ ^ 2 := by
    intro n hn
    have hrel := fourierCoeffOn_of_hasDeriv_right hab hn hgC_cont.continuousOn hgC_hasDeriv hg'C_int
    have hper : gC b - gC a = 0 := by
      dsimp only [gC, b]; rw [centeredOdd_add_two_pi, sub_self]
    have hbaC : (b : ℂ) - (a : ℂ) = 2 * (Real.pi : ℂ) := by
      have : ((b - a : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := congrArg Complex.ofReal hba
      push_cast at this; exact this
    rw [hper, mul_zero, zero_sub, hbaC] at hrel
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul_eq : (Complex.I * (n : ℂ)) * fourierCoeffOn hab gC n = fourierCoeffOn hab g'C n := by
      rw [hrel]
      field_simp [hpi_ne, hn_ne, hI_ne]
    rw [← hmul_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  -- Vanishing of even Fourier modes `n = 2 * k`
  have hfcoeff_even : ∀ n : ℤ, Even n → fourierCoeffOn hab gC n = 0 := by
    rintro n ⟨k, rfl⟩
    rw [fourierCoeffOn_eq_integral, hba]
    suffices hzero : ∫ x in a..b, fourier (-(k + k)) (x : AddCircle (2 * Real.pi)) • gC x = 0 by
      rw [hzero, smul_zero]
    have hf_cont : Continuous (fun x : ℝ => fourier (-(k + k)) (x : AddCircle (2 * Real.pi)) • gC x) :=
      ((map_continuous (fourier (-(k + k)))).comp (AddCircle.continuous_mk' _)).smul hgC_cont
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) a (a + Real.pi))
      (hf_cont.intervalIntegrable (μ := volume) (a + Real.pi) b)).symm
    rw [hsplit]
    have hshift : ∫ x in (a + Real.pi)..b, fourier (-(k + k)) (x : AddCircle (2 * Real.pi)) • gC x =
        ∫ x in a..(a + Real.pi), fourier (-(k + k)) ((x + Real.pi : ℝ) : AddCircle (2 * Real.pi)) • gC (x + Real.pi) := by
      have h1 := intervalIntegral.integral_comp_add_right
        (fun y : ℝ => fourier (-(k + k)) (y : AddCircle (2 * Real.pi)) • gC y) Real.pi (a := a) (b := a + Real.pi)
      have hb' : a + Real.pi + Real.pi = b := by dsimp only [b]; ring
      rw [hb'] at h1
      exact h1.symm
    rw [hshift]
    have hneg_pt : ∀ x : ℝ,
        fourier (-(k + k)) ((x + Real.pi : ℝ) : AddCircle (2 * Real.pi)) • gC (x + Real.pi) =
        -(fourier (-(k + k)) (x : AddCircle (2 * Real.pi)) • gC x) := by
      intro x
      have hg_neg : gC (x + Real.pi) = -gC x := by
        dsimp only [gC]; rw [centeredOdd_add_pi, Complex.ofReal_neg]
      have hfour_eq : fourier (-(k + k)) ((x + Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          fourier (-(k + k)) (x : AddCircle (2 * Real.pi)) := by
        rw [fourier_coe_apply, fourier_coe_apply]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
        have hexp_eq : 2 * ↑Real.pi * Complex.I * ↑(-(k + k)) * ↑(x + Real.pi) / ↑(2 * Real.pi) =
            2 * ↑Real.pi * Complex.I * ↑(-(k + k)) * ↑x / ↑(2 * Real.pi) + (-k : ℤ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; field_simp [hpi_ne]; ring
        rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hg_neg, hfour_eq, smul_neg]
    simp_rw [hneg_pt, intervalIntegral.integral_neg]
    ring
  -- Vanishing of `n = ±1` Fourier modes from Steiner centroid choice
  have hfcoeff_pm1 : fourierCoeffOn hab gC 1 = 0 ∧ fourierCoeffOn hab gC (-1) = 0 := by
    have h1 : ∀ s : ℤ, s = 1 ∨ s = -1 → fourierCoeffOn hab gC s = 0 := by
      intro s hs
      rw [fourierCoeffOn_eq_integral, hba]
      suffices hzero : ∫ x in a..b, fourier (-s) (x : AddCircle (2 * Real.pi)) • gC x = 0 by
        rw [hzero, smul_zero]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
      have hrew : (fun x : ℝ => fourier (-s) (x : AddCircle (2 * Real.pi)) • gC x) =
          fun x => ((centeredOdd P x * Real.cos x : ℝ) : ℂ) +
            (-((s : ℝ) : ℂ) * Complex.I) * ((centeredOdd P x * Real.sin x : ℝ) : ℂ) := by
        ext x
        rw [fourier_coe_apply, smul_eq_mul]
        dsimp only [gC]
        have harg : 2 * ↑Real.pi * Complex.I * ↑(-s) * ↑x / ↑(2 * Real.pi) = ((-s * x : ℝ) : ℂ) * Complex.I := by
          push_cast; field_simp [hpi_ne]
        rw [harg, Complex.exp_mul_I]
        rcases hs with rfl | rfl
        · simp; ring
        · simp; ring
      have hc1 : Continuous (fun x : ℝ => ((centeredOdd P x * Real.cos x : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_centeredOdd P).mul Real.continuous_cos)
      have hc2 : Continuous (fun x : ℝ => (-((s : ℝ) : ℂ) * Complex.I) * ((centeredOdd P x * Real.sin x : ℝ) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_centeredOdd P).mul Real.continuous_sin))
      rw [hrew, intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
        integral_centeredOdd_mul_cos P a, integral_centeredOdd_mul_sin P a]
      simp
    exact ⟨h1 1 (Or.inl rfl), h1 (-1) (Or.inr rfl)⟩
  -- Parseval comparison: `9 * ∫_a^b g̃² ≤ ∫_a^b g̃'²`
  have hsum_g := hasSum_sq_fourierCoeffOn hab hgC_L2
  have hsum_g' := hasSum_sq_fourierCoeffOn hab hg'C_L2
  have hterm : ∀ n : ℤ, 9 * ‖fourierCoeffOn hab gC n‖ ^ 2 ≤ ‖fourierCoeffOn hab g'C n‖ ^ 2 := by
    intro n
    by_cases hev : Even n
    · rw [hfcoeff_even n hev, norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    · by_cases h1 : n = 1
      · rw [h1, hfcoeff_pm1.1, norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
      · by_cases hm1 : n = -1
        · rw [hm1, hfcoeff_pm1.2, norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
        · have hn0 : n ≠ 0 := fun h0 => hev (h0 ▸ ⟨0, rfl⟩)
          have hge3 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hnot2 : n ≠ 2 := fun h2 => hev (h2 ▸ ⟨1, rfl⟩)
            have hnotm2 : n ≠ -2 := fun hm2 => hev (hm2 ▸ ⟨-1, rfl⟩)
            have hcases : n ≤ -3 ∨ 3 ≤ n := by omega
            have hsqZ : (9 : ℤ) ≤ n * n := by rcases hcases with h | h <;> nlinarith
            have hsqR : (9 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hsqZ
            linarith
          rw [hfcoeff_deriv n hn0]
          exact mul_le_mul_of_nonneg_right hge3 (sq_nonneg _)
  have htsum_le : 9 * ∑' n : ℤ, ‖fourierCoeffOn hab gC n‖ ^ 2 ≤
      ∑' n : ℤ, ‖fourierCoeffOn hab g'C n‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (hsum_g.summable.mul_left 9) hsum_g'.summable
  rw [tsum_sq_fourierCoeffOn hab hgC_L2, tsum_sq_fourierCoeffOn hab hg'C_L2, hba,
    smul_eq_mul, smul_eq_mul] at htsum_le
  have hL2_full : 9 * ∫ x in a..b, centeredOdd P x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
    have hnorm_g : (fun x : ℝ => ‖gC x‖ ^ 2) = fun x => centeredOdd P x ^ 2 := by
      ext x; simp [gC, Complex.norm_real, sq_abs]
    have hnorm_g' : (fun x : ℝ => ‖g'C x‖ ^ 2) = fun x => g' x ^ 2 := by
      ext x; simp [g'C, Complex.norm_real, sq_abs]
    rw [hnorm_g, hnorm_g'] at htsum_le
    have hpos : 0 < (2 * Real.pi)⁻¹ := inv_pos.2 (by positivity)
    have hmul : (2 * Real.pi)⁻¹ * (9 * ∫ x in a..b, centeredOdd P x ^ 2) ≤
        (2 * Real.pi)⁻¹ * ∫ x in a..b, g' x ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul hpos
  -- Relate `∫_a^b g̃²` and `∫_a^b g̃'²` to `2 * ∑_k ∫_{β_k}^{β_{k+1}} (g̃_k² / g̃_k'²)`
  have hg'_half_eq : ∀ k : Fin W.r,
      ∫ x in W.β k.castSucc..W.β k.succ, g' x ^ 2 =
      ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (tVec x) ^ 2 := by
    intro k
    let k2 : Fin (2 * W.r) := ⟨k.1, by omega⟩
    have hcast : γ k2.castSucc = W.β k.castSucc := by
      simp only [γ, k2, Fin.val_castSucc, k.2, ↓reduceDIte]; rfl
    have hsucc : γ k2.succ = W.β k.succ := by
      by_cases hk' : k.1 + 1 < W.r
      · simp only [γ, k2, Fin.val_succ, hk', ↓reduceDIte]; rfl
      · have heq : k.1 + 1 = W.r := by omega
        simp only [γ, k2, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
        have hlast : k.succ = Fin.last W.r := Fin.ext (by simp [heq])
        rw [h0, hlast, W.hβ0, W.hβlast]
    have hle : W.β k.castSucc ≤ W.β k.succ := W.hβ_strict.monotone (Fin.castSucc_le_succ k)
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ≠ W.β k.succ := by
      rw [ae_iff]; simp
    filter_upwards [hae] with x hxne hxmem
    rw [Set.uIoc_of_le hle] at hxmem
    have hxIco : x ∈ Set.Ico (γ k2.castSucc) (γ k2.succ) := by
      rw [hcast, hsucc]
      exact ⟨hxmem.1.le, lt_of_le_of_ne hxmem.2 hxne⟩
    rw [hg'_eq_on k2 hxIco]
    simp [ct2, k2, k.2]
  have hg'_shift_sq : ∀ x ∈ Set.Ico a (a + Real.pi), g' (x + Real.pi) ^ 2 = g' x ^ 2 := by
    intro x hx
    have hax : a ≤ x := hx.1
    have hxb : x < b := lt_of_lt_of_le hx.2 (by dsimp only [b]; linarith [Real.pi_pos])
    obtain ⟨k2, hk2⟩ := hex_arc hax hxb
    have hk_lt : k2.1 < W.r := by
      by_contra hge
      push Not at hge
      have h1 : γ ⟨W.r, by omega⟩ ≤ γ k2.castSucc :=
        hγ_strict.monotone (by change W.r ≤ k2.1; exact hge)
      have h2 : γ ⟨W.r, by omega⟩ = a + Real.pi := by
        simp only [γ, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
        rw [h0]
      linarith [hk2.1, hx.2]
    let k : Fin W.r := ⟨k2.1, hk_lt⟩
    let k2' : Fin (2 * W.r) := ⟨k2.1 + W.r, by omega⟩
    have hc1 : γ k2.castSucc = W.β k.castSucc := by simp [γ, k, hk_lt]
    have hs1 : γ k2.succ = W.β k.succ := by
      by_cases hk' : k2.1 + 1 < W.r
      · simp [γ, k, hk']
      · have heq : k2.1 + 1 = W.r := by omega
        simp only [γ, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
        have hlast : k.succ = Fin.last W.r := Fin.ext (by simp [k, heq])
        rw [h0, hlast, W.hβ0, W.hβlast]
    have hc2 : γ k2'.castSucc = W.β k.castSucc + Real.pi := by
      have hnot : ¬ (k2.1 + W.r < W.r) := by omega
      simp only [γ, k2', Fin.val_castSucc, hnot, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    have hs2 : γ k2'.succ = W.β k.succ + Real.pi := by
      have hnot : ¬ (k2.1 + W.r + 1 < W.r) := by omega
      simp only [γ, k2', Fin.val_succ, hnot, ↓reduceDIte]
      have hidx : (⟨k2.1 + W.r + 1 - W.r, by omega⟩ : Fin (W.r + 1)) = k.succ := Fin.ext (by simp [k]; omega)
      rw [hidx]
    have hx' : x + Real.pi ∈ Set.Ico (γ k2'.castSucc) (γ k2'.succ) := by
      rw [hc2, hs2]; rw [hc1, hs1] at hk2
      exact ⟨by linarith [hk2.1], by linarith [hk2.2]⟩
    rw [hg'_eq_on k2 hk2, hg'_eq_on k2' hx']
    have hnot' : ¬ (k2.1 + W.r < W.r) := by omega
    have hct_same : ct2 k2' = ct2 k2 := by
      simp only [ct2, k2', hk_lt, hnot', ↓reduceDIte, Nat.add_sub_cancel]
    rw [hct_same, tVec_add_pi, inner_neg_right, neg_sq]
  have hint_g'_full : ∫ x in a..b, g' x ^ 2 =
      2 * ∑ k : Fin W.r, ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (tVec x) ^ 2 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg'_sq_int a (a + Real.pi)) (hg'_sq_int (a + Real.pi) b)).symm
    have hsecond : ∫ x in (a + Real.pi)..b, g' x ^ 2 = ∫ x in a..(a + Real.pi), g' x ^ 2 := by
      have h1 := intervalIntegral.integral_comp_add_right (fun y => g' y ^ 2) Real.pi (a := a) (b := a + Real.pi)
      have hb' : a + Real.pi + Real.pi = b := by dsimp only [b]; ring
      rw [hb'] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ x ∂volume, x ≠ a + Real.pi := by rw [ae_iff]; simp
      filter_upwards [hae] with x hxne hxmem
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hxmem
      exact hg'_shift_sq x ⟨hxmem.1.le, lt_of_le_of_ne hxmem.2 hxne⟩
    have hfirst : ∫ x in a..(a + Real.pi), g' x ^ 2 =
        ∑ k : Fin W.r, ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (tVec x) ^ 2 := by
      have hsum := sum_integral_fin W.β (fun x => g' x ^ 2) (fun k => hg'_sq_int _ _)
      rw [W.hβlast, ← W.hβ0] at hsum
      change ∫ x in W.β 0..(W.β 0 + Real.pi), g' x ^ 2 = _
      rw [← hsum]
      exact Finset.sum_congr rfl fun k _ => hg'_half_eq k
    rw [hsplit, hsecond, hfirst]; ring
  have hint_g_full : ∫ x in a..b, centeredOdd P x ^ 2 =
      2 * ∑ k : Fin W.r, ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (uVec x) ^ 2 := by
    have hcont_sq : Continuous (fun x => centeredOdd P x ^ 2) := (continuous_centeredOdd P).pow 2
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ := volume) a (a + Real.pi))
      (hcont_sq.intervalIntegrable (μ := volume) (a + Real.pi) b)).symm
    have hsecond : ∫ x in (a + Real.pi)..b, centeredOdd P x ^ 2 =
        ∫ x in a..(a + Real.pi), centeredOdd P x ^ 2 := by
      have h1 := intervalIntegral.integral_comp_add_right (fun y => centeredOdd P y ^ 2) Real.pi
        (a := a) (b := a + Real.pi)
      have hb' : a + Real.pi + Real.pi = b := by dsimp only [b]; ring
      rw [hb'] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [centeredOdd_add_pi, neg_sq]
    have hfirst : ∫ x in a..(a + Real.pi), centeredOdd P x ^ 2 =
        ∑ k : Fin W.r, ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (uVec x) ^ 2 := by
      have hsum := sum_integral_fin W.β (fun x => centeredOdd P x ^ 2)
        (fun k => hcont_sq.intervalIntegrable _ _)
      rw [W.hβlast, ← W.hβ0] at hsum
      change ∫ x in W.β 0..(W.β 0 + Real.pi), centeredOdd P x ^ 2 = _
      rw [← hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hle : W.β k.castSucc ≤ W.β k.succ := W.hβ_strict.monotone (Fin.castSucc_le_succ k)
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hle] at hx
      rw [hct_eq k hx.1 hx.2]
    rw [hsplit, hsecond, hfirst]; ring
  -- Combine `9 * ∑ ∫ g̃² ≤ ∑ ∫ g̃'²` with translation-invariant factor-1 deficit
  set S_g : ℝ := ∑ k : Fin W.r, ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (uVec x) ^ 2
  set S_g' : ℝ := ∑ k : Fin W.r, ∫ x in W.β k.castSucc..W.β k.succ, inner ℝ (ct k) (tVec x) ^ 2
  have h9 : 9 * S_g ≤ S_g' := by rw [hint_g_full, hint_g'_full] at hL2_full; linarith
  have hdef : S_g' - S_g ≤ (Real.pi / 4) * D ^ 2 - polyArea P := by
    have h1 := sum_widthPartition_centered_odd_deficit_eq P W z₀
    have h2 := sum_widthPartition_odd_deficit_le P W hD hdiam
    have hsub : S_g' - S_g = ∑ k : Fin W.r,
        ∫ x in W.β k.castSucc..W.β k.succ, (inner ℝ (ct k) (tVec x) ^ 2 - inner ℝ (ct k) (uVec x) ^ 2) := by
      dsimp only [S_g', S_g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (intervalIntegral.integral_sub
        (((continuous_inner_tVec (ct k)).pow 2).intervalIntegrable _ _)
        (((continuous_inner_uVec (ct k)).pow 2).intervalIntegrable _ _)).symm
    rw [hsub]; exact (h1.trans_le h2)
  have hSg'_le : S_g' ≤ (9 / 8 : ℝ) * ((Real.pi / 4) * D ^ 2 - polyArea P) := by linarith
  -- Pointwise bound via IVT zero of `centeredOdd P` + symmetric 1D Cauchy–Schwarz!
  obtain ⟨θ₀, ⟨hθ₀_lo, hθ₀_hi⟩, hθ₀_zero⟩ :=
    exists_antiperiodic_eq_zero (continuous_centeredOdd P) (centeredOdd_add_pi P) a
  have hθ₀_pi_zero : centeredOdd P (θ₀ + Real.pi) = 0 := by
    rw [centeredOdd_add_pi, hθ₀_zero, neg_zero]
  -- Shift `θ` by `k * π` into `[θ₀, θ₀ + π]` preserving `|centeredOdd P θ|`
  set q : ℤ := ⌊(θ - θ₀) / Real.pi⌋
  set θ' : ℝ := θ - (q : ℝ) * Real.pi
  have hθ'_lo : θ₀ ≤ θ' := by
    have h := Int.floor_le ((θ - θ₀) / Real.pi)
    have h1 := mul_le_mul_of_nonneg_right h Real.pi_pos.le
    rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1
    dsimp only [θ', q]; linarith
  have hθ'_hi : θ' ≤ θ₀ + Real.pi := by
    have h := Int.lt_floor_add_one ((θ - θ₀) / Real.pi)
    have h1 := mul_lt_mul_of_pos_right h Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1
    dsimp only [θ', q]; linarith
  have habs_eq : |centeredOdd P θ'| = |centeredOdd P θ| := by
    have hshift_abs : ∀ (m : ℤ) (x : ℝ), |centeredOdd P (x + (m : ℝ) * Real.pi)| = |centeredOdd P x| := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [show x + ((n + 1 : ℤ) : ℝ) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi by push_cast; ring,
          centeredOdd_add_pi, abs_neg]
        simpa using ih x
      | pred n ih =>
        intro x
        have hstep := centeredOdd_add_pi P (x + ((-n - 1 : ℤ) : ℝ) * Real.pi)
        rw [show x + ((-n - 1 : ℤ) : ℝ) * Real.pi + Real.pi = x + ((-n : ℤ) : ℝ) * Real.pi by push_cast; ring] at hstep
        have := congrArg abs hstep
        rw [abs_neg] at this
        rw [← this]; simpa using ih x
    have h := hshift_abs q θ'
    rw [show θ' + (q : ℝ) * Real.pi = θ by dsimp only [θ']; ring] at h
    exact h.symm
  -- Apply FTC on `[θ₀, θ']` and `[θ', θ₀ + π]`, both inside `[a, b]`!
  have hftc1 : centeredOdd P θ' = ∫ x in θ₀..θ', g' x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hθ'_lo
      (continuous_centeredOdd P).continuousOn
      (fun x hx => hg'_hasDeriv_right x ⟨lt_of_le_of_lt hθ₀_lo hx.1,
        lt_of_lt_of_le hx.2 (by dsimp only [b]; linarith)⟩)
      (hg'_int θ₀ θ')
    rw [hθ₀_zero, sub_zero] at h; exact h.symm
  have hftc2 : -centeredOdd P θ' = ∫ x in θ'..(θ₀ + Real.pi), g' x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hθ'_hi
      (continuous_centeredOdd P).continuousOn
      (fun x hx => hg'_hasDeriv_right x ⟨lt_of_le_of_lt (hθ₀_lo.trans hθ'_lo) hx.1,
        lt_of_lt_of_le hx.2 (by dsimp only [b]; linarith)⟩)
      (hg'_int θ' (θ₀ + Real.pi))
    rw [hθ₀_pi_zero, zero_sub] at h; exact h.symm
  have h1_abs : |centeredOdd P θ'| ≤ ∫ x in θ₀..θ', |g' x| := by
    rw [hftc1]
    exact intervalIntegral.abs_integral_le_integral_abs hθ'_lo
  have h2_abs : |centeredOdd P θ'| ≤ ∫ x in θ'..(θ₀ + Real.pi), |g' x| := by
    rw [← abs_neg, hftc2]
    exact intervalIntegral.abs_integral_le_integral_abs hθ'_hi
  have h2g : 2 * |centeredOdd P θ'| ≤ ∫ x in θ₀..(θ₀ + Real.pi), |g' x| := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hg'_int θ₀ θ').abs) ((hg'_int θ' (θ₀ + Real.pi)).abs)
    linarith
  have hcs := sq_integral_abs_le_mul_integral_sq (by linarith [Real.pi_pos] : θ₀ ≤ θ₀ + Real.pi)
    (hg'_int θ₀ (θ₀ + Real.pi)) (hg'_sq_int θ₀ (θ₀ + Real.pi))
  rw [add_sub_cancel_left] at hcs
  -- Show `∫_{θ₀}^{θ₀ + π} g'² = S_g'` by `π`-periodicity of `g'²` on `[a, a + 2π)`!
  have hint_θ₀ : ∫ x in θ₀..(θ₀ + Real.pi), g' x ^ 2 = S_g' := by
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg'_sq_int θ₀ (a + Real.pi)) (hg'_sq_int (a + Real.pi) (θ₀ + Real.pi))).symm
    have hshift : ∫ x in (a + Real.pi)..(θ₀ + Real.pi), g' x ^ 2 = ∫ x in a..θ₀, g' x ^ 2 := by
      have h1 := intervalIntegral.integral_comp_add_right (fun y => g' y ^ 2) Real.pi (a := a) (b := θ₀)
      rw [← h1]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ x ∂volume, x ≠ a + Real.pi := by rw [ae_iff]; simp
      filter_upwards [hae] with x hxne hxmem
      rw [Set.uIoc_of_le hθ₀_lo] at hxmem
      exact hg'_shift_sq x ⟨hxmem.1.le, lt_of_le_of_ne (hxmem.2.trans hθ₀_hi) hxne⟩
    have hcomb : ∫ x in θ₀..(θ₀ + Real.pi), g' x ^ 2 = ∫ x in a..(a + Real.pi), g' x ^ 2 := by
      rw [hsplit1, hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
        (hg'_sq_int a θ₀) (hg'_sq_int θ₀ (a + Real.pi))]
    rw [hcomb]
    have hsum := sum_integral_fin W.β (fun x => g' x ^ 2) (fun k => hg'_sq_int _ _)
    rw [W.hβlast, ← W.hβ0] at hsum
    change ∫ x in W.β 0..(W.β 0 + Real.pi), g' x ^ 2 = S_g'
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => hg'_half_eq k
  rw [hint_θ₀] at hcs
  have h4sq : 4 * |centeredOdd P θ'| ^ 2 ≤ Real.pi * S_g' := by
    have hsq := pow_le_pow_left₀ (by positivity) h2g 2
    nlinarith
  have hsq_final : |centeredOdd P θ| ^ 2 ≤ (9 * Real.pi / 32) * ((Real.pi / 4) * D ^ 2 - polyArea P) := by
    rw [← habs_eq]
    have hmul := mul_le_mul_of_nonneg_left hSg'_le Real.pi_pos.le
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_final

/-- Every point `x ∈ convexHull ℝ E` satisfies `⟨x, uVec θ⟩ ≤ supportFun P θ`. -/
private lemma inner_le_supportFun_of_mem_convexHull {E : Finset Plane} {m : ℕ}
    (P : CyclicPoly E m) {x : Plane} (hx : x ∈ convexHull ℝ (E : Set Plane)) (θ : ℝ) :
    inner ℝ x (uVec θ) ≤ supportFun P θ := by
  let H : Set Plane := {y : Plane | inner ℝ y (uVec θ) ≤ supportFun P θ}
  have hH_conv : Convex ℝ H := by
    intro y hy z hz a b ha hb hab
    change inner ℝ y (uVec θ) ≤ supportFun P θ at hy
    change inner ℝ z (uVec θ) ≤ supportFun P θ at hz
    change inner ℝ (a • y + b • z) (uVec θ) ≤ supportFun P θ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hy ha
    have h2 := mul_le_mul_of_nonneg_left hz hb
    have hsum : a * supportFun P θ + b * supportFun P θ = supportFun P θ := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hE_sub : (E : Set Plane) ⊆ H := fun y hy => by
    obtain ⟨i, rfl⟩ := P.v_surj y hy
    exact Finset.le_sup' (fun j : Fin m => inner ℝ (P.v j) (uVec θ)) (Finset.mem_univ i)
  exact convexHull_min hE_sub hH_conv hx

/-- Hahn–Banach inner-disk criterion: if `⟨z₀, uVec θ⟩ + r ≤ supportFun P θ` for every `θ`,
then `Metric.closedBall z₀ r ⊆ convexHull ℝ (A : Set Plane)`. -/
private lemma closedBall_subset_convexHull_of_supportFun_ge {A : Finset Plane} {m : ℕ}
    (P : CyclicPoly (extremePts A) m) (z₀ : Plane) (r : ℝ)
    (hsupp : ∀ θ : ℝ, inner ℝ z₀ (uVec θ) + r ≤ supportFun P θ) :
    Metric.closedBall z₀ r ⊆ convexHull ℝ (A : Set Plane) := by
  intro x hx
  by_contra hnot
  have hconv : Convex ℝ (convexHull ℝ (A : Set Plane)) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (A : Set Plane)) := A.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  -- Represent the continuous linear functional `f` as `y ↦ ⟨w, y⟩` on `Plane`
  let e0 : Plane := !₂[1, 0]
  let e1 : Plane := !₂[0, 1]
  let w : Plane := !₂[f e0, f e1]
  have hf_eq : ∀ y : Plane, f y = inner ℝ y w := by
    intro y
    have hy : y = y 0 • e0 + y 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1]
    conv_lhs => rw [hy, map_add, map_smul, map_smul]
    rw [inner_plane_coords]
    simp [w, smul_eq_mul]
  have hAne : (extremePts A).Nonempty := ⟨P.v ⟨0, by have := P.hm; omega⟩, P.v_mem _⟩
  obtain ⟨y₀, hy₀⟩ := hAne
  have hy₀_hull : y₀ ∈ convexHull ℝ (A : Set Plane) :=
    subset_convexHull ℝ (A : Set Plane) (extremePts_subset A hy₀)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h1 := hlt_u y₀ hy₀_hull
    rw [hf_eq, hw0, inner_zero_right] at h1
    rw [hf_eq, hw0, inner_zero_right] at hu_lt
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  set v : Plane := (‖w‖⁻¹) • w
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨θ, hθ⟩ := exists_uVec_of_norm_one hv_norm
  have hsupp_lt : supportFun P θ < inner ℝ x (uVec θ) := by
    have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by have := P.hm; omega⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_fin (fun k : Fin m => inner ℝ (P.v k) (uVec θ))
    have hEq : supportFun P θ = inner ℝ (P.v i) (uVec θ) := hi
    rw [hEq]
    have hi_hull : P.v i ∈ convexHull ℝ (A : Set Plane) :=
      subset_convexHull ℝ (A : Set Plane) (extremePts_subset A (P.v_mem i))
    have h1 := hlt_u (P.v i) hi_hull
    rw [hf_eq] at h1 hu_lt
    have hscale : ∀ y : Plane, inner ℝ y (uVec θ) = ‖w‖⁻¹ * inner ℝ y w := fun y => by
      rw [hθ]; dsimp only [v]; rw [real_inner_smul_right]
    rw [hscale (P.v i), hscale x]
    exact mul_lt_mul_of_pos_left (lt_trans h1 hu_lt) (inv_pos.2 hw_pos)
  have hx_le : inner ℝ x (uVec θ) ≤ inner ℝ z₀ (uVec θ) + r := by
    have hdist : ‖x - z₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : inner ℝ (x - z₀) (uVec θ) ≤ ‖x - z₀‖ * ‖uVec θ‖ := real_inner_le_norm _ _
    rw [norm_uVec, mul_one, inner_sub_left] at h1
    linarith
  linarith [hsupp θ]

/-- **Unconditional Simultaneous Outer & Inner `O(D^{1/2})` Steiner Annular Circularity (`∀ n ≥ 3`):**
For every `n ≥ 3`, every `n`-point diameter minimiser `A`, and any convex-hull polygon
`P : CyclicPoly (extremePts A) m`, around the explicit shared center `z₀ := steinerCentroid P`:
1. **Outer disk:** `∀ x ∈ A, dist x z₀ ≤ D / 2 + (3 * π / 8) * √((√3 / 2 - c_n) * D + √3 / π)`.
2. **Sharp inner inscribed disk:**
   `Metric.closedBall z₀ (D / 2 - (1 / 2) * √(2 * π * (√3 / 2 - c_n) * D + 2 * √3) - (3 * π / 8) * √((√3 / 2 - c_n) * D + √3 / π)) ⊆ convexHull ℝ (A : Set Plane)`.
3. **Clean absolute-constant inner disk (`C_in = 3 > 2.8947`, non-vacuous for `D > 36`):**
   `Metric.closedBall z₀ (D / 2 - 3 * √D) ⊆ convexHull ℝ (A : Set Plane)`. -/
theorem steiner_annular_circularity_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) :
    let z₀ := steinerCentroid P
    let D := minDiam n
    let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    (∀ x ∈ A, dist x z₀ ≤ D / 2 + E_out) ∧
    (Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane)) ∧
    (Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane)) := by
  intro z₀ D c E_out E_w
  have hD_ge1 : 1 ≤ D := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < D := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D := fun x hx y hy => by
    dsimp only [D]
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have harea := (linear_isodiametric_area_stability hn hA P).1
  have hodd_bound : ∀ θ : ℝ, |centeredOdd P θ| ≤ E_out := by
    intro θ
    have h1 := abs_centeredOdd_le_sqrt P hD_pos.le hdiam_E θ
    have hmul : (9 * Real.pi / 32) * ((Real.pi / 4) * D ^ 2 - polyArea P) ≤
        (3 * Real.pi / 8) ^ 2 * ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi) := by
      have h2 := mul_le_mul_of_nonneg_left harea (by positivity : (0 : ℝ) ≤ 9 * Real.pi / 32)
      have heq : (9 * Real.pi / 32) * ((Real.pi / 2) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / 2) =
          (3 * Real.pi / 8) ^ 2 * ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi) := by
        field_simp [Real.pi_pos.ne']; ring
      dsimp only [D, c] at heq ⊢
      linarith
    have hsqrt := Real.sqrt_le_sqrt hmul
    have hrhs : Real.sqrt ((3 * Real.pi / 8) ^ 2 * ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)) = E_out := by
      dsimp only [E_out]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    exact h1.trans (hsqrt.trans_eq hrhs)
  have hsplit_supp : ∀ θ : ℝ,
      supportFun P θ - inner ℝ z₀ (uVec θ) = (1 / 2 : ℝ) * widthFun P θ + centeredOdd P θ := by
    intro θ; unfold centeredOdd widthFun oddSupportFun; ring
  -- Part 1: Outer disk
  have hout : ∀ x ∈ A, dist x z₀ ≤ D / 2 + E_out := by
    intro x hx
    by_cases hxz : x = z₀
    · rw [hxz, dist_self]; positivity
    · have hpos : 0 < ‖x - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
      set v : Plane := (‖x - z₀‖⁻¹) • (x - z₀)
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
          inv_mul_cancel₀ hpos.ne']
      obtain ⟨θ, hθ⟩ := exists_uVec_of_norm_one hv_norm
      have hdist_eq : dist x z₀ = inner ℝ (x - z₀) (uVec θ) := by
        rw [dist_eq_norm, hθ]; dsimp only [v]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
      have hx_hull : x ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane) := by
        rw [← convexHull_extremePts A]
        exact subset_convexHull ℝ (A : Set Plane) hx
      have hle_supp := inner_le_supportFun_of_mem_convexHull P hx_hull θ
      have hw_le := widthFun_le_diam P hdiam_E θ
      have hodd_le := (abs_le.1 (hodd_bound θ)).2
      rw [hdist_eq, inner_sub_left]
      linarith [hsplit_supp θ]
  -- Part 2: Sharp inner disk
  have hin_sharp : Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane) := by
    refine closedBall_subset_convexHull_of_supportFun_ge P z₀ (D / 2 - E_w - E_out) fun θ => ?_
    have hw_ge := directional_width_ge_of_isMinimiser hn hA P θ
    have hodd_ge := (abs_le.1 (hodd_bound θ)).1
    have hw_ge' : D - 2 * E_w ≤ widthFun P θ := by
      dsimp only [D, c, E_w]; linarith
    linarith [hsplit_supp θ]
  -- Part 3: Clean absolute-constant inner disk (`C_in = 3 > 2.8947`)
  have hin_abs : Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane) := by
    refine (Metric.closedBall_subset_closedBall ?_).trans hin_sharp
    have hc_nn : 0 ≤ c := zero_le_secondOrderDefect n
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3_lt : Real.sqrt 3 < (17321 / 10000 : ℝ) := by nlinarith
    have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
    have hEw_le : E_w ≤ (15 / 10 : ℝ) * Real.sqrt D := by
      have hrad : 2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3 ≤ 9 * D := by
        have h1 : 2 * Real.pi * (Real.sqrt 3 / 2 - c) * D ≤ Real.pi * Real.sqrt 3 * D := by
          have : 0 ≤ 2 * Real.pi * c * D := by positivity
          linarith
        have h2 : 2 * Real.sqrt 3 ≤ 2 * Real.sqrt 3 * D := by nlinarith
        have h3 : Real.pi * Real.sqrt 3 + 2 * Real.sqrt 3 ≤ 9 := by nlinarith
        nlinarith
      have hsq := Real.sqrt_le_sqrt hrad
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
      dsimp only [E_w]; linarith
    have hEout_le : E_out ≤ (15 / 10 : ℝ) * Real.sqrt D := by
      have hdiv_lt : Real.sqrt 3 / Real.pi < (56 / 100 : ℝ) := by
        rw [div_lt_iff₀ Real.pi_pos]; nlinarith
      have hrad : (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi ≤ (143 / 100 : ℝ) * D := by
        have h1 : (Real.sqrt 3 / 2 - c) * D ≤ (Real.sqrt 3 / 2) * D := by
          have : 0 ≤ c * D := by positivity
          linarith
        have h2 : Real.sqrt 3 / Real.pi ≤ (56 / 100 : ℝ) * D := by nlinarith
        nlinarith
      have hsq := Real.sqrt_le_sqrt hrad
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hrt143 : Real.sqrt (143 / 100 : ℝ) < (12 / 10 : ℝ) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 143 / 100), Real.sqrt_nonneg (143 / 100 : ℝ)]
      have hcoef : 3 * Real.pi / 8 < (118 / 100 : ℝ) := by linarith
      have hprod : (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi) ≤
          (118 / 100 : ℝ) * ((12 / 10 : ℝ) * Real.sqrt D) := by
        have h1 : Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi) ≤ (12 / 10 : ℝ) * Real.sqrt D := by
          nlinarith [Real.sqrt_nonneg D]
        exact mul_le_mul hcoef.le h1 (Real.sqrt_nonneg _) (by norm_num)
      dsimp only [E_out]
      nlinarith [Real.sqrt_nonneg D]
    linarith
  exact ⟨hout, hin_sharp, hin_abs⟩

end Erdos103
