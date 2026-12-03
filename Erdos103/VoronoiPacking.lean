module

public import Erdos103.Defs
public import Erdos103.BezdekFodor8
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Universal Planar Voronoi–Cap Packing Inequality

Self-contained, `sorry`-free measure-theoretic proof — avoiding a triangulation of the full
packing point set (using only a hull fan-triangle area decomposition) — of a universal
Groemer (1960) / Oler (1961) / Folkman–Graham (1969)-type planar packing inequality (with
perimeter coefficient `1 / √3`, slightly weaker than Groemer–Oler's sharp `1 / 2` perimeter
coefficient, yet already strong enough to eliminate quadrilateral hulls `m = 4` at `n = 11` with
`17.01 < 10 √3`; cf. Fejes Tóth 1953, Jung 1901) for finite unit-separated planar sets:

For every finite unit-separated set `A ⊂ ℝ²` (`IsSeparated' 1 (A : Set Plane)`) whose
extreme points form a convex `m`-gon `P : CyclicPoly (extremePts A) m` (`3 ≤ m`),
```
  (A.card : ℝ) ≤ (2 / √3) * polyArea P + (1 / √3) * polyPerim P + 1.
```

## Proof Architecture (Avoiding Full Point-Set Triangulation & Euler's Formula)
Let `K := convexHull ℝ (A : Set Plane)`, `Q := {x | ∃ y ∈ K, dist x y ≤ 1 / 2}`, and `R := 1 / √3`.
1. **Parallel-body upper bound:** Nearest-point projection onto `K` covers `Q` by `m - 2` fan
   triangles from `P.v 0`, `m` outward edge rectangles of width `1 / 2`, and `m` exterior
   normal sectors of radius `1 / 2` whose angles sum to `2 π`, giving
   `volume Q ≤ ENNReal.ofReal (polyArea P + polyPerim P / 2 + π / 4)`.
2. **Disjoint trimmed Voronoi cells:** Define strict cells
   `W'(p) := {x ∈ Metric.ball p R | x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}`.
   - Pairwise disjointness of Voronoi caps `C_q` inside `B(p, 1/√3)` follows in 2 lines from
     the Jung identity `‖a - b‖² + ‖b - c‖² + ‖c - a‖² + ‖a + b + c‖² = 3 (‖a‖² + ‖b‖² + ‖c‖²)`.
   - Disjointness of `B(p, 1/√3) \ Q` from every Voronoi cap `C_q` follows in 3 lines from
     the parallelogram law `‖x - p‖² + ‖x - q‖² = 2 ‖x - (p + q)/2‖² + (1/2) ‖p - q‖²`.
   - For interior points `p ∈ A \ E`, `B(p, 1/√3)` avoids all exterior normal cones (`5/4 > 1/3`),
     and any overlapping edge caps are nested (`K_j ⊆ K_k`), yielding `volume (W' p) ≥ √3 / 2`.
   - Summing the analogous corner lower bounds over `v ∈ E` (`∑ θ_i = (m - 2) π`) cancels `π / 4`
     and yields `(A.card : ℝ) ≤ (2 / √3) * polyArea P + (1 / √3) * polyPerim P + 1`.
-/

open scoped BigOperators Real ENNReal Classical
open MeasureTheory

namespace Erdos103.VoronoiPacking

open Erdos103.BezdekFodor8

/-! ### 1. Measure-Preserving Coordinates, Isometries, & Basic 2D Volumes -/

/-- Canonical measurable equivalence `Plane ≃ᵐ ℝ × ℝ` sending `p ↦ (p 0, p 1)`. -/
private def planeToProd : Plane ≃ᵐ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun x := !₂[x.1, x.2]
  left_inv p := by apply plane_ext <;> simp
  right_inv x := by ext <;> simp
  measurable_toFun :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurable.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable
  measurable_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable

@[simp] private lemma planeToProd_apply (p : Plane) : planeToProd p = (p 0, p 1) := rfl

@[simp] private lemma planeToProd_symm_apply (x : ℝ × ℝ) : planeToProd.symm x = !₂[x.1, x.2] := rfl

/-- `planeToProd` preserves 2D Lebesgue measure `volume`. -/
private lemma volume_preserving_planeToProd :
    MeasurePreserving planeToProd (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) := by
  have h : (planeToProd : Plane → ℝ × ℝ) = (MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ WithLp.ofLp := rfl
  rw [h]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_plane_eq_prod (S : Set Plane) :
    volume S = volume (planeToProd '' S) := by
  have h := volume_preserving_planeToProd.measure_preimage_emb planeToProd.measurableEmbedding
    (planeToProd '' S)
  rw [Set.preimage_image_eq _ planeToProd.injective] at h
  exact h

private lemma volume_image_add_left (p₀ : Plane) (S : Set Plane) :
    volume ((fun y => p₀ + y) '' S) = volume S := by
  have heq : (fun y => p₀ + y) '' S = (fun y => (-p₀) + y) ⁻¹' S := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨(-p₀) + x, hx, by abel⟩
  rw [heq, MeasureTheory.measure_preimage_add]

/-- `orthoFrameIsometry p₀ e₁ e₂` preserves 2D Lebesgue measure `volume`. -/
private lemma volume_orthoFrameIsometry_image (p₀ e₁ e₂ : Plane)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (S : Set Plane) :
    volume (orthoFrameIsometry p₀ e₁ e₂ he₁ he₂ horth '' S) = volume S := by
  let L : Plane ≃ₗᵢ[ℝ] Plane :=
    { toFun := fun z => (z 0) • e₁ + (z 1) • e₂
      invFun := fun y => !₂[inner ℝ y e₁, inner ℝ y e₂]
      map_add' := fun u v => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r u => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun z => by
        have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have h22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact horth
        apply plane_ext
        · simp only [Matrix.cons_val_zero, inner_add_left, real_inner_smul_left, h11, h21]; ring
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_left,
            real_inner_smul_left, horth, h22]; ring
      right_inv := fun y => by
        have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
          have := norm_sq_plane e₁; rw [he₁, one_pow] at this; linarith
        have hsq2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
          have := norm_sq_plane e₂; rw [he₂, one_pow] at this; linarith
        have h01 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by rw [← inner_plane_eq]; exact horth
        have hdet2 : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 := by
          have hid : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 =
              (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) := by ring
          rw [h01, hsq1, hsq2] at hid; linarith
        have hsum0 : e₁ 0 ^ 2 + e₂ 0 ^ 2 = 1 := by
          have hrel : (e₂ 0 - e₁ 1) ^ 2 + (e₂ 1 + e₁ 0) ^ 2 = 0 ∨
                      (e₂ 0 + e₁ 1) ^ 2 + (e₂ 1 - e₁ 0) ^ 2 = 0 := by
            have hdet_pm : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = 1 ∨ e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = -1 :=
              sq_eq_one_iff.1 hdet2
            rcases hdet_pm with hp | hm
            · right; nlinarith only [hsq1, hsq2, hp]
            · left; nlinarith only [hsq1, hsq2, hm]
          rcases hrel with h | h
          · have h1 : e₂ 0 = e₁ 1 := by nlinarith only [h, sq_nonneg (e₂ 1 + e₁ 0)]
            rw [h1]; exact hsq1
          · have h1 : e₂ 0 = -e₁ 1 := by nlinarith only [h, sq_nonneg (e₂ 1 - e₁ 0)]
            rw [h1, neg_sq]; exact hsq1
        have hsum1 : e₁ 1 ^ 2 + e₂ 1 ^ 2 = 1 := by linarith
        have hcross : e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1 = 0 := by
          have h1 : (e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1) ^ 2 =
              (e₁ 0 ^ 2 + e₂ 0 ^ 2) * (e₁ 1 ^ 2 + e₂ 1 ^ 2) - (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 := by ring
          rw [hsum0, hsum1, hdet2] at h1; nlinarith only [h1]
        apply plane_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, inner_plane_eq]
          linear_combination y 0 * hsum0 + y 1 * hcross
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, inner_plane_eq]
          linear_combination y 0 * hcross + y 1 * hsum1
      norm_map' := fun z => by
        change ‖(z 0) • e₁ + (z 1) • e₂‖ = ‖z‖
        have hsq : ‖(z 0) • e₁ + (z 1) • e₂‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            he₁, he₂, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
            horth, mul_zero, mul_zero, mul_zero, add_zero, norm_sq_plane]
        have hnn1 : 0 ≤ ‖(z 0) • e₁ + (z 1) • e₂‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖z‖ := norm_nonneg _
        nlinarith only [hsq, hnn1, hnn2] }
  have hImg : orthoFrameIsometry p₀ e₁ e₂ he₁ he₂ horth '' S = (fun y => p₀ + y) '' (L '' S) := by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by rw [orthoFrameIsometry_apply]; change p₀ + (z 0 • e₁ + z 1 • e₂) = _; abel⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by rw [orthoFrameIsometry_apply]; change _ = p₀ + (z 0 • e₁ + z 1 • e₂); abel⟩
  rw [hImg, volume_image_add_left]
  have hmp := L.measurePreserving
  have hpre := hmp.measure_preimage_emb L.toHomeomorph.measurableEmbedding (L '' S)
  rw [Set.preimage_image_eq _ L.injective] at hpre
  exact hpre.symm

/-- Exact 2D Lebesgue measure of an open ball `Metric.ball p r` (`0 ≤ r`). -/
private lemma volume_ball_plane (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball p r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  rw [hcard]
  have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hgamma, div_one, hsq,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Exact 2D Lebesgue measure of a closed axis-aligned rectangle `[a, b] × [c, d]` in `Plane`. -/
private lemma volume_rect_plane {a b c d : ℝ} (hab : a ≤ b) :
    volume ({p : Plane | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d}) =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [volume_plane_eq_prod]
  have himg : planeToProd '' {p : Plane | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d} =
      Set.Icc a b ×ˢ Set.Icc c d := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, planeToProd_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨p, ⟨hp0, hp1⟩, rfl, rfl⟩; exact ⟨hp0, hp1⟩
    · rintro ⟨hx, hy⟩; exact ⟨!₂[x, y], ⟨by simpa using hx, by simpa using hy⟩, by simp, by simp⟩
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]

/-- Volume of the standard unit right triangle `{(x, y) : 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1}` is `1/2`. -/
private lemma volume_unitTriangle_plane :
    volume ({p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}) = ENNReal.ofReal (1 / 2) := by
  rw [volume_plane_eq_prod]
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have himg : planeToProd '' {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} = T := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, planeToProd_apply, Prod.mk.injEq, T]
    constructor
    · rintro ⟨p, hp, rfl, rfl⟩; exact hp
    · rintro h; exact ⟨!₂[x, y], by simpa using h, by simp, by simp⟩
  rw [himg]
  have hmeas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst |>.measurableSet
    have h2 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2} := isClosed_le continuous_const continuous_snd |>.measurableSet
    have h3 : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ≤ 1} :=
      isClosed_le (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
    exact h1.inter (h2.inter h3)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0 := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [hx, ↓reduceIte]
      have hset : Prod.mk x ⁻¹' T = Set.Icc 0 (1 - x) := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, T]
        constructor
        · rintro ⟨_, h2, h3⟩; exact ⟨h2, by linarith⟩
        · rintro ⟨h2, h3⟩; exact ⟨hx.1, h2, by linarith⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · simp only [hx, ↓reduceIte]
      have hset : Prod.mk x ⁻¹' T = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  have hint : ∫⁻ x, (if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (1 - x) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  have hint1 : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal hint1
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => sub_nonneg.2 hx.2),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hval : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x - x ^ 2 / 2)
      (f' := fun x => 1 - x) (a := 0) (b := 1)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℝ) * x ^ (2 - 1) / 2) x := by
          simpa using (hasDerivAt_pow 2 x).div_const 2
        have h3 := h1.sub h2
        convert h3 using 1; norm_num)
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    rw [h]; norm_num
  rw [hval]

/-- Exact 2D Lebesgue measure of a convex triangle `convexHull ℝ {a, b, c}` is `|det2 (b - a) (c - a)| / 2`. -/
private lemma volume_triangle_plane (a b c : Plane) :
    volume (convexHull ℝ ({a, b, c} : Set Plane)) =
      ENNReal.ofReal (|det2 (b - a) (c - a)| / 2) := by
  let u : Plane := b - a
  let v : Plane := c - a
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => (z 0) • u + (z 1) • v
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hf_apply : ∀ z : Plane, f z = (z 0) • u + (z 1) • v := fun _ => rfl
  set U : Set Plane := {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
  have himg : convexHull ℝ ({a, b, c} : Set Plane) = (fun y => a + y) '' (f '' U) := by
    ext x
    constructor
    · intro hx
      have hfin : ({a, b, c} : Set Plane) = (({a, b, c} : Finset Plane) : Set Plane) := by simp
      rw [hfin, mem_convexHull_finset_iff] at hx
      obtain ⟨w, hw0, hw1, hwx⟩ := hx
      by_cases hab : a = b
      · by_cases hac : a = c
        · subst hab hac
          refine ⟨0, ⟨0, ⟨le_rfl, le_rfl, by norm_num⟩, by rw [hf_apply]; simp⟩, ?_⟩
          have hsing : ({a, a, a} : Finset Plane) = {a} := by ext z; simp
          rw [hsing, Finset.sum_singleton] at hw1 hwx
          rw [hw1, one_smul] at hwx; dsimp only; rw [add_zero, hwx]
        · subst hab
          have hpair : ({a, a, c} : Finset Plane) = {a, c} := by ext z; simp
          rw [hpair, Finset.sum_pair hac] at hw1 hwx
          refine ⟨(w c) • v, ⟨!₂[0, w c], ⟨by simp, by simpa using hw0 c (by simp), by
            have := hw0 a (by simp); simp; linarith⟩, by rw [hf_apply]; simp⟩, ?_⟩
          dsimp only [v]; rw [← hwx, show w a = 1 - w c by linarith]; module
      · by_cases hac : a = c
        · subst hac
          have hpair : ({a, b, a} : Finset Plane) = {a, b} := by ext z; simp [or_comm]
          rw [hpair, Finset.sum_pair hab] at hw1 hwx
          refine ⟨(w b) • u, ⟨!₂[w b, 0], ⟨by simpa using hw0 b (by simp), by simp, by
            have := hw0 a (by simp); simp; linarith⟩, by rw [hf_apply]; simp⟩, ?_⟩
          dsimp only [u]; rw [← hwx, show w a = 1 - w b by linarith]; module
        · by_cases hbc : b = c
          · subst hbc
            have hpair : ({a, b, b} : Finset Plane) = {a, b} := by ext z; simp
            rw [hpair, Finset.sum_pair hab] at hw1 hwx
            refine ⟨(w b) • u, ⟨!₂[w b, 0], ⟨by simpa using hw0 b (by simp), by simp, by
              have := hw0 a (by simp); simp; linarith⟩, by rw [hf_apply]; simp⟩, ?_⟩
            dsimp only [u]; rw [← hwx, show w a = 1 - w b by linarith]; module
          · have hsum1 : w a + w b + w c = 1 := by
              rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hw1; linarith
            have hsumx : w a • a + w b • b + w c • c = x := by
              rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hwx
              rw [← hwx]; abel
            refine ⟨w b • u + w c • v, ⟨!₂[w b, w c], ⟨by simpa using hw0 b (by simp),
              by simpa using hw0 c (by simp), by
              have := hw0 a (by simp); simp; linarith⟩, by rw [hf_apply]; simp⟩, ?_⟩
            dsimp only [u, v]; rw [← hsumx, show w a = 1 - w b - w c by linarith]; module
    · rintro ⟨_, ⟨z, ⟨hz0, hz1, hz01⟩, rfl⟩, rfl⟩
      dsimp only
      have hcomb : a + f z = (1 - z 0 - z 1) • a + z 0 • b + z 1 • c := by
        rw [hf_apply]; dsimp only [u, v]; module
      rw [hcomb]
      have ha : a ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
      have hb : b ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
      have hc : c ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
      by_cases h1 : z 0 + z 1 = 0
      · have hz00 : z 0 = 0 := by linarith
        have hz10 : z 1 = 0 := by linarith
        rw [hz00, hz10]; simpa using ha
      · have hpos : 0 < z 0 + z 1 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
        set t : ℝ := z 0 + z 1
        have hbc_mem : (z 0 / t) • b + (z 1 / t) • c ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
          (convex_convexHull ℝ _) hb hc (div_nonneg hz0 hpos.le) (div_nonneg hz1 hpos.le)
            (by rw [← add_div, div_self hpos.ne'])
        have hfull : (1 - t) • a + t • ((z 0 / t) • b + (z 1 / t) • c) ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
          (convex_convexHull ℝ _) ha hbc_mem (by linarith) hpos.le (by ring)
        convert hfull using 1
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne', show 1 - z 0 - z 1 = 1 - t by dsimp [t]; ring]
        abel
  have hdet : LinearMap.det f = det2 u v := by
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B f, Matrix.det_fin_two]
    have h00 : (LinearMap.toMatrix B B f) 0 0 = u 0 := by
      simp [LinearMap.toMatrix_apply, B, hf_apply]
    have h10 : (LinearMap.toMatrix B B f) 1 0 = u 1 := by
      simp [LinearMap.toMatrix_apply, B, hf_apply]
    have h01 : (LinearMap.toMatrix B B f) 0 1 = v 0 := by
      simp [LinearMap.toMatrix_apply, B, hf_apply]
    have h11 : (LinearMap.toMatrix B B f) 1 1 = v 1 := by
      simp [LinearMap.toMatrix_apply, B, hf_apply]
    rw [h00, h10, h01, h11, det2]; ring
  rw [himg, volume_image_add_left, MeasureTheory.Measure.addHaar_image_linearMap,
    hdet, volume_unitTriangle_plane, ← ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv,
    one_mul, ← div_eq_mul_inv]

/-- Exact 2D Lebesgue measure of any bounded open polar region `polarCoord.symm '' S` (`S ⊆ polarCoord.target`). -/
private lemma volume_polar_region {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ polarCoord.target)
    (hS_open : IsOpen S) (hfin : volume (polarCoord.symm '' S) ≠ ⊤) :
    volume (planeToProd.symm '' (polarCoord.symm '' S)) =
      ENNReal.ofReal (∫ p in S, p.1) := by
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  rw [volume_plane_eq_prod]
  have himg : planeToProd '' (planeToProd.symm '' (polarCoord.symm '' S)) = polarCoord.symm '' S := by
    rw [← Set.image_comp]; simp [Function.comp_def]
  rw [himg]
  have himg_eq : polarCoord.symm '' S = polarCoord.source ∩ polarCoord ⁻¹' S := by
    ext x; constructor
    · rintro ⟨p, hpS, rfl⟩
      have hp_tgt : p ∈ polarCoord.target := hS_sub hpS
      refine ⟨polarCoord.map_target hp_tgt, ?_⟩
      rw [Set.mem_preimage, polarCoord.right_inv hp_tgt]; exact hpS
    · rintro ⟨hx_src, hxS⟩
      exact ⟨polarCoord x, hxS, polarCoord.left_inv hx_src⟩
  have hmeas_img : MeasurableSet (polarCoord.symm '' S) := by
    rw [himg_eq]
    exact (polarCoord.continuousOn.isOpen_inter_preimage polarCoord.open_source hS_open).measurableSet
  have hind : ∫ (p : ℝ × ℝ), (polarCoord.symm '' S).indicator (fun _ => (1 : ℝ)) p =
      ∫ p in S, p.1 := by
    rw [← integral_comp_polarCoord_symm]
    have heq : Set.EqOn (fun p : ℝ × ℝ => p.1 • (polarCoord.symm '' S).indicator (fun _ => (1 : ℝ)) (polarCoord.symm p))
        (S.indicator (fun p : ℝ × ℝ => p.1)) polarCoord.target := by
      intro p hp
      dsimp only
      by_cases hpS : p ∈ S
      · have hmem : polarCoord.symm p ∈ polarCoord.symm '' S := Set.mem_image_of_mem _ hpS
        rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hmem]; simp
      · have hnmem : polarCoord.symm p ∉ polarCoord.symm '' S := by
          rintro ⟨q, hqS, hqp⟩
          exact hpS (by
            have h1 := polarCoord.right_inv (hS_sub hqS)
            have h2 := polarCoord.right_inv hp
            rw [hqp] at h1; rw [← h2, h1]; exact hqS)
        rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hnmem]; simp
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet heq,
      setIntegral_indicator hS_meas, Set.inter_eq_right.2 hS_sub]
  have hvol_eq : volume (polarCoord.symm '' S) =
      ENNReal.ofReal (∫ (p : ℝ × ℝ), (polarCoord.symm '' S).indicator (fun _ => (1 : ℝ)) p) := by
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) hmeas_img, smul_eq_mul, mul_one,
      Measure.real_def, ENNReal.ofReal_toReal hfin]
  rw [hvol_eq, hind]

/-- Exact 2D Lebesgue measure of a polar circular sector `{(r cos θ, r sin θ) : 0 < r < R, θ₁ < θ < θ₂}`
with `-π ≤ θ₁ ≤ θ₂ ≤ π` and `0 ≤ R`: equals `R² * (θ₂ - θ₁) / 2`. -/
private lemma volume_polar_sector {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R)
    (h1 : -Real.pi ≤ θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ Real.pi) :
    volume (planeToProd.symm '' (polarCoord.symm '' (Set.Ioo 0 R ×ˢ Set.Ioo θ₁ θ₂))) =
      ENNReal.ofReal (R ^ 2 * (θ₂ - θ₁) / 2) := by
  set S : Set (ℝ × ℝ) := Set.Ioo 0 R ×ˢ Set.Ioo θ₁ θ₂
  have hS_sub : S ⊆ polarCoord.target := fun p hp => by
    rw [polarCoord_target]
    exact ⟨hp.1.1, lt_of_le_of_lt h1 hp.2.1, lt_of_lt_of_le hp.2.2 h2⟩
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hfin : volume (polarCoord.symm '' S) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure (ℝ × ℝ))) (x := (0 : ℝ × ℝ)) (r := R + 1)).ne ?_
    refine measure_mono fun x hx => ?_
    rcases hx with ⟨⟨r, θ⟩, ⟨⟨hr0, hrR⟩, _⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    simp only [polarCoord_symm_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    exact ⟨by nlinarith [Real.abs_cos_le_one θ], by nlinarith [Real.abs_sin_le_one θ]⟩
  rw [volume_polar_region hS_sub hS_open hfin]
  have hint : ∫ p in S, p.1 = (∫ r in Set.Ioo (0 : ℝ) R, r) * (∫ _θ in Set.Ioo θ₁ θ₂, (1 : ℝ)) := by
    have hprod : ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo θ₁ θ₂, p.1 * (1 : ℝ) =
        (∫ r in Set.Ioo (0 : ℝ) R, r) * (∫ _θ in Set.Ioo θ₁ θ₂, (1 : ℝ)) :=
      setIntegral_prod_mul (f := fun r : ℝ => r) (g := fun _ : ℝ => (1 : ℝ))
        (Set.Ioo 0 R) (Set.Ioo θ₁ θ₂)
    simpa only [mul_one] using hprod
  rw [hint, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le h12]
  have h1int : ∫ r in (0 : ℝ)..R, r = R ^ 2 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => r ^ 2 / 2)
      (f' := fun r => r) (a := 0) (b := R)
      (fun x _ => by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
      (continuous_id.intervalIntegrable 0 R)
    rw [h]; ring
  have h2int : ∫ _θ in θ₁..θ₂, (1 : ℝ) = θ₂ - θ₁ := by simp
  rw [h1int, h2int]; congr 1; ring

/-- Exact 2D Lebesgue measure of an open circular cap `{x : Plane | ‖x‖ < R ∧ d < x 0}`
for `0 < d < R` with `α := Real.arccos (d / R) ∈ (0, π / 2)`:
equals `ENNReal.ofReal (R ^ 2 * (α - Real.sin α * Real.cos α))`. -/
private lemma volume_cap_plane {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    volume ({x : Plane | ‖x‖ < R ∧ d < x 0}) =
      ENNReal.ofReal (R ^ 2 * (Real.arccos (d / R) - Real.sin (Real.arccos (d / R)) * (d / R))) := by
  have hR : 0 < R := lt_trans hd hdR
  set α : ℝ := Real.arccos (d / R)
  have hdr_pos : 0 < d / R := div_pos hd hR
  have hdr_lt1 : d / R < 1 := (div_lt_one hR).2 hdR
  have hα_pos : 0 < α := Real.arccos_pos.2 hdr_lt1
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hdr_pos
  have hcos_α : Real.cos α = d / R := Real.cos_arccos (by linarith) hdr_lt1.le
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-α) α ∧ d < p.1 * Real.cos p.2 ∧ p.1 < R}
  have hcos_pos_on : ∀ θ ∈ Set.Icc (-α) α, 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hα_lt], by linarith [hθ.2, hα_lt]⟩
  have hS_sub : S ⊆ polarCoord.target := fun p hp => by
    rw [polarCoord_target]
    have hc : 0 < Real.cos p.2 := hcos_pos_on p.2 ⟨hp.1.1.le, hp.1.2.le⟩
    have hr0 : 0 < p.1 := by nlinarith only [hp.2.1, hc, hd]
    exact ⟨hr0, by linarith [hp.1.1, hα_lt, Real.pi_pos], by linarith [hp.1.2, hα_lt, Real.pi_pos]⟩
  have hS_open : IsOpen S := by
    have h1 : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-α) α} :=
      isOpen_Ioo.preimage continuous_snd
    have h2 : IsOpen {p : ℝ × ℝ | d < p.1 * Real.cos p.2} :=
      isOpen_lt continuous_const (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))
    have h3 : IsOpen {p : ℝ × ℝ | p.1 < R} :=
      isOpen_lt continuous_fst continuous_const
    exact h1.inter (h2.inter h3)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hcap_eq : {x : Plane | ‖x‖ < R ∧ d < x 0} =
      planeToProd.symm '' (polarCoord.symm '' S) := by
    ext x
    constructor
    · rintro ⟨hxR, hxd⟩
      have hx0_pos : 0 < x 0 := lt_trans hd hxd
      have hsrc : planeToProd x ∈ polarCoord.source := by
        rw [polarCoord_source]; left; exact hx0_pos
      set p := polarCoord (planeToProd x) with hp_def
      have hp_tgt : p ∈ polarCoord.target := polarCoord.map_source hsrc
      have hp_inv : polarCoord.symm p = planeToProd x := polarCoord.left_inv hsrc
      have hcos_eq : p.1 * Real.cos p.2 = x 0 := by
        have := congrArg Prod.fst hp_inv; simpa [polarCoord_symm_apply] using this
      have hsin_eq : p.1 * Real.sin p.2 = x 1 := by
        have := congrArg Prod.snd hp_inv; simpa [polarCoord_symm_apply] using this
      have hp1_pos : 0 < p.1 := (polarCoord_target ▸ hp_tgt).1
      have hp1_eq : p.1 = ‖x‖ := by
        have hsq : p.1 ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_plane, ← hcos_eq, ← hsin_eq]
          have hcs := Real.sin_sq_add_cos_sq p.2
          nlinarith only [hcs]
        nlinarith only [hsq, hp1_pos, norm_nonneg x]
      have hp1_ltR : p.1 < R := by rwa [hp1_eq]
      have hcos_gt : Real.cos α < Real.cos p.2 := by
        rw [hcos_α, div_lt_iff₀ hR]
        have h1 : d < p.1 * Real.cos p.2 := by linarith
        have hcos_p2_pos : 0 < Real.cos p.2 := by nlinarith only [h1, hd, hp1_pos]
        nlinarith only [h1, hp1_ltR, hcos_p2_pos]
      have hp2_mem : p.2 ∈ Set.Ioo (-α) α := by
        have hp2_bnd := (polarCoord_target ▸ hp_tgt).2
        have habs_lt : |p.2| < α := by
          by_contra hge; push Not at hge
          have hle : Real.cos |p.2| ≤ Real.cos α :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨hα_pos.le, by linarith [hα_lt, Real.pi_pos]⟩
              ⟨abs_nonneg p.2, by rw [abs_le]; exact ⟨hp2_bnd.1.le, hp2_bnd.2.le⟩⟩
              hge
          rw [Real.cos_abs] at hle; linarith
        exact abs_lt.1 habs_lt
      have hpS : p ∈ S := ⟨hp2_mem, by linarith, hp1_ltR⟩
      exact ⟨planeToProd x, ⟨p, hpS, hp_inv⟩, planeToProd.symm_apply_apply x⟩
    · rintro ⟨_, ⟨⟨r, θ⟩, ⟨hθ, hrcos, hrR⟩, rfl⟩, rfl⟩
      have hc : 0 < Real.cos θ := hcos_pos_on θ ⟨hθ.1.le, hθ.2.le⟩
      have hr0 : 0 < r := by nlinarith only [hrcos, hc, hd]
      have hnorm : ‖planeToProd.symm (polarCoord.symm (r, θ))‖ = r := by
        have hsq : ‖planeToProd.symm (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
          rw [norm_sq_plane]; simp only [planeToProd_symm_apply, polarCoord_symm_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcs := Real.sin_sq_add_cos_sq θ
          nlinarith only [hcs]
        nlinarith only [hsq, hr0, norm_nonneg (planeToProd.symm (polarCoord.symm (r, θ)))]
      refine ⟨by rwa [hnorm], ?_⟩
      simpa [planeToProd_symm_apply, polarCoord_symm_apply] using hrcos
  have hfin : volume (polarCoord.symm '' S) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure (ℝ × ℝ))) (x := (0 : ℝ × ℝ)) (r := R + 1)).ne ?_
    refine measure_mono fun x hx => ?_
    rcases hx with ⟨⟨r, θ⟩, ⟨hθ, hrcos, hrR⟩, rfl⟩
    have hc : 0 < Real.cos θ := hcos_pos_on θ ⟨hθ.1.le, hθ.2.le⟩
    have hr0 : 0 < r := by nlinarith only [hrcos, hc, hd]
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    simp only [polarCoord_symm_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    exact ⟨by nlinarith [Real.abs_cos_le_one θ], by nlinarith [Real.abs_sin_le_one θ]⟩
  rw [hcap_eq, volume_polar_region hS_sub hS_open hfin]
  have hint_S : IntegrableOn (fun p : ℝ × ℝ => p.1) S volume := by
    have hsub_box : S ⊆ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-α) α := fun p hp => by
      have hc : 0 < Real.cos p.2 := hcos_pos_on p.2 ⟨hp.1.1.le, hp.1.2.le⟩
      exact ⟨⟨by nlinarith only [hp.2.1, hc, hd], hp.2.2.le⟩, ⟨hp.1.1.le, hp.1.2.le⟩⟩
    exact (continuous_fst.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_box
  have hint_ind : Integrable (S.indicator (fun p : ℝ × ℝ => p.1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hS_meas).2 hint_S
  have hfub : ∫ p in S, p.1 =
      ∫ θ in Set.Ioo (-α) α, (R ^ 2 - (d / Real.cos θ) ^ 2) / 2 := by
    rw [← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod_symm _ hint_ind]
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ Set.Ioo (-α) α
    · rw [Set.indicator_of_mem hθ]
      have hc : 0 < Real.cos θ := hcos_pos_on θ ⟨hθ.1.le, hθ.2.le⟩
      have hd_le_R : d / Real.cos θ ≤ R := by
        rw [div_le_iff₀ hc]
        have hcos_ge : Real.cos α ≤ Real.cos θ := by
          have habs : |θ| ≤ α := abs_le.2 ⟨hθ.1.le, hθ.2.le⟩
          rw [← Real.cos_abs θ]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg θ, by linarith [habs, hα_lt, Real.pi_pos]⟩
            ⟨hα_pos.le, by linarith [hα_lt, Real.pi_pos]⟩ habs
        rw [hcos_α] at hcos_ge
        have : d ≤ R * Real.cos θ := by rw [div_le_iff₀ hR] at hcos_ge; linarith
        linarith
      have hslice : (fun r : ℝ => S.indicator (fun p : ℝ × ℝ => p.1) (r, θ)) =
          (Set.Ioo (d / Real.cos θ) R).indicator (fun r : ℝ => r) := by
        ext r
        have hiff : (r, θ) ∈ S ↔ r ∈ Set.Ioo (d / Real.cos θ) R := by
          simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo, div_lt_iff₀ hc]
          exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩
        by_cases hr : r ∈ Set.Ioo (d / Real.cos θ) R
        · rw [Set.indicator_of_mem (hiff.2 hr), Set.indicator_of_mem hr]
        · rw [Set.indicator_of_notMem (mt hiff.1 hr), Set.indicator_of_notMem hr]
      dsimp only
      rw [hslice, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hd_le_R]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => r ^ 2 / 2)
        (f' := fun r => r) (a := d / Real.cos θ) (b := R)
        (fun x _ => by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
        (continuous_id.intervalIntegrable _ _)
      rw [h]; ring
    · rw [Set.indicator_of_notMem hθ]
      have hzero : (fun r : ℝ => S.indicator (fun p : ℝ × ℝ => p.1) (r, θ)) = 0 := by
        ext r; simp only [Pi.zero_apply]
        have hnot : (r, θ) ∉ S := fun hm => hθ hm.1
        exact Set.indicator_of_notMem hnot _
      dsimp only
      rw [hzero]; exact integral_zero ℝ ℝ
  rw [hfub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -α ≤ α)]
  have hderiv : ∀ θ ∈ Set.uIcc (-α) α,
      HasDerivAt (fun t => (R ^ 2 * t - d ^ 2 * (Real.sin t / Real.cos t)) / 2)
        ((R ^ 2 - (d / Real.cos θ) ^ 2) / 2) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith : -α ≤ α)] at hθ
    have hc : Real.cos θ ≠ 0 := (hcos_pos_on θ hθ).ne'
    have htan : HasDerivAt (fun t => Real.sin t / Real.cos t) (1 / Real.cos θ ^ 2) θ := by
      have h1 := (Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cos θ) hc
      convert h1 using 1
      have hcs := Real.sin_sq_add_cos_sq θ
      field_simp [hc]; linarith
    have hlin : HasDerivAt (fun t => R ^ 2 * t) (R ^ 2) θ := by
      simpa using (hasDerivAt_id θ).const_mul (R ^ 2)
    have hcomb := (hlin.sub (htan.const_mul (d ^ 2))).div_const 2
    convert hcomb using 1
    field_simp [hc]
  have hint_cont : IntervalIntegrable (fun θ => (R ^ 2 - (d / Real.cos θ) ^ 2) / 2) volume (-α) α := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : -α ≤ α)]
    exact ((continuousOn_const.sub ((continuousOn_const.div Real.continuous_cos.continuousOn
      fun θ hθ => (hcos_pos_on θ hθ).ne').pow 2)).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
  congr 1
  have hcos_ne : Real.cos α ≠ 0 := by rw [hcos_α]; exact hdr_pos.ne'
  rw [Real.sin_neg, Real.cos_neg, hcos_α]
  field_simp [hR.ne', hd.ne']; ring

/-! ### 2. Oriented Caps, Half-Caps, Sectors, Cap-Density Convexity, & Disjointness Identities -/

/-- Oriented open circular cap `{x | dist x p₀ < R ∧ d < inner ℝ (x - p₀) u}` for unit `u`, `0 < d < R`. -/
private lemma volume_oriented_cap_plane (p₀ u : Plane) (hu : ‖u‖ = 1) {R d : ℝ}
    (hd : 0 < d) (hdR : d < R) :
    volume ({x : Plane | dist x p₀ < R ∧ d < inner ℝ (x - p₀) u}) =
      ENNReal.ofReal (R ^ 2 * (Real.arccos (d / R) - Real.sin (Real.arccos (d / R)) * (d / R))) := by
  set e₂ : Plane := !₂[-u 1, u 0]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu, one_pow] at this; linarith
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [norm_sq_plane]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith
    nlinarith only [hsq, norm_nonneg e₂]
  have horth : inner ℝ u e₂ = 0 := by
    rw [inner_plane_eq]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let iso := orthoFrameIsometry p₀ u e₂ hu he₂ horth
  have hImg : {x : Plane | dist x p₀ < R ∧ d < inner ℝ (x - p₀) u} =
      iso '' {z : Plane | ‖z‖ < R ∧ d < z 0} := by
    have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have h21 : inner ℝ e₂ u = 0 := by rw [real_inner_comm]; exact horth
    ext x
    constructor
    · rintro ⟨hdist, hdin⟩
      refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
      have hiso0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
      have hnorm : ‖iso.symm x‖ < R := by
        rw [← dist_zero_right, ← iso.dist_eq, iso.apply_symm_apply, hiso0]; exact hdist
      have hcoord : (iso.symm x) 0 = inner ℝ (x - p₀) u := by
        set z := iso.symm x
        have hax : p₀ + (z 0) • u + (z 1) • e₂ = x := by
          rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
        have hsub : x - p₀ = (z 0) • u + (z 1) • e₂ := by rw [← hax]; abel
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      exact ⟨hnorm, by rw [hcoord]; exact hdin⟩
    · rintro ⟨z, ⟨hzR, hzd⟩, rfl⟩
      have hiso0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
      have hdist : dist (iso z) p₀ < R := by
        rw [← hiso0, iso.dist_eq, dist_zero_right]; exact hzR
      have hcoord : inner ℝ (iso z - p₀) u = z 0 := by
        have hsub : iso z - p₀ = (z 0) • u + (z 1) • e₂ := by rw [orthoFrameIsometry_apply]; abel
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      exact ⟨hdist, by rw [hcoord]; exact hzd⟩
  rw [hImg, volume_orthoFrameIsometry_image, volume_cap_plane hd hdR]

/-- A line `{x : Plane | x 1 = 0}` has 2D Lebesgue measure `0`. -/
private lemma volume_xaxis_zero : volume ({x : Plane | x 1 = 0}) = 0 := by
  rw [volume_plane_eq_prod]
  have himg : planeToProd '' {x : Plane | x 1 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by
    ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      Set.mem_singleton_iff, true_and, planeToProd_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨p, hp1, _, rfl⟩; exact hp1
    · intro hb; exact ⟨!₂[a, 0], by simp, by simp, hb.symm⟩
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Oriented open half-cap `{x | dist x p₀ < R ∧ d < inner ℝ (x - p₀) u ∧ 0 < inner ℝ (x - p₀) v}`
(with `u, v` orthonormal) has volume exactly half of the full cap. -/
private lemma volume_oriented_halfCap_plane (p₀ u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : inner ℝ u v = 0) {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    volume ({x : Plane | dist x p₀ < R ∧ d < inner ℝ (x - p₀) u ∧ 0 < inner ℝ (x - p₀) v}) =
      ENNReal.ofReal ((R ^ 2 * (Real.arccos (d / R) - Real.sin (Real.arccos (d / R)) * (d / R))) / 2) := by
  let iso := orthoFrameIsometry p₀ u v hu hv horth
  set Hpos : Set Plane := {z : Plane | ‖z‖ < R ∧ d < z 0 ∧ 0 < z 1}
  set Hneg : Set Plane := {z : Plane | ‖z‖ < R ∧ d < z 0 ∧ z 1 < 0}
  set Hz : Set Plane := {z : Plane | ‖z‖ < R ∧ d < z 0 ∧ z 1 = 0}
  set C : Set Plane := {z : Plane | ‖z‖ < R ∧ d < z 0}
  have hImg : {x : Plane | dist x p₀ < R ∧ d < inner ℝ (x - p₀) u ∧ 0 < inner ℝ (x - p₀) v} =
      iso '' Hpos := by
    have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have h22 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have h21 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact horth
    have hiso0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
    ext x
    constructor
    · rintro ⟨hdist, hdu, hdv⟩
      refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
      have hnorm : ‖iso.symm x‖ < R := by
        rw [← dist_zero_right, ← iso.dist_eq, iso.apply_symm_apply, hiso0]; exact hdist
      set z := iso.symm x
      have hax : p₀ + (z 0) • u + (z 1) • v = x := by
        rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
      have hsub : x - p₀ = (z 0) • u + (z 1) • v := by rw [← hax]; abel
      have hc0 : z 0 = inner ℝ (x - p₀) u := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      have hc1 : z 1 = inner ℝ (x - p₀) v := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, h22]; ring
      exact ⟨hnorm, by rw [hc0]; exact hdu, by rw [hc1]; exact hdv⟩
    · rintro ⟨z, ⟨hzR, hzd, hzy⟩, rfl⟩
      have hdist : dist (iso z) p₀ < R := by rw [← hiso0, iso.dist_eq, dist_zero_right]; exact hzR
      have hsub : iso z - p₀ = (z 0) • u + (z 1) • v := by rw [orthoFrameIsometry_apply]; abel
      have hc0 : inner ℝ (iso z - p₀) u = z 0 := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      have hc1 : inner ℝ (iso z - p₀) v = z 1 := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, h22]; ring
      exact ⟨hdist, by rw [hc0]; exact hzd, by rw [hc1]; exact hzy⟩
  rw [hImg, volume_orthoFrameIsometry_image]
  -- Reflection `z ↦ (z 0, -z 1)` maps `Hpos` onto `Hneg`, preserving `volume`.
  have hneg_eq : volume Hneg = volume Hpos := by
    let e₁ : Plane := !₂[1, 0]
    let e₂ : Plane := !₂[0, -1]
    have he₁ : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [e₁]
      nlinarith only [hsq, norm_nonneg e₁]
    have he₂ : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [e₂]
      nlinarith only [hsq, norm_nonneg e₂]
    have ho : inner ℝ e₁ e₂ = 0 := by rw [inner_plane_eq]; simp [e₁, e₂]
    let refl := orthoFrameIsometry 0 e₁ e₂ he₁ he₂ ho
    have hRimg : refl '' Hpos = Hneg := by
      ext z
      have hrf : ∀ w : Plane, refl w = !₂[w 0, -w 1] := fun w => by
        rw [orthoFrameIsometry_apply]; apply plane_ext <;> simp [e₁, e₂]
      constructor
      · rintro ⟨w, ⟨hwR, hwd, hwy⟩, rfl⟩
        rw [hrf]
        have hnorm : ‖(!₂[w 0, -w 1] : Plane)‖ = ‖w‖ := by
          have hsq : ‖(!₂[w 0, -w 1] : Plane)‖ ^ 2 = ‖w‖ ^ 2 := by
            rw [norm_sq_plane, norm_sq_plane]; simp
          nlinarith only [hsq, norm_nonneg (!₂[w 0, -w 1] : Plane), norm_nonneg w]
        exact ⟨by rwa [hnorm], by simpa using hwd, by simp; linarith⟩
      · rintro ⟨hzR, hzd, hzy⟩
        refine ⟨!₂[z 0, -z 1], ?_, by rw [hrf]; apply plane_ext <;> simp⟩
        have hnorm : ‖(!₂[z 0, -z 1] : Plane)‖ = ‖z‖ := by
          have hsq : ‖(!₂[z 0, -z 1] : Plane)‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [norm_sq_plane, norm_sq_plane]; simp
          nlinarith only [hsq, norm_nonneg (!₂[z 0, -z 1] : Plane), norm_nonneg z]
        exact ⟨by rwa [hnorm], by simpa using hzd, by simp; linarith⟩
    rw [← hRimg, volume_orthoFrameIsometry_image]
  have hHz_zero : volume Hz = 0 :=
    measure_mono_null (fun z hz => hz.2.2) volume_xaxis_zero
  have hC_split : C = (Hpos ∪ Hneg) ∪ Hz := by
    ext z; simp only [C, Hpos, Hneg, Hz, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy (z 1) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h1, h2, hlt⟩)
      · exact Or.inr ⟨h1, h2, heq⟩
      · exact Or.inl (Or.inl ⟨h1, h2, hgt⟩)
    · rintro ((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hmeas_neg : MeasurableSet Hneg := by
    have heq : Hneg = {z : Plane | ‖z‖ < R} ∩ ({z : Plane | d < z 0} ∩ {z : Plane | z 1 < 0}) := rfl
    rw [heq]
    exact ((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const))).measurableSet
  have hmeas_z : MeasurableSet Hz := by
    have heq : Hz = {z : Plane | ‖z‖ < R} ∩ ({z : Plane | d < z 0} ∩ {z : Plane | z 1 = 0}) := rfl
    rw [heq]
    exact ((isOpen_lt continuous_norm continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        (isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet))
  have hdisj1 : Disjoint Hpos Hneg := Set.disjoint_left.2 fun _ h1 h2 => by linarith [h1.2.2, h2.2.2]
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Hz := Set.disjoint_left.2 fun _ h1 h2 => by
    rcases h1 with h1 | h1 <;> linarith [h1.2.2, h2.2.2]
  have hsum : volume C = volume Hpos + volume Hpos := by
    rw [hC_split, measure_union hdisj2 hmeas_z, hHz_zero, add_zero,
      measure_union hdisj1 hmeas_neg, hneg_eq]
  have hcap := volume_cap_plane hd hdR
  change volume C = _ at hcap
  have hpos_fin : volume Hpos ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := (0 : Plane)) (r := R)).ne ?_
    exact measure_mono fun z hz => by simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hrhs_nn : 0 ≤ R ^ 2 * (Real.arccos (d / R) - Real.sin (Real.arccos (d / R)) * (d / R)) := by
    have hR : 0 < R := lt_trans hd hdR
    set α := Real.arccos (d / R)
    have hα_pos : 0 < α := Real.arccos_pos.2 ((div_lt_one hR).2 hdR)
    have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (div_pos hd hR)
    have hcos : Real.cos α = d / R := Real.cos_arccos (by linarith [div_pos hd hR]) ((div_lt_one hR).2 hdR).le
    rw [← hcos]
    have hsin_le : Real.sin α ≤ α := Real.sin_le hα_pos.le
    have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith)
    have hprod : Real.sin α * Real.cos α ≤ α := by nlinarith only [hsin_le, hcos_le1, hsin_nn]
    exact mul_nonneg (sq_nonneg R) (sub_nonneg.2 hprod)
  have h2eq : (volume Hpos).toReal + (volume Hpos).toReal =
      R ^ 2 * (Real.arccos (d / R) - Real.sin (Real.arccos (d / R)) * (d / R)) := by
    have := congrArg ENNReal.toReal (hsum.symm.trans hcap)
    rw [ENNReal.toReal_add hpos_fin hpos_fin, ENNReal.toReal_ofReal hrhs_nn] at this
    exact this
  rw [← ENNReal.ofReal_toReal hpos_fin]
  congr 1; linarith

/-- **Closed Exterior-Normal Sector Upper Bound (`ε`-inflation, zero boundary-null boilerplate):**
For `r > 0` and `α₁ < α₂` with `α₂ - α₁ < π`, the closed wedge
`{x | dist x p₀ ≤ r ∧ 0 ≤ inner ℝ (x - p₀) (tVec α₁) ∧ inner ℝ (x - p₀) (tVec α₂) ≤ 0}`
has 2D Lebesgue measure at most `ENNReal.ofReal (r ^ 2 * (α₂ - α₁) / 2)`. -/
private lemma volume_closed_sector_le (p₀ : Plane) {r α₁ α₂ : ℝ} (hr : 0 < r)
    (h12 : α₁ < α₂) (hspan : α₂ - α₁ < Real.pi) :
    volume ({x : Plane | dist x p₀ ≤ r ∧
        0 ≤ inner ℝ (x - p₀) (tVec α₁) ∧ inner ℝ (x - p₀) (tVec α₂) ≤ 0}) ≤
      ENNReal.ofReal (r ^ 2 * (α₂ - α₁) / 2) := by
  set W : Set Plane := {x : Plane | dist x p₀ ≤ r ∧
      0 ≤ inner ℝ (x - p₀) (tVec α₁) ∧ inner ℝ (x - p₀) (tVec α₂) ≤ 0}
  set θ₀ : ℝ := (α₁ + α₂) / 2
  set δ : ℝ := (α₂ - α₁) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < Real.pi / 2 := by dsimp [δ]; linarith
  set e₁ : Plane := uVec θ₀
  set e₂ : Plane := tVec θ₀
  have he₁ : ‖e₁‖ = 1 := norm_uVec θ₀
  have he₂ : ‖e₂‖ = 1 := norm_tVec θ₀
  have horth : inner ℝ e₁ e₂ = 0 := by
    rw [inner_plane_eq]; simp only [e₁, e₂, uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let iso := orthoFrameIsometry p₀ e₁ e₂ he₁ he₂ horth
  have hfin_W : volume W ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := p₀) (r := r + 1)).ne ?_
    exact measure_mono fun x hx => by rw [Metric.mem_ball]; linarith [hx.1]
  -- Bound `(volume W).toReal ≤ (r + ε)² * (δ + ε)` for every small `ε > 0`, then pass to `ε → 0`.
  have hbound : ∀ ε : ℝ, 0 < ε → ε < (Real.pi / 2 - δ) / 2 →
      volume W ≤ ENNReal.ofReal ((r + ε) ^ 2 * (2 * (δ + ε)) / 2) := by
    intro ε hε hε_small
    set S : Set Plane := iso '' (planeToProd.symm '' (polarCoord.symm ''
        (Set.Ioo 0 (r + ε) ×ˢ Set.Ioo (-(δ + ε)) (δ + ε))))
    have hsub : W ⊆ {p₀} ∪ S := by
      intro x hxW
      by_cases hxp : x = p₀
      · exact Or.inl hxp
      · right
        set z := iso.symm x
        have hiso0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
        have hz_ne : z ≠ 0 := fun h0 => hxp (by
          have := congrArg iso h0; rw [iso.apply_symm_apply, hiso0] at this; exact this)
        have hz_norm_le : ‖z‖ ≤ r := by
          rw [← dist_zero_right, ← iso.dist_eq, iso.apply_symm_apply, hiso0]; exact hxW.1
        have hsub_x : x - p₀ = (z 0) • e₁ + (z 1) • e₂ := by
          have hax := iso.apply_symm_apply x; rw [orthoFrameIsometry_apply] at hax; rw [← hax]; abel
        -- Express `inner ℝ (x - p₀) (tVec α₁)` and `inner ℝ (x - p₀) (tVec α₂)` in `(z 0, z 1)`!
        have hα₁_eq : α₁ = θ₀ - δ := by dsimp [θ₀, δ]; ring
        have hα₂_eq : α₂ = θ₀ + δ := by dsimp [θ₀, δ]; ring
        have hin1 : 0 ≤ z 0 * Real.sin δ + z 1 * Real.cos δ := by
          have h := hxW.2.1
          rw [hsub_x, inner_add_left, real_inner_smul_left, real_inner_smul_left, hα₁_eq] at h
          have he1t : inner ℝ e₁ (tVec (θ₀ - δ)) = Real.sin δ := by
            dsimp [e₁]; rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
            have := Real.sin_sub θ₀ (θ₀ - δ)
            rw [show θ₀ - (θ₀ - δ) = δ by ring] at this; linarith
          have he2t : inner ℝ e₂ (tVec (θ₀ - δ)) = Real.cos δ := by
            dsimp [e₂]; rw [inner_plane_eq]; simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
            have := Real.cos_sub θ₀ (θ₀ - δ)
            rw [show θ₀ - (θ₀ - δ) = δ by ring] at this; linarith
          rw [he1t, he2t] at h; exact h
        have hin2 : -(z 0 * Real.sin δ) + z 1 * Real.cos δ ≤ 0 := by
          have h := hxW.2.2
          rw [hsub_x, inner_add_left, real_inner_smul_left, real_inner_smul_left, hα₂_eq] at h
          have he1t : inner ℝ e₁ (tVec (θ₀ + δ)) = -Real.sin δ := by
            dsimp [e₁]; rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
            have := Real.sin_sub θ₀ (θ₀ + δ)
            rw [show θ₀ - (θ₀ + δ) = -δ by ring, Real.sin_neg] at this; linarith
          have he2t : inner ℝ e₂ (tVec (θ₀ + δ)) = Real.cos δ := by
            dsimp [e₂]; rw [inner_plane_eq]; simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
            have := Real.cos_sub θ₀ (θ₀ + δ)
            rw [show θ₀ - (θ₀ + δ) = -δ by ring, Real.cos_neg] at this; linarith
          rw [he1t, he2t] at h; linarith
        have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
        have hcosδ : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
        -- Deduce `z 0 > 0`! (Since `2 * z 0 * sin δ ≥ 0` ⇒ `z 0 ≥ 0`; if `z 0 = 0`, `z 1 * cos δ = 0` ⇒ `z = 0`!)
        have hz0_pos : 0 < z 0 := by
          have hz0_nn : 0 ≤ z 0 := by nlinarith only [hin1, hin2, hsinδ]
          refine lt_of_le_of_ne hz0_nn ?_
          intro h0
          rw [← h0, zero_mul, zero_add] at hin1
          rw [← h0, zero_mul, neg_zero, zero_add] at hin2
          have hz1_0 : z 1 = 0 := by nlinarith only [hin1, hin2, hcosδ]
          exact hz_ne (plane_ext (by simp [← h0]) (by simp [hz1_0]))
        have hsrc : planeToProd z ∈ polarCoord.source := by
          rw [polarCoord_source]; left; exact hz0_pos
        set q := polarCoord (planeToProd z)
        have hq_tgt : q ∈ polarCoord.target := polarCoord.map_source hsrc
        have hq_inv : polarCoord.symm q = planeToProd z := polarCoord.left_inv hsrc
        have hq1_pos : 0 < q.1 := (polarCoord_target ▸ hq_tgt).1
        have hcos_eq : q.1 * Real.cos q.2 = z 0 := by
          have := congrArg Prod.fst hq_inv; simpa [polarCoord_symm_apply] using this
        have hsin_eq : q.1 * Real.sin q.2 = z 1 := by
          have := congrArg Prod.snd hq_inv; simpa [polarCoord_symm_apply] using this
        have hq1_eq : q.1 = ‖z‖ := by
          have hsq : q.1 ^ 2 = ‖z‖ ^ 2 := by
            rw [norm_sq_plane, ← hcos_eq, ← hsin_eq]
            have hcs := Real.sin_sq_add_cos_sq q.2; nlinarith only [hcs]
          nlinarith only [hsq, hq1_pos, norm_nonneg z]
        have hq2_abs : |q.2| ≤ δ := by
          -- From `hin1, hin2`: `sin(δ + q.2) ≥ 0` and `sin(δ - q.2) ≥ 0`, with `cos q.2 > 0` ⇒ `q.2 ∈ (-π/2, π/2)`.
          have hcos_q2 : 0 < Real.cos q.2 := by nlinarith only [hcos_eq, hz0_pos, hq1_pos]
          have hq2_bnd := (polarCoord_target ▸ hq_tgt).2
          have hq2_half : -Real.pi / 2 < q.2 ∧ q.2 < Real.pi / 2 := by
            constructor <;> by_contra hle <;> push Not at hle
            · have hcos_np : Real.cos q.2 ≤ 0 := by
                have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -q.2) (by linarith) (by linarith [hq2_bnd.1, Real.pi_pos])
                rwa [Real.cos_neg] at this
              linarith
            · have hcos_np : Real.cos q.2 ≤ 0 :=
                Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hq2_bnd.2, Real.pi_pos])
              linarith
          have hs1 : 0 ≤ Real.sin (δ + q.2) := by
            rw [Real.sin_add]
            have : q.1 * (Real.sin δ * Real.cos q.2 + Real.cos δ * Real.sin q.2) ≥ 0 := by
              have heq : q.1 * (Real.sin δ * Real.cos q.2 + Real.cos δ * Real.sin q.2) =
                  z 0 * Real.sin δ + z 1 * Real.cos δ := by rw [← hcos_eq, ← hsin_eq]; ring
              linarith
            nlinarith only [this, hq1_pos]
          have hs2 : 0 ≤ Real.sin (δ - q.2) := by
            rw [Real.sin_sub]
            have : q.1 * (Real.sin δ * Real.cos q.2 - Real.cos δ * Real.sin q.2) ≥ 0 := by
              have heq : q.1 * (Real.sin δ * Real.cos q.2 - Real.cos δ * Real.sin q.2) =
                  z 0 * Real.sin δ - z 1 * Real.cos δ := by rw [← hcos_eq, ← hsin_eq]; ring
              linarith
            nlinarith only [this, hq1_pos]
          rw [abs_le]
          constructor
          · by_contra hlt; push Not at hlt
            have hneg : Real.sin (δ + q.2) < 0 := by
              have := Real.sin_pos_of_pos_of_lt_pi (x := -(δ + q.2)) (by linarith) (by linarith)
              rw [Real.sin_neg] at this; linarith
            linarith
          · by_contra hgt; push Not at hgt
            have hneg : Real.sin (δ - q.2) < 0 := by
              have := Real.sin_pos_of_pos_of_lt_pi (x := -(δ - q.2)) (by linarith) (by linarith)
              rw [Real.sin_neg] at this; linarith
            linarith
        have hq_mem : q ∈ Set.Ioo (0 : ℝ) (r + ε) ×ˢ Set.Ioo (-(δ + ε)) (δ + ε) := by
          have habs := abs_le.1 hq2_abs
          exact ⟨⟨hq1_pos, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        exact ⟨z, ⟨planeToProd z, ⟨q, hq_mem, hq_inv⟩, planeToProd.symm_apply_apply z⟩,
          iso.apply_symm_apply x⟩
    calc volume W ≤ volume ({p₀} ∪ S) := measure_mono hsub
      _ ≤ volume ({p₀} : Set Plane) + volume S := measure_union_le _ _
      _ = volume S := by rw [measure_singleton, zero_add]
      _ = ENNReal.ofReal ((r + ε) ^ 2 * ((δ + ε) - (-(δ + ε))) / 2) := by
          dsimp [S]; rw [volume_orthoFrameIsometry_image]
          exact volume_polar_sector (by linarith) (by linarith) (by linarith) (by linarith)
      _ = ENNReal.ofReal ((r + ε) ^ 2 * (2 * (δ + ε)) / 2) := by congr 1; ring
  -- Conclude `volume W ≤ ENNReal.ofReal (r² * (α₂ - α₁) / 2)` by taking `ε → 0⁺`!
  rw [← ENNReal.ofReal_toReal hfin_W]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hgt; push Not at hgt
  set gap : ℝ := (volume W).toReal - r ^ 2 * (α₂ - α₁) / 2
  have hgap : 0 < gap := by dsimp [gap]; linarith
  -- Choose `ε > 0` small enough that `(r + ε)² (δ + ε) - r² δ < gap`!
  set M : ℝ := (r + 1) ^ 2 + 2 * (r + 1) * (δ + 1) + 1
  have hM_pos : 0 < M := by positivity
  set ε : ℝ := min (min (1 / 2) ((Real.pi / 2 - δ) / 4)) (gap / (2 * M))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (by norm_num) (by linarith)) (div_pos hgap (by positivity))
  have hε_le1 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_sm : ε < (Real.pi / 2 - δ) / 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hε_gap : ε ≤ gap / (2 * M) := min_le_right _ _
  have hle := hbound ε hε_pos hε_sm
  have htr : (volume W).toReal ≤ (r + ε) ^ 2 * (2 * (δ + ε)) / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hdiff : (r + ε) ^ 2 * (2 * (δ + ε)) / 2 - r ^ 2 * (α₂ - α₁) / 2 =
      ε * (r ^ 2 + 2 * r * δ + 2 * r * ε + δ * ε + ε ^ 2) := by dsimp [δ]; ring
  have hpoly_le : r ^ 2 + 2 * r * δ + 2 * r * ε + δ * ε + ε ^ 2 ≤ M := by
    dsimp [M]; nlinarith only [hr, hδ_pos, hε_pos, hε_le1]
  have hprod_lt : ε * (r ^ 2 + 2 * r * δ + 2 * r * ε + δ * ε + ε ^ 2) < gap := by
    have h1 : ε * (r ^ 2 + 2 * r * δ + 2 * r * ε + δ * ε + ε ^ 2) ≤ ε * M :=
      mul_le_mul_of_nonneg_left hpoly_le hε_pos.le
    have h2 : ε * M ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_right hε_gap hM_pos.le
      have heq : gap / (2 * M) * M = gap / 2 := by field_simp [hM_pos.ne']
      linarith
    linarith
  dsimp [gap] at hprod_lt; linarith

/-- **Cap-Area Convexity Bound on `[0, π / 6]`:**
For every `α ∈ [0, π / 6]`,
`(1 / 3) * (α - sin α * cos α) ≤ ((π / 3 - √3 / 2) / π) * α`. -/
private lemma cap_area_le_linear {α : ℝ} (h0 : 0 ≤ α) (h6 : α ≤ Real.pi / 6) :
    (1 / 3 : ℝ) * (α - Real.sin α * Real.cos α) ≤
      ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α := by
  let g : ℝ → ℝ := fun t => t - (1 / 2) * Real.sin (2 * t)
  have hg_eq : ∀ t : ℝ, t - Real.sin t * Real.cos t = g t := fun t => by
    dsimp [g]; rw [Real.sin_two_mul]; ring
  have hderiv1 : ∀ t : ℝ, HasDerivAt g (1 - Real.cos (2 * t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t h1
    have h3 := (hasDerivAt_id t).sub (h2.const_mul (1 / 2))
    convert h3 using 1
    · funext y; simp [g]
    · ring
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 - Real.cos (2 * x)) (2 * Real.sin (2 * t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t h1
    have h3 := (hasDerivAt_const t (1 : ℝ)).sub h2
    convert h3 using 1; ring
  have hconv : ConvexOn ℝ (Set.Icc 0 (Real.pi / 6)) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 (Real.pi / 6)) ?_ ?_ ?_ ?_
    · exact (continuous_id.sub (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
    · intro x _; exact (hderiv1 x).differentiableAt.differentiableWithinAt
    · intro x _
      have heq : deriv g = fun t => 1 - Real.cos (2 * t) := funext fun t => (hderiv1 t).deriv
      rw [heq]; exact (hderiv2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have heq : deriv g = fun t => 1 - Real.cos (2 * t) := funext fun t => (hderiv1 t).deriv
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [heq, (hderiv2 x).deriv]
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))
  -- Apply convexity at `α = (1 - t) * 0 + t * (π / 6)` with `t = α / (π / 6) ∈ [0, 1]`.
  set t : ℝ := α / (Real.pi / 6)
  have hpi6 : 0 < Real.pi / 6 := by positivity
  have ht0 : 0 ≤ t := div_nonneg h0 hpi6.le
  have ht1 : t ≤ 1 := (div_le_one hpi6).2 h6
  have hpt : (1 - t) * 0 + t * (Real.pi / 6) = α := by
    dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hpi6.ne']
  have hle := hconv.2 (Set.left_mem_Icc.2 hpi6.le) (Set.right_mem_Icc.2 hpi6.le)
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, hpt] at hle
  have hg0 : g 0 = 0 := by simp [g]
  have hg6 : g (Real.pi / 6) = Real.pi / 6 - Real.sqrt 3 / 4 := by
    dsimp [g]; rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three]; ring
  rw [hg0, mul_zero, zero_add, hg6] at hle
  rw [hg_eq]
  have hcalc : (1 / 3 : ℝ) * (t * (Real.pi / 6 - Real.sqrt 3 / 4)) =
      ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α := by
    dsimp [t]; field_simp [Real.pi_pos.ne']; ring
  linarith

/-- **2-Line Jung Identity — Pairwise Disjointness of Voronoi Caps Inside `B(p, 1 / √3)`:**
If `p, q₁, q₂` are pairwise separated by `≥ 1`, NO point `x ∈ Metric.ball p (1 / √3)` can satisfy
both `dist x q₁ ≤ dist x p` and `dist x q₂ ≤ dist x p`. -/
private lemma voronoi_caps_disjoint {p q₁ q₂ : Plane}
    (hp1 : 1 ≤ dist p q₁) (hp2 : 1 ≤ dist p q₂) (h12 : 1 ≤ dist q₁ q₂) :
    Disjoint {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ dist x q₁ ≤ dist x p}
             {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ dist x q₂ ≤ dist x p} := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  set a : Plane := p - x
  set b : Plane := q₁ - x
  set c : Plane := q₂ - x
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_lt : ‖a‖ ^ 2 < 1 / 3 := by
    have hlt : ‖a‖ < 1 / Real.sqrt 3 := by dsimp [a]; rw [← dist_eq_norm, dist_comm]; exact h1.1
    have hsq : ‖a‖ ^ 2 < (1 / Real.sqrt 3) ^ 2 := by nlinarith only [hlt, norm_nonneg a, div_pos one_pos hrt3_pos]
    rwa [div_pow, one_pow, hrt3_sq] at hsq
  have hb_le : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have h : ‖b‖ ≤ ‖a‖ := by dsimp [a, b]; rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q₁, dist_comm p]; exact h1.2
    nlinarith only [h, norm_nonneg b, norm_nonneg a]
  have hc_le : ‖c‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have h : ‖c‖ ≤ ‖a‖ := by dsimp [a, c]; rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q₂, dist_comm p]; exact h2.2
    nlinarith only [h, norm_nonneg c, norm_nonneg a]
  have hab : 1 ≤ ‖a - b‖ ^ 2 := by
    have : a - b = p - q₁ := by dsimp [a, b]; abel
    rw [this, ← dist_eq_norm]; nlinarith only [hp1]
  have hbc : 1 ≤ ‖b - c‖ ^ 2 := by
    have : b - c = q₁ - q₂ := by dsimp [b, c]; abel
    rw [this, ← dist_eq_norm]; nlinarith only [h12]
  have hca : 1 ≤ ‖c - a‖ ^ 2 := by
    have : c - a = q₂ - p := by dsimp [a, c]; abel
    rw [this, ← dist_eq_norm, dist_comm]; nlinarith only [hp2]
  have hjung : ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a + b + c‖ ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    rw [norm_sq_plane, norm_sq_plane, norm_sq_plane, norm_sq_plane, norm_sq_plane, norm_sq_plane, norm_sq_plane]
    simp only [PiLp.sub_apply, PiLp.add_apply]; ring
  nlinarith only [hjung, ha_lt, hb_le, hc_le, hab, hbc, hca, sq_nonneg ‖a + b + c‖]

/-- **3-Line Parallelogram Law — Outside `K + B̄(0, 1/2)` Is Strictly Inside the Voronoi Cell:**
If `K` is convex, `p, q ∈ K`, `1 ≤ dist p q`, `x ∈ Metric.ball p (1 / √3)`, and `∀ y ∈ K, 1 / 2 < dist x y`,
then `dist x p < dist x q`. -/
private lemma parallelogram_cap_disjoint_outside {K : Set Plane} (hK : Convex ℝ K)
    {p q x : Plane} (hpK : p ∈ K) (hqK : q ∈ K) (hpq : 1 ≤ dist p q)
    (hxR : dist x p < 1 / Real.sqrt 3) (hx_out : ∀ y ∈ K, (1 / 2 : ℝ) < dist x y) :
    dist x p < dist x q := by
  by_contra hle; push Not at hle
  set m : Plane := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmK : m ∈ K := hK hpK hqK (by norm_num) (by norm_num) (by norm_num)
  have hxm : (1 / 2 : ℝ) < dist x m := hx_out m hmK
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxp_sq : dist x p ^ 2 < 1 / 3 := by
    have hsq : dist x p ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      nlinarith only [hxR, dist_nonneg (x := x) (y := p), div_pos one_pos hrt3_pos]
    rwa [div_pow, one_pow, hrt3_sq] at hsq
  have hxq_sq : dist x q ^ 2 ≤ dist x p ^ 2 := by
    nlinarith only [hle, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
  have hxm_sq : (1 / 4 : ℝ) < dist x m ^ 2 := by nlinarith only [hxm]
  have hpq_sq : (1 : ℝ) ≤ dist p q ^ 2 := by nlinarith only [hpq]
  have hpar : dist x p ^ 2 + dist x q ^ 2 = 2 * dist x m ^ 2 + (1 / 2 : ℝ) * dist p q ^ 2 := by
    rw [dist_sq_plane, dist_sq_plane, dist_sq_plane, dist_sq_plane]
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  linarith

/-! ### 3. Polygon Perimeter/Area, Edge Angles, Fan Triangulation, & Parallel-Body Upper Bound -/

/-- Perimeter of a convex `m`-gon `P : CyclicPoly E m`. -/
@[expose] public noncomputable def polyPerim {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) : ℝ :=
  ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i))

/-- Signed fan-triangulation area of a convex `m`-gon `P : CyclicPoly E m`. -/
@[expose] public noncomputable def polyArea {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) : ℝ :=
  ∑ k : Fin (m - 2),
    det2 (P.v ⟨k.1 + 1, by have := P.hm; omega⟩ - P.v ⟨0, by have := P.hm; omega⟩)
         (P.v ⟨k.1 + 2, by have := P.hm; omega⟩ - P.v ⟨0, by have := P.hm; omega⟩) / 2

private lemma cyclicNext_inj {m : ℕ} (hm : 0 < m) : Function.Injective (cyclicNext hm) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [cyclicNext] at hv
  have hi := i.2; have hj := j.2
  apply Fin.ext
  by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hv; omega
  · have hjm : j.1 + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hi1, hjm, Nat.mod_self] at hv; omega
  · have him : i.1 + 1 = m := by omega
    rw [him, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hv; omega
  · omega

private lemma cyclicPrev_local {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ∃ p : Fin m, cyclicNext hm p = i := by
  by_cases h0 : i.1 = 0
  · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
    simp only [cyclicNext, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [cyclicNext, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

private lemma det2_tVec_eq_neg_inner_uVec (θ : ℝ) (w : Plane) :
    det2 (tVec θ) w = -inner ℝ w (uVec θ) := by
  rw [inner_plane_eq]; simp only [det2, tVec, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma uVec_add_two_pi' (θ : ℝ) : uVec (θ + 2 * Real.pi) = uVec θ := by
  apply plane_ext
  · simp only [uVec, Matrix.cons_val_zero, Real.cos_add_two_pi]
  · simp only [uVec, Matrix.cons_val_one, Real.sin_add_two_pi]

/-- Strict support inequality on a `CyclicPoly E m`: every vertex `P.v j` other than the two
endpoints `i` and `cyclicNext i` lies strictly on the positive side of edge `i`. -/
private lemma cyclicPoly_support_pos' {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (i j : Fin m) (hji : j ≠ i) (hjn : j ≠ cyclicNext (by have := P.hm; omega) i) :
    0 < det2 (P.v (cyclicNext (by have := P.hm; omega) i) - P.v i) (P.v j - P.v i) := by
  have hm0 : 0 < m := by have := P.hm; omega
  let e : Fin m → Plane := fun k => P.v (cyclicNext hm0 k) - P.v k
  have hnn : 0 ≤ det2 (e i) (P.v j - P.v i) :=
    P.support_nonneg i (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hei_ne : e i ≠ 0 := by
    intro h0; have hpos := P.det_edge_pos i
    change 0 < det2 (e i) (e (cyclicNext hm0 i)) at hpos
    rw [h0] at hpos; simp [det2] at hpos
  have hnorm_pos : 0 < ‖e i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hei_ne)
  set s : ℝ := inner ℝ (e i) (P.v j - P.v i) / ‖e i‖ ^ 2 with hs_def
  have hparam : P.v j - P.v i = s • e i := by
    apply plane_ext
    · have h0 : ‖e i‖ ^ 2 * ((P.v j - P.v i) 0 - s * (e i) 0) =
          -(e i) 1 * det2 (e i) (P.v j - P.v i) := by
        rw [hs_def]
        have hm : ‖e i‖ ^ 2 * (inner ℝ (e i) (P.v j - P.v i) / ‖e i‖ ^ 2 * (e i) 0) =
            inner ℝ (e i) (P.v j - P.v i) * (e i) 0 := by field_simp [hnorm_pos.ne']
        rw [mul_sub, hm, norm_sq_plane, inner_plane_eq, det2]; ring
      rw [← hzero, mul_zero] at h0
      have hd := (mul_eq_zero.1 h0).resolve_left hnorm_pos.ne'
      simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    · have h1 : ‖e i‖ ^ 2 * ((P.v j - P.v i) 1 - s * (e i) 1) =
          (e i) 0 * det2 (e i) (P.v j - P.v i) := by
        rw [hs_def]
        have hm : ‖e i‖ ^ 2 * (inner ℝ (e i) (P.v j - P.v i) / ‖e i‖ ^ 2 * (e i) 1) =
            inner ℝ (e i) (P.v j - P.v i) * (e i) 1 := by field_simp [hnorm_pos.ne']
        rw [mul_sub, hm, norm_sq_plane, inner_plane_eq, det2]; ring
      rw [← hzero, mul_zero] at h1
      have hd := (mul_eq_zero.1 h1).resolve_left hnorm_pos.ne'
      simp only [PiLp.smul_apply, smul_eq_mul]; linarith
  have hs_pos : 0 < s := by
    have hs_nn : 0 ≤ s := by
      obtain ⟨p, hpi⟩ := cyclicPrev_local hm0 i
      have h1 := P.support_nonneg p (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
      have hre : P.v j - P.v p = s • e i + e p := by
        have : P.v i - P.v p = e p := by simp only [e, hpi]
        rw [← this, ← hparam]; abel
      change 0 ≤ det2 (e p) (P.v j - P.v p) at h1
      rw [hre, det2_add_right, det2_smul_right, det2_self, add_zero] at h1
      have hpos : 0 < det2 (e p) (e i) := by
        have := P.det_edge_pos p
        change 0 < det2 (e p) (e (cyclicNext hm0 p)) at this
        rwa [hpi] at this
      nlinarith only [h1, hpos]
    refine lt_of_le_of_ne hs_nn ?_
    intro hs0; rw [← hs0, zero_smul] at hparam
    exact hji (P.v_inj (sub_eq_zero.1 hparam))
  have hs_lt1 : s < 1 := by
    have hs_le1 : s ≤ 1 := by
      let k := cyclicNext hm0 i
      have h1 := P.support_nonneg k (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
      have hre : P.v j - P.v k = (s - 1) • e i := by
        have : P.v k - P.v i = e i := rfl
        rw [sub_smul, one_smul, ← hparam, ← this]; abel
      change 0 ≤ det2 (e k) (P.v j - P.v k) at h1
      rw [hre, det2_smul_right, det2_anticomm (e k) (e i)] at h1
      have hpos : 0 < det2 (e i) (e k) := P.det_edge_pos i
      nlinarith only [h1, hpos]
    refine lt_of_le_of_ne hs_le1 ?_
    intro hs1; rw [hs1, one_smul] at hparam
    exact hjn (P.v_inj (sub_left_inj.1 hparam))
  have hpar : ∀ k : Fin m, 0 ≤ det2 (e k) (P.v i - P.v j) →
      0 ≤ det2 (e k) (P.v (cyclicNext hm0 i) - P.v j) → det2 (e k) (e i) = 0 := by
    intro k hki hkn
    have hvi : P.v i - P.v j = (-s) • e i := by rw [neg_smul, ← hparam]; abel
    have hvn : P.v (cyclicNext hm0 i) - P.v j = (1 - s) • e i := by
      have : P.v (cyclicNext hm0 i) - P.v i = e i := rfl
      rw [sub_smul, one_smul, ← hparam, ← this]; abel
    rw [hvi, det2_smul_right] at hki
    rw [hvn, det2_smul_right] at hkn
    nlinarith only [hki, hkn, hs_pos, hs_lt1]
  have hdet_j : det2 (e j) (e i) = 0 :=
    hpar j (P.support_nonneg j (P.v i) (subset_convexHull ℝ _ (P.v_mem i)))
           (P.support_nonneg j (P.v (cyclicNext hm0 i)) (subset_convexHull ℝ _ (P.v_mem _)))
  obtain ⟨pj, hpj_next⟩ := cyclicPrev_local hm0 j
  have hdet_pj : det2 (e pj) (e i) = 0 := by
    refine hpar pj ?_ ?_
    · have h := P.support_nonneg pj (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
      change 0 ≤ det2 (e pj) (P.v i - P.v pj) at h
      have hre : P.v i - P.v pj = (P.v i - P.v j) + e pj := by
        have : P.v j - P.v pj = e pj := by simp only [e, hpj_next]
        rw [← this]; abel
      rw [hre, det2_add_right, det2_self, add_zero] at h; exact h
    · have h := P.support_nonneg pj (P.v (cyclicNext hm0 i)) (subset_convexHull ℝ _ (P.v_mem _))
      change 0 ≤ det2 (e pj) (P.v (cyclicNext hm0 i) - P.v pj) at h
      have hre : P.v (cyclicNext hm0 i) - P.v pj = (P.v (cyclicNext hm0 i) - P.v j) + e pj := by
        have : P.v j - P.v pj = e pj := by simp only [e, hpj_next]
        rw [← this]; abel
      rw [hre, det2_add_right, det2_self, add_zero] at h; exact h
  have hdet0 : det2 (e pj) (e j) = 0 := by
    have hid : det2 (e pj) (e j) * (e i) 0 = (e j) 0 * det2 (e pj) (e i) - (e pj) 0 * det2 (e j) (e i) := by
      simp only [det2]; ring
    have hid1 : det2 (e pj) (e j) * (e i) 1 = (e j) 1 * det2 (e pj) (e i) - (e pj) 1 * det2 (e j) (e i) := by
      simp only [det2]; ring
    rw [hdet_pj, hdet_j, mul_zero, mul_zero, sub_self] at hid hid1
    by_cases h0 : (e i) 0 = 0
    · have h1 : (e i) 1 ≠ 0 := fun h1 => hei_ne (plane_ext (by simp [h0]) (by simp [h1]))
      exact (mul_eq_zero.1 hid1).resolve_right h1
    · exact (mul_eq_zero.1 hid).resolve_right h0
  have hpos : 0 < det2 (e pj) (e j) := by
    have := P.det_edge_pos pj
    change 0 < det2 (e pj) (e (cyclicNext hm0 pj)) at this
    rwa [hpj_next] at this
  linarith

/-- **Fan Triangulation Cover (`K ⊆ ⋃_{k < m-2} Δ(v_0, v_{k+1}, v_{k+2})`):**
Every point `y ∈ convexHull ℝ E` lies in at least one of the `m - 2` fan triangles from `P.v 0`. -/
private lemma convexHull_subset_fan_triangles {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    convexHull ℝ (E : Set Plane) ⊆
      ⋃ k : Fin (m - 2),
        convexHull ℝ ({P.v ⟨0, by have := P.hm; omega⟩,
                       P.v ⟨k.1 + 1, by have := P.hm; omega⟩,
                       P.v ⟨k.1 + 2, by have := P.hm; omega⟩} : Set Plane) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  intro y hy
  set S : Finset (Fin (m - 2)) :=
    Finset.univ.filter fun k : Fin (m - 2) =>
      0 ≤ det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩) (y - P.v ⟨0, hm0⟩)
  have h0S : (⟨0, by omega⟩ : Fin (m - 2)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnext : cyclicNext hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show 1 < m by omega)])
    simpa [hnext] using P.support_nonneg ⟨0, hm0⟩ y hy
  set k : Fin (m - 2) := S.max' ⟨⟨0, by omega⟩, h0S⟩
  have hk_mem : k ∈ S := Finset.max'_mem S _
  set a : Plane := P.v ⟨0, hm0⟩
  set b : Plane := P.v ⟨k.1 + 1, by omega⟩
  set c : Plane := P.v ⟨k.1 + 2, by omega⟩
  have h1 : 0 ≤ det2 (b - a) (y - a) := (Finset.mem_filter.1 hk_mem).2
  have h2 : 0 ≤ det2 (c - b) (y - b) := by
    have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
    simpa [b, c, hnext] using P.support_nonneg ⟨k.1 + 1, by omega⟩ y hy
  have h3 : 0 ≤ det2 (a - c) (y - c) := by
    by_cases hlast : k.1 + 2 = m - 1
    · have hnext : cyclicNext hm0 ⟨k.1 + 2, by omega⟩ = ⟨0, hm0⟩ := Fin.ext (by
        simp [cyclicNext, show k.1 + 2 + 1 = m by omega])
      simpa [a, c, hnext] using P.support_nonneg ⟨k.1 + 2, by omega⟩ y hy
    · have hk'_lt : k.1 + 1 < m - 2 := by omega
      let k' : Fin (m - 2) := ⟨k.1 + 1, hk'_lt⟩
      have hk'_not : k' ∉ S := fun hm' => by
        have hle : k' ≤ k := Finset.le_max' S k' hm'
        have : k'.1 ≤ k.1 := hle
        dsimp [k'] at this; omega
      have hneg : det2 (c - a) (y - a) < 0 := by
        by_contra hge; push Not at hge
        exact hk'_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
      have hre : det2 (a - c) (y - c) = -det2 (c - a) (y - a) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith
  have hD : 0 < det2 (b - a) (c - a) := by
    have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
    have hre : det2 (b - a) (c - a) = det2 (c - b) (a - b) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [hre]
    have hpos := cyclicPoly_support_pos' P ⟨k.1 + 1, by omega⟩ ⟨0, hm0⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by rw [hnext]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
    simpa [a, b, c, hnext] using hpos
  -- Cramer's rule gives nonnegative barycentric coordinates `(w, u, v)` summing to `1`!
  set D : ℝ := det2 (b - a) (c - a)
  set u : ℝ := det2 (a - c) (y - c) / D
  set v : ℝ := det2 (b - a) (y - a) / D
  set w : ℝ := det2 (c - b) (y - b) / D
  have hu_nn : 0 ≤ u := div_nonneg h3 hD.le
  have hv_nn : 0 ≤ v := div_nonneg h1 hD.le
  have hw_nn : 0 ≤ w := div_nonneg h2 hD.le
  have hsum1 : w + u + v = 1 := by
    dsimp only [u, v, w]
    have hnum : det2 (c - b) (y - b) + det2 (a - c) (y - c) + det2 (b - a) (y - a) = D := by
      dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
    rw [← add_div, ← add_div, hnum, div_self hD.ne']
  have hy_eq : y = w • a + u • b + v • c := by
    apply plane_ext
    · have h0 : D * (y 0 - (w * a 0 + u * b 0 + v * c 0)) = 0 := by
        dsimp only [u, v, w]
        rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne']
        dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
      have hd := (mul_eq_zero.1 h0).resolve_left hD.ne'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · have h1' : D * (y 1 - (w * a 1 + u * b 1 + v * c 1)) = 0 := by
        dsimp only [u, v, w]
        rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne']
        dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
      have hd := (mul_eq_zero.1 h1').resolve_left hD.ne'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
  rw [hy_eq]
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hw1 : w = 1 := by linarith
    rw [hu0, hv0, hw1]; simpa using ha
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    set t : ℝ := u + v
    have hbc : (u / t) • b + (v / t) • c ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
      (convex_convexHull ℝ _) hb hc (div_nonneg hu_nn huv_pos.le) (div_nonneg hv_nn huv_pos.le)
        (by rw [← add_div, div_self huv_pos.ne'])
    have hfull : w • a + t • ((u / t) • b + (v / t) • c) ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
      (convex_convexHull ℝ _) ha hbc hw_nn huv_pos.le (by dsimp [t]; linarith)
    convert hfull using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ huv_pos.ne',
      mul_div_cancel₀ _ huv_pos.ne']; abel

/-- 2D Lebesgue measure of `convexHull ℝ E` is bounded above by `ENNReal.ofReal (polyArea P)`. -/
private lemma volume_convexHull_le_polyArea {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    volume (convexHull ℝ (E : Set Plane)) ≤ ENNReal.ofReal (polyArea P) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have htri_pos : ∀ k : Fin (m - 2),
      0 < det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
               (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) := fun k => by
    have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
    have hre : det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                    (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) =
        det2 (P.v (cyclicNext hm0 ⟨k.1 + 1, by omega⟩) - P.v ⟨k.1 + 1, by omega⟩)
             (P.v ⟨0, hm0⟩ - P.v ⟨k.1 + 1, by omega⟩) := by
      rw [hnext]; simp only [det2, PiLp.sub_apply]; ring
    rw [hre]
    exact cyclicPoly_support_pos' P ⟨k.1 + 1, by omega⟩ ⟨0, hm0⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by rw [hnext]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
  calc volume (convexHull ℝ (E : Set Plane))
      ≤ volume (⋃ k : Fin (m - 2),
          convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩, P.v ⟨k.1 + 2, by omega⟩} : Set Plane)) :=
        measure_mono (convexHull_subset_fan_triangles P)
    _ ≤ ∑ k : Fin (m - 2),
          volume (convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩, P.v ⟨k.1 + 2, by omega⟩} : Set Plane)) := by
        exact measure_iUnion_fintype_le _ _
    _ = ∑ k : Fin (m - 2),
          ENNReal.ofReal (det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                               (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) / 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [volume_triangle_plane, abs_of_pos (htri_pos k)]
    _ = ENNReal.ofReal (polyArea P) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by linarith [htri_pos k])]
        rfl

/-- Positive trigonometric linear combination identity for an intermediate unit normal `uVec θ`
with `α₁ < θ < α₂` and `α₂ - α₁ < π`. -/
private lemma uVec_between_combo {α₁ θ α₂ : ℝ} :
    Real.sin (α₂ - α₁) • uVec θ =
      Real.sin (α₂ - θ) • uVec α₁ + Real.sin (θ - α₁) • uVec α₂ := by
  apply plane_ext
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring

/-- If `α₁ < θ < α₂` and `α₂ - α₁ < π`, and `uVec α₁`, `uVec α₂` are the outward unit normals of
edges `i` and `cyclicNext i`, then `P.v (cyclicNext i)` is the unique strict maximizer of
`z ↦ inner ℝ z (uVec θ)` over `E`. -/
private lemma strict_max_of_between_normals {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {i : Fin m} {α₁ θ α₂ : ℝ} (h1 : α₁ < θ) (h2 : θ < α₂) (hspan : α₂ - α₁ < Real.pi)
    (he1 : P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
      dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec α₁)
    (he2 : P.v (cyclicNext (by have := P.hm; omega) (cyclicNext (by have := P.hm; omega) i)) -
        P.v (cyclicNext (by have := P.hm; omega) i) =
      dist (P.v (cyclicNext (by have := P.hm; omega) i))
           (P.v (cyclicNext (by have := P.hm; omega) (cyclicNext (by have := P.hm; omega) i))) • tVec α₂)
    {z : Plane} (hzE : z ∈ E) (hz_ne : z ≠ P.v (cyclicNext (by have := P.hm; omega) i)) :
    inner ℝ (z - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec θ) < 0 := by
  have hm0 : 0 < m := by have := P.hm; omega
  set v₁ : Plane := P.v (cyclicNext hm0 i)
  have hL1_pos : 0 < dist (P.v i) v₁ := dist_pos.2 fun h =>
    cyclicNext_ne_self (by have := P.hm; omega) i (P.v_inj h.symm)
  have hL2_pos : 0 < dist v₁ (P.v (cyclicNext hm0 (cyclicNext hm0 i))) := dist_pos.2 fun h =>
    cyclicNext_ne_self (by have := P.hm; omega) (cyclicNext hm0 i) (P.v_inj h.symm)
  have hsup1 : inner ℝ (z - v₁) (uVec α₁) ≤ 0 := by
    have h := P.support_nonneg i z (subset_convexHull ℝ _ hzE)
    have hsub : z - P.v i = (z - v₁) + (v₁ - P.v i) := by abel
    rw [hsub, det2_add_right, det2_self, add_zero, he1, det2_smul_left,
      det2_tVec_eq_neg_inner_uVec] at h
    nlinarith only [h, hL1_pos]
  have hsup2 : inner ℝ (z - v₁) (uVec α₂) ≤ 0 := by
    have h := P.support_nonneg (cyclicNext hm0 i) z (subset_convexHull ℝ _ hzE)
    rw [he2, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at h
    nlinarith only [h, hL2_pos]
  have hs0 : 0 < Real.sin (α₂ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan
  have hs1 : 0 < Real.sin (α₂ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlin : Real.sin (α₂ - α₁) * inner ℝ (z - v₁) (uVec θ) =
      Real.sin (α₂ - θ) * inner ℝ (z - v₁) (uVec α₁) +
      Real.sin (θ - α₁) * inner ℝ (z - v₁) (uVec α₂) := by
    have := congrArg (fun w => inner ℝ (z - v₁) w) (uVec_between_combo (α₁ := α₁) (θ := θ) (α₂ := α₂))
    simpa only [real_inner_smul_right, inner_add_right] using this
  have hnot_both : ¬ (inner ℝ (z - v₁) (uVec α₁) = 0 ∧ inner ℝ (z - v₁) (uVec α₂) = 0) := by
    rintro ⟨h01, h02⟩
    have hdet : det2 (uVec α₁) (uVec α₂) = Real.sin (α₂ - α₁) := det2_uVec α₁ α₂
    have hzw0 : (z - v₁) 0 * Real.sin (α₂ - α₁) = 0 := by
      rw [← hdet]; rw [inner_plane_eq] at h01 h02
      simp only [det2] at *
      linear_combination (uVec α₂ 1) * h01 - (uVec α₁ 1) * h02
    have hzw1 : (z - v₁) 1 * Real.sin (α₂ - α₁) = 0 := by
      rw [← hdet]; rw [inner_plane_eq] at h01 h02
      simp only [det2] at *
      linear_combination -(uVec α₂ 0) * h01 + (uVec α₁ 0) * h02
    have h0' := (mul_eq_zero.1 hzw0).resolve_right hs0.ne'
    have h1' := (mul_eq_zero.1 hzw1).resolve_right hs0.ne'
    exact hz_ne (sub_eq_zero.1 (plane_ext (by simpa using h0') (by simpa using h1')))
  have hle : Real.sin (α₂ - α₁) * inner ℝ (z - v₁) (uVec θ) < 0 := by
    rcases lt_or_eq_of_le hsup1 with hlt1 | heq1
    · nlinarith only [hlin, hs1, hs2, hlt1, hsup2]
    · have hlt2 : inner ℝ (z - v₁) (uVec α₂) < 0 :=
        lt_of_le_of_ne hsup2 fun heq2 => hnot_both ⟨heq1, heq2⟩
      nlinarith only [hlin, hs1, hs2, heq1, hlt2]
  nlinarith only [hle, hs0]

/-- **Intrinsic Edge-Angle Parameterization of Any `CyclicPoly E m`:**
Constructs strictly increasing outward normal angles `α : Fin (m + 1) → ℝ` with
`α (i + 1) - α i < π`, `α m = α 0 + 2 π`, and `P.v (i + 1) - P.v i = L_i • tVec (α i)`. -/
private lemma cyclicPoly_edge_angles {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    ∃ α : Fin (m + 1) → ℝ,
      StrictMono α ∧
      (∀ i : Fin m, α i.succ - α i.castSucc < Real.pi) ∧
      α (Fin.last m) = α 0 + 2 * Real.pi ∧
      (∀ i : Fin m,
        P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
          dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc)) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let e : Fin m → Plane := fun i => P.v (cyclicNext hm0 i) - P.v i
  let L : Fin m → ℝ := fun i => dist (P.v i) (P.v (cyclicNext hm0 i))
  have hL_eq : ∀ i : Fin m, L i = ‖e i‖ := fun i => by dsimp [L, e]; rw [dist_comm, dist_eq_norm]
  have hL_pos : ∀ i : Fin m, 0 < L i := fun i =>
    dist_pos.2 fun h => cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
  let β : Fin m → ℝ := fun i =>
    Real.arccos (inner ℝ (e i) (e (cyclicNext hm0 i)) / (L i * L (cyclicNext hm0 i)))
  have hβ_props : ∀ i : Fin m, 0 < β i ∧ β i < Real.pi ∧
      Real.cos (β i) = inner ℝ (e i) (e (cyclicNext hm0 i)) / (L i * L (cyclicNext hm0 i)) ∧
      Real.sin (β i) = det2 (e i) (e (cyclicNext hm0 i)) / (L i * L (cyclicNext hm0 i)) := by
    intro i
    have hdet : 0 < det2 (e i) (e (cyclicNext hm0 i)) := P.det_edge_pos i
    have hprod : 0 < L i * L (cyclicNext hm0 i) := mul_pos (hL_pos i) (hL_pos _)
    have hid := inner_sq_add_det2_sq (e i) (e (cyclicNext hm0 i))
    rw [← hL_eq i, ← hL_eq (cyclicNext hm0 i)] at hid
    set c := inner ℝ (e i) (e (cyclicNext hm0 i)) / (L i * L (cyclicNext hm0 i))
    set s := det2 (e i) (e (cyclicNext hm0 i)) / (L i * L (cyclicNext hm0 i))
    have hs_pos : 0 < s := div_pos hdet hprod
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      rw [div_pow, div_pow, ← add_div, hid, ← mul_pow, div_self (pow_ne_zero 2 hprod.ne')]
    have hc_lt1 : c < 1 := by nlinarith only [hcs, hs_pos]
    have hc_gt : -1 < c := by nlinarith only [hcs, hs_pos]
    have hβ_pos : 0 < β i := Real.arccos_pos.2 hc_lt1
    have hβ_lt : β i < Real.pi := Real.arccos_lt_pi.2 hc_gt
    have hcos : Real.cos (β i) = c := Real.cos_arccos hc_gt.le hc_lt1.le
    have hsin_pos : 0 < Real.sin (β i) := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
    have hsin_sq : Real.sin (β i) ^ 2 = s ^ 2 := by
      have := Real.sin_sq_add_cos_sq (β i); rw [hcos] at this; linarith
    have hsin : Real.sin (β i) = s := by nlinarith only [hsin_sq, hsin_pos, hs_pos]
    exact ⟨hβ_pos, hβ_lt, hcos, hsin⟩
  let α₀ : ℝ := angle2 (e ⟨0, hm0⟩) - Real.pi / 2
  let α : Fin (m + 1) → ℝ := fun k => α₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k.1), β j
  have hα0 : α 0 = α₀ := by simp [α]
  have hα_step_eq : ∀ i : Fin m, α i.succ = α i.castSucc + β i := by
    intro i
    dsimp only [α, Fin.val_succ, Fin.val_castSucc]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin m => j.1 < i.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases heq : j.1 = i.1
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rintro (rfl | hlt) <;> omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin m => j.1 < i.1) := by simp
    rw [hfilt, Finset.sum_insert hnotmem]; ring
  have hα_strict : StrictMono α := by
    let f : ℕ → ℝ := fun k => if h : k ≤ m then α ⟨k, by omega⟩ else α (Fin.last m) + (k : ℝ)
    have hf : StrictMono f := strictMono_nat_of_lt_succ fun k => by
      by_cases hk : k < m
      · have h1 : k ≤ m := by omega
        have h2 : k + 1 ≤ m := by omega
        simp only [f, h1, h2, ↓reduceDIte]
        have heq := hα_step_eq ⟨k, hk⟩
        have hpos := (hβ_props ⟨k, hk⟩).1
        change α (⟨k, hk⟩ : Fin m).castSucc < α (⟨k, hk⟩ : Fin m).succ
        linarith
      · by_cases hk2 : k = m
        · rw [hk2]; simp only [f, le_refl, ↓reduceDIte, show ¬ (m + 1 ≤ m) by omega]
          have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
          rw [this]; have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          linarith
        · simp only [f, show ¬ (k ≤ m) by omega, show ¬ (k + 1 ≤ m) by omega, ↓reduceDIte]
          push_cast; linarith
    intro a b hab
    have h1 := hf (show a.1 < b.1 from hab)
    have ha : a.1 ≤ m := by omega
    have hb : b.1 ≤ m := by omega
    simpa [f, ha, hb] using h1
  have hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi := fun i => by
    rw [hα_step_eq i]; linarith [(hβ_props i).2.1]
  -- Rotation induction: `e k = L k • tVec (α k)` for all `k < m`, and `tVec (α m) = tVec (α 0)`.
  have hrot : ∀ (θ : ℝ) (i : Fin m), e i = L i • tVec θ →
      e (cyclicNext hm0 i) = L (cyclicNext hm0 i) • tVec (θ + β i) := by
    intro θ i hei
    obtain ⟨_, _, hcos, hsin⟩ := hβ_props i
    have hLi := hL_pos i
    have hLn := hL_pos (cyclicNext hm0 i)
    set w : Plane := e (cyclicNext hm0 i)
    have hin : inner ℝ (tVec θ) w = L (cyclicNext hm0 i) * Real.cos (β i) := by
      rw [hcos]
      have h1 : inner ℝ (e i) w = L i * inner ℝ (tVec θ) w := by rw [hei, real_inner_smul_left]
      rw [h1]; field_simp [hLi.ne', hLn.ne']
    have hdet : det2 (tVec θ) w = L (cyclicNext hm0 i) * Real.sin (β i) := by
      rw [hsin]
      have h1 : det2 (e i) w = L i * det2 (tVec θ) w := by rw [hei, det2_smul_left]
      rw [h1]; field_simp [hLi.ne', hLn.ne']
    have hdecomp := plane_decomp_uVec_tVec θ w
    have hu_in : inner ℝ (uVec θ) w = -det2 (tVec θ) w := by
      rw [det2_tVec_eq_neg_inner_uVec, real_inner_comm]; ring
    have hdet_u : det2 (uVec θ) w = inner ℝ (tVec θ) w := by
      rw [inner_plane_eq]; simp only [det2, uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hu_in, hdet_u, hdet, hin] at hdecomp
    rw [hdecomp]
    apply plane_ext
    · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [Real.sin_add]; ring
    · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.cos_add]; ring
  have hbase : e ⟨0, hm0⟩ = L ⟨0, hm0⟩ • tVec (α 0) := by
    rw [hα0]; dsimp [α₀]; rw [tVec_sub_pi_div_two, hL_eq]
    exact eq_norm_smul_uVec_angle2 (e ⟨0, hm0⟩)
  have ht_edge_nat : ∀ k : ℕ, (hk : k < m) → e ⟨k, hk⟩ = L ⟨k, hk⟩ • tVec (α ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; exact hbase
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have hnext : cyclicNext hm0 ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hk])
      have hstep := hrot (α ⟨k, by omega⟩) ⟨k, hk'⟩ (ih hk')
      have hαeq : α ⟨k, by omega⟩ + β ⟨k, hk'⟩ = α ⟨k + 1, by omega⟩ := by
        simpa using (hα_step_eq ⟨k, hk'⟩).symm
      rw [hnext, hαeq] at hstep; exact hstep
  have ht_edge : ∀ i : Fin m, e i = L i • tVec (α i.castSucc) := fun i => ht_edge_nat i.1 i.2
  have ht_wrap : tVec (α (Fin.last m)) = tVec (α 0) := by
    have hlast_idx : cyclicNext hm0 ⟨m - 1, by omega⟩ = ⟨0, hm0⟩ := Fin.ext (by
      simp [cyclicNext, show m - 1 + 1 = m by omega])
    have hstep := hrot (α ⟨m - 1, by omega⟩) ⟨m - 1, by omega⟩ (ht_edge_nat (m - 1) (by omega))
    have hαeq : α ⟨m - 1, by omega⟩ + β ⟨m - 1, by omega⟩ = α (Fin.last m) := by
      have h1 : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := Fin.ext rfl
      have h2 : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp [show m - 1 + 1 = m by omega])
      rw [← h1, ← h2, hα_step_eq]
    rw [hlast_idx, hαeq] at hstep
    have heq : L ⟨0, hm0⟩ • tVec (α (Fin.last m)) = L ⟨0, hm0⟩ • tVec (α 0) := hstep.symm.trans hbase
    exact smul_right_injective Plane (hL_pos ⟨0, hm0⟩).ne' heq
  -- Deduce `α (Fin.last m) - α 0 = N * (2 π)` for `N : ℤ`, with `N ≥ 1` and `N < 2`, hence `N = 1`!
  have hcos_eq : Real.cos (α (Fin.last m)) = Real.cos (α 0) := by
    have := congrArg (fun p : Plane => p 1) ht_wrap; simpa [tVec] using this
  have hsin_eq : Real.sin (α (Fin.last m)) = Real.sin (α 0) := by
    have := congrArg (fun p : Plane => p 0) ht_wrap; simp [tVec] at this; linarith
  have hexp1 : Complex.exp (↑(α (Fin.last m) - α 0) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I]
    have hc : Real.cos (α (Fin.last m) - α 0) = 1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq]; linarith [Real.sin_sq_add_cos_sq (α 0)]
    have hs : Real.sin (α (Fin.last m) - α 0) = 0 := by
      rw [Real.sin_sub, hcos_eq, hsin_eq]; ring
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]; simp
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 hexp1
  have hwrapN : α (Fin.last m) - α 0 = (N : ℝ) * (2 * Real.pi) := by
    have hmul : ((α (Fin.last m) - α 0 : ℝ) : ℂ) * Complex.I =
        (((N : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_assoc] using hN
    exact Complex.ofReal_inj.1 (mul_right_cancel₀ Complex.I_ne_zero hmul)
  have hN_ge1 : 1 ≤ N := by
    have hpos : (0 : ℝ) < α (Fin.last m) - α 0 :=
      sub_pos.2 (hα_strict (Fin.mk_lt_mk.2 hm0))
    have hNR : (0 : ℝ) < (N : ℝ) := by nlinarith [hwrapN, hpos, Real.pi_pos]
    have hNpos : 0 < N := by exact_mod_cast hNR
    omega
  have hN_lt2 : N < 2 := by
    by_contra hN2; push Not at hN2
    have hge4 : α 0 + 4 * Real.pi ≤ α (Fin.last m) := by
      have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith [hwrapN, hNR, Real.pi_pos]
    set T : Finset (Fin (m + 1)) := Finset.univ.filter fun k => α 0 + 2 * Real.pi < α k
    have hlast_T : Fin.last m ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [Real.pi_pos]⟩
    set k₀ : Fin (m + 1) := T.min' ⟨Fin.last m, hlast_T⟩
    have hk₀_gt : α 0 + 2 * Real.pi < α k₀ := (Finset.mem_filter.1 (Finset.min'_mem T _)).2
    have hk₀_pos : 0 < k₀.1 := by
      by_contra h0
      have : k₀ = 0 := Fin.ext (show k₀.1 = (0 : Fin (m + 1)).1 by simp only [Fin.val_zero]; omega)
      rw [this] at hk₀_gt; linarith [Real.pi_pos]
    let i₂ : Fin m := ⟨k₀.1 - 1, by omega⟩
    have hi₂_succ : i₂.succ = k₀ := Fin.ext (by simp [i₂]; omega)
    have hi₂_le : α i₂.castSucc ≤ α 0 + 2 * Real.pi := by
      by_contra hgt; push Not at hgt
      have hmem : i₂.castSucc ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
      have hle : k₀ ≤ i₂.castSucc := Finset.min'_le T _ hmem
      have : k₀.1 ≤ i₂.1 := hle
      dsimp [i₂] at this; omega
    let i₀ : Fin m := ⟨0, hm0⟩
    have hi₀_cast : i₀.castSucc = 0 := Fin.ext rfl
    have hi₀_lt : α 0 < α i₀.succ := by rw [← hi₀_cast]; exact hα_strict (Fin.castSucc_lt_succ (i := i₀))
    set θ : ℝ := (α 0 + min (α i₀.succ) (α i₂.succ - 2 * Real.pi)) / 2
    have hθ_gt : α 0 < θ := by
      dsimp [θ]; have : α 0 < min (α i₀.succ) (α i₂.succ - 2 * Real.pi) :=
        lt_min hi₀_lt (by rw [hi₂_succ]; linarith)
      linarith
    have hθ_lt1 : θ < α i₀.succ := by
      dsimp [θ]; have := min_le_left (α i₀.succ) (α i₂.succ - 2 * Real.pi); linarith
    have hθ_lt2 : θ + 2 * Real.pi < α i₂.succ := by
      dsimp [θ]; have := min_le_right (α i₀.succ) (α i₂.succ - 2 * Real.pi)
      rw [← hi₂_succ] at hk₀_gt; linarith
    have hθ_gt2 : α i₂.castSucc < θ + 2 * Real.pi := by linarith
    -- Helper: `e (cyclicNext hm0 i) = L ... • tVec (α i.succ)` (handling wrap-around at `m - 1`).
    have ht_next : ∀ i : Fin m, e (cyclicNext hm0 i) = L (cyclicNext hm0 i) • tVec (α i.succ) := by
      intro i
      by_cases hi : i.1 + 1 < m
      · have hidx : (cyclicNext hm0 i).castSucc = i.succ := Fin.ext (by
          simp [cyclicNext, Nat.mod_eq_of_lt hi])
        rw [← hidx]; exact ht_edge (cyclicNext hm0 i)
      · have him : i.1 + 1 = m := by omega
        have hidx1 : cyclicNext hm0 i = ⟨0, hm0⟩ := Fin.ext (by simp [cyclicNext, him])
        have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
        rw [hidx1, hidx2, ht_wrap]; exact hbase
    have hne : P.v (cyclicNext hm0 i₀) ≠ P.v (cyclicNext hm0 i₂) := by
      intro heq
      have hi_eq : i₀ = i₂ := cyclicNext_inj hm0 (P.v_inj heq)
      have hstep0 := hα_step i₀
      rw [hi₀_cast, hi_eq, hi₂_succ] at hstep0
      linarith [Real.pi_pos]
    have hmax1 : inner ℝ (P.v (cyclicNext hm0 i₂) - P.v (cyclicNext hm0 i₀)) (uVec θ) < 0 :=
      strict_max_of_between_normals P (i := i₀) (α₁ := α i₀.castSucc) (θ := θ) (α₂ := α i₀.succ)
        (by rw [hi₀_cast]; exact hθ_gt) hθ_lt1 (hα_step i₀)
        (ht_edge i₀) (ht_next i₀) (P.v_mem _) hne.symm
    have hmax2 : inner ℝ (P.v (cyclicNext hm0 i₀) - P.v (cyclicNext hm0 i₂)) (uVec (θ + 2 * Real.pi)) < 0 :=
      strict_max_of_between_normals P (i := i₂) (α₁ := α i₂.castSucc) (θ := θ + 2 * Real.pi) (α₂ := α i₂.succ)
        hθ_gt2 hθ_lt2 (hα_step i₂)
        (ht_edge i₂) (ht_next i₂) (P.v_mem _) hne
    rw [uVec_add_two_pi'] at hmax2
    have hneg : inner ℝ (P.v (cyclicNext hm0 i₀) - P.v (cyclicNext hm0 i₂)) (uVec θ) =
        -inner ℝ (P.v (cyclicNext hm0 i₂) - P.v (cyclicNext hm0 i₀)) (uVec θ) := by
      rw [← inner_neg_left]; congr 1; abel
    linarith
  have hN1 : N = 1 := by omega
  have hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi := by
    rw [hN1] at hwrapN; push_cast at hwrapN; linarith
  exact ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩

/-- Exact 2D Lebesgue measure of an oriented closed rectangle along orthonormal `(u, v)`. -/
private lemma volume_oriented_rect_plane (p₀ u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : inner ℝ u v = 0) {a b : ℝ} (ha : 0 ≤ a) :
    volume ({x : Plane | inner ℝ (x - p₀) u ∈ Set.Icc 0 a ∧ inner ℝ (x - p₀) v ∈ Set.Icc 0 b}) =
      ENNReal.ofReal (a * b) := by
  let iso := orthoFrameIsometry p₀ u v hu hv horth
  have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h22 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h21 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact horth
  have hImg : {x : Plane | inner ℝ (x - p₀) u ∈ Set.Icc 0 a ∧ inner ℝ (x - p₀) v ∈ Set.Icc 0 b} =
      iso '' {z : Plane | z 0 ∈ Set.Icc 0 a ∧ z 1 ∈ Set.Icc 0 b} := by
    ext x
    constructor
    · rintro ⟨hu_m, hv_m⟩
      refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
      set z := iso.symm x
      have hax : p₀ + (z 0) • u + (z 1) • v = x := by
        rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
      have hsub : x - p₀ = (z 0) • u + (z 1) • v := by rw [← hax]; abel
      have hc0 : z 0 = inner ℝ (x - p₀) u := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      have hc1 : z 1 = inner ℝ (x - p₀) v := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, h22]; ring
      exact ⟨by rw [hc0]; exact hu_m, by rw [hc1]; exact hv_m⟩
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
      have hsub : iso z - p₀ = (z 0) • u + (z 1) • v := by rw [orthoFrameIsometry_apply]; abel
      have hc0 : inner ℝ (iso z - p₀) u = z 0 := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      have hc1 : inner ℝ (iso z - p₀) v = z 1 := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, h22]; ring
      exact ⟨by rw [hc0]; exact hz0, by rw [hc1]; exact hz1⟩
  rw [hImg, volume_orthoFrameIsometry_image, volume_rect_plane ha]
  congr 1; ring

/-- **Parallel-Body Upper Bound (`Steiner's Formula ≤`):**
For `K = convexHull ℝ E` and `Q = {x | ∃ y ∈ K, dist x y ≤ 1 / 2}`,
`volume Q ≤ ENNReal.ofReal (polyArea P + polyPerim P / 2 + Real.pi / 4)`. -/
private lemma volume_parallel_body_le {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    volume ({x : Plane | ∃ y ∈ convexHull ℝ (E : Set Plane), dist x y ≤ 1 / 2}) ≤
      ENNReal.ofReal (polyArea P + polyPerim P / 2 + Real.pi / 4) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles P
  set K : Set Plane := convexHull ℝ (E : Set Plane)
  set Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ 1 / 2}
  let L : Fin m → ℝ := fun i => dist (P.v i) (P.v (cyclicNext hm0 i))
  let rect : Fin m → Set Plane := fun i =>
    {x : Plane | inner ℝ (x - P.v i) (uVec (α i.castSucc)) ∈ Set.Icc 0 (1 / 2) ∧
                 inner ℝ (x - P.v i) (tVec (α i.castSucc)) ∈ Set.Icc 0 (L i)}
  let extSec : Fin m → Set Plane := fun i =>
    {x : Plane | dist x (P.v (cyclicNext hm0 i)) ≤ 1 / 2 ∧
                 0 ≤ inner ℝ (x - P.v (cyclicNext hm0 i)) (tVec (α i.castSucc)) ∧
                 inner ℝ (x - P.v (cyclicNext hm0 i)) (tVec (α i.succ)) ≤ 0}
  have hK_ne : K.Nonempty := ⟨P.v ⟨0, hm0⟩, subset_convexHull ℝ _ (P.v_mem _)⟩
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsComplete K := (E.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
  -- Helper: `e (cyclicNext hm0 i) = L ... • tVec (α i.succ)`.
  have ht_next : ∀ i : Fin m,
      P.v (cyclicNext hm0 (cyclicNext hm0 i)) - P.v (cyclicNext hm0 i) =
        L (cyclicNext hm0 i) • tVec (α i.succ) := by
    intro i
    by_cases hi : i.1 + 1 < m
    · have hidx : (cyclicNext hm0 i).castSucc = i.succ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [← hidx]; exact ht_edge (cyclicNext hm0 i)
    · have him : i.1 + 1 = m := by omega
      have hidx1 : cyclicNext hm0 i = ⟨0, hm0⟩ := Fin.ext (by simp [cyclicNext, him])
      have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
      rw [hidx1, hidx2, hα_wrap, tVec_add_two_pi]; exact ht_edge ⟨0, hm0⟩
  -- Cover `Q ⊆ K ∪ (⋃ i, rect i) ∪ (⋃ i, extSec i)` via Hilbert nearest-point projection!
  have hcover : Q ⊆ K ∪ (⋃ i : Fin m, rect i) ∪ (⋃ i : Fin m, extSec i) := by
    intro x ⟨y₀, hy₀K, hxy₀⟩
    by_cases hxK : x ∈ K
    · exact Or.inl (Or.inl hxK)
    · obtain ⟨y, hyK, hy_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x
      have hxy_le : ‖x - y‖ ≤ 1 / 2 := by
        have hle : ‖x - y‖ ≤ ‖x - y₀‖ := by
          rw [hy_min]
          exact ciInf_le (f := fun w : K => ‖x - (w : Plane)‖)
            ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨y₀, hy₀K⟩
        rw [← dist_eq_norm, ← dist_eq_norm] at hle
        rw [← dist_eq_norm]; linarith
      have hw_ne : x - y ≠ 0 := fun h0 => hxK (by rw [sub_eq_zero.1 h0]; exact hyK)
      have hw_pos : 0 < ‖x - y‖ := norm_pos_iff.2 hw_ne
      have hvar : ∀ z ∈ K, inner ℝ (x - y) (z - y) ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hK_conv hyK).1 hy_min
      -- Shift `angle2 (x - y)` by an integer multiple of `2 π` into `[α 0, α (Fin.last m))`.
      set φ₀ : ℝ := angle2 (x - y)
      set k_sh : ℤ := Int.floor ((φ₀ - α 0) / (2 * Real.pi))
      set θ : ℝ := φ₀ - (k_sh : ℝ) * (2 * Real.pi)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hθ_lo : α 0 ≤ θ := by
        have hfl := Int.floor_le ((φ₀ - α 0) / (2 * Real.pi))
        have hmul := mul_le_mul_of_nonneg_right hfl h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [θ]; linarith
      have hθ_hi : θ < α (Fin.last m) := by
        have hfl := Int.lt_floor_add_one ((φ₀ - α 0) / (2 * Real.pi))
        have hmul := mul_lt_mul_of_pos_right hfl h2pi
        rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [θ]; rw [hα_wrap]; linarith
      have huVec_θ : uVec θ = uVec φ₀ := by
        have hmul : ∀ n : ℤ, uVec (φ₀ - (n : ℝ) * (2 * Real.pi)) = uVec φ₀ := fun n => by
          apply plane_ext
          · simp only [uVec, Matrix.cons_val_zero]
            rw [sub_eq_add_neg, ← neg_mul, show -(n : ℝ) * (2 * Real.pi) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
            exact Real.cos_add_int_mul_two_pi φ₀ (-n)
          · simp only [uVec, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [sub_eq_add_neg, ← neg_mul, show -(n : ℝ) * (2 * Real.pi) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
            exact Real.sin_add_int_mul_two_pi φ₀ (-n)
        exact hmul k_sh
      have hxy_eq : x - y = ‖x - y‖ • uVec θ := by
        rw [huVec_θ]; exact eq_norm_smul_uVec_angle2 (x - y)
      have hvar_u : ∀ z ∈ K, inner ℝ (z - y) (uVec θ) ≤ 0 := fun z hz => by
        have h := hvar z hz
        rw [hxy_eq, real_inner_smul_left, real_inner_comm] at h
        nlinarith only [h, hw_pos]
      -- Find unique `i : Fin m` with `α i.castSucc ≤ θ < α i.succ`.
      set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => α i.castSucc ≤ θ
      have h0S : (⟨0, hm0⟩ : Fin m) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hθ_lo⟩
      set i : Fin m := S.max' ⟨⟨0, hm0⟩, h0S⟩
      have hi_lo : α i.castSucc ≤ θ := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
      have hi_hi : θ < α i.succ := by
        by_cases hlast : i.1 + 1 = m
        · have : i.succ = Fin.last m := Fin.ext (by simp [hlast])
          rwa [this]
        · let i' : Fin m := ⟨i.1 + 1, by omega⟩
          have hi'_not : i' ∉ S := fun hm' => by
            have hle : i' ≤ i := Finset.le_max' S i' hm'
            have : i'.1 ≤ i.1 := hle
            dsimp [i'] at this; omega
          have hlt : θ < α i'.castSucc := by
            by_contra hge; push Not at hge
            exact hi'_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
          have : i'.castSucc = i.succ := Fin.ext rfl
          rwa [this] at hlt
      -- Split on `θ = α i.castSucc` (edge rectangle) vs `α i.castSucc < θ < α i.succ` (exterior sector)!
      rcases eq_or_lt_of_le hi_lo with hθ_eq | hθ_gt
      · -- Case A: `x ∈ rect i`!
        left; right; refine Set.mem_iUnion.2 ⟨i, ?_⟩
        rw [← hθ_eq] at hxy_eq hvar_u
        have hLi_pos : 0 < L i := dist_pos.2 fun h =>
          cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
        have hsup_K : ∀ z ∈ K, inner ℝ (z - P.v i) (uVec (α i.castSucc)) ≤ 0 := fun z hz => by
          have h := P.support_nonneg i z hz
          rw [ht_edge i, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at h
          nlinarith only [h, hLi_pos]
        have hy_on_line : inner ℝ (y - P.v i) (uVec (α i.castSucc)) = 0 := by
          have hle1 : inner ℝ (y - P.v i) (uVec (α i.castSucc)) ≤ 0 := hsup_K y hyK
          have hle2 : inner ℝ (P.v i - y) (uVec (α i.castSucc)) ≤ 0 :=
            hvar_u (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
          have hneg : inner ℝ (P.v i - y) (uVec (α i.castSucc)) =
              -inner ℝ (y - P.v i) (uVec (α i.castSucc)) := by
            rw [← inner_neg_left]; congr 1; abel
          linarith
        -- Express `y ∈ K = convexHull ℝ E` as a convex combination of `E`; all weights off `{v_i, v_{i+1}}` vanish!
        obtain ⟨w, hw0, hw1, hwy⟩ := mem_convexHull_finset_iff.1 hyK
        have hsum0 : ∑ z ∈ E, w z * (-inner ℝ (z - P.v i) (uVec (α i.castSucc))) = 0 := by
          have hlin : ∑ z ∈ E, w z * inner ℝ (z - P.v i) (uVec (α i.castSucc)) =
              inner ℝ (y - P.v i) (uVec (α i.castSucc)) := by
            have hy_sub : y - P.v i = ∑ z ∈ E, w z • (z - P.v i) := by
              simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwy]
            rw [hy_sub, sum_inner]
            refine Finset.sum_congr rfl fun z _ => by rw [real_inner_smul_left]
          simp only [mul_neg, Finset.sum_neg_distrib, hlin, hy_on_line, neg_zero]
        have hw_zero : ∀ z ∈ E, z ≠ P.v i → z ≠ P.v (cyclicNext hm0 i) → w z = 0 := by
          intro z hzE hzi hzn
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z' hz' =>
            mul_nonneg (hw0 z' hz') (neg_nonneg.2 (hsup_K z' (subset_convexHull ℝ _ hz')))).1 hsum0 z hzE
          obtain ⟨j, rfl⟩ := P.v_surj z hzE
          have hpos_det := cyclicPoly_support_pos' P i j (fun h => hzi (by rw [h])) (fun h => hzn (by rw [h]))
          rw [ht_edge i, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hpos_det
          have hneg_pos : 0 < -inner ℝ (P.v j - P.v i) (uVec (α i.castSucc)) := by
            nlinarith only [hpos_det, hLi_pos]
          exact (mul_eq_zero.1 hall).resolve_right hneg_pos.ne'
        have hvi_ne : P.v i ≠ P.v (cyclicNext hm0 i) := fun h =>
          cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
        have hwy_pair : y = w (P.v i) • P.v i + w (P.v (cyclicNext hm0 i)) • P.v (cyclicNext hm0 i) := by
          rw [← hwy]
          have hsub_pair : ({P.v i, P.v (cyclicNext hm0 i)} : Finset Plane) ⊆ E := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact P.v_mem _
          rw [← Finset.sum_subset hsub_pair (fun z hzE hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hw_zero z hzE hnot.1 hnot.2, zero_smul]), Finset.sum_pair hvi_ne]
        have hw1_pair : w (P.v i) + w (P.v (cyclicNext hm0 i)) = 1 := by
          rw [← hw1]
          have hsub_pair : ({P.v i, P.v (cyclicNext hm0 i)} : Finset Plane) ⊆ E := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact P.v_mem _
          rw [← Finset.sum_subset hsub_pair (fun z hzE hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hw_zero z hzE hnot.1 hnot.2), Finset.sum_pair hvi_ne]
        have hy_sub : y - P.v i = (w (P.v (cyclicNext hm0 i)) * L i) • tVec (α i.castSucc) := by
          have h1 : y - P.v i = w (P.v (cyclicNext hm0 i)) • (P.v (cyclicNext hm0 i) - P.v i) := by
            rw [hwy_pair, show w (P.v i) = 1 - w (P.v (cyclicNext hm0 i)) by linarith]; module
          rw [h1, ht_edge i, smul_smul]
        have hx_sub : x - P.v i = ‖x - y‖ • uVec (α i.castSucc) +
            (w (P.v (cyclicNext hm0 i)) * L i) • tVec (α i.castSucc) := by
          have : x - P.v i = (x - y) + (y - P.v i) := by abel
          exact this.trans (congrArg₂ (· + ·) hxy_eq hy_sub)
        have huu : inner ℝ (uVec (α i.castSucc)) (uVec (α i.castSucc)) = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
        have htt : inner ℝ (tVec (α i.castSucc)) (tVec (α i.castSucc)) = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
        have hut : inner ℝ (uVec (α i.castSucc)) (tVec (α i.castSucc)) = 0 := by
          rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have htu : inner ℝ (tVec (α i.castSucc)) (uVec (α i.castSucc)) = 0 := by
          rw [real_inner_comm]; exact hut
        have hcu : inner ℝ (x - P.v i) (uVec (α i.castSucc)) = ‖x - y‖ := by
          rw [hx_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, huu, htu]; ring
        have hct : inner ℝ (x - P.v i) (tVec (α i.castSucc)) = w (P.v (cyclicNext hm0 i)) * L i := by
          rw [hx_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hut, htt]; ring
        have hw_n_nn : 0 ≤ w (P.v (cyclicNext hm0 i)) := hw0 _ (P.v_mem _)
        have hw_n_le1 : w (P.v (cyclicNext hm0 i)) ≤ 1 := by
          have := hw0 _ (P.v_mem i); linarith
        refine ⟨?_, ?_⟩
        · rw [hcu]; exact ⟨hw_pos.le, hxy_le⟩
        · rw [hct]; exact ⟨mul_nonneg hw_n_nn hLi_pos.le, by nlinarith only [hw_n_le1, hLi_pos]⟩
      · -- Case B: `α i.castSucc < θ < α i.succ` ⇒ `y = P.v (cyclicNext hm0 i)` and `x ∈ extSec i`!
        right; refine Set.mem_iUnion.2 ⟨i, ?_⟩
        set v₁ : Plane := P.v (cyclicNext hm0 i)
        obtain ⟨w, hw0, hw1, hwy⟩ := mem_convexHull_finset_iff.1 hyK
        have hy_le : inner ℝ (y - v₁) (uVec θ) ≤ 0 := by
          have hy_sub : y - v₁ = ∑ z ∈ E, w z • (z - v₁) := by
            simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwy]
          rw [hy_sub, sum_inner]
          refine Finset.sum_nonpos fun z hzE => ?_
          rw [real_inner_smul_left]
          by_cases hzv : z = v₁
          · rw [hzv, sub_self, inner_zero_left, mul_zero]
          · exact mul_nonpos_of_nonneg_of_nonpos (hw0 z hzE)
              (strict_max_of_between_normals P hθ_gt hi_hi (hα_step i)
                (ht_edge i) (ht_next i) hzE hzv).le
        have hy_ge : 0 ≤ inner ℝ (y - v₁) (uVec θ) := by
          have h := hvar_u v₁ (subset_convexHull ℝ _ (P.v_mem _))
          have hneg : inner ℝ (v₁ - y) (uVec θ) = -inner ℝ (y - v₁) (uVec θ) := by
            rw [← inner_neg_left]; congr 1; abel
          linarith
        have hsum0 : ∑ z ∈ E, w z * (-inner ℝ (z - v₁) (uVec θ)) = 0 := by
          have hlin : ∑ z ∈ E, w z * inner ℝ (z - v₁) (uVec θ) = inner ℝ (y - v₁) (uVec θ) := by
            have hy_sub : y - v₁ = ∑ z ∈ E, w z • (z - v₁) := by
              simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwy]
            rw [hy_sub, sum_inner]
            refine Finset.sum_congr rfl fun z _ => by rw [real_inner_smul_left]
          simp only [mul_neg, Finset.sum_neg_distrib, hlin]; linarith
        have hw_zero : ∀ z ∈ E, z ≠ v₁ → w z = 0 := fun z hzE hzv => by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z' hz' => by
            by_cases h' : z' = v₁
            · rw [h', sub_self, inner_zero_left, neg_zero, mul_zero]
            · exact mul_nonneg (hw0 z' hz') (neg_nonneg.2
                (strict_max_of_between_normals P hθ_gt hi_hi (hα_step i)
                  (ht_edge i) (ht_next i) hz' h').le)).1 hsum0 z hzE
          have hpos := neg_pos.2 (strict_max_of_between_normals P hθ_gt hi_hi (hα_step i)
            (ht_edge i) (ht_next i) hzE hzv)
          exact (mul_eq_zero.1 hall).resolve_right hpos.ne'
        have hy_eq_v1 : y = v₁ := by
          have hv1E : ({v₁} : Finset Plane) ⊆ E := Finset.singleton_subset_iff.2 (P.v_mem _)
          have hw1' : w v₁ = 1 := by
            rw [← hw1, ← Finset.sum_subset hv1E (fun z hzE hnot =>
              hw_zero z hzE (Finset.notMem_singleton.1 hnot)), Finset.sum_singleton]
          rw [← hwy, ← Finset.sum_subset hv1E (fun z hzE hnot => by
            rw [hw_zero z hzE (Finset.notMem_singleton.1 hnot), zero_smul]),
            Finset.sum_singleton, hw1', one_smul]
        rw [hy_eq_v1] at hxy_eq hxy_le hw_pos
        refine ⟨by rw [dist_eq_norm]; exact hxy_le, ?_, ?_⟩
        · rw [hxy_eq, real_inner_smul_left]
          have hin : inner ℝ (uVec θ) (tVec (α i.castSucc)) = Real.sin (θ - α i.castSucc) := by
            rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [Real.sin_sub θ (α i.castSucc)]; ring
          rw [hin]
          exact mul_nonneg hw_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα_step i]))
        · rw [hxy_eq, real_inner_smul_left]
          have hin : inner ℝ (uVec θ) (tVec (α i.succ)) = -Real.sin (α i.succ - θ) := by
            rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [Real.sin_sub (α i.succ) θ]; ring
          rw [hin]
          have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α i.succ - θ) (by linarith [hα_step i])
          nlinarith only [hw_pos, hs]
  -- Measure subadditivity on `K ∪ (⋃ rect) ∪ (⋃ extSec)`!
  have hrect_vol : volume (⋃ i : Fin m, rect i) ≤ ENNReal.ofReal (polyPerim P / 2) := by
    calc volume (⋃ i : Fin m, rect i)
        ≤ ∑ i : Fin m, volume (rect i) := measure_iUnion_fintype_le _ _
      _ = ∑ i : Fin m, ENNReal.ofReal (L i / 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have horth : inner ℝ (uVec (α i.castSucc)) (tVec (α i.castSucc)) = 0 := by
            rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          rw [volume_oriented_rect_plane (P.v i) (uVec (α i.castSucc)) (tVec (α i.castSucc))
            (norm_uVec _) (norm_tVec _) horth (by norm_num)]
          congr 1; ring
      _ = ENNReal.ofReal (polyPerim P / 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
          congr 1; simp only [polyPerim, L, Finset.sum_div]
  have hsec_vol : volume (⋃ i : Fin m, extSec i) ≤ ENNReal.ofReal (Real.pi / 4) := by
    calc volume (⋃ i : Fin m, extSec i)
        ≤ ∑ i : Fin m, volume (extSec i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin m, ENNReal.ofReal ((1 / 2 : ℝ) ^ 2 * (α i.succ - α i.castSucc) / 2) := by
          refine Finset.sum_le_sum fun i _ =>
            volume_closed_sector_le (P.v (cyclicNext hm0 i)) (by norm_num)
              (hα_strict (Fin.castSucc_lt_succ (i := i))) (hα_step i)
      _ = ENNReal.ofReal (Real.pi / 4) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have hlt := hα_strict (Fin.castSucc_lt_succ (i := i))
            have hnn : 0 ≤ α i.succ - α i.castSucc := sub_nonneg.2 hlt.le
            positivity)]
          congr 1
          have htel : ∀ n (f : Fin (n + 1) → ℝ),
              ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
            intro n
            induction n with
            | zero => intro f; simp
            | succ n ih =>
              intro f
              rw [Fin.sum_univ_castSucc]
              simp_rw [Fin.succ_castSucc]
              rw [ih (fun j => f j.castSucc)]
              have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
              simp only [Fin.castSucc_zero, h2]; ring
          have hfac : ∑ i : Fin m, ((1 / 2 : ℝ) ^ 2 * (α i.succ - α i.castSucc) / 2) =
              (1 / 8 : ℝ) * ∑ i : Fin m, (α i.succ - α i.castSucc) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hfac, htel m α, hα_wrap]; ring
  have harea_nn : 0 ≤ polyArea P := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
    have hre : det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                    (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) =
        det2 (P.v (cyclicNext hm0 ⟨k.1 + 1, by omega⟩) - P.v ⟨k.1 + 1, by omega⟩)
             (P.v ⟨0, hm0⟩ - P.v ⟨k.1 + 1, by omega⟩) := by
      rw [hnext]; simp only [det2, PiLp.sub_apply]; ring
    rw [hre]
    exact div_nonneg (P.support_nonneg ⟨k.1 + 1, by omega⟩ (P.v ⟨0, hm0⟩)
      (subset_convexHull ℝ _ (P.v_mem _))) (by norm_num)
  have hperim_nn : 0 ≤ polyPerim P / 2 :=
    div_nonneg (Finset.sum_nonneg fun i _ => dist_nonneg) (by norm_num)
  calc volume Q
      ≤ volume (K ∪ (⋃ i : Fin m, rect i) ∪ (⋃ i : Fin m, extSec i)) := measure_mono hcover
    _ ≤ volume (K ∪ (⋃ i : Fin m, rect i)) + volume (⋃ i : Fin m, extSec i) := measure_union_le _ _
    _ ≤ (volume K + volume (⋃ i : Fin m, rect i)) + volume (⋃ i : Fin m, extSec i) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal (polyArea P) + ENNReal.ofReal (polyPerim P / 2)) + ENNReal.ofReal (Real.pi / 4) :=
        add_le_add (add_le_add (volume_convexHull_le_polyArea P) hrect_vol) hsec_vol
    _ = ENNReal.ofReal (polyArea P + polyPerim P / 2 + Real.pi / 4) := by
        rw [← ENNReal.ofReal_add harea_nn hperim_nn,
          ← ENNReal.ofReal_add (add_nonneg harea_nn hperim_nn) (by positivity)]

/-! ### 4. Disjoint Open Circular Caps, Angle-Sum Bounds, & Cauchy–Schwarz Edge-Cap Nesting -/

private lemma uVec_add_int_two_pi (φ : ℝ) (k : ℤ) :
    uVec (φ + (k : ℝ) * (2 * Real.pi)) = uVec φ := by
  apply plane_ext
  · simp only [uVec, Matrix.cons_val_zero]; exact Real.cos_add_int_mul_two_pi φ k
  · simp only [uVec, Matrix.cons_val_one, Matrix.cons_val_zero]; exact Real.sin_add_int_mul_two_pi φ k

private lemma inner_uVec_uVec (φ₁ φ₂ : ℝ) :
    inner ℝ (uVec φ₁) (uVec φ₂) = Real.cos (φ₁ - φ₂) := by
  rw [inner_plane_eq]; simp only [uVec, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Real.cos_sub]

private lemma inner_tVec_uVec (φ₁ φ₂ : ℝ) :
    inner ℝ (tVec φ₁) (uVec φ₂) = Real.sin (φ₂ - φ₁) := by
  rw [inner_plane_eq]; simp only [tVec, uVec, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Real.sin_sub]; ring

private lemma uVec_sub_eq (φ ψ : ℝ) :
    uVec (φ - ψ) = Real.cos ψ • uVec φ - Real.sin ψ • tVec φ := by
  apply plane_ext
  · simp only [uVec, tVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [Real.cos_sub]; ring
  · simp only [uVec, tVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_sub]; ring

/-- Any affine line `{x : Plane | inner ℝ (x - p₀) u = d}` (with `‖u‖ = 1`) has 2D Lebesgue measure `0`. -/
private lemma volume_affine_line_zero (p₀ u : Plane) (hu : ‖u‖ = 1) (d : ℝ) :
    volume ({x : Plane | inner ℝ (x - p₀) u = d}) = 0 := by
  set e₁ : Plane := !₂[-u 1, u 0]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu, one_pow] at this; linarith
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [norm_sq_plane]; simp only [e₁, Matrix.cons_val_one, Matrix.cons_val_zero, neg_sq]; linarith
    nlinarith only [hsq, norm_nonneg e₁]
  have horth : inner ℝ e₁ u = 0 := by
    rw [inner_plane_eq]; simp only [e₁, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  let iso := orthoFrameIsometry (p₀ + d • u) e₁ u he₁ hu horth
  have hImg : {x : Plane | inner ℝ (x - p₀) u = d} = iso '' {z : Plane | z 1 = 0} := by
    have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    ext x
    constructor
    · intro hx
      change inner ℝ (x - p₀) u = d at hx
      refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
      set z := iso.symm x
      have hax : (p₀ + d • u) + (z 0) • e₁ + (z 1) • u = x := by
        rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
      have hsub : x - p₀ = (z 0) • e₁ + (d + z 1) • u := by rw [← hax]; module
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, h11] at hx
      change z 1 = 0; linarith
    · rintro ⟨z, hz1, rfl⟩
      change z 1 = 0 at hz1
      change inner ℝ (iso z - p₀) u = d
      have hsub : iso z - p₀ = (z 0) • e₁ + (d + z 1) • u := by
        rw [orthoFrameIsometry_apply]; module
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, h11, hz1]; ring
  rw [hImg, volume_orthoFrameIsometry_image, volume_xaxis_zero]

/-- **Disjoint Open Circular Caps ⇒ Disjoint Open Angular Intervals (Mod `2 π`):**
If two open circular caps in `B(p, R)` with half-angles `α₁, α₂ ∈ (0, π / 2)` are disjoint, then
their open angular intervals `(φ₁ - α₁, φ₁ + α₁)` and `(φ₂ + 2πk - α₂, φ₂ + 2πk + α₂)` are
disjoint for every `k : ℤ`. -/
private lemma disjoint_caps_imp_disjoint_arcs {p : Plane} {R φ₁ φ₂ α₁ α₂ : ℝ} (hR : 0 < R)
    (hα₁ : 0 < α₁) (hα₁' : α₁ < Real.pi / 2) (hα₂ : 0 < α₂) (hα₂' : α₂ < Real.pi / 2)
    (hdisj : Disjoint
      {x : Plane | dist x p < R ∧ R * Real.cos α₁ < inner ℝ (x - p) (uVec φ₁)}
      {x : Plane | dist x p < R ∧ R * Real.cos α₂ < inner ℝ (x - p) (uVec φ₂)})
    (k : ℤ) :
    Disjoint (Set.Ioo (φ₁ - α₁) (φ₁ + α₁))
             (Set.Ioo (φ₂ + (k : ℝ) * (2 * Real.pi) - α₂) (φ₂ + (k : ℝ) * (2 * Real.pi) + α₂)) := by
  refine Set.disjoint_left.2 fun θ h1 h2 => ?_
  have hlt1 : |θ - φ₁| < α₁ := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hlt2 : |θ - (φ₂ + (k : ℝ) * (2 * Real.pi))| < α₂ :=
    abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hc1 : Real.cos α₁ < Real.cos (θ - φ₁) := by
    rw [← Real.cos_abs (θ - φ₁)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨hα₁.le, by linarith⟩ hlt1
  have hc2 : Real.cos α₂ < Real.cos (θ - (φ₂ + (k : ℝ) * (2 * Real.pi))) := by
    rw [← Real.cos_abs (θ - (φ₂ + (k : ℝ) * (2 * Real.pi)))]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨hα₂.le, by linarith⟩ hlt2
  have hc1_pos : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα₁'⟩
  have hc2_pos : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα₂'⟩
  have hcos1_pos : 0 < Real.cos (θ - φ₁) := lt_trans hc1_pos hc1
  have hcos2_pos : 0 < Real.cos (θ - (φ₂ + (k : ℝ) * (2 * Real.pi))) := lt_trans hc2_pos hc2
  set q₁ : ℝ := Real.cos α₁ / Real.cos (θ - φ₁)
  set q₂ : ℝ := Real.cos α₂ / Real.cos (θ - (φ₂ + (k : ℝ) * (2 * Real.pi)))
  have hq₁_lt : q₁ < 1 := (div_lt_one hcos1_pos).2 hc1
  have hq₂_lt : q₂ < 1 := (div_lt_one hcos2_pos).2 hc2
  have hq₁_pos : 0 < q₁ := div_pos hc1_pos hcos1_pos
  set r : ℝ := R * ((max q₁ q₂ + 1) / 2)
  have hmax_lt : max q₁ q₂ < 1 := max_lt hq₁_lt hq₂_lt
  have hmax_pos : 0 < max q₁ q₂ := lt_of_lt_of_le hq₁_pos (le_max_left _ _)
  have hr_pos : 0 < r := by dsimp [r]; nlinarith only [hR, hmax_pos]
  have hr_lt : r < R := by dsimp [r]; nlinarith only [hR, hmax_lt]
  set x : Plane := p + r • uVec θ
  have hx_dist : dist x p < R := by
    rw [dist_eq_norm, show x - p = r • uVec θ by dsimp [x]; abel, norm_smul, norm_uVec,
      mul_one, Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hx1 : R * Real.cos α₁ < inner ℝ (x - p) (uVec φ₁) := by
    rw [show x - p = r • uVec θ by dsimp [x]; abel, real_inner_smul_left, inner_uVec_uVec]
    have hr_gt : R * q₁ < r := by
      dsimp [r]; have := le_max_left q₁ q₂; nlinarith only [hR, hmax_lt, this]
    have hmul := mul_lt_mul_of_pos_right hr_gt hcos1_pos
    rwa [mul_assoc, div_mul_cancel₀ _ hcos1_pos.ne'] at hmul
  have hx2 : R * Real.cos α₂ < inner ℝ (x - p) (uVec φ₂) := by
    rw [show x - p = r • uVec θ by dsimp [x]; abel, real_inner_smul_left,
      ← uVec_add_int_two_pi φ₂ k, inner_uVec_uVec]
    have hr_gt : R * q₂ < r := by
      dsimp [r]; have := le_max_right q₁ q₂; nlinarith only [hR, hmax_lt, this]
    have hmul := mul_lt_mul_of_pos_right hr_gt hcos2_pos
    rwa [mul_assoc, div_mul_cancel₀ _ hcos2_pos.ne'] at hmul
  exact Set.disjoint_left.1 hdisj ⟨hx_dist, hx1⟩ ⟨hx_dist, hx2⟩

/-- **Angle-Sum Bound in a Sector `[a, b]`:**
If finitely many pairwise-disjoint open caps have angular intervals `(φ_r - α_r, φ_r + α_r) ⊆ (a, b)`,
then `∑ r ∈ S, α_r ≤ (b - a) / 2`. -/
private lemma sum_halfAngles_le_of_disjoint_in_Ioo {ι : Type*} (S : Finset ι) {p : Plane} {R a b : ℝ}
    (hR : 0 < R) (hab : a ≤ b) (φ α : ι → ℝ)
    (hα_pos : ∀ r ∈ S, 0 < α r) (hα_lt : ∀ r ∈ S, α r < Real.pi / 2)
    (hsub : ∀ r ∈ S, a ≤ φ r - α r ∧ φ r + α r ≤ b)
    (hdisj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₁) < inner ℝ (x - p) (uVec (φ r₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₂) < inner ℝ (x - p) (uVec (φ r₂))}) :
    ∑ r ∈ S, α r ≤ (b - a) / 2 := by
  let I : ι → Set ℝ := fun r => Set.Ioo (φ r - α r) (φ r + α r)
  have hI_disj : Set.PairwiseDisjoint (S : Set ι) I := by
    intro r₁ hr₁ r₂ hr₂ hne
    have hd := disjoint_caps_imp_disjoint_arcs hR (hα_pos r₁ hr₁) (hα_lt r₁ hr₁)
      (hα_pos r₂ hr₂) (hα_lt r₂ hr₂) (hdisj r₁ hr₁ r₂ hr₂ hne) 0
    simpa [I] using hd
  have hI_sub : (⋃ r ∈ S, I r) ⊆ Set.Ioo a b := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨r, hr, htI⟩ := ht
    exact ⟨lt_of_le_of_lt (hsub r hr).1 htI.1, lt_of_lt_of_le htI.2 (hsub r hr).2⟩
  have hvol : ∑ r ∈ S, volume (I r) ≤ volume (Set.Ioo a b) := by
    rw [← measure_biUnion_finset hI_disj (fun _ _ => isOpen_Ioo.measurableSet)]
    exact measure_mono hI_sub
  have hlhs : ∑ r ∈ S, volume (I r) = ENNReal.ofReal (∑ r ∈ S, 2 * α r) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r hr => by linarith [hα_pos r hr])]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [I, Real.volume_Ioo]; congr 1; ring
  rw [hlhs, Real.volume_Ioo] at hvol
  have hle : ∑ r ∈ S, 2 * α r ≤ b - a := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun r hr => by linarith [hα_pos r hr]),
      ENNReal.toReal_ofReal (sub_nonneg.2 hab)] at this
  rw [← Finset.mul_sum] at hle; linarith

/-- **Full-Circle Angle-Sum Bound (`≤ π`):**
For any finite family of pairwise-disjoint open caps in `B(p, R)` with half-angles `α_r ∈ (0, π / 6]`,
we have `∑ r ∈ S, α_r ≤ π`. -/
private lemma sum_halfAngles_le_pi_of_disjoint {ι : Type*} (S : Finset ι) {p : Plane} {R : ℝ}
    (hR : 0 < R) (φ α : ι → ℝ)
    (hα_pos : ∀ r ∈ S, 0 < α r) (hα_le : ∀ r ∈ S, α r ≤ Real.pi / 6)
    (hdisj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₁) < inner ℝ (x - p) (uVec (φ r₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₂) < inner ℝ (x - p) (uVec (φ r₂))}) :
    ∑ r ∈ S, α r ≤ Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  -- Shift each `φ r` into `[0, 2 π)` by an integer multiple of `2 π`.
  let ksh : ι → ℤ := fun r => Int.floor (φ r / (2 * Real.pi))
  let ψ : ι → ℝ := fun r => φ r - (ksh r : ℝ) * (2 * Real.pi)
  have hψ_lo : ∀ r, 0 ≤ ψ r := fun r => by
    have hfl := Int.floor_le (φ r / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right hfl h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [ψ, ksh]; linarith
  have hψ_hi : ∀ r, ψ r < 2 * Real.pi := fun r => by
    have hfl := Int.lt_floor_add_one (φ r / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right hfl h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [ψ, ksh]; linarith
  have huVec_ψ : ∀ r, uVec (ψ r) = uVec (φ r) := fun r => by
    have h := uVec_add_int_two_pi (φ r) (-ksh r)
    have heq : φ r + ((-ksh r : ℤ) : ℝ) * (2 * Real.pi) = ψ r := by dsimp [ψ]; push_cast; ring
    rwa [heq] at h
  -- Fold each open interval `(ψ r - α r, ψ r + α r)` modulo `2 π` into `[0, 2 π)`.
  let J : ι → Set ℝ := fun r =>
    (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ico 0 (2 * Real.pi)) ∪
    ((fun t => t + 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0)) ∪
    ((fun t => t - 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)))
  have hJ_meas : ∀ r, MeasurableSet (J r) := fun r => by
    have h1 : MeasurableSet (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ico 0 (2 * Real.pi)) :=
      isOpen_Ioo.measurableSet.inter measurableSet_Ico
    have h2 : MeasurableSet ((fun t => t + 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0)) :=
      (measurableEmbedding_addRight (2 * Real.pi)).measurableSet_image.2
        (isOpen_Ioo.measurableSet.inter measurableSet_Iio)
    have h3 : MeasurableSet ((fun t => t - 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi))) :=
      (measurableEmbedding_subRight (2 * Real.pi)).measurableSet_image.2
        (isOpen_Ioo.measurableSet.inter measurableSet_Ici)
    exact (h1.union h2).union h3
  have hJ_sub : ∀ r ∈ S, J r ⊆ Set.Ico 0 (2 * Real.pi) := fun r hr t ht => by
    have hα_lt : α r < Real.pi := by linarith [hα_le r hr, Real.pi_pos]
    rcases ht with (h1 | ⟨u, ⟨huI, hu0⟩, rfl⟩) | ⟨u, ⟨huI, hu2⟩, rfl⟩
    · exact h1.2
    · simp only [Set.mem_Iio] at hu0
      exact ⟨by linarith [huI.1, hψ_lo r, hα_lt], by linarith [hu0]⟩
    · simp only [Set.mem_Ici] at hu2
      exact ⟨by linarith [hu2], by linarith [huI.2, hψ_hi r, hα_lt]⟩
  have hJ_mem_shift : ∀ r t, t ∈ J r → ∃ m : ℤ, t + (m : ℝ) * (2 * Real.pi) ∈ Set.Ioo (ψ r - α r) (ψ r + α r) := by
    intro r t ht
    rcases ht with (h1 | ⟨u, ⟨huI, _⟩, rfl⟩) | ⟨u, ⟨huI, _⟩, rfl⟩
    · exact ⟨0, by simpa using h1.1⟩
    · refine ⟨-1, ?_⟩; convert huI using 1; push_cast; ring
    · refine ⟨1, ?_⟩; convert huI using 1; push_cast; ring
  have hJ_disj : Set.PairwiseDisjoint (S : Set ι) J := by
    intro r₁ hr₁ r₂ hr₂ hne
    refine Set.disjoint_left.2 fun t ht1 ht2 => ?_
    obtain ⟨m₁, hm₁⟩ := hJ_mem_shift r₁ t ht1
    obtain ⟨m₂, hm₂⟩ := hJ_mem_shift r₂ t ht2
    have hdisj_ψ : Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₁) < inner ℝ (x - p) (uVec (ψ r₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₂) < inner ℝ (x - p) (uVec (ψ r₂))} := by
      rw [huVec_ψ r₁, huVec_ψ r₂]; exact hdisj r₁ hr₁ r₂ hr₂ hne
    have harc := disjoint_caps_imp_disjoint_arcs hR (hα_pos r₁ hr₁) (by linarith [hα_le r₁ hr₁, Real.pi_pos])
      (hα_pos r₂ hr₂) (by linarith [hα_le r₂ hr₂, Real.pi_pos]) hdisj_ψ (m₁ - m₂)
    have ht1' : t + (m₁ : ℝ) * (2 * Real.pi) ∈ Set.Ioo (ψ r₁ - α r₁) (ψ r₁ + α r₁) := hm₁
    have ht2' : t + (m₁ : ℝ) * (2 * Real.pi) ∈
        Set.Ioo (ψ r₂ + ((m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) - α r₂)
                (ψ r₂ + ((m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) + α r₂) := by
      push_cast; exact ⟨by linarith [hm₂.1], by linarith [hm₂.2]⟩
    exact Set.disjoint_left.1 harc ht1' ht2'
  have hJ_vol : ∀ r ∈ S, volume (J r) = ENNReal.ofReal (2 * α r) := by
    intro r hr
    have hα_lt : α r < Real.pi := by linarith [hα_le r hr, Real.pi_pos]
    set A₁ : Set ℝ := Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ico 0 (2 * Real.pi)
    set A₂ : Set ℝ := (fun t => t + 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0)
    set A₃ : Set ℝ := (fun t => t - 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi))
    have hA₂_vol : volume A₂ = volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) := by
      have heq : A₂ = (fun t => t + -(2 * Real.pi)) ⁻¹' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) := by
        ext t; simp only [A₂, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; convert hu using 1; ring
        · intro ht; exact ⟨t + -(2 * Real.pi), ht, by ring⟩
      rw [heq, MeasureTheory.measure_preimage_add_right]
    have hA₃_vol : volume A₃ = volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
      have heq : A₃ = (fun t => t + (2 * Real.pi)) ⁻¹' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
        ext t; simp only [A₃, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; convert hu using 1; ring
        · intro ht; exact ⟨t + 2 * Real.pi, ht, by ring⟩
      rw [heq, MeasureTheory.measure_preimage_add_right]
    -- Since `α r < π`, at most one of `A₂` and `A₃` is nonempty, and `A₁, A₂, A₃` are pairwise disjoint!
    have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.2 fun t ht1 ⟨u, ⟨huI, hu0⟩, htu⟩ => by
      linarith [ht1.1.2, huI.1, htu, hα_lt]
    have hd13 : Disjoint A₁ A₃ := Set.disjoint_left.2 fun t ht1 ⟨u, ⟨huI, hu2⟩, htu⟩ => by
      linarith [ht1.1.1, huI.2, htu, hα_lt]
    have hd23 : Disjoint A₂ A₃ := Set.disjoint_left.2 fun t ⟨u, ⟨huI, hu0⟩, htu⟩ ⟨v, ⟨hvI, hv2⟩, htv⟩ => by
      linarith [huI.1, hvI.2, htu, htv, hα_lt]
    have hm2 : MeasurableSet A₂ := (measurableEmbedding_addRight (2 * Real.pi)).measurableSet_image.2
      (isOpen_Ioo.measurableSet.inter measurableSet_Iio)
    have hm3 : MeasurableSet A₃ := (measurableEmbedding_subRight (2 * Real.pi)).measurableSet_image.2
      (isOpen_Ioo.measurableSet.inter measurableSet_Ici)
    have hsplit : volume (J r) = volume A₁ + volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) +
        volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
      dsimp only [J]
      rw [measure_union (Disjoint.union_left hd13 hd23) hm3, measure_union hd12 hm2, hA₂_vol, hA₃_vol]
    -- Reassemble the 3 disjoint pieces of `Set.Ioo (ψ r - α r) (ψ r + α r)`!
    have hunion : (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ico 0 (2 * Real.pi)) ∪
        (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) ∪
        (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) =
        Set.Ioo (ψ r - α r) (ψ r + α r) := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio, Set.mem_Ici]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro ht
        by_cases h0 : t < 0
        · exact Or.inl (Or.inr ⟨ht, h0⟩)
        · push Not at h0
          by_cases h2 : t < 2 * Real.pi
          · exact Or.inl (Or.inl ⟨ht, h0, h2⟩)
          · push Not at h2; exact Or.inr ⟨ht, h2⟩
    have hpart1 : Disjoint A₁ (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) :=
      Set.disjoint_left.2 fun t h1 h2 => by
        have h1' := h1.2; have h2' := h2.2
        simp only [Set.mem_Ico] at h1'; simp only [Set.mem_Iio] at h2'; linarith
    have hpart2 : Disjoint (A₁ ∪ (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0))
        (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) :=
      Set.disjoint_left.2 fun t h1 h2 => by
        have h2' := h2.2; simp only [Set.mem_Ici] at h2'
        rcases h1 with h1 | h1
        · have h1' := h1.2; simp only [Set.mem_Ico] at h1'; linarith
        · have h1' := h1.2; simp only [Set.mem_Iio] at h1'; linarith [h2pi]
    have hreasm : volume (Set.Ioo (ψ r - α r) (ψ r + α r)) =
        volume A₁ + volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) +
        volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
      conv_lhs => rw [← hunion]
      rw [measure_union hpart2 (isOpen_Ioo.measurableSet.inter measurableSet_Ici),
        measure_union hpart1 (isOpen_Ioo.measurableSet.inter measurableSet_Iio)]
    rw [hsplit, ← hreasm, Real.volume_Ioo]; congr 1; ring
  have hvol : ∑ r ∈ S, volume (J r) ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    rw [← measure_biUnion_finset hJ_disj (fun r _ => hJ_meas r)]
    exact measure_mono (Set.iUnion₂_subset hJ_sub)
  have hlhs : ∑ r ∈ S, volume (J r) = ENNReal.ofReal (∑ r ∈ S, 2 * α r) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r hr => by linarith [hα_pos r hr])]
    exact Finset.sum_congr rfl fun r hr => hJ_vol r hr
  rw [hlhs, Real.volume_Ico, sub_zero] at hvol
  have hle : ∑ r ∈ S, 2 * α r ≤ 2 * Real.pi := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun r hr => by linarith [hα_pos r hr]),
      ENNReal.toReal_ofReal h2pi.le] at this
  rw [← Finset.mul_sum] at hle; linarith

/-- **3-Line Cauchy–Schwarz Cap-Nesting Lemma (CCW Direction `+φ`):**
For `R = 1 / √3`, `0 < φ ≤ π / 2`, `1 / √3 < s`, and `h₁ * cos φ + s * sin φ ≤ h₂`,
the cap along `uVec (θ + φ)` at depth `1/2 + h₂` is contained in the cap along `uVec θ` at depth `1/2 + h₁`. -/
private lemma edge_cap_subset_ccw {p : Plane} {θ φ h₁ h₂ s : ℝ}
    (hφ_pos : 0 < φ) (hφ_le : φ ≤ Real.pi / 2) (hs : 1 / Real.sqrt 3 < s)
    (hh₂ : h₁ * Real.cos φ + s * Real.sin φ ≤ h₂) :
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h₂ < inner ℝ (x - p) (uVec (θ + φ))} ⊆
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h₁ < inner ℝ (x - p) (uVec θ)} := by
  intro x ⟨hxR, hx_in⟩
  refine ⟨hxR, ?_⟩
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
  have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hexp : inner ℝ (x - p) (uVec (θ + φ)) =
      Real.cos φ * inner ℝ (x - p) (uVec θ) + Real.sin φ * inner ℝ (x - p) (tVec θ) := by
    rw [uVec_add_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcs : inner ℝ (x - p) (tVec θ) ≤ 1 / Real.sqrt 3 := by
    have h := real_inner_le_norm (x - p) (tVec θ)
    rw [norm_tVec, mul_one, ← dist_eq_norm] at h; linarith
  have hstrict : 1 / 2 < Real.cos φ * (inner ℝ (x - p) (uVec θ) - h₁) := by
    nlinarith only [hx_in, hexp, hh₂, hcs, hsin_pos, hs]
  have hdiff_pos : 0 < inner ℝ (x - p) (uVec θ) - h₁ := by
    by_contra hle; push Not at hle; nlinarith only [hstrict, hcos_nn, hle]
  nlinarith only [hstrict, hcos_le1, hdiff_pos]

/-- **3-Line Cauchy–Schwarz Cap-Nesting Lemma (CW Direction `-ψ`):**
Symmetric version for `uVec (θ - ψ)` with `0 < ψ ≤ π / 2`, `1 / √3 < s`, and `h₁ * cos ψ + s * sin ψ ≤ h₂`. -/
private lemma edge_cap_subset_cw {p : Plane} {θ ψ h₁ h₂ s : ℝ}
    (hψ_pos : 0 < ψ) (hψ_le : ψ ≤ Real.pi / 2) (hs : 1 / Real.sqrt 3 < s)
    (hh₂ : h₁ * Real.cos ψ + s * Real.sin ψ ≤ h₂) :
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h₂ < inner ℝ (x - p) (uVec (θ - ψ))} ⊆
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h₁ < inner ℝ (x - p) (uVec θ)} := by
  intro x ⟨hxR, hx_in⟩
  refine ⟨hxR, ?_⟩
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ_le⟩
  have hcos_le1 : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hexp : inner ℝ (x - p) (uVec (θ - ψ)) =
      Real.cos ψ * inner ℝ (x - p) (uVec θ) - Real.sin ψ * inner ℝ (x - p) (tVec θ) := by
    rw [uVec_sub_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hcs : -inner ℝ (x - p) (tVec θ) ≤ 1 / Real.sqrt 3 := by
    have h := real_inner_le_norm (-(x - p)) (tVec θ)
    rw [inner_neg_left, norm_neg, norm_tVec, mul_one, ← dist_eq_norm] at h; linarith
  have hstrict : 1 / 2 < Real.cos ψ * (inner ℝ (x - p) (uVec θ) - h₁) := by
    nlinarith only [hx_in, hexp, hh₂, hcs, hsin_pos, hs]
  have hdiff_pos : 0 < inner ℝ (x - p) (uVec θ) - h₁ := by
    by_contra hle; push Not at hle; nlinarith only [hstrict, hcos_nn, hle]
  nlinarith only [hstrict, hcos_le1, hdiff_pos]

/-- Strict depth increase helper: for `0 < φ ≤ π / 2` and `0 ≤ h₁ < s`,
`h₁ < h₁ * cos φ + s * sin φ`. -/
private lemma depth_strict_increase {φ h₁ s : ℝ} (hφ_pos : 0 < φ) (hφ_le : φ ≤ Real.pi / 2)
    (hh₁ : 0 ≤ h₁) (hlt : h₁ < s) : h₁ < h₁ * Real.cos φ + s * Real.sin φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
  have hsc1 : 1 ≤ Real.sin φ + Real.cos φ := by
    have hsq : 1 ≤ (Real.sin φ + Real.cos φ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq φ; nlinarith only [this, hsin_pos, hcos_nn]
    nlinarith only [hsq, hsin_pos, hcos_nn]
  nlinarith only [hsc1, hsin_pos, hh₁, hlt]

/-- Numerical helper: if `0 ≤ h < 1 / √3 - 1 / 2` and `1 ≤ h² + s²` with `0 ≤ s`, then `1 / √3 < s`. -/
private lemma tangent_gt_inv_sqrt3 {h s : ℝ} (hh0 : 0 ≤ h) (hh_lt : h < 1 / Real.sqrt 3 - 1 / 2)
    (hs0 : 0 ≤ s) (hsq : 1 ≤ h ^ 2 + s ^ 2) : 1 / Real.sqrt 3 < s := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hinv_lt : 1 / Real.sqrt 3 < 10 / 17 := by
    rw [div_lt_div_iff₀ hrt3_pos (by norm_num)]; linarith
  have hh_num : h < 1 / 10 := by linarith
  have hs_sq : (1 / Real.sqrt 3) ^ 2 < s ^ 2 := by
    rw [div_pow, one_pow, hrt3_sq]
    nlinarith only [hsq, hh0, hh_num]
  nlinarith only [hs_sq, hs0, div_pos one_pos hrt3_pos]

/-- If two caps at depth `≥ 1/2` in `B(p, 1/√3)` intersect, their normal directions satisfy
`1 / 2 < cos (φ₁ - φ₂)` (equivalently, angular separation `< π / 3` modulo `2 π`). -/
private lemma cos_gt_half_of_caps_inter {p : Plane} {φ₁ φ₂ d₁ d₂ : ℝ}
    (hd₁ : 1 / 2 ≤ d₁) (hd₂ : 1 / 2 ≤ d₂)
    {x : Plane} (hxR : dist x p < 1 / Real.sqrt 3)
    (hx1 : d₁ < inner ℝ (x - p) (uVec φ₁)) (hx2 : d₂ < inner ℝ (x - p) (uVec φ₂)) :
    (1 / 2 : ℝ) < Real.cos (φ₁ - φ₂) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set w : Plane := x - p
  have hw_sq : ‖w‖ ^ 2 < 1 / 3 := by
    have hlt : ‖w‖ < 1 / Real.sqrt 3 := by rwa [← dist_eq_norm]
    have hsq : ‖w‖ ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      nlinarith only [hlt, norm_nonneg w, div_pos one_pos hrt3_pos]
    rwa [div_pow, one_pow, hrt3_sq] at hsq
  have hw_pos : 0 < ‖w‖ := by
    have h1 := real_inner_le_norm w (uVec φ₁)
    rw [norm_uVec, mul_one] at h1; linarith
  have h1 : (1 / 2 : ℝ) < inner ℝ w (uVec φ₁) := by linarith
  have h2 : (1 / 2 : ℝ) < inner ℝ w (uVec φ₂) := by linarith
  -- Decompose `w = a • uVec φ₁ + b • tVec φ₁` with `a > 1/2`, `a² + b² < 1/3`, so `b² < 1/12`!
  set a : ℝ := inner ℝ w (uVec φ₁)
  set b : ℝ := inner ℝ w (tVec φ₁)
  have hab_sq : a ^ 2 + b ^ 2 = ‖w‖ ^ 2 := by
    have h := inner_sq_add_det2_sq (uVec φ₁) w
    rw [norm_uVec, one_pow, one_mul, real_inner_comm] at h
    have hdet : det2 (uVec φ₁) w = b := by
      dsimp [b]; rw [inner_plane_eq]; simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hdet] at h; exact h
  have hb_sq : b ^ 2 < 1 / 12 := by nlinarith only [hab_sq, hw_sq, h1]
  have hinner2 : inner ℝ w (uVec φ₂) = a * Real.cos (φ₂ - φ₁) + b * Real.sin (φ₂ - φ₁) := by
    have hdecomp := plane_decomp_uVec_tVec φ₁ w
    have hdet : det2 (uVec φ₁) w = b := by
      dsimp [b]; rw [inner_plane_eq]; simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have ha_eq : inner ℝ (uVec φ₁) w = a := real_inner_comm _ _
    rw [ha_eq, hdet] at hdecomp
    conv_lhs => rw [hdecomp]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_uVec_uVec, inner_tVec_uVec,
      show Real.cos (φ₁ - φ₂) = Real.cos (φ₂ - φ₁) by rw [← Real.cos_neg]; congr 1; ring]
  rw [hinner2] at h2
  by_contra hle; push Not at hle
  set c : ℝ := Real.cos (φ₁ - φ₂)
  have hc_eq : Real.cos (φ₂ - φ₁) = c := by
    dsimp [c]; rw [← Real.cos_neg]; congr 1; ring
  have hs_sq : Real.sin (φ₂ - φ₁) ^ 2 = 1 - c ^ 2 := by
    have := Real.sin_sq_add_cos_sq (φ₂ - φ₁); rw [hc_eq] at this; linarith
  have ha_lt1 : a < 1 := by
    have ha_sq : a ^ 2 < 1 / 3 := by nlinarith only [hab_sq, hw_sq, sq_nonneg b]
    nlinarith only [ha_sq, h1]
  have hpos_lhs : 0 < 1 / 2 - a * c := by nlinarith only [h1, ha_lt1, hle]
  have hlt_bs : 1 / 2 - a * c < b * Real.sin (φ₂ - φ₁) := by rw [hc_eq] at h2; linarith
  have hsq_lt : (1 / 2 - a * c) ^ 2 < b ^ 2 * (1 - c ^ 2) := by
    have := mul_self_lt_mul_self hpos_lhs.le hlt_bs
    nlinarith only [this, hs_sq]
  have hquad : 12 * a ^ 2 - 12 * a * c + 4 * c ^ 2 - 1 > 0 := by
    have hdiff : 12 * a ^ 2 - 12 * a * c + 4 * c ^ 2 - 1 =
        6 * a * (2 * a - 1) + (1 / 2 - c) * (12 * a - 4 * c - 2) := by ring
    nlinarith only [hdiff, h1, hle]
  nlinarith only [hsq_lt, hab_sq, hw_sq, hquad, sq_nonneg c]

/-- **Universal Maximal-Edge-Cap Disjointness & Covering Theorem (for Contiguous Index Subsets):**
Given `P : CyclicPoly E m`, edge angles `α`, `p ∈ K`, and a nonempty subset `J ⊆ Fin m` equipped
with a shifted angle `αS : Fin m → ℝ` such that:
- `∀ j ∈ J, uVec (αS j) = uVec (α j.castSucc) ∧ tVec (αS j) = tVec (α j.castSucc)`
- `∀ j ∈ J, 1 ≤ dist p (P.v j) ∧ 1 ≤ dist p (P.v (cyclicNext hm0 j))`
- For any `j₁, j₂ ∈ J` with `0 < αS j₂ - αS j₁ < π / 2` (or wrapped across `2 π` if `J = Finset.univ`),
  every intermediate edge walking CCW from `j₁` to `j₂` lies in `J`,
the inclusion-maximal subset `Jmax ⊆ J` of nonempty edge caps `K_j(p)` covers `⋃ j ∈ J, K_j(p)` and
is pairwise disjoint! -/
private lemma edge_caps_maximal_disjoint {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p : Plane} (hpK : p ∈ convexHull ℝ (E : Set Plane))
    (J : Finset (Fin m))
    (hJ_dist : ∀ j ∈ J, 1 ≤ dist p (P.v j) ∧ 1 ≤ dist p (P.v (cyclicNext (by have := P.hm; omega) j)))
    (hJ_closed : ∀ j₁ ∈ J, ∀ j₂ ∈ J, ∀ s : ℕ,
      let hm0 : 0 < m := by have := P.hm; omega
      let walk : ℕ → Fin m := fun t => ⟨(j₁.1 + t) % m, Nat.mod_lt _ hm0⟩
      let αwalk : ℕ → ℝ := fun t =>
        if hlt : j₁.1 + t < m then α ⟨j₁.1 + t, by omega⟩
        else α (walk t).castSucc + 2 * Real.pi
      0 < s → s < m → walk s = j₂ → αwalk s - αwalk 0 < Real.pi / 2 →
      ∀ t : ℕ, t ≤ s → walk t ∈ J) :
    ∃ Jmax ⊆ J,
      (∀ j ∈ Jmax, 0 ≤ inner ℝ (P.v j - p) (uVec (α j.castSucc)) ∧
        inner ℝ (P.v j - p) (uVec (α j.castSucc)) < 1 / Real.sqrt 3 - 1 / 2) ∧
      (∀ j ∈ J,
        {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
          1 / 2 + inner ℝ (P.v j - p) (uVec (α j.castSucc)) < inner ℝ (x - p) (uVec (α j.castSucc))} ⊆
        ⋃ r ∈ Jmax,
          {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            1 / 2 + inner ℝ (P.v r - p) (uVec (α r.castSucc)) < inner ℝ (x - p) (uVec (α r.castSucc))}) ∧
      (∀ j₁ ∈ Jmax, ∀ j₂ ∈ Jmax, j₁ ≠ j₂ →
        Disjoint
          {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            1 / 2 + inner ℝ (P.v j₁ - p) (uVec (α j₁.castSucc)) < inner ℝ (x - p) (uVec (α j₁.castSucc))}
          {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            1 / 2 + inner ℝ (P.v j₂ - p) (uVec (α j₂.castSucc)) < inner ℝ (x - p) (uVec (α j₂.castSucc))}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  let Kcap : Fin m → Set Plane := fun j =>
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h j < inner ℝ (x - p) (uVec (α j.castSucc))}
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ convexHull ℝ (E : Set Plane) →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  have hh_nn : ∀ j : Fin m, 0 ≤ h j := fun j => by
    have hs := hsup_K j p hpK
    have hneg : inner ℝ (p - P.v j) (uVec (α j.castSucc)) = -h j := by
      dsimp [h]; rw [← inner_neg_left]; congr 1; abel
    linarith
  have hh_next_eq : ∀ j : Fin m, inner ℝ (P.v (cyclicNext hm0 j) - p) (uVec (α j.castSucc)) = h j := fun j => by
    have hsub : P.v (cyclicNext hm0 j) - p = (P.v (cyclicNext hm0 j) - P.v j) + (P.v j - p) := by abel
    rw [hsub, inner_add_left, ht_edge j, real_inner_smul_left]
    have horth : inner ℝ (tVec (α j.castSucc)) (uVec (α j.castSucc)) = 0 := by
      rw [inner_tVec_uVec, sub_self, Real.sin_zero]
    rw [horth, mul_zero, zero_add]
  have hh_lt_of_ne : ∀ j : Fin m, (Kcap j).Nonempty → h j < 1 / Real.sqrt 3 - 1 / 2 := by
    rintro j ⟨x, hxR, hxin⟩
    have hcs := real_inner_le_norm (x - p) (uVec (α j.castSucc))
    rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
  -- Define `Jmax` as the non-dominated active indices in `J`!
  let Jact : Finset (Fin m) := J.filter fun j => (Kcap j).Nonempty
  let Jmax : Finset (Fin m) := Jact.filter fun j => ¬ ∃ r ∈ Jact, h r < h j ∧ Kcap j ⊆ Kcap r
  have hJmax_sub : Jmax ⊆ J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hJmax_h : ∀ j ∈ Jmax, 0 ≤ h j ∧ h j < 1 / Real.sqrt 3 - 1 / 2 := fun j hj =>
    ⟨hh_nn j, hh_lt_of_ne j (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2⟩
  -- Covering property: pick minimizer of `h` among `{r ∈ Jact | Kcap j ⊆ Kcap r}`!
  have hcover : ∀ j ∈ J, Kcap j ⊆ ⋃ r ∈ Jmax, Kcap r := by
    intro j hj x hx
    have hj_act : j ∈ Jact := Finset.mem_filter.2 ⟨hj, ⟨x, hx⟩⟩
    let C : Finset (Fin m) := Jact.filter fun r => Kcap j ⊆ Kcap r
    have hjC : j ∈ C := Finset.mem_filter.2 ⟨hj_act, Set.Subset.rfl⟩
    obtain ⟨r₀, hr₀C, hr₀_min⟩ := Finset.exists_min_image C h ⟨j, hjC⟩
    have hr₀_act : r₀ ∈ Jact := (Finset.mem_filter.1 hr₀C).1
    have hr₀_sub : Kcap j ⊆ Kcap r₀ := (Finset.mem_filter.1 hr₀C).2
    have hr₀_max : r₀ ∈ Jmax := by
      refine Finset.mem_filter.2 ⟨hr₀_act, ?_⟩
      rintro ⟨r₁, hr₁_act, hlt, hsub⟩
      have hr₁C : r₁ ∈ C := Finset.mem_filter.2 ⟨hr₁_act, hr₀_sub.trans hsub⟩
      linarith [hr₀_min r₁ hr₁C]
    exact Set.mem_biUnion hr₀_max (hr₀_sub hx)
  -- Chain domination helper: along ANY CCW path `j₁ → ... → j₂` in `J` of total angle `< π / 2`,
  -- the minimum-depth edge `r_*` absorbs ALL edges in the path (`Kcap a ⊆ Kcap r_*` and `h r_* < h a` for `a ≠ r_*`).
  have hchain : ∀ (j₁ j₂ : Fin m), j₁ ∈ J → j₂ ∈ J → (Kcap j₁).Nonempty → (Kcap j₂).Nonempty →
      ∀ s : ℕ, 0 < s → s < m →
      (⟨(j₁.1 + s) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₂ →
      (if hlt : j₁.1 + s < m then α ⟨j₁.1 + s, by omega⟩
       else α (⟨(j₁.1 + s) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc + 2 * Real.pi) -
        α j₁.castSucc < Real.pi / 2 →
      ∃ r ∈ Jact, Kcap j₁ ⊆ Kcap r ∧ Kcap j₂ ⊆ Kcap r ∧ (h r < h j₁ ∨ h r < h j₂) := by
    intro j₁ j₂ hj₁ hj₂ hne₁ hne₂ s hs_pos hs_lt hwalk_end hangle_lt
    let walk : ℕ → Fin m := fun t => ⟨(j₁.1 + t) % m, Nat.mod_lt _ hm0⟩
    let αw : ℕ → ℝ := fun t =>
      if hlt : j₁.1 + t < m then α ⟨j₁.1 + t, by omega⟩
      else α (walk t).castSucc + 2 * Real.pi
    have hαw_0 : αw 0 = α j₁.castSucc := by
      simp only [αw, add_zero, j₁.2, ↓reduceDIte]; rfl
    have hαw_tot : αw s - αw 0 < Real.pi / 2 := by rw [hαw_0]; exact hangle_lt
    have hαw_uVec : ∀ t : ℕ, uVec (αw t) = uVec (α (walk t).castSucc) := fun t => by
      dsimp only [αw, walk]
      split_ifs with hlt
      · congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
      · rw [uVec_add_two_pi']
    have hαw_tVec : ∀ t : ℕ, tVec (αw t) = tVec (α (walk t).castSucc) := fun t => by
      dsimp only [αw, walk]
      split_ifs with hlt
      · congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
      · rw [tVec_add_two_pi]
    have hαw_step : ∀ t : ℕ, t < s → 0 < αw (t + 1) - αw t := fun t ht => by
      dsimp only [αw, walk]
      have h1 : j₁.1 + t < 2 * m := by omega
      have h2 : j₁.1 + (t + 1) < 2 * m := by omega
      split_ifs with ha hb hb
      · exact sub_pos.2 (hα_strict (Fin.mk_lt_mk.2 (by omega)))
      · omega
      · have hmod : (j₁.1 + (t + 1)) % m = 0 := by
          rw [show j₁.1 + (t + 1) = m by omega, Nat.mod_self]
        have hlt_last : α ⟨j₁.1 + t, by omega⟩ < α (Fin.last m) :=
          hα_strict (Fin.mk_lt_mk.2 (show j₁.1 + t < (Fin.last m).1 by simp [Fin.last]; omega))
        have h0_eq : (⟨(j₁.1 + (t + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc = 0 :=
          Fin.ext (by simp [hmod])
        rw [h0_eq]; linarith [hα_wrap]
      · have hmod1 : (j₁.1 + t) % m = j₁.1 + t - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (j₁.1 + (t + 1)) % m = j₁.1 + t - m + 1 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hlt' : (⟨(j₁.1 + t) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc <
            (⟨(j₁.1 + (t + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc :=
          Fin.mk_lt_mk.2 (by simp [hmod1, hmod2])
        linarith [hα_strict hlt']
    have hαw_strict : ∀ a b : ℕ, a < b → b ≤ s → αw a < αw b := by
      intro a b hab hbs
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases hEq : a = b
        · rw [hEq]; linarith [hαw_step b (by omega)]
        · exact lt_trans (ih (by omega) (by omega)) (by linarith [hαw_step b (by omega)])
    have hwalk_next : ∀ t : ℕ, cyclicNext hm0 (walk t) = walk (t + 1) := fun t => by
      apply Fin.ext; simp only [cyclicNext, walk]; rw [Nat.mod_add_mod, add_assoc]
    -- All `t ∈ [0, s]` lie in `J` by `hJ_closed`!
    have hwalk_J : ∀ t : ℕ, t ≤ s → walk t ∈ J := fun t ht =>
      hJ_closed j₁ hj₁ j₂ hj₂ s hs_pos hs_lt hwalk_end hαw_tot t ht
    -- Pick `t_* ∈ range (s + 1)` minimizing `h (walk t)`!
    let Rng : Finset ℕ := Finset.range (s + 1)
    have h0Rng : 0 ∈ Rng := Finset.mem_range.2 (by omega)
    have hsRng : s ∈ Rng := Finset.mem_range.2 (by omega)
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image Rng (fun t => h (walk t)) ⟨0, h0Rng⟩
    have ht₀_le : t₀ ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₀_mem)
    set r₀ : Fin m := walk t₀
    have hr₀_J : r₀ ∈ J := hwalk_J t₀ ht₀_le
    have hr₀_h_le : h r₀ ≤ h j₁ := by
      have h0 := ht₀_min 0 h0Rng
      have hw0 : walk 0 = j₁ := Fin.ext (by simp [walk, Nat.mod_eq_of_lt j₁.2])
      rwa [hw0] at h0
    have hr₀_h_lt : h r₀ < 1 / Real.sqrt 3 - 1 / 2 := lt_of_le_of_lt hr₀_h_le (hh_lt_of_ne j₁ hne₁)
    -- Show `Kcap (walk a) ⊆ Kcap r₀` and `h r₀ < h (walk a)` for EVERY `a ≤ s` with `a ≠ t₀`!
    have habsorb : ∀ a : ℕ, a ≤ s → a ≠ t₀ → Kcap (walk a) ⊆ Kcap r₀ ∧ h r₀ < h (walk a) := by
      intro a ha_le ha_ne
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · -- `a < t₀`: use the CW vertex `w := P.v r₀` shared by `walk (t₀ - 1)` and `r₀`!
        set tprev : ℕ := t₀ - 1
        have htprev_eq : tprev + 1 = t₀ := by omega
        have hprev_next : cyclicNext hm0 (walk tprev) = r₀ := by
          rw [hwalk_next, htprev_eq]
        set w : Plane := P.v r₀
        have hw_dist : 1 ≤ dist p w := (hJ_dist r₀ hr₀_J).1
        set s' : ℝ := -inner ℝ (w - p) (tVec (αw t₀))
        -- Show `s' ≥ 0` from `h (walk tprev) ≥ h r₀`!
        set β' : ℝ := αw t₀ - αw tprev
        have hβ'_pos : 0 < β' := by dsimp [β']; rw [← htprev_eq]; exact hαw_step tprev (by omega)
        have hβ'_lt : β' < Real.pi / 2 := by
          have hlo : αw 0 ≤ αw tprev := by
            by_cases h0 : tprev = 0
            · rw [h0]
            · exact (hαw_strict 0 tprev (by omega) (by omega)).le
          have hhi : αw t₀ ≤ αw s := by
            by_cases hs' : t₀ = s
            · rw [hs']
            · exact (hαw_strict t₀ s (by omega) le_rfl).le
          dsimp [β']; linarith [hαw_tot]
        have hprev_eq : h (walk tprev) = h r₀ * Real.cos β' + s' * Real.sin β' := by
          have h1 := hh_next_eq (walk tprev)
          rw [hprev_next] at h1
          rw [← h1, ← hαw_uVec tprev, show αw tprev = αw t₀ - β' by dsimp [β']; ring,
            uVec_sub_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
            hαw_uVec t₀]
          dsimp [h, s']; ring
        have hs'_nn : 0 ≤ s' := by
          have hge : h r₀ ≤ h (walk tprev) := ht₀_min tprev (Finset.mem_range.2 (by omega))
          have hsin_pos : 0 < Real.sin β' := Real.sin_pos_of_pos_of_lt_pi hβ'_pos (by linarith [Real.pi_pos])
          have hcos_le1 : Real.cos β' ≤ 1 := Real.cos_le_one β'
          nlinarith only [hge, hprev_eq, hsin_pos, hcos_le1, hh_nn r₀]
        have hs'_gt : 1 / Real.sqrt 3 < s' := by
          have hsq : 1 ≤ h r₀ ^ 2 + s' ^ 2 := by
            have hid := inner_sq_add_det2_sq (uVec (α r₀.castSucc)) (w - p)
            rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
            have hdet : det2 (uVec (α r₀.castSucc)) (w - p) = -s' := by
              dsimp [s']; rw [hαw_tVec t₀, inner_plane_eq]
              simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
            rw [hdet, neg_sq] at hid
            have hdn : 1 ≤ ‖w - p‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith only [hw_dist]
            dsimp [h]; linarith
          exact tangent_gt_inv_sqrt3 (hh_nn r₀) hr₀_h_lt hs'_nn hsq
        set ψ : ℝ := αw t₀ - αw a
        have hψ_pos : 0 < ψ := sub_pos.2 (hαw_strict a t₀ hlt ht₀_le)
        have hψ_lt : ψ < Real.pi / 2 := by
          have hlo : αw 0 ≤ αw a := by
            by_cases h0 : a = 0
            · rw [h0]
            · exact (hαw_strict 0 a (by omega) (by omega)).le
          have hhi : αw t₀ ≤ αw s := by
            by_cases hs' : t₀ = s
            · rw [hs']
            · exact (hαw_strict t₀ s (by omega) le_rfl).le
          dsimp [ψ]; linarith [hαw_tot]
        have ha_ge : h r₀ * Real.cos ψ + s' * Real.sin ψ ≤ h (walk a) := by
          have hsup := hsup_K (walk a) w (subset_convexHull ℝ _ (P.v_mem r₀))
          have hsub : w - P.v (walk a) = (w - p) - (P.v (walk a) - p) := by abel
          rw [hsub, inner_sub_left] at hsup
          have hexp : inner ℝ (w - p) (uVec (α (walk a).castSucc)) =
              h r₀ * Real.cos ψ + s' * Real.sin ψ := by
            rw [← hαw_uVec a, show αw a = αw t₀ - ψ by dsimp [ψ]; ring,
              uVec_sub_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
              hαw_uVec t₀]
            dsimp [h, s']; ring
          dsimp [h]; linarith
        have hsub_cap : Kcap (walk a) ⊆ Kcap r₀ := by
          have hc := edge_cap_subset_cw (p := p) (θ := αw t₀) hψ_pos hψ_lt.le hs'_gt ha_ge
          have heq1 : αw t₀ - ψ = αw a := by dsimp [ψ]; ring
          rw [heq1, hαw_uVec a, hαw_uVec t₀] at hc; exact hc
        have hh_lt' : h r₀ < h (walk a) :=
          lt_of_lt_of_le (depth_strict_increase hψ_pos hψ_lt.le (hh_nn r₀) (by linarith)) ha_ge
        exact ⟨hsub_cap, hh_lt'⟩
      · -- `t₀ < a`: use the CCW vertex `v := P.v (cyclicNext hm0 r₀)` shared by `r₀` and `walk (t₀ + 1)`!
        set v : Plane := P.v (cyclicNext hm0 r₀)
        have hv_dist : 1 ≤ dist p v := (hJ_dist r₀ hr₀_J).2
        set s' : ℝ := inner ℝ (v - p) (tVec (αw t₀))
        set β' : ℝ := αw (t₀ + 1) - αw t₀
        have hβ'_pos : 0 < β' := hαw_step t₀ (by omega)
        have hβ'_lt : β' < Real.pi / 2 := by
          have hlo : αw 0 ≤ αw t₀ := by
            by_cases h0 : t₀ = 0
            · rw [h0]
            · exact (hαw_strict 0 t₀ (by omega) (by omega)).le
          have hhi : αw (t₀ + 1) ≤ αw s := by
            by_cases hs' : t₀ + 1 = s
            · rw [hs']
            · exact (hαw_strict (t₀ + 1) s (by omega) le_rfl).le
          dsimp [β']; linarith [hαw_tot]
        have hnext_eq : h (walk (t₀ + 1)) = h r₀ * Real.cos β' + s' * Real.sin β' := by
          have hv_eq : P.v (walk (t₀ + 1)) = v := by dsimp [v]; rw [hwalk_next t₀]
          dsimp [h]; rw [hv_eq, ← hαw_uVec (t₀ + 1), show αw (t₀ + 1) = αw t₀ + β' by dsimp [β']; ring,
            uVec_add_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            hαw_uVec t₀, hh_next_eq r₀]
          dsimp [h, s']; ring
        have hs'_nn : 0 ≤ s' := by
          have hge : h r₀ ≤ h (walk (t₀ + 1)) := ht₀_min (t₀ + 1) (Finset.mem_range.2 (by omega))
          have hsin_pos : 0 < Real.sin β' := Real.sin_pos_of_pos_of_lt_pi hβ'_pos (by linarith [Real.pi_pos])
          have hcos_le1 : Real.cos β' ≤ 1 := Real.cos_le_one β'
          nlinarith only [hge, hnext_eq, hsin_pos, hcos_le1, hh_nn r₀]
        have hs'_gt : 1 / Real.sqrt 3 < s' := by
          have hsq : 1 ≤ h r₀ ^ 2 + s' ^ 2 := by
            have hid := inner_sq_add_det2_sq (uVec (α r₀.castSucc)) (v - p)
            rw [norm_uVec, one_pow, one_mul, real_inner_comm, hh_next_eq r₀] at hid
            have hdet : det2 (uVec (α r₀.castSucc)) (v - p) = s' := by
              dsimp [s']; rw [hαw_tVec t₀, inner_plane_eq]
              simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
            rw [hdet] at hid
            have hdn : 1 ≤ ‖v - p‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith only [hv_dist]
            linarith
          exact tangent_gt_inv_sqrt3 (hh_nn r₀) hr₀_h_lt hs'_nn hsq
        set φ : ℝ := αw a - αw t₀
        have hφ_pos : 0 < φ := sub_pos.2 (hαw_strict t₀ a hgt ha_le)
        have hφ_lt : φ < Real.pi / 2 := by
          have hlo : αw 0 ≤ αw t₀ := by
            by_cases h0 : t₀ = 0
            · rw [h0]
            · exact (hαw_strict 0 t₀ (by omega) (by omega)).le
          have hhi : αw a ≤ αw s := by
            by_cases hs' : a = s
            · rw [hs']
            · exact (hαw_strict a s (by omega) le_rfl).le
          dsimp [φ]; linarith [hαw_tot]
        have ha_ge : h r₀ * Real.cos φ + s' * Real.sin φ ≤ h (walk a) := by
          have hsup := hsup_K (walk a) v (subset_convexHull ℝ _ (P.v_mem _))
          have hsub : v - P.v (walk a) = (v - p) - (P.v (walk a) - p) := by abel
          rw [hsub, inner_sub_left] at hsup
          have hexp : inner ℝ (v - p) (uVec (α (walk a).castSucc)) =
              h r₀ * Real.cos φ + s' * Real.sin φ := by
            rw [← hαw_uVec a, show αw a = αw t₀ + φ by dsimp [φ]; ring,
              uVec_add_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              hαw_uVec t₀, hh_next_eq r₀]
            dsimp [h, s']; ring
          dsimp [h]; linarith
        have hsub_cap : Kcap (walk a) ⊆ Kcap r₀ := by
          have hc := edge_cap_subset_ccw (p := p) (θ := αw t₀) hφ_pos hφ_lt.le hs'_gt ha_ge
          have heq1 : αw t₀ + φ = αw a := by dsimp [φ]; ring
          rw [heq1, hαw_uVec a, hαw_uVec t₀] at hc; exact hc
        have hh_lt' : h r₀ < h (walk a) :=
          lt_of_lt_of_le (depth_strict_increase hφ_pos hφ_lt.le (hh_nn r₀) (by linarith)) ha_ge
        exact ⟨hsub_cap, hh_lt'⟩
    have hw0 : walk 0 = j₁ := Fin.ext (by simp [walk, Nat.mod_eq_of_lt j₁.2])
    have hws : walk s = j₂ := hwalk_end
    have hsub1 : Kcap j₁ ⊆ Kcap r₀ := by
      by_cases h0 : t₀ = 0
      · rw [← hw0, ← h0]
      · rw [← hw0]; exact (habsorb 0 (Nat.zero_le s) (Ne.symm h0)).1
    have hsub2 : Kcap j₂ ⊆ Kcap r₀ := by
      by_cases hs' : t₀ = s
      · rw [← hws, ← hs']
      · rw [← hws]; exact (habsorb s le_rfl (Ne.symm hs')).1
    have hr₀_act : r₀ ∈ Jact := Finset.mem_filter.2 ⟨hr₀_J, hne₁.mono hsub1⟩
    have hstrict : h r₀ < h j₁ ∨ h r₀ < h j₂ := by
      by_cases h0 : t₀ = 0
      · right; rw [← hws]; exact (habsorb s le_rfl (by omega)).2
      · left; rw [← hw0]; exact (habsorb 0 (Nat.zero_le s) (Ne.symm h0)).2
    exact ⟨r₀, hr₀_act, hsub1, hsub2, hstrict⟩
  -- Pairwise disjointness of `Jmax`: if `Kcap j₁ ∩ Kcap j₂ ≠ ∅`, `cos (α j₁ - α j₂) > 1/2`,
  -- so one of the two CCW paths `j₁ → j₂` or `j₂ → j₁` has total angle `< π / 3 < π / 2`!
  have hdisj : ∀ j₁ ∈ Jmax, ∀ j₂ ∈ Jmax, j₁ ≠ j₂ → Disjoint (Kcap j₁) (Kcap j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    have hj₁_act := (Finset.mem_filter.1 hj₁).1
    have hj₂_act := (Finset.mem_filter.1 hj₂).1
    have hj₁_max := (Finset.mem_filter.1 hj₁).2
    have hj₂_max := (Finset.mem_filter.1 hj₂).2
    have hj₁_J := (Finset.mem_filter.1 hj₁_act).1
    have hj₂_J := (Finset.mem_filter.1 hj₂_act).1
    have hcos : (1 / 2 : ℝ) < Real.cos (α j₁.castSucc - α j₂.castSucc) :=
      cos_gt_half_of_caps_inter (by linarith [hh_nn j₁]) (by linarith [hh_nn j₂]) hx1.1 hx1.2 hx2.2
    -- Compute the two CCW angle differences `Δ₁₂` (from `j₁` to `j₂`) and `Δ₂₁` (from `j₂` to `j₁`), summing to `2 π`!
    let s₁₂ : ℕ := (j₂.1 + m - j₁.1) % m
    let s₂₁ : ℕ := (j₁.1 + m - j₂.1) % m
    have hs₁₂_pos : 0 < s₁₂ := by
      dsimp [s₁₂]; by_cases hlt : j₁.1 < j₂.1
      · rw [show j₂.1 + m - j₁.1 = (j₂.1 - j₁.1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · have : j₂.1 < j₁.1 := lt_of_le_of_ne (by omega) (fun heq => hne (Fin.ext heq.symm))
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hs₁₂_lt : s₁₂ < m := Nat.mod_lt _ hm0
    have hs₂₁_pos : 0 < s₂₁ := by
      dsimp [s₂₁]; by_cases hlt : j₂.1 < j₁.1
      · rw [show j₁.1 + m - j₂.1 = (j₁.1 - j₂.1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · have : j₁.1 < j₂.1 := lt_of_le_of_ne (by omega) (fun heq => hne (Fin.ext heq))
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hs₂₁_lt : s₂₁ < m := Nat.mod_lt _ hm0
    have hwalk12 : (⟨(j₁.1 + s₁₂) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₂ := by
      apply Fin.ext; change (j₁.1 + s₁₂) % m = j₂.1
      by_cases hlt : j₁.1 < j₂.1
      · have hs1 : s₁₂ = j₂.1 - j₁.1 := by
          dsimp [s₁₂]; rw [show j₂.1 + m - j₁.1 = (j₂.1 - j₁.1) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hs1, show j₁.1 + (j₂.1 - j₁.1) = j₂.1 by omega, Nat.mod_eq_of_lt j₂.2]
      · have : j₂.1 < j₁.1 := lt_of_le_of_ne (by omega) (fun heq => hne (Fin.ext heq.symm))
        have hs1 : s₁₂ = j₂.1 + m - j₁.1 := by dsimp [s₁₂]; exact Nat.mod_eq_of_lt (by omega)
        rw [hs1, show j₁.1 + (j₂.1 + m - j₁.1) = j₂.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j₂.2]
    have hwalk21 : (⟨(j₂.1 + s₂₁) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₁ := by
      apply Fin.ext; change (j₂.1 + s₂₁) % m = j₁.1
      by_cases hlt : j₂.1 < j₁.1
      · have hs2 : s₂₁ = j₁.1 - j₂.1 := by
          dsimp [s₂₁]; rw [show j₁.1 + m - j₂.1 = (j₁.1 - j₂.1) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hs2, show j₂.1 + (j₁.1 - j₂.1) = j₁.1 by omega, Nat.mod_eq_of_lt j₁.2]
      · have : j₁.1 < j₂.1 := lt_of_le_of_ne (by omega) (fun heq => hne (Fin.ext heq))
        have hs2 : s₂₁ = j₁.1 + m - j₂.1 := by dsimp [s₂₁]; exact Nat.mod_eq_of_lt (by omega)
        rw [hs2, show j₂.1 + (j₁.1 + m - j₂.1) = j₁.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j₁.2]
    -- Compute the two angle gaps `Δ₁₂, Δ₂₁ ∈ (0, 2 π)` with `Δ₁₂ + Δ₂₁ = 2 π` and `cos Δ₁₂ = cos Δ₂₁ > 1/2`!
    set Δ₁₂ : ℝ := (if hlt : j₁.1 + s₁₂ < m then α ⟨j₁.1 + s₁₂, by omega⟩
        else α (⟨(j₁.1 + s₁₂) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc + 2 * Real.pi) - α j₁.castSucc
    set Δ₂₁ : ℝ := (if hlt : j₂.1 + s₂₁ < m then α ⟨j₂.1 + s₂₁, by omega⟩
        else α (⟨(j₂.1 + s₂₁) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc + 2 * Real.pi) - α j₂.castSucc
    have hΔ_props : 0 < Δ₁₂ ∧ 0 < Δ₂₁ ∧ Δ₁₂ + Δ₂₁ = 2 * Real.pi ∧
        Real.cos Δ₁₂ = Real.cos (α j₁.castSucc - α j₂.castSucc) := by
      by_cases hlt : j₁.1 < j₂.1
      · have hs1 : s₁₂ = j₂.1 - j₁.1 := by
          dsimp [s₁₂]; rw [show j₂.1 + m - j₁.1 = (j₂.1 - j₁.1) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs2 : s₂₁ = j₁.1 + m - j₂.1 := by dsimp [s₂₁]; exact Nat.mod_eq_of_lt (by omega)
        have hΔ1 : Δ₁₂ = α j₂.castSucc - α j₁.castSucc := by
          dsimp [Δ₁₂]; simp only [hs1, show j₁.1 + (j₂.1 - j₁.1) < m by omega, ↓reduceDIte]
          congr 2; apply Fin.ext; simp; omega
        have hΔ2 : Δ₂₁ = α j₁.castSucc + 2 * Real.pi - α j₂.castSucc := by
          dsimp [Δ₂₁]; simp only [hs2, show ¬ (j₂.1 + (j₁.1 + m - j₂.1) < m) by omega, ↓reduceDIte]
          have hm1 : (j₂.1 + (j₁.1 + m - j₂.1)) % m = j₁.1 := by
            rw [show j₂.1 + (j₁.1 + m - j₂.1) = j₁.1 + m by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt j₁.2
          congr 3; apply Fin.ext; simp [hm1]
        have hlt_α : α j₁.castSucc < α j₂.castSucc := hα_strict (Fin.mk_lt_mk.2 hlt)
        have hlt_2pi : α j₂.castSucc - α j₁.castSucc < 2 * Real.pi := by
          have h1 : α 0 ≤ α j₁.castSucc := hα_strict.monotone (Fin.zero_le _)
          have h2 : α j₂.castSucc < α (Fin.last m) := hα_strict (Fin.castSucc_lt_last j₂)
          linarith [hα_wrap]
        refine ⟨by linarith, by linarith, by linarith, ?_⟩
        rw [hΔ1, ← Real.cos_neg]; congr 1; ring
      · have hgt : j₂.1 < j₁.1 := lt_of_le_of_ne (by omega) (fun heq => hne (Fin.ext heq.symm))
        have hs2 : s₂₁ = j₁.1 - j₂.1 := by
          dsimp [s₂₁]; rw [show j₁.1 + m - j₂.1 = (j₁.1 - j₂.1) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs1 : s₁₂ = j₂.1 + m - j₁.1 := by dsimp [s₁₂]; exact Nat.mod_eq_of_lt (by omega)
        have hΔ2 : Δ₂₁ = α j₁.castSucc - α j₂.castSucc := by
          dsimp [Δ₂₁]; simp only [hs2, show j₂.1 + (j₁.1 - j₂.1) < m by omega, ↓reduceDIte]
          congr 2; apply Fin.ext; simp; omega
        have hΔ1 : Δ₁₂ = α j₂.castSucc + 2 * Real.pi - α j₁.castSucc := by
          dsimp [Δ₁₂]; simp only [hs1, show ¬ (j₁.1 + (j₂.1 + m - j₁.1) < m) by omega, ↓reduceDIte]
          have hm1 : (j₁.1 + (j₂.1 + m - j₁.1)) % m = j₂.1 := by
            rw [show j₁.1 + (j₂.1 + m - j₁.1) = j₂.1 + m by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt j₂.2
          congr 3; apply Fin.ext; simp [hm1]
        have hlt_α : α j₂.castSucc < α j₁.castSucc := hα_strict (Fin.mk_lt_mk.2 hgt)
        have hlt_2pi : α j₁.castSucc - α j₂.castSucc < 2 * Real.pi := by
          have h1 : α 0 ≤ α j₂.castSucc := hα_strict.monotone (Fin.zero_le _)
          have h2 : α j₁.castSucc < α (Fin.last m) := hα_strict (Fin.castSucc_lt_last j₁)
          linarith [hα_wrap]
        refine ⟨by linarith, by linarith, by linarith, ?_⟩
        rw [hΔ1, show α j₂.castSucc + 2 * Real.pi - α j₁.castSucc =
          2 * Real.pi - (α j₁.castSucc - α j₂.castSucc) by ring, Real.cos_two_pi_sub]
    have hlt_half : Δ₁₂ < Real.pi / 2 ∨ Δ₂₁ < Real.pi / 2 := by
      by_contra hboth; push Not at hboth
      have hΔ_bnd : Real.pi / 2 ≤ Δ₁₂ ∧ Δ₁₂ ≤ 3 * Real.pi / 2 := ⟨hboth.1, by linarith [hΔ_props.2.2.1, hboth.2]⟩
      have hcos_np : Real.cos Δ₁₂ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hΔ_bnd.1 (by linarith [hΔ_bnd.2])
      linarith [hΔ_props.2.2.2, hcos]
    rcases hlt_half with h12 | h21
    · obtain ⟨r, hr_act, hsub1, hsub2, hlt_or⟩ :=
        hchain j₁ j₂ hj₁_J hj₂_J ⟨x, hx1⟩ ⟨x, hx2⟩ s₁₂ hs₁₂_pos hs₁₂_lt hwalk12 h12
      rcases hlt_or with hlt1 | hlt2
      · exact hj₁_max ⟨r, hr_act, hlt1, hsub1⟩
      · exact hj₂_max ⟨r, hr_act, hlt2, hsub2⟩
    · obtain ⟨r, hr_act, hsub2, hsub1, hlt_or⟩ :=
        hchain j₂ j₁ hj₂_J hj₁_J ⟨x, hx2⟩ ⟨x, hx1⟩ s₂₁ hs₂₁_pos hs₂₁_lt hwalk21 h21
      rcases hlt_or with hlt2 | hlt1
      · exact hj₂_max ⟨r, hr_act, hlt2, hsub2⟩
      · exact hj₁_max ⟨r, hr_act, hlt1, hsub1⟩
  exact ⟨Jmax, hJmax_sub, hJmax_h, hcover, hdisj⟩

/-! ### 5. Per-Point Trimmed Voronoi Cell Lower Bounds & Universal Packing Theorem -/

/-- Exact 2D Lebesgue measure of an open exterior-normal sector `{x | dist x p₀ < r ∧
0 < inner (x - p₀) (tVec α₁) ∧ inner (x - p₀) (tVec α₂) < 0}` for `r > 0`, `0 < α₂ - α₁ < π`. -/
private lemma volume_open_sector_plane (p₀ : Plane) {r α₁ α₂ : ℝ} (hr : 0 < r)
    (h12 : α₁ < α₂) (hspan : α₂ - α₁ < Real.pi) :
    volume ({x : Plane | dist x p₀ < r ∧
        0 < inner ℝ (x - p₀) (tVec α₁) ∧ inner ℝ (x - p₀) (tVec α₂) < 0}) =
      ENNReal.ofReal (r ^ 2 * (α₂ - α₁) / 2) := by
  set θ₀ : ℝ := (α₁ + α₂) / 2
  set δ : ℝ := (α₂ - α₁) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < Real.pi / 2 := by dsimp [δ]; linarith
  set e₁ : Plane := uVec θ₀
  set e₂ : Plane := tVec θ₀
  have he₁ : ‖e₁‖ = 1 := norm_uVec θ₀
  have he₂ : ‖e₂‖ = 1 := norm_tVec θ₀
  have horth : inner ℝ e₁ e₂ = 0 := by
    rw [inner_plane_eq]; simp only [e₁, e₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  let iso := orthoFrameIsometry p₀ e₁ e₂ he₁ he₂ horth
  have hiso0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
  have hα₁_eq : α₁ = θ₀ - δ := by dsimp [θ₀, δ]; ring
  have hα₂_eq : α₂ = θ₀ + δ := by dsimp [θ₀, δ]; ring
  have he1t1 : inner ℝ e₁ (tVec (θ₀ - δ)) = Real.sin δ := by
    dsimp [e₁]; rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    have := Real.sin_sub θ₀ (θ₀ - δ); rw [show θ₀ - (θ₀ - δ) = δ by ring] at this; linarith
  have he2t1 : inner ℝ e₂ (tVec (θ₀ - δ)) = Real.cos δ := by
    dsimp [e₂]; rw [inner_plane_eq]; simp only [tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    have := Real.cos_sub θ₀ (θ₀ - δ); rw [show θ₀ - (θ₀ - δ) = δ by ring] at this; linarith
  have he1t2 : inner ℝ e₁ (tVec (θ₀ + δ)) = -Real.sin δ := by
    dsimp [e₁]; rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    have := Real.sin_sub θ₀ (θ₀ + δ); rw [show θ₀ - (θ₀ + δ) = -δ by ring, Real.sin_neg] at this; linarith
  have he2t2 : inner ℝ e₂ (tVec (θ₀ + δ)) = Real.cos δ := by
    dsimp [e₂]; rw [inner_plane_eq]; simp only [tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    have := Real.cos_sub θ₀ (θ₀ + δ); rw [show θ₀ - (θ₀ + δ) = -δ by ring, Real.cos_neg] at this; linarith
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
  have hImg : {x : Plane | dist x p₀ < r ∧
        0 < inner ℝ (x - p₀) (tVec α₁) ∧ inner ℝ (x - p₀) (tVec α₂) < 0} =
      iso '' (planeToProd.symm '' (polarCoord.symm ''
        (Set.Ioo 0 r ×ˢ Set.Ioo (-δ) δ))) := by
    ext x
    constructor
    · rintro ⟨hdist, ht1, ht2⟩
      set z := iso.symm x
      have hax : p₀ + (z 0) • e₁ + (z 1) • e₂ = x := by
        rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
      have hsub_x : x - p₀ = (z 0) • e₁ + (z 1) • e₂ := by rw [← hax]; abel
      have hz_norm : ‖z‖ < r := by
        rw [← dist_zero_right, ← iso.dist_eq, iso.apply_symm_apply, hiso0]; exact hdist
      have hin1 : 0 < z 0 * Real.sin δ + z 1 * Real.cos δ := by
        rw [hsub_x, inner_add_left, real_inner_smul_left, real_inner_smul_left, hα₁_eq, he1t1, he2t1] at ht1
        exact ht1
      have hin2 : -(z 0 * Real.sin δ) + z 1 * Real.cos δ < 0 := by
        rw [hsub_x, inner_add_left, real_inner_smul_left, real_inner_smul_left, hα₂_eq, he1t2, he2t2] at ht2
        linarith
      have hz0_pos : 0 < z 0 := by nlinarith only [hin1, hin2, hsinδ]
      have hsrc : planeToProd z ∈ polarCoord.source := by rw [polarCoord_source]; left; exact hz0_pos
      set q := polarCoord (planeToProd z)
      have hq_tgt : q ∈ polarCoord.target := polarCoord.map_source hsrc
      have hq_inv : polarCoord.symm q = planeToProd z := polarCoord.left_inv hsrc
      have hq1_pos : 0 < q.1 := (polarCoord_target ▸ hq_tgt).1
      have hcos_eq : q.1 * Real.cos q.2 = z 0 := by
        have := congrArg Prod.fst hq_inv; simpa [polarCoord_symm_apply] using this
      have hsin_eq : q.1 * Real.sin q.2 = z 1 := by
        have := congrArg Prod.snd hq_inv; simpa [polarCoord_symm_apply] using this
      have hq1_eq : q.1 = ‖z‖ := by
        have hsq : q.1 ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_sq_plane, ← hcos_eq, ← hsin_eq]
          have hcs := Real.sin_sq_add_cos_sq q.2; nlinarith only [hcs]
        nlinarith only [hsq, hq1_pos, norm_nonneg z]
      have hcos_q2 : 0 < Real.cos q.2 := by nlinarith only [hcos_eq, hz0_pos, hq1_pos]
      have hq2_bnd := (polarCoord_target ▸ hq_tgt).2
      have hq2_half : -Real.pi / 2 < q.2 ∧ q.2 < Real.pi / 2 := by
        constructor <;> by_contra hle <;> push Not at hle
        · have hcos_np : Real.cos q.2 ≤ 0 := by
            have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -q.2) (by linarith) (by linarith [hq2_bnd.1, Real.pi_pos])
            rwa [Real.cos_neg] at this
          linarith
        · have hcos_np : Real.cos q.2 ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hq2_bnd.2, Real.pi_pos])
          linarith
      have hs1 : 0 < Real.sin (δ + q.2) := by
        rw [Real.sin_add]
        have heq : q.1 * (Real.sin δ * Real.cos q.2 + Real.cos δ * Real.sin q.2) =
            z 0 * Real.sin δ + z 1 * Real.cos δ := by rw [← hcos_eq, ← hsin_eq]; ring
        nlinarith only [heq, hin1, hq1_pos]
      have hs2 : 0 < Real.sin (δ - q.2) := by
        rw [Real.sin_sub]
        have heq : q.1 * (Real.sin δ * Real.cos q.2 - Real.cos δ * Real.sin q.2) =
            z 0 * Real.sin δ - z 1 * Real.cos δ := by rw [← hcos_eq, ← hsin_eq]; ring
        nlinarith only [heq, hin2, hq1_pos]
      have hq2_lo : -δ < q.2 := by
        by_contra hle; push Not at hle
        have hnp : Real.sin (δ + q.2) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(δ + q.2)) (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        linarith
      have hq2_hi : q.2 < δ := by
        by_contra hge; push Not at hge
        have hnp : Real.sin (δ - q.2) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(δ - q.2)) (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        linarith
      exact ⟨z, ⟨planeToProd z, ⟨q, ⟨⟨hq1_pos, by linarith⟩, ⟨hq2_lo, hq2_hi⟩⟩, hq_inv⟩,
        planeToProd.symm_apply_apply z⟩, iso.apply_symm_apply x⟩
    · rintro ⟨_, ⟨_, ⟨q, ⟨⟨hq1_pos, hq1_lt⟩, ⟨hq2_lo, hq2_hi⟩⟩, rfl⟩, rfl⟩, rfl⟩
      set z : Plane := planeToProd.symm (polarCoord.symm q)
      have hz0 : z 0 = q.1 * Real.cos q.2 := by simp [z, polarCoord_symm_apply]
      have hz1 : z 1 = q.1 * Real.sin q.2 := by simp [z, polarCoord_symm_apply]
      have hz_norm : ‖z‖ = q.1 := by
        have hsq : ‖z‖ ^ 2 = q.1 ^ 2 := by
          rw [norm_sq_plane, hz0, hz1]
          have hcs := Real.sin_sq_add_cos_sq q.2; nlinarith only [hcs]
        nlinarith only [hsq, norm_nonneg z, hq1_pos]
      have hdist : dist (iso z) p₀ < r := by
        rw [← hiso0, iso.dist_eq, dist_zero_right, hz_norm]; exact hq1_lt
      have hsub_x : iso z - p₀ = (z 0) • e₁ + (z 1) • e₂ := by rw [orthoFrameIsometry_apply]; abel
      have hs1 : 0 < Real.sin (δ + q.2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hs2 : 0 < Real.sin (δ - q.2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      refine ⟨hdist, ?_, ?_⟩
      · rw [hsub_x, inner_add_left, real_inner_smul_left, real_inner_smul_left, hα₁_eq, he1t1, he2t1, hz0, hz1]
        have heq : q.1 * Real.cos q.2 * Real.sin δ + q.1 * Real.sin q.2 * Real.cos δ =
            q.1 * Real.sin (δ + q.2) := by rw [Real.sin_add]; ring
        rw [heq]; exact mul_pos hq1_pos hs1
      · rw [hsub_x, inner_add_left, real_inner_smul_left, real_inner_smul_left, hα₂_eq, he1t2, he2t2, hz0, hz1]
        have heq : q.1 * Real.cos q.2 * (-Real.sin δ) + q.1 * Real.sin q.2 * Real.cos δ =
            -(q.1 * Real.sin (δ - q.2)) := by rw [Real.sin_sub]; ring
        rw [heq]; linarith [mul_pos hq1_pos hs2]
  rw [hImg, volume_orthoFrameIsometry_image,
    volume_polar_sector hr.le (by linarith) (by linarith) (by linarith)]
  congr 1; dsimp [δ]; ring

/-- **Classification of `B(p, 1/√3) \ Q`:**
For `p ∈ K = convexHull ℝ E` separated by `≥ 1` from all vertices `v ∈ E \ {p}`, any point
`x ∈ B(p, 1/√3)` with `x ∉ Q` lies either in an edge cap `K_j(p)` (`1/2 + h_j < inner (x - p) (uVec α_j)`)
or (only when `p = P.v (cyclicNext i)`) in the open exterior normal cone at `p`. -/
private lemma mem_edge_cap_or_ext_cone_of_not_mem_Q {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {α : Fin (m + 1) → ℝ}
    (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p x : Plane} (hpK : p ∈ convexHull ℝ (E : Set Plane))
    (hp_sep : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v)
    (hxR : dist x p < 1 / Real.sqrt 3)
    (hx_out : ∀ y ∈ convexHull ℝ (E : Set Plane), (1 / 2 : ℝ) < dist x y) :
    (∃ j : Fin m, 1 / 2 + inner ℝ (P.v j - p) (uVec (α j.castSucc)) < inner ℝ (x - p) (uVec (α j.castSucc))) ∨
    (∃ i : Fin m, p = P.v (cyclicNext (by have := P.hm; omega) i) ∧
      0 < inner ℝ (x - p) (tVec (α i.castSucc)) ∧ inner ℝ (x - p) (tVec (α i.succ)) < 0) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set K : Set Plane := convexHull ℝ (E : Set Plane)
  have hK_ne : K.Nonempty := ⟨P.v ⟨0, hm0⟩, subset_convexHull ℝ _ (P.v_mem _)⟩
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsComplete K := (E.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
  obtain ⟨y, hyK, hy_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x
  have hxy_gt : (1 / 2 : ℝ) < ‖x - y‖ := by rw [← dist_eq_norm]; exact hx_out y hyK
  have hw_pos : 0 < ‖x - y‖ := by linarith
  have hvar : ∀ z ∈ K, inner ℝ (x - y) (z - y) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hyK).1 hy_min
  -- Shift `angle2 (x - y)` into `[α 0, α (Fin.last m))`.
  set φ₀ : ℝ := angle2 (x - y)
  set k_sh : ℤ := Int.floor ((φ₀ - α 0) / (2 * Real.pi))
  set θ : ℝ := φ₀ - (k_sh : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ_lo : α 0 ≤ θ := by
    have hfl := Int.floor_le ((φ₀ - α 0) / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right hfl h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [θ]; linarith
  have hθ_hi : θ < α (Fin.last m) := by
    have hfl := Int.lt_floor_add_one ((φ₀ - α 0) / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right hfl h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [θ]; rw [hα_wrap]; linarith
  have huVec_θ : uVec θ = uVec φ₀ := by
    have h := uVec_add_int_two_pi φ₀ (-k_sh)
    have heq : φ₀ + ((-k_sh : ℤ) : ℝ) * (2 * Real.pi) = θ := by dsimp [θ]; push_cast; ring
    rwa [heq] at h
  have hxy_eq : x - y = ‖x - y‖ • uVec θ := by
    rw [huVec_θ]; exact eq_norm_smul_uVec_angle2 (x - y)
  have hvar_u : ∀ z ∈ K, inner ℝ (z - y) (uVec θ) ≤ 0 := fun z hz => by
    have h := hvar z hz
    rw [hxy_eq, real_inner_smul_left, real_inner_comm] at h
    nlinarith only [h, hw_pos]
  set S : Finset (Fin m) := Finset.univ.filter fun j : Fin m => α j.castSucc ≤ θ
  have h0S : (⟨0, hm0⟩ : Fin m) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hθ_lo⟩
  set j : Fin m := S.max' ⟨⟨0, hm0⟩, h0S⟩
  have hj_lo : α j.castSucc ≤ θ := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
  have hj_hi : θ < α j.succ := by
    by_cases hlast : j.1 + 1 = m
    · have : j.succ = Fin.last m := Fin.ext (by simp [hlast]); rwa [this]
    · let j' : Fin m := ⟨j.1 + 1, by omega⟩
      have hj'_not : j' ∉ S := fun hm' => by
        have hle : j' ≤ j := Finset.le_max' S j' hm'
        have : j'.1 ≤ j.1 := hle; dsimp [j'] at this; omega
      have hlt : θ < α j'.castSucc := by
        by_contra hge; push Not at hge
        exact hj'_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
      have : j'.castSucc = j.succ := Fin.ext rfl
      rwa [this] at hlt
  rcases eq_or_lt_of_le hj_lo with hθ_eq | hθ_gt
  · -- Case A: `θ = α j.castSucc` ⇒ `x ∈ K_j(p)`!
    left; refine ⟨j, ?_⟩
    rw [← hθ_eq] at hxy_eq hvar_u
    have hLj_pos : 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := dist_pos.2 fun h =>
      cyclicNext_ne_self (by omega) j (P.v_inj h.symm)
    have hy_le : inner ℝ (y - P.v j) (uVec (α j.castSucc)) ≤ 0 := by
      have h := P.support_nonneg j y hyK
      rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at h
      nlinarith only [h, hLj_pos]
    have hy_ge : 0 ≤ inner ℝ (y - P.v j) (uVec (α j.castSucc)) := by
      have h := hvar_u (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
      have hneg : inner ℝ (P.v j - y) (uVec (α j.castSucc)) = -inner ℝ (y - P.v j) (uVec (α j.castSucc)) := by
        rw [← inner_neg_left]; congr 1; abel
      linarith
    have hxy_in : inner ℝ (x - y) (uVec (α j.castSucc)) = ‖x - y‖ := by
      conv_lhs => rw [hxy_eq]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_uVec, one_pow, mul_one]
    have hsub : x - p = (x - y) + (y - P.v j) + (P.v j - p) := by abel
    rw [hsub, inner_add_left, inner_add_left, hxy_in]; linarith
  · -- Case B: `α j.castSucc < θ < α j.succ` ⇒ `y = P.v (cyclicNext hm0 j)`!
    have ht_next : P.v (cyclicNext hm0 (cyclicNext hm0 j)) - P.v (cyclicNext hm0 j) =
        dist (P.v (cyclicNext hm0 j)) (P.v (cyclicNext hm0 (cyclicNext hm0 j))) • tVec (α j.succ) := by
      by_cases hj : j.1 + 1 < m
      · have hidx : (cyclicNext hm0 j).castSucc = j.succ := Fin.ext (by
          simp [cyclicNext, Nat.mod_eq_of_lt hj])
        rw [← hidx]; exact ht_edge (cyclicNext hm0 j)
      · have hjm : j.1 + 1 = m := by omega
        have hidx1 : cyclicNext hm0 j = ⟨0, hm0⟩ := Fin.ext (by simp [cyclicNext, hjm])
        have hidx2 : j.succ = Fin.last m := Fin.ext (by simp [hjm])
        rw [hidx1, hidx2, hα_wrap, tVec_add_two_pi]; exact ht_edge ⟨0, hm0⟩
    set v₁ : Plane := P.v (cyclicNext hm0 j)
    obtain ⟨w, hw0, hw1, hwy⟩ := mem_convexHull_finset_iff.1 hyK
    have hy_le : inner ℝ (y - v₁) (uVec θ) ≤ 0 := by
      have hy_sub : y - v₁ = ∑ z ∈ E, w z • (z - v₁) := by
        simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwy]
      rw [hy_sub, sum_inner]
      refine Finset.sum_nonpos fun z hzE => ?_
      rw [real_inner_smul_left]
      by_cases hzv : z = v₁
      · rw [hzv, sub_self, inner_zero_left, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (hw0 z hzE)
          (strict_max_of_between_normals P hθ_gt hj_hi (hα_step j) (ht_edge j) ht_next hzE hzv).le
    have hy_ge : 0 ≤ inner ℝ (y - v₁) (uVec θ) := by
      have h := hvar_u v₁ (subset_convexHull ℝ _ (P.v_mem _))
      have hneg : inner ℝ (v₁ - y) (uVec θ) = -inner ℝ (y - v₁) (uVec θ) := by
        rw [← inner_neg_left]; congr 1; abel
      linarith
    have hsum0 : ∑ z ∈ E, w z * (-inner ℝ (z - v₁) (uVec θ)) = 0 := by
      have hlin : ∑ z ∈ E, w z * inner ℝ (z - v₁) (uVec θ) = inner ℝ (y - v₁) (uVec θ) := by
        have hy_sub : y - v₁ = ∑ z ∈ E, w z • (z - v₁) := by
          simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwy]
        rw [hy_sub, sum_inner]
        refine Finset.sum_congr rfl fun z _ => by rw [real_inner_smul_left]
      simp only [mul_neg, Finset.sum_neg_distrib, hlin]; linarith
    have hw_zero : ∀ z ∈ E, z ≠ v₁ → w z = 0 := fun z hzE hzv => by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z' hz' => by
        by_cases h' : z' = v₁
        · rw [h', sub_self, inner_zero_left, neg_zero, mul_zero]
        · exact mul_nonneg (hw0 z' hz') (neg_nonneg.2
            (strict_max_of_between_normals P hθ_gt hj_hi (hα_step j)
              (ht_edge j) ht_next hz' h').le)).1 hsum0 z hzE
      have hpos := neg_pos.2 (strict_max_of_between_normals P hθ_gt hj_hi (hα_step j)
        (ht_edge j) ht_next hzE hzv)
      exact (mul_eq_zero.1 hall).resolve_right hpos.ne'
    have hy_eq_v1 : y = v₁ := by
      have hv1E : ({v₁} : Finset Plane) ⊆ E := Finset.singleton_subset_iff.2 (P.v_mem _)
      have hw1' : w v₁ = 1 := by
        rw [← hw1, ← Finset.sum_subset hv1E (fun z hzE hnot =>
          hw_zero z hzE (Finset.notMem_singleton.1 hnot)), Finset.sum_singleton]
      rw [← hwy, ← Finset.sum_subset hv1E (fun z hzE hnot => by
        rw [hw_zero z hzE (Finset.notMem_singleton.1 hnot), zero_smul]),
        Finset.sum_singleton, hw1', one_smul]
    by_cases hpv : p = v₁
    · right
      rw [← hpv] at hy_eq_v1
      rw [hy_eq_v1] at hxy_eq hw_pos
      refine ⟨j, hpv, ?_, ?_⟩
      · rw [hxy_eq, real_inner_smul_left, real_inner_comm, inner_tVec_uVec]
        exact mul_pos hw_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_step j]))
      · rw [hxy_eq, real_inner_smul_left, real_inner_comm, inner_tVec_uVec,
          show θ - α j.succ = -(α j.succ - θ) by ring, Real.sin_neg]
        have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α j.succ - θ) (by linarith [hα_step j])
        nlinarith only [hw_pos, hs]
    · -- `v₁ ≠ p` ⇒ `1 ≤ dist p v₁` ⇒ `‖x - p‖² ≥ ‖x - v₁‖² + ‖p - v₁‖² > 1/4 + 1 = 5/4 > 1/3`!
      exfalso
      have hdv : 1 ≤ dist p v₁ := hp_sep v₁ (P.v_mem _) (Ne.symm hpv)
      rw [hy_eq_v1] at hxy_gt hvar
      have hvp := hvar p hpK
      have hexp : ‖x - p‖ ^ 2 = ‖x - v₁‖ ^ 2 + ‖p - v₁‖ ^ 2 - 2 * inner ℝ (x - v₁) (p - v₁) := by
        have hsub : x - p = (x - v₁) - (p - v₁) := by abel
        rw [hsub, norm_sub_sq_real]; ring
      have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hxp_sq : ‖x - p‖ ^ 2 < 1 / 3 := by
        have hlt : ‖x - p‖ < 1 / Real.sqrt 3 := by rwa [← dist_eq_norm]
        have hsq : ‖x - p‖ ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
          nlinarith only [hlt, norm_nonneg (x - p), div_pos one_pos hrt3_pos]
        rwa [div_pow, one_pow, hrt3_sq] at hsq
      have hpv_sq : 1 ≤ ‖p - v₁‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith only [hdv]
      nlinarith only [hexp, hxp_sq, hxy_gt, hpv_sq, hvp]

/-- Half-space characterization of Voronoi bisectors: for `p ≠ q`,
`dist x q ≤ dist x p ↔ dist p q / 2 ≤ inner ℝ (x - p) (uVec (angle2 (q - p)))`. -/
private lemma dist_le_iff_inner_angle2 {p q x : Plane} (hpq : p ≠ q) :
    dist x q ≤ dist x p ↔ dist p q / 2 ≤ inner ℝ (x - p) (uVec (angle2 (q - p))) := by
  have hd_pos : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  have hd_eq : dist p q = ‖q - p‖ := by rw [dist_comm, dist_eq_norm]
  have hexp : dist x q ^ 2 - dist x p ^ 2 = ‖q - p‖ ^ 2 - 2 * inner ℝ (x - p) (q - p) := by
    rw [dist_eq_norm, dist_eq_norm, show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real]; ring
  have hin : inner ℝ (x - p) (q - p) = ‖q - p‖ * inner ℝ (x - p) (uVec (angle2 (q - p))) := by
    conv_lhs => rw [eq_norm_smul_uVec_angle2 (q - p)]
    rw [real_inner_smul_right]
  rw [hd_eq]
  constructor
  · intro h
    have hsq : dist x q ^ 2 ≤ dist x p ^ 2 := by nlinarith only [h, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
    nlinarith only [hsq, hexp, hin, hd_pos]
  · intro h
    have hsq : dist x q ^ 2 ≤ dist x p ^ 2 := by nlinarith only [h, hexp, hin, hd_pos]
    nlinarith only [hsq, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]

/-- Strict half-space characterization of Voronoi bisectors. -/
private lemma dist_lt_iff_inner_angle2 {p q x : Plane} (hpq : p ≠ q) :
    dist x q < dist x p ↔ dist p q / 2 < inner ℝ (x - p) (uVec (angle2 (q - p))) := by
  have hd_pos : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  have hd_eq : dist p q = ‖q - p‖ := by rw [dist_comm, dist_eq_norm]
  have hexp : dist x q ^ 2 - dist x p ^ 2 = ‖q - p‖ ^ 2 - 2 * inner ℝ (x - p) (q - p) := by
    rw [dist_eq_norm, dist_eq_norm, show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real]; ring
  have hin : inner ℝ (x - p) (q - p) = ‖q - p‖ * inner ℝ (x - p) (uVec (angle2 (q - p))) := by
    conv_lhs => rw [eq_norm_smul_uVec_angle2 (q - p)]
    rw [real_inner_smul_right]
  rw [hd_eq]
  constructor
  · intro h
    have hsq : dist x q ^ 2 < dist x p ^ 2 := by nlinarith only [h, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
    nlinarith only [hsq, hexp, hin, hd_pos]
  · intro h
    have hsq : dist x q ^ 2 < dist x p ^ 2 := by nlinarith only [h, hexp, hin, hd_pos]
    nlinarith only [hsq, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]

/-- Linear half-angle upper bound for any closed (hence also open) circular cap in `B(p, 1/√3)`
at depth `d ∈ [1/2, 1/√3)`. -/
private lemma volume_cap_le_linear_halfAngle (p u : Plane) (hu : ‖u‖ = 1) {d : ℝ}
    (hd_lo : 1 / 2 ≤ d) (hd_hi : d < 1 / Real.sqrt 3) :
    let α := Real.arccos (d / (1 / Real.sqrt 3))
    0 < α ∧ α ≤ Real.pi / 6 ∧ (1 / Real.sqrt 3) * Real.cos α = d ∧
    volume ({x : Plane | dist x p < 1 / Real.sqrt 3 ∧ d ≤ inner ℝ (x - p) u}) ≤
      ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set R : ℝ := 1 / Real.sqrt 3
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hd_pos : 0 < d := by linarith
  set α : ℝ := Real.arccos (d / R)
  have hratio_lt1 : d / R < 1 := (div_lt_one hR_pos).2 hd_hi
  have hratio_ge : Real.sqrt 3 / 2 ≤ d / R := by
    have heq : d / R = d * Real.sqrt 3 := by dsimp [R]; field_simp [hrt3_pos.ne']
    rw [heq]; nlinarith only [hd_lo, hrt3_pos]
  have hα_pos : 0 < α := Real.arccos_pos.2 hratio_lt1
  have hα_le6 : α ≤ Real.pi / 6 := by
    have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 6) (by linarith [Real.pi_pos]), hcos6]
    exact Real.arccos_le_arccos hratio_ge
  have hcos_α : Real.cos α = d / R :=
    Real.cos_arccos (by linarith [div_pos hd_pos hR_pos]) hratio_lt1.le
  have hRcos : R * Real.cos α = d := by rw [hcos_α, mul_div_cancel₀ _ hR_pos.ne']
  have hsub_union : {x : Plane | dist x p < R ∧ d ≤ inner ℝ (x - p) u} ⊆
      {x : Plane | dist x p < R ∧ d < inner ℝ (x - p) u} ∪
      {x : Plane | inner ℝ (x - p) u = d} := fun x hx => by
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · exact Or.inl ⟨hx.1, hlt⟩
    · exact Or.inr heq.symm
  have hvol_le : volume ({x : Plane | dist x p < R ∧ d ≤ inner ℝ (x - p) u}) ≤
      ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α) := by
    calc volume ({x : Plane | dist x p < R ∧ d ≤ inner ℝ (x - p) u})
        ≤ volume ({x : Plane | dist x p < R ∧ d < inner ℝ (x - p) u} ∪
                  {x : Plane | inner ℝ (x - p) u = d}) := measure_mono hsub_union
      _ ≤ volume ({x : Plane | dist x p < R ∧ d < inner ℝ (x - p) u}) +
            volume ({x : Plane | inner ℝ (x - p) u = d}) := measure_union_le _ _
      _ = ENNReal.ofReal (R ^ 2 * (α - Real.sin α * (d / R))) := by
            rw [volume_affine_line_zero p u hu d, add_zero, volume_oriented_cap_plane p u hu hd_pos hd_hi]
      _ = ENNReal.ofReal ((1 / 3 : ℝ) * (α - Real.sin α * Real.cos α)) := by
            congr 1; rw [← hcos_α]; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]
      _ ≤ ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α) :=
            ENNReal.ofReal_le_ofReal (cap_area_le_linear hα_pos.le hα_le6)
  exact ⟨hα_pos, hα_le6, hRcos, hvol_le⟩

private lemma one_le_dist_of_isSeparated' {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q : Plane}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) : 1 ≤ dist p q := by
  have h : 1 ≤ edist p q := hsep hp hq hpq
  rw [edist_dist] at h
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (dist p q) := by simpa using h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h1

/-- **Interior Trimmed Voronoi Cell Lower Bound (`p ∈ A \ extremePts A`):**
For every unit-separated interior point `p ∈ A \ E`, `volume (W' p) ≥ ENNReal.ofReal (√3 / 2)`. -/
private lemma cell_volume_interior {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p : Plane} (hpA : p ∈ A) (hpE : p ∉ extremePts A) :
    ENNReal.ofReal (Real.sqrt 3 / 2) ≤
      volume ({x : Plane | dist x p < 1 / Real.sqrt 3 ∧
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ 1 / 2) ∧
        ∀ q ∈ A, q ≠ p → dist x p < dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ 1 / 2}
  set R : ℝ := 1 / Real.sqrt 3
  let Wp : Set Plane := {x : Plane | dist x p < R ∧ x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hpK : p ∈ K := by
    have : p ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hpA
    rwa [convexHull_extremePts A] at this
  have hp_sep_E : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v := fun v hvE hvp =>
    hdist p hpA v (extremePts_subset A hvE) hvp.symm
  have hJ_dist : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      1 ≤ dist p (P.v j) ∧ 1 ≤ dist p (P.v (cyclicNext hm0 j)) := fun j _ =>
    ⟨hdist p hpA (P.v j) (extremePts_subset A (P.v_mem j)) (fun h => hpE (h ▸ P.v_mem j)),
     hdist p hpA _ (extremePts_subset A (P.v_mem _)) (fun h => hpE (h ▸ P.v_mem _))⟩
  obtain ⟨Jmax, _, hJmax_h, hJmax_cov, hJmax_disj⟩ :=
    edge_caps_maximal_disjoint P hα_strict hα_wrap ht_edge hpK Finset.univ hJ_dist
      (fun _ _ _ _ _ _ _ _ _ _ _ => Finset.mem_univ _)
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  let Qact : Finset Plane := (A.erase p).filter fun q => dist p q < 2 * R
  let S : Finset (Plane ⊕ Fin m) := Qact.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Jmax.map ⟨Sum.inr, Sum.inr_injective⟩
  let φ : Plane ⊕ Fin m → ℝ := fun r => match r with
    | Sum.inl q => angle2 (q - p)
    | Sum.inr j => α j.castSucc
  let dcap : Plane ⊕ Fin m → ℝ := fun r => match r with
    | Sum.inl q => dist p q / 2
    | Sum.inr j => 1 / 2 + h j
  let αcap : Plane ⊕ Fin m → ℝ := fun r => Real.arccos (dcap r / R)
  have hdcap_bnd : ∀ r ∈ S, 1 / 2 ≤ dcap r ∧ dcap r < R := by
    intro r hr
    rcases Finset.mem_union.1 hr with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
      have hq_er := (Finset.mem_filter.1 hq).1
      have hq_lt := (Finset.mem_filter.1 hq).2
      have hq_ne : q ≠ p := (Finset.mem_erase.1 hq_er).1
      have hqA : q ∈ A := (Finset.mem_erase.1 hq_er).2
      have hd1 : 1 ≤ dist p q := hdist p hpA q hqA hq_ne.symm
      exact ⟨by dsimp [dcap]; linarith, by dsimp [dcap]; linarith⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
      have hh := hJmax_h j hj
      exact ⟨by dsimp [dcap, h]; linarith [hh.1], by dsimp [dcap, h, R]; linarith [hh.2]⟩
  have hα_props : ∀ r ∈ S, 0 < αcap r ∧ αcap r ≤ Real.pi / 6 ∧ R * Real.cos (αcap r) = dcap r ∧
      volume ({x : Plane | dist x p < R ∧ dcap r ≤ inner ℝ (x - p) (uVec (φ r))}) ≤
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap r) := fun r hr =>
    volume_cap_le_linear_halfAngle p (uVec (φ r)) (norm_uVec _) (hdcap_bnd r hr).1 (hdcap_bnd r hr).2
  -- Pairwise disjointness of open caps on `S`!
  have hS_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap r₁) < inner ℝ (x - p) (uVec (φ r₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap r₂) < inner ℝ (x - p) (uVec (φ r₂))} := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [(hα_props r₁ hr₁).2.2.1, (hα_props r₂ hr₂).2.2.1]
    have hK_out : ∀ j ∈ Jmax, ∀ x : Plane,
        dist x p < R → 1 / 2 + h j < inner ℝ (x - p) (uVec (α j.castSucc)) →
        ∀ y ∈ K, (1 / 2 : ℝ) < dist x y := by
      intro j _ x _ hxin y hyK
      have hLj : 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := dist_pos.2 fun heq =>
        cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
      have hsup : inner ℝ (y - P.v j) (uVec (α j.castSucc)) ≤ 0 := by
        have hs := P.support_nonneg j y hyK
        rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
        nlinarith only [hs, hLj]
      have hsub : x - y = (x - p) - (P.v j - p) - (y - P.v j) := by abel
      have hgt : (1 / 2 : ℝ) < inner ℝ (x - y) (uVec (α j.castSucc)) := by
        rw [hsub, inner_sub_left, inner_sub_left]; dsimp [h] at hxin; linarith
      have hcs := real_inner_le_norm (x - y) (uVec (α j.castSucc))
      rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
    rcases Finset.mem_union.1 hr₁ with h1 | h1 <;> rcases Finset.mem_union.1 hr₂ with h2 | h2
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1; have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hq12 : q₁ ≠ q₂ := fun heq => hne (by rw [heq])
      have hd := voronoi_caps_disjoint (hdist p hpA q₁ (Finset.mem_erase.1 hq₁_er).2 hq₁_ne)
        (hdist p hpA q₂ (Finset.mem_erase.1 hq₂_er).2 hq₂_ne)
        (hdist q₁ (Finset.mem_erase.1 hq₁_er).2 q₂ (Finset.mem_erase.1 hq₂_er).2 hq12)
      refine Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd
        ⟨hx1.1, ((dist_lt_iff_inner_angle2 hq₁_ne).2 hx1.2).le⟩
        ⟨hx2.1, ((dist_lt_iff_inner_angle2 hq₂_ne).2 hx2.2).le⟩
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₁A : q₁ ∈ A := (Finset.mem_erase.1 hq₁_er).2
      have hq₁K : q₁ ∈ K := by
        have : q₁ ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hq₁A
        rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 : dist x q₁ < dist x p := (dist_lt_iff_inner_angle2 hq₁_ne).2 hx1.2
      have hlt2 : dist x p < dist x q₁ :=
        parallelogram_cap_disjoint_outside (convex_convexHull ℝ _) hpK hq₁K
          (hdist p hpA q₁ hq₁A hq₁_ne) hx1.1 (hK_out j₂ hj₂ x hx2.1 hx2.2)
      linarith
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hq₂A : q₂ ∈ A := (Finset.mem_erase.1 hq₂_er).2
      have hq₂K : q₂ ∈ K := by
        have : q₂ ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hq₂A
        rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 : dist x q₂ < dist x p := (dist_lt_iff_inner_angle2 hq₂_ne).2 hx2.2
      have hlt2 : dist x p < dist x q₂ :=
        parallelogram_cap_disjoint_outside (convex_convexHull ℝ _) hpK hq₂K
          (hdist p hpA q₂ hq₂A hq₂_ne) hx1.1 (hK_out j₁ hj₁ x hx1.1 hx1.2)
      linarith
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      exact hJmax_disj j₁ hj₁ j₂ hj₂ (fun heq => hne (by rw [heq]))
  -- Sum of half-angles `∑ r ∈ S, αcap r ≤ π`!
  have hsum_α : ∑ r ∈ S, αcap r ≤ Real.pi :=
    sum_halfAngles_le_pi_of_disjoint S hR_pos φ αcap
      (fun r hr => (hα_props r hr).1) (fun r hr => (hα_props r hr).2.1) hS_disj
  -- Cover `Metric.ball p R ⊆ Wp ∪ ⋃ r ∈ S, CapClosed r`!
  let CapCl : Plane ⊕ Fin m → Set Plane := fun r =>
    {x : Plane | dist x p < R ∧ dcap r ≤ inner ℝ (x - p) (uVec (φ r))}
  have hball_cov : Metric.ball p R ⊆ Wp ∪ ⋃ r ∈ S, CapCl r := by
    intro x hx
    rw [Metric.mem_ball] at hx
    by_cases hxW : x ∈ Wp
    · exact Or.inl hxW
    · right
      by_cases hxQ : x ∈ Q
      · -- Some `q ∈ A \ {p}` has `dist x q ≤ dist x p`!
        have hex : ∃ q ∈ A, q ≠ p ∧ dist x q ≤ dist x p := by
          by_contra hall; push Not at hall
          exact hxW ⟨hx, hxQ, hall⟩
        obtain ⟨q, hqA, hqp, hxq⟩ := hex
        have hq_lt : dist p q < 2 * R := by
          have htri := dist_triangle p x q
          rw [dist_comm p x] at htri; linarith
        have hq_act : q ∈ Qact := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hqp, hqA⟩, hq_lt⟩
        have hrS : Sum.inl q ∈ S := Finset.mem_union_left _ (Finset.mem_map.2 ⟨q, hq_act, rfl⟩)
        exact Set.mem_biUnion hrS ⟨hx, (dist_le_iff_inner_angle2 hqp.symm).1 hxq⟩
      · -- `x ∉ Q` ⇒ `x ∈ K_j(p)` for some `j`, hence in `K_r(p)` for some `r ∈ Jmax`!
        have hx_out : ∀ y ∈ K, (1 / 2 : ℝ) < dist x y := by
          intro y hyK; by_contra hle; push Not at hle; exact hxQ ⟨y, hyK, hle⟩
        rcases mem_edge_cap_or_ext_cone_of_not_mem_Q P hα_step hα_wrap ht_edge
            hpK hp_sep_E hx hx_out with ⟨j, hj⟩ | ⟨i, hpi, _, _⟩
        · have hmem := hJmax_cov j (Finset.mem_univ j) ⟨hx, hj⟩
          simp only [Set.mem_iUnion] at hmem
          obtain ⟨r, hrJ, hxr⟩ := hmem
          have hrS : Sum.inr r ∈ S := Finset.mem_union_right _ (Finset.mem_map.2 ⟨r, hrJ, rfl⟩)
          exact Set.mem_biUnion hrS ⟨hxr.1, hxr.2.le⟩
        · exfalso; exact hpE (hpi ▸ P.v_mem _)
  -- Compare volumes via `measure_union_le` + `measure_biUnion_finset_le`!
  have hc_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [hrt3_sq]; norm_num
    have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hsq, hrt3_pos]
    exact div_nonneg (by linarith) Real.pi_pos.le
  have hbad_le : volume (⋃ r ∈ S, CapCl r) ≤ ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
    calc volume (⋃ r ∈ S, CapCl r)
        ≤ ∑ r ∈ S, volume (CapCl r) := measure_biUnion_finset_le S CapCl
      _ ≤ ∑ r ∈ S, ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap r) :=
          Finset.sum_le_sum fun r hr => (hα_props r hr).2.2.2
      _ = ENNReal.ofReal (∑ r ∈ S, ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap r) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r hr => mul_nonneg hc_nn (hα_props r hr).1.le)]
      _ ≤ ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have h1 := mul_le_mul_of_nonneg_left hsum_α hc_nn
          rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1
  have hball_vol : volume (Metric.ball p R) = ENNReal.ofReal (Real.pi / 3) := by
    rw [volume_ball_plane p hR_pos.le]; congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
  have hWp_fin : volume Wp ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := p) (r := R)).ne
      (measure_mono fun x hx => by rw [Metric.mem_ball]; exact hx.1)
  have hineq : ENNReal.ofReal (Real.pi / 3) ≤ volume Wp + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
    calc ENNReal.ofReal (Real.pi / 3) = volume (Metric.ball p R) := hball_vol.symm
      _ ≤ volume (Wp ∪ ⋃ r ∈ S, CapCl r) := measure_mono hball_cov
      _ ≤ volume Wp + volume (⋃ r ∈ S, CapCl r) := measure_union_le _ _
      _ ≤ volume Wp + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := add_le_add le_rfl hbad_le
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hWp_fin, ENNReal.ofReal_ne_top⟩) hineq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hWp_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by
      have hpi3 := Real.pi_gt_three
      have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
      linarith)] at htr
  change ENNReal.ofReal (Real.sqrt 3 / 2) ≤ volume Wp
  rw [← ENNReal.ofReal_toReal hWp_fin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Extreme-Vertex Trimmed Voronoi Cell Lower Bound (`p = P.v (cyclicNext i) ∈ extremePts A`):**
With exterior turning angle `β_i = α i.succ - α i.castSucc ∈ (0, π)`,
`volume (W' (P.v (cyclicNext i))) ≥ β_i/8 + (2π - β_i)/6 - (π/3 - √3/2)/6 - ((π/3 - √3/2)/(2π)) * (4π/3 - β_i)`. -/
private lemma cell_volume_extreme {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    (i : Fin m) :
    let hm0 : 0 < m := by have := P.hm; omega
    let p := P.v (cyclicNext hm0 i)
    let β := α i.succ - α i.castSucc
    ENNReal.ofReal (β / 8 + (2 * Real.pi - β) / 6 - (Real.pi / 3 - Real.sqrt 3 / 2) / 6 -
        ((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) ≤
      volume ({x : Plane | dist x p < 1 / Real.sqrt 3 ∧
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ 1 / 2) ∧
        ∀ q ∈ A, q ≠ p → dist x p < dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ 1 / 2}
  set R : ℝ := 1 / Real.sqrt 3
  set i' : Fin m := cyclicNext hm0 i
  set p : Plane := P.v i'
  set α₁ : ℝ := α i.castSucc
  set α₂ : ℝ := α i.succ
  set β : ℝ := α₂ - α₁
  let Wp : Set Plane := {x : Plane | dist x p < R ∧ x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hR_gt_half : (1 / 2 : ℝ) < R := by
    have hlt : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
    dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
  have hβ_pos : 0 < β := sub_pos.2 (hα_strict (Fin.castSucc_lt_succ (i := i)))
  have hβ_lt : β < Real.pi := hα_step i
  have hpE : p ∈ E := P.v_mem i'
  have hpA : p ∈ A := extremePts_subset A hpE
  have hpK : p ∈ K := subset_convexHull ℝ _ hpE
  have hp_sep_E : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v := fun v hvE hvp =>
    hdist p hpA v (extremePts_subset A hvE) hvp.symm
  -- Helper: outgoing edge `i'` has tangent `tVec α₂` and outward normal `uVec α₂`.
  have ht_next : P.v (cyclicNext hm0 i') - p = dist p (P.v (cyclicNext hm0 i')) • tVec α₂ := by
    by_cases hi : i.1 + 1 < m
    · have hidx : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hi])
      dsimp [p, α₂]; rw [← hidx]; exact ht_edge i'
    · have him : i.1 + 1 = m := by omega
      have hidx1 : i' = ⟨0, hm0⟩ := Fin.ext (by simp [i', cyclicNext, him])
      have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
      dsimp [p, α₂]; rw [hidx1, hidx2, hα_wrap, tVec_add_two_pi]; exact ht_edge ⟨0, hm0⟩
  have huVec_i' : uVec (α i'.castSucc) = uVec α₂ := by
    by_cases hi : i.1 + 1 < m
    · have hidx : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hi])
      rw [hidx]
    · have him : i.1 + 1 = m := by omega
      have hidx1 : i' = ⟨0, hm0⟩ := Fin.ext (by simp [i', cyclicNext, him])
      have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
      have h0cast : (⟨0, hm0⟩ : Fin m).castSucc = 0 := Fin.ext rfl
      dsimp [α₂]; rw [hidx1, hidx2, hα_wrap, uVec_add_two_pi', h0cast]
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K → inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  have hh_i : h i = 0 := by
    have hsub : P.v i - p = -(dist (P.v i) p • tVec α₁) := by
      have := ht_edge i; dsimp [p, α₁] at *; rw [← this]; abel
    dsimp [h]; rw [hsub, inner_neg_left, real_inner_smul_left, inner_tVec_uVec, sub_self, Real.sin_zero]; ring
  have hh_i' : h i' = 0 := by dsimp [h, p]; rw [sub_self, inner_zero_left]
  -- Part 1: Open exterior sector `C_ext_half` of radius `1/2` sits strictly inside `Wp`!
  set C_ext_half : Set Plane := {x : Plane | dist x p < 1 / 2 ∧
      0 < inner ℝ (x - p) (tVec α₁) ∧ inner ℝ (x - p) (tVec α₂) < 0}
  set C_ext_cl : Set Plane := {x : Plane | dist x p ≤ R ∧
      0 ≤ inner ℝ (x - p) (tVec α₁) ∧ inner ℝ (x - p) (tVec α₂) ≤ 0}
  have hC_half_sub : C_ext_half ⊆ Wp := by
    intro x ⟨hx12, _, _⟩
    refine ⟨lt_trans hx12 hR_gt_half, ⟨p, hpK, hx12.le⟩, fun q hqA hqp => ?_⟩
    have h1 : 1 ≤ dist p q := hdist p hpA q hqA hqp.symm
    have htri := dist_triangle p x q; rw [dist_comm p x] at htri; linarith
  have hC_half_open : IsOpen C_ext_half := by
    have heq : C_ext_half = {x : Plane | dist x p < 1 / 2} ∩
        ({x : Plane | 0 < inner ℝ (x - p) (tVec α₁)} ∩
          {x : Plane | inner ℝ (x - p) (tVec α₂) < 0}) := rfl
    rw [heq]
    exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)).inter
        (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const))
  have hC_half_vol : volume C_ext_half = ENNReal.ofReal (β / 8) := by
    rw [volume_open_sector_plane p (by norm_num) (sub_pos.1 hβ_pos) hβ_lt]; congr 1; dsimp [β]; ring
  have hC_cl_vol : volume C_ext_cl ≤ ENNReal.ofReal (β / 6) := by
    calc volume C_ext_cl ≤ ENNReal.ofReal (R ^ 2 * β / 2) :=
          volume_closed_sector_le p hR_pos (sub_pos.1 hβ_pos) hβ_lt
      _ = ENNReal.ofReal (β / 6) := by congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
  set S_i : Set Plane := Metric.ball p R \ C_ext_cl
  set Wp_int : Set Plane := Wp \ C_ext_cl
  have hdisj_half_int : Disjoint Wp_int C_ext_half :=
    Set.disjoint_left.2 fun x hx1 hx2 => hx1.2 ⟨(lt_trans hx2.1 hR_gt_half).le, hx2.2.1.le, hx2.2.2.le⟩
  have hWp_split : volume Wp_int + ENNReal.ofReal (β / 8) ≤ volume Wp := by
    rw [← hC_half_vol, ← measure_union hdisj_half_int hC_half_open.measurableSet]
    exact measure_mono (Set.union_subset Set.sdiff_subset hC_half_sub)
  have hSi_vol : ENNReal.ofReal ((2 * Real.pi - β) / 6) ≤ volume S_i := by
    have hball_sub : Metric.ball p R ⊆ S_i ∪ C_ext_cl := fun x hx => by
      by_cases hC : x ∈ C_ext_cl
      · exact Or.inr hC
      · exact Or.inl ⟨hx, hC⟩
    have hball_vol : volume (Metric.ball p R) = ENNReal.ofReal (Real.pi / 3) := by
      rw [volume_ball_plane p hR_pos.le]; congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
    have hSi_fin : volume S_i ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := p) (r := R)).ne
        (measure_mono Set.sdiff_subset)
    have hineq : ENNReal.ofReal (Real.pi / 3) ≤ volume S_i + ENNReal.ofReal (β / 6) := by
      calc ENNReal.ofReal (Real.pi / 3) = volume (Metric.ball p R) := hball_vol.symm
        _ ≤ volume (S_i ∪ C_ext_cl) := measure_mono hball_sub
        _ ≤ volume S_i + volume C_ext_cl := measure_union_le _ _
        _ ≤ volume S_i + ENNReal.ofReal (β / 6) := add_le_add le_rfl hC_cl_vol
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hSi_fin, ENNReal.ofReal_ne_top⟩) hineq
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hSi_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at htr
    rw [← ENNReal.ofReal_toReal hSi_fin]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Part 2: Two `30°` incident half-caps `H_minus` and `H_plus` absorb `(K_i ∪ K_{i'}) ∩ S_i`!
  set H_minus : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) (uVec α₁) ∧
      0 < inner ℝ (x - p) (-tVec α₁)}
  set H_plus : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) (uVec α₂) ∧
      0 < inner ℝ (x - p) (tVec α₂)}
  have hH_vol_eq : volume H_minus = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) ∧
      volume H_plus = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) := by
    have harc : Real.arccos ((1 / 2 : ℝ) / R) = Real.pi / 6 := by
      have heq : (1 / 2 : ℝ) / R = Real.sqrt 3 / 2 := by dsimp [R]; field_simp [hrt3_pos.ne']
      rw [heq, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hval : (R ^ 2 * (Real.arccos ((1 / 2 : ℝ) / R) - Real.sin (Real.arccos ((1 / 2 : ℝ) / R)) * ((1 / 2 : ℝ) / R))) / 2 =
        (Real.pi / 3 - Real.sqrt 3 / 2) / 12 := by
      rw [harc, Real.sin_pi_div_six]
      have heq : (1 / 2 : ℝ) / R = Real.sqrt 3 / 2 := by dsimp [R]; field_simp [hrt3_pos.ne']
      rw [heq]; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
    have horth1 : inner ℝ (uVec α₁) (-tVec α₁) = 0 := by
      rw [inner_neg_right, real_inner_comm, inner_tVec_uVec, sub_self, Real.sin_zero, neg_zero]
    have horth2 : inner ℝ (uVec α₂) (tVec α₂) = 0 := by
      rw [real_inner_comm, inner_tVec_uVec, sub_self, Real.sin_zero]
    constructor
    · rw [volume_oriented_halfCap_plane p (uVec α₁) (-tVec α₁) (norm_uVec _) (by rw [norm_neg, norm_tVec])
        horth1 (by norm_num) hR_gt_half, hval]
    · rw [volume_oriented_halfCap_plane p (uVec α₂) (tVec α₂) (norm_uVec _) (norm_tVec _)
        horth2 (by norm_num) hR_gt_half, hval]
  -- Algebraic 1-line absorption of `K_i ∩ S_i` and `K_{i'} ∩ S_i` into `H_minus ∪ H_plus`!
  have hinc_absorb : ∀ x ∈ S_i,
      (1 / 2 < inner ℝ (x - p) (uVec α₁) ∨ 1 / 2 < inner ℝ (x - p) (uVec α₂)) →
      x ∈ H_minus ∪ H_plus := by
    intro x ⟨hxR, hx_notC⟩ hinc
    rw [Metric.mem_ball] at hxR
    have hnot_wedge : inner ℝ (x - p) (tVec α₁) < 0 ∨ 0 < inner ℝ (x - p) (tVec α₂) := by
      by_contra hboth; push Not at hboth
      exact hx_notC ⟨hxR.le, hboth.1, hboth.2⟩
    have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
    have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
    have hsc : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
    set u₁ := inner ℝ (x - p) (uVec α₁)
    set t₁ := inner ℝ (x - p) (tVec α₁)
    set u₂ := inner ℝ (x - p) (uVec α₂)
    set t₂ := inner ℝ (x - p) (tVec α₂)
    have hrot_u2 : u₂ = u₁ * Real.cos β + t₁ * Real.sin β := by
      dsimp [u₂, u₁, t₁]
      rw [show α₂ = α₁ + β by dsimp [β]; ring, uVec_add_eq, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]; ring
    have hrot_t2 : t₂ = -u₁ * Real.sin β + t₁ * Real.cos β := by
      dsimp [t₂, u₁, t₁]
      have ht_add : tVec (α₁ + β) = -(Real.sin β • uVec α₁) + Real.cos β • tVec α₁ := by
        apply plane_ext
        · simp only [uVec, tVec, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]; rw [Real.sin_add]; ring
        · simp only [uVec, tVec, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]; rw [Real.cos_add]; ring
      rw [show α₂ = α₁ + β by dsimp [β]; ring, ht_add, inner_add_right, inner_neg_right,
        real_inner_smul_right, real_inner_smul_right]; ring
    have hrot_u1 : u₁ = u₂ * Real.cos β - t₂ * Real.sin β := by
      dsimp [u₁, u₂, t₂]
      rw [show α₁ = α₂ - β by dsimp [β]; ring, uVec_sub_eq, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right]; ring
    have hrot_t1 : t₁ = u₂ * Real.sin β + t₂ * Real.cos β := by
      dsimp [t₁, u₂, t₂]
      have ht_sub : tVec (α₂ - β) = Real.sin β • uVec α₂ + Real.cos β • tVec α₂ := by
        apply plane_ext
        · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]; rw [Real.sin_sub]; ring
        · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]; rw [Real.cos_sub]; ring
      rw [show α₁ = α₂ - β by dsimp [β]; ring, ht_sub, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]; ring
    rcases hinc with hu1 | hu2
    · by_cases ht1_neg : t₁ < 0
      · left; refine ⟨hxR, hu1, ?_⟩; rw [inner_neg_right]; linarith
      · push Not at ht1_neg
        have ht2_pos : 0 < t₂ := hnot_wedge.resolve_left (not_lt.2 ht1_neg)
        have hcos_pos : 0 < Real.cos β := by
          by_contra hle; push Not at hle; nlinarith only [hrot_t2, ht2_pos, hu1, ht1_neg, hsinβ, hle]
        have hu2_gt : 1 / 2 < u₂ := by
          have hid : u₂ * Real.cos β - u₁ = t₂ * Real.sin β := by
            rw [hrot_u2, hrot_t2]; linear_combination u₁ * hsc
          have h1 : u₁ < u₂ * Real.cos β := by nlinarith only [hid, ht2_pos, hsinβ]
          nlinarith only [h1, hu1, hcos_pos, hcos_le1]
        exact Or.inr ⟨hxR, hu2_gt, ht2_pos⟩
    · by_cases ht2_pos : 0 < t₂
      · exact Or.inr ⟨hxR, hu2, ht2_pos⟩
      · push Not at ht2_pos
        have ht1_neg : t₁ < 0 := hnot_wedge.resolve_right (not_lt.2 ht2_pos)
        have hcos_pos : 0 < Real.cos β := by
          by_contra hle; push Not at hle; nlinarith only [hrot_t1, ht1_neg, hu2, ht2_pos, hsinβ, hle]
        have hu1_gt : 1 / 2 < u₁ := by
          have hid : u₁ * Real.cos β - u₂ = -t₁ * Real.sin β := by
            rw [hrot_u1, hrot_t1]; linear_combination u₂ * hsc
          have h1 : u₂ < u₁ * Real.cos β := by nlinarith only [hid, ht1_neg, hsinβ]
          nlinarith only [h1, hu2, hcos_pos, hcos_le1]
        left; refine ⟨hxR, hu1_gt, ?_⟩; rw [inner_neg_right]; linarith
  -- Part 3: Shifted edge angles `αS j ∈ (α₂, α₁ + 2 π)` for `j ∉ {i, i'}` & flank absorption into `K_i ∪ K_{i'}`!
  let αS : Fin m → ℝ := fun j => if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi
  have hαS_uVec : ∀ j : Fin m, uVec (αS j) = uVec (α j.castSucc) := fun j => by
    dsimp [αS]; split_ifs
    · rfl
    · exact uVec_add_two_pi' _
  have hαS_range : ∀ j : Fin m, j ≠ i → j ≠ i' → α₂ < αS j ∧ αS j < α₁ + 2 * Real.pi := by
    intro j hji hji'
    dsimp [αS, α₁, α₂]
    by_cases hlt : i.1 < j.1
    · simp only [hlt, ↓reduceIte]
      have hge : i.1 + 1 < j.1 := by
        have hne_val : j.1 ≠ i.1 + 1 := fun heq => hji' (Fin.ext (by
          simp [i', cyclicNext, heq.symm, Nat.mod_eq_of_lt j.2]))
        omega
      have h1 : α i.succ < α j.castSucc :=
        hα_strict (Fin.mk_lt_mk.2 (show i.succ.1 < j.castSucc.1 by simp; omega))
      have h2 : α j.castSucc < α (Fin.last m) := hα_strict (Fin.castSucc_lt_last j)
      have h3 : α 0 ≤ α i.castSucc := hα_strict.monotone (Fin.zero_le _)
      exact ⟨h1, by linarith [hα_wrap]⟩
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.1 < i.1 := lt_of_le_of_ne (by omega) (fun heq => hji (Fin.ext heq))
      have h2 : α j.castSucc < α i.castSucc := hα_strict (Fin.mk_lt_mk.2 hlt')
      have h1 : α i.succ < α j.castSucc + 2 * Real.pi := by
        by_cases hlast : i.1 + 1 = m
        · have hi'_0 : i' = ⟨0, hm0⟩ := Fin.ext (by simp [i', cyclicNext, hlast])
          have hj_pos : 0 < j.1 := by
            by_contra h0; exact hji' (Fin.ext (by rw [hi'_0]; simp; omega))
          have hsu : i.succ = Fin.last m := Fin.ext (by simp [hlast])
          have h0j : α 0 < α j.castSucc := hα_strict (Fin.mk_lt_mk.2 hj_pos)
          rw [hsu, hα_wrap]; linarith
        · have hlt_last : α i.succ < α (Fin.last m) :=
            hα_strict (Fin.mk_lt_mk.2 (show i.succ.1 < (Fin.last m).1 by simp [Fin.last]; omega))
          have h0j : α 0 ≤ α j.castSucc := hα_strict.monotone (Fin.zero_le _)
          linarith [hα_wrap]
      exact ⟨h1, by linarith⟩
  let Jmid : Finset (Fin m) := Finset.univ.filter fun j =>
    j ≠ i ∧ j ≠ i' ∧ α₂ + Real.pi / 2 < αS j ∧ αS j < α₁ + 3 * Real.pi / 2
  have hflank_absorb : ∀ j : Fin m, j ≠ i → j ≠ i' → j ∉ Jmid →
      ∀ x : Plane, dist x p < R → 1 / 2 + h j < inner ℝ (x - p) (uVec (α j.castSucc)) →
      1 / 2 < inner ℝ (x - p) (uVec α₁) ∨ 1 / 2 < inner ℝ (x - p) (uVec α₂) := by
    intro j hji hji' hj_not x hxR hxin
    have hr := hαS_range j hji hji'
    have hor : αS j ≤ α₂ + Real.pi / 2 ∨ α₁ + 3 * Real.pi / 2 ≤ αS j := by
      by_contra hboth; push Not at hboth
      exact hj_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hji', hboth.1, hboth.2⟩)
    rcases hor with hleft | hright
    · -- `0 < φ := αS j - α₂ ≤ π / 2`: use `v_{i+2} := P.v (cyclicNext i')` with `1 ≤ L_{i'}`!
      right
      set φ : ℝ := αS j - α₂
      have hφ_pos : 0 < φ := sub_pos.2 hr.1
      have hφ_le : φ ≤ Real.pi / 2 := by dsimp [φ]; linarith
      set v₂ : Plane := P.v (cyclicNext hm0 i')
      have hL2 : 1 ≤ dist p v₂ := hp_sep_E v₂ (P.v_mem _) (fun heq =>
        cyclicNext_ne_self (by omega) i' (P.v_inj heq))
      have hL2_gt : 1 / Real.sqrt 3 < dist p v₂ := by
        have hlt : 1 / Real.sqrt 3 < 1 := by
          rw [div_lt_one hrt3_pos]; nlinarith only [hrt3_sq, hrt3_pos]
        linarith
      have hhj_ge : 0 * Real.cos φ + dist p v₂ * Real.sin φ ≤ h j := by
        have hs := hsup_K j v₂ (subset_convexHull ℝ _ (P.v_mem _))
        have hsub : v₂ - P.v j = (v₂ - p) - (P.v j - p) := by abel
        rw [hsub, inner_sub_left] at hs
        have hin : inner ℝ (v₂ - p) (uVec (α j.castSucc)) = dist p v₂ * Real.sin φ := by
          rw [ht_next, real_inner_smul_left, ← hαS_uVec j, inner_tVec_uVec]
        dsimp [h]; linarith
      have hc := edge_cap_subset_ccw (p := p) (θ := α₂) hφ_pos hφ_le hL2_gt hhj_ge
      have hx' : x ∈ {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h j < inner ℝ (x - p) (uVec (α₂ + φ))} := by
        have heq : α₂ + φ = αS j := by dsimp [φ]; ring
        rw [heq, hαS_uVec j]; exact ⟨hxR, hxin⟩
      have hres := (hc hx').2; linarith
    · -- `0 < ψ := α₁ + 2 π - αS j ≤ π / 2`: use `v_i := P.v i` with `1 ≤ L_i`!
      left
      set ψ : ℝ := α₁ + 2 * Real.pi - αS j
      have hψ_pos : 0 < ψ := by dsimp [ψ]; linarith [hr.2]
      have hψ_le : ψ ≤ Real.pi / 2 := by dsimp [ψ]; linarith
      have hL1 : 1 ≤ dist (P.v i) p := by
        rw [dist_comm]; exact hp_sep_E (P.v i) (P.v_mem i) (fun heq =>
          cyclicNext_ne_self (by omega) i (P.v_inj heq.symm))
      have hL1_gt : 1 / Real.sqrt 3 < dist (P.v i) p := by
        have hlt : 1 / Real.sqrt 3 < 1 := by
          rw [div_lt_one hrt3_pos]; nlinarith only [hrt3_sq, hrt3_pos]
        linarith
      have hhj_ge : 0 * Real.cos ψ + dist (P.v i) p * Real.sin ψ ≤ h j := by
        have hs := hsup_K j (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
        have hsub : P.v i - P.v j = (P.v i - p) - (P.v j - p) := by abel
        rw [hsub, inner_sub_left] at hs
        have hpi_vec : P.v i - p = -(dist (P.v i) p • tVec α₁) := by
          have := ht_edge i; dsimp [p, α₁] at *; rw [← this]; abel
        have hin : inner ℝ (P.v i - p) (uVec (α j.castSucc)) = dist (P.v i) p * Real.sin ψ := by
          rw [hpi_vec, inner_neg_left, real_inner_smul_left, ← hαS_uVec j, inner_tVec_uVec]
          have hsin : -Real.sin (αS j - α₁) = Real.sin ψ := by
            dsimp [ψ]
            rw [show α₁ + 2 * Real.pi - αS j = 2 * Real.pi - (αS j - α₁) by ring, Real.sin_two_pi_sub]
          rw [← hsin]; ring
        dsimp [h]; linarith
      have hc := edge_cap_subset_cw (p := p) (θ := α₁) hψ_pos hψ_le hL1_gt hhj_ge
      have hx' : x ∈ {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ 1 / 2 + h j < inner ℝ (x - p) (uVec (α₁ - ψ))} := by
        have heq : α₁ - ψ = αS j + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [ψ]; push_cast; ring
        rw [heq, uVec_add_int_two_pi, hαS_uVec j]; exact ⟨hxR, hxin⟩
      have hres := (hc hx').2; linarith
  -- Part 4: Apply `edge_caps_maximal_disjoint` to `Jmid`!
  have hJmid_dist : ∀ j ∈ Jmid, 1 ≤ dist p (P.v j) ∧ 1 ≤ dist p (P.v (cyclicNext hm0 j)) := by
    intro j hj
    have hjf := (Finset.mem_filter.1 hj).2
    have h1 : P.v j ≠ p := fun heq => hjf.2.1 (P.v_inj heq)
    have h2 : P.v (cyclicNext hm0 j) ≠ p := fun heq => hjf.1 (cyclicNext_inj hm0 (P.v_inj heq))
    exact ⟨hp_sep_E _ (P.v_mem _) h1, hp_sep_E _ (P.v_mem _) h2⟩
  have hJmid_closed : ∀ j₁ ∈ Jmid, ∀ j₂ ∈ Jmid, ∀ s : ℕ,
      let walk : ℕ → Fin m := fun t => ⟨(j₁.1 + t) % m, Nat.mod_lt _ hm0⟩
      let αwalk : ℕ → ℝ := fun t =>
        if hlt : j₁.1 + t < m then α ⟨j₁.1 + t, by omega⟩
        else α (walk t).castSucc + 2 * Real.pi
      0 < s → s < m → walk s = j₂ → αwalk s - αwalk 0 < Real.pi / 2 →
      ∀ t : ℕ, t ≤ s → walk t ∈ Jmid := by
    intro j₁ hj₁ j₂ hj₂ s walk αwalk hs_pos hs_lt hws hang t ht
    have h1f := (Finset.mem_filter.1 hj₁).2
    have h2f := (Finset.mem_filter.1 hj₂).2
    -- Note: for `j ∈ Jmid`, `αS j ∈ (α₂ + π/2, α₁ + 3π/2)`, an interval of width `π - β < π`.
    -- Show `walk t` strictly stays in the cyclic arc from `j₁` to `j₂` without ever hitting `i` or `i'`!
    -- Specifically, `αwalk u` is `αS (walk u)` (plus an integer multiple of `2π` that is constant on `[0, s]`!).
    have hαw_0 : αwalk 0 = α j₁.castSucc := by simp only [αwalk, add_zero, j₁.2, ↓reduceDIte]; rfl
    have hαw_step : ∀ u : ℕ, u < s → 0 < αwalk (u + 1) - αwalk u := fun u hu => by
      dsimp only [αwalk, walk]
      have hu1 : j₁.1 + u < 2 * m := by omega
      have hu2 : j₁.1 + (u + 1) < 2 * m := by omega
      split_ifs with ha hb hb
      · exact sub_pos.2 (hα_strict (Fin.mk_lt_mk.2 (by omega)))
      · omega
      · have hmod : (j₁.1 + (u + 1)) % m = 0 := by
          rw [show j₁.1 + (u + 1) = m by omega, Nat.mod_self]
        have hlt_last : α ⟨j₁.1 + u, by omega⟩ < α (Fin.last m) :=
          hα_strict (Fin.mk_lt_mk.2 (show j₁.1 + u < (Fin.last m).1 by simp [Fin.last]; omega))
        have h0_eq : (⟨(j₁.1 + (u + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc = 0 := Fin.ext (by simp [hmod])
        rw [h0_eq]; linarith [hα_wrap]
      · have hmod1 : (j₁.1 + u) % m = j₁.1 + u - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (j₁.1 + (u + 1)) % m = j₁.1 + u - m + 1 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hlt' : (⟨(j₁.1 + u) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc <
            (⟨(j₁.1 + (u + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m).castSucc :=
          Fin.mk_lt_mk.2 (by simp [hmod1, hmod2])
        linarith [hα_strict hlt']
    have hαw_mono : ∀ a b : ℕ, a ≤ b → b ≤ s → αwalk a ≤ αwalk b := by
      intro a b hab hbs
      induction b with
      | zero => rw [show a = 0 by omega]
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega) (by omega)).trans (by linarith [hαw_step b (by omega)])
    -- Shift `c := αS j₁ - αwalk 0 ∈ {0, 2π}`: then `αwalk t + c ∈ [αS j₁, αS j₁ + π/2)`!
    set c : ℝ := αS j₁ - αwalk 0
    have hc_cases : c = 0 ∨ c = 2 * Real.pi := by
      dsimp [c, αS]; rw [hαw_0]; split_ifs <;> [left; right] <;> ring
    have hshift_lo : αS j₁ ≤ αwalk t + c := by
      have := hαw_mono 0 t (Nat.zero_le t) ht; dsimp [c]; linarith
    have hshift_hi : αwalk t + c < αS j₁ + Real.pi / 2 := by
      have := hαw_mono t s ht le_rfl; dsimp [c]; linarith
    -- Also `αwalk s + c = αS j₂` (because `αwalk s + c ≡ αS j₂ (mod 2π)` and both lie in `(α₂ + π/2, α₁ + 2π)`)!
    have hmod_eq : ∀ u : ℕ, u ≤ s → ∃ k : ℤ, αwalk u + c = αS (walk u) + (k : ℝ) * (2 * Real.pi) := by
      intro u _
      have h1 : ∃ k₁ : ℤ, αwalk u = α (walk u).castSucc + (k₁ : ℝ) * (2 * Real.pi) := by
        dsimp only [αwalk, walk]
        split_ifs with hlt
        · refine ⟨0, ?_⟩; simp only [Int.cast_zero, zero_mul, add_zero]
          congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
        · exact ⟨1, by simp⟩
      have h2 : ∃ k₂ : ℤ, αS (walk u) = α (walk u).castSucc + (k₂ : ℝ) * (2 * Real.pi) := by
        dsimp [αS]; split_ifs
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
      rcases hc_cases with hc0 | hc2
      · exact ⟨k₁ - k₂, by rw [hk₁, hk₂, hc0]; push_cast; ring⟩
      · exact ⟨k₁ + 1 - k₂, by rw [hk₁, hk₂, hc2]; push_cast; ring⟩
    -- Prove `αwalk s + c = αS j₂`!
    have hwalk_s_eq : αwalk s + c = αS j₂ := by
      obtain ⟨k, hk⟩ := hmod_eq s le_rfl
      rw [hws] at hk
      have hlo : α₂ + Real.pi / 2 < αwalk s + c := by
        have := hαw_mono 0 s (Nat.zero_le s) le_rfl; dsimp [c]; linarith [h1f.2.2.1]
      have hhi : αwalk s + c < α₁ + 2 * Real.pi := by
        dsimp [c]; linarith [hang, h1f.2.2.2]
      have hk_lo : -1 < (k : ℝ) := by
        have h2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          dsimp [β] at hβ_pos; linarith [hk, hlo, h2f.2.2.2, hβ_pos, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hk_hi : (k : ℝ) < 1 := by
        have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
          dsimp [β] at hβ_lt; linarith [hk, hhi, h2f.2.2.1, hβ_lt, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lo
        have h2 : k < 1 := by exact_mod_cast hk_hi
        omega
      rw [hk, hk0]; simp
    have hshift_hi2 : αwalk t + c ≤ αS j₂ := by
      have := hαw_mono t s ht le_rfl; linarith
    -- Therefore `αwalk t + c ∈ (α₂ + π/2, α₁ + 3π/2)`!
    -- Check `walk t ≠ i`, `walk t ≠ i'`, and `αS (walk t) = αwalk t + c`!
    obtain ⟨kt, hkt⟩ := hmod_eq t ht
    have hkt_lo : α₂ + Real.pi / 2 < αwalk t + c := by linarith [h1f.2.2.1]
    have hkt_hi : αwalk t + c < α₁ + 3 * Real.pi / 2 := by linarith [h2f.2.2.2]
    have hwt_ne_i : walk t ≠ i := by
      intro heq
      rw [heq] at hkt
      have hαSi : αS i = α₁ + 2 * Real.pi := by dsimp [αS, α₁]; simp
      rw [hαSi] at hkt
      have hk_gt : -1 < (kt : ℝ) := by
        have h2 : -(2 * Real.pi) < (kt : ℝ) * (2 * Real.pi) := by
          dsimp [β] at hβ_pos; linarith [hkt, hkt_lo, hβ_pos, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hk_lt : (kt : ℝ) < 0 := by
        have h2 : (kt : ℝ) * (2 * Real.pi) < 0 := by linarith [hkt, hkt_hi, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have h1 : (-1 : ℤ) < kt := by exact_mod_cast hk_gt
      have h2 : kt < 0 := by exact_mod_cast hk_lt
      omega
    have hwt_ne_i' : walk t ≠ i' := by
      intro heq
      rw [heq] at hkt
      have hαSi' : αS i' = α₂ := by
        dsimp [αS, α₂]
        by_cases hi : i.1 + 1 < m
        · have hlt' : i.1 < i'.1 := by simp [i', cyclicNext, Nat.mod_eq_of_lt hi]
          simp only [hlt', ↓reduceIte]; congr 1; apply Fin.ext; simp [i', cyclicNext, Nat.mod_eq_of_lt hi]
        · have him : i.1 + 1 = m := by omega
          have hi'0 : i' = ⟨0, hm0⟩ := Fin.ext (by simp [i', cyclicNext, him])
          rw [hi'0]
          have hnot' : ¬ (i.1 < (⟨0, hm0⟩ : Fin m).1) := by simp
          simp only [hnot', ↓reduceIte]
          have hsu : i.succ = Fin.last m := Fin.ext (by simp [him])
          rw [hsu, hα_wrap]; rfl
      rw [hαSi'] at hkt
      have hk_gt : 0 < (kt : ℝ) := by
        have h2 : 0 < (kt : ℝ) * (2 * Real.pi) := by linarith [hkt, hkt_lo, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hk_lt : (kt : ℝ) < 1 := by
        have h2 : (kt : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
          dsimp [β] at hβ_pos; linarith [hkt, hkt_hi, hβ_pos, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have h1 : (0 : ℤ) < kt := by exact_mod_cast hk_gt
      have h2 : kt < 1 := by exact_mod_cast hk_lt
      omega
    have hwt_rng := hαS_range (walk t) hwt_ne_i hwt_ne_i'
    have hkt0 : kt = 0 := by
      have hk_gt : -1 < (kt : ℝ) := by
        have h2 : -(2 * Real.pi) < (kt : ℝ) * (2 * Real.pi) := by
          dsimp [β] at hβ_pos; linarith [hkt, hkt_lo, hwt_rng.2, hβ_pos, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have hk_lt : (kt : ℝ) < 1 := by
        have h2 : (kt : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
          dsimp [β] at hβ_lt; linarith [hkt, hkt_hi, hwt_rng.1, hβ_lt, Real.pi_pos]
        nlinarith only [h2, Real.pi_pos]
      have h1 : (-1 : ℤ) < kt := by exact_mod_cast hk_gt
      have h2 : kt < 1 := by exact_mod_cast hk_lt
      omega
    have hαSt : αS (walk t) = αwalk t + c := by rw [hkt, hkt0]; simp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hwt_ne_i, hwt_ne_i', by linarith, by linarith⟩
  obtain ⟨Jmax, hJmax_sub, hJmax_h, hJmax_cov, hJmax_disj⟩ :=
    edge_caps_maximal_disjoint P hα_strict hα_wrap ht_edge hpK Jmid hJmid_dist hJmid_closed
  -- Part 5: Shifted Voronoi angles `φ_q ∈ [α₂ + π/2, α₁ + 3π/2]` for every `q ∈ Qact`!
  let Qact : Finset Plane := (A.erase p).filter fun q => dist p q < 2 * R
  let shiftQ : Plane → ℝ := fun q =>
    let φ₀ := angle2 (q - p)
    let k := Int.floor ((φ₀ - α₂) / (2 * Real.pi))
    φ₀ - (k : ℝ) * (2 * Real.pi)
  have hshiftQ_uVec : ∀ q : Plane, uVec (shiftQ q) = uVec (angle2 (q - p)) := fun q => by
    dsimp [shiftQ]
    set φ₀ := angle2 (q - p); set k := Int.floor ((φ₀ - α₂) / (2 * Real.pi))
    have h := uVec_add_int_two_pi φ₀ (-k)
    have heq : φ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = φ₀ - (k : ℝ) * (2 * Real.pi) := by push_cast; ring
    rwa [heq] at h
  have hshiftQ_range : ∀ q ∈ Qact, α₂ + Real.pi / 2 ≤ shiftQ q ∧ shiftQ q ≤ α₁ + 3 * Real.pi / 2 := by
    intro q hq
    have hq_er := (Finset.mem_filter.1 hq).1
    have hqp : q ≠ p := (Finset.mem_erase.1 hq_er).1
    have hqA : q ∈ A := (Finset.mem_erase.1 hq_er).2
    have hqK : q ∈ K := by
      have : q ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hqA
      rwa [convexHull_extremePts A] at this
    have h2pi : 0 < 2 * Real.pi := by positivity
    set φ₀ := angle2 (q - p); set k := Int.floor ((φ₀ - α₂) / (2 * Real.pi))
    have hlo : α₂ ≤ shiftQ q := by
      have hfl := Int.floor_le ((φ₀ - α₂) / (2 * Real.pi))
      have hmul := mul_le_mul_of_nonneg_right hfl h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [shiftQ]; linarith
    have hhi : shiftQ q < α₂ + 2 * Real.pi := by
      have hfl := Int.lt_floor_add_one ((φ₀ - α₂) / (2 * Real.pi))
      have hmul := mul_lt_mul_of_pos_right hfl h2pi
      rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [shiftQ]; linarith
    have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
    have hu_in1 : inner ℝ (uVec (shiftQ q)) (uVec α₁) ≤ 0 := by
      have hs := hsup_K i q hqK
      have hsub : q - P.v i = (q - p) + (p - P.v i) := by abel
      rw [hsub, inner_add_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
        Real.sin_zero, mul_zero, add_zero] at hs
      rw [hshiftQ_uVec q]
      have hqp_eq := eq_norm_smul_uVec_angle2 (q - p)
      rw [hqp_eq, real_inner_smul_left] at hs
      nlinarith only [hs, hnorm_pos]
    have hu_in2 : inner ℝ (uVec (shiftQ q)) (uVec α₂) ≤ 0 := by
      have hs := hsup_K i' q hqK
      rw [huVec_i'] at hs
      rw [hshiftQ_uVec q]
      have hqp_eq := eq_norm_smul_uVec_angle2 (q - p)
      rw [hqp_eq, real_inner_smul_left] at hs
      nlinarith only [hs, hnorm_pos]
    rw [inner_uVec_uVec] at hu_in1 hu_in2
    constructor
    · by_contra hlt; push Not at hlt
      have hcos_pos : 0 < Real.cos (shiftQ q - α₂) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    · by_contra hgt; push Not at hgt
      by_cases hle2 : shiftQ q ≤ α₁ + 2 * Real.pi
      · have hcos_pos : 0 < Real.cos (shiftQ q - α₁) := by
          have heq : Real.cos (shiftQ q - α₁) = Real.cos (α₁ + 2 * Real.pi - shiftQ q) := by
            rw [show α₁ + 2 * Real.pi - shiftQ q = 2 * Real.pi - (shiftQ q - α₁) by ring, Real.cos_two_pi_sub]
          rw [heq]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith
      · push Not at hle2
        -- `α₁ + 2 π < shiftQ q < α₂ + 2 π`: `uVec (shiftQ q)` is a positive combo of `uVec α₁, uVec α₂`!
        set ψ := shiftQ q - 2 * Real.pi
        have hψ1 : α₁ < ψ := by dsimp [ψ]; linarith
        have hψ2 : ψ < α₂ := by dsimp [ψ]; linarith
        have hcomb := uVec_between_combo (α₁ := α₁) (θ := ψ) (α₂ := α₂)
        have hψ_u : uVec ψ = uVec (shiftQ q) := by
          have h := uVec_add_int_two_pi (shiftQ q) (-1)
          have heq : shiftQ q + ((-1 : ℤ) : ℝ) * (2 * Real.pi) = ψ := by dsimp [ψ]; push_cast; ring
          rwa [heq] at h
        rw [hψ_u] at hcomb
        have hdot := congrArg (fun w => inner ℝ (uVec (shiftQ q)) w) hcomb
        simp only [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, norm_uVec,
          one_pow, mul_one, inner_uVec_uVec] at hdot
        have hs0 : 0 < Real.sin (α₂ - α₁) := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
        have hs1 : 0 < Real.sin (α₂ - ψ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hs2 : 0 < Real.sin (ψ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        nlinarith only [hdot, hs0, hs1, hs2, hu_in1, hu_in2]
  -- Part 6: Combine `Qact` and `Jmax` inside `(α₂ + π/3, α₁ + 5π/3)` and sum half-angles!
  let S : Finset (Plane ⊕ Fin m) := Qact.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Jmax.map ⟨Sum.inr, Sum.inr_injective⟩
  let φ : Plane ⊕ Fin m → ℝ := fun r => match r with
    | Sum.inl q => shiftQ q
    | Sum.inr j => αS j
  let dcap : Plane ⊕ Fin m → ℝ := fun r => match r with
    | Sum.inl q => dist p q / 2
    | Sum.inr j => 1 / 2 + h j
  let αcap : Plane ⊕ Fin m → ℝ := fun r => Real.arccos (dcap r / R)
  have hdcap_bnd : ∀ r ∈ S, 1 / 2 ≤ dcap r ∧ dcap r < R := by
    intro r hr
    rcases Finset.mem_union.1 hr with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
      have hq_er := (Finset.mem_filter.1 hq).1
      have hq_lt := (Finset.mem_filter.1 hq).2
      have hd1 : 1 ≤ dist p q := hdist p hpA q (Finset.mem_erase.1 hq_er).2 (Finset.mem_erase.1 hq_er).1.symm
      exact ⟨by dsimp [dcap]; linarith, by dsimp [dcap]; linarith⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
      have hh := hJmax_h j hj
      exact ⟨by dsimp [dcap, h]; linarith [hh.1], by dsimp [dcap, h, R]; linarith [hh.2]⟩
  have hα_props : ∀ r ∈ S, 0 < αcap r ∧ αcap r ≤ Real.pi / 6 ∧ R * Real.cos (αcap r) = dcap r ∧
      volume ({x : Plane | dist x p < R ∧ dcap r ≤ inner ℝ (x - p) (uVec (φ r))}) ≤
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap r) := fun r hr =>
    volume_cap_le_linear_halfAngle p (uVec (φ r)) (norm_uVec _) (hdcap_bnd r hr).1 (hdcap_bnd r hr).2
  have hS_arc_sub : ∀ r ∈ S, α₂ + Real.pi / 3 ≤ φ r - αcap r ∧ φ r + αcap r ≤ α₁ + 5 * Real.pi / 3 := by
    intro r hr
    rcases Finset.mem_union.1 hr with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
      have hα6 := (hα_props (Sum.inl q) hr).2.1
      have hrng := hshiftQ_range q hq
      exact ⟨by dsimp [φ]; linarith [hrng.1, hα6], by dsimp [φ]; linarith [hrng.2, hα6]⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
      have hα6 := (hα_props (Sum.inr j) hr).2.1
      have hjf := (Finset.mem_filter.1 (hJmax_sub hj)).2
      exact ⟨by dsimp [φ]; linarith [hjf.2.2.1, hα6], by dsimp [φ]; linarith [hjf.2.2.2, hα6]⟩
  have hS_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap r₁) < inner ℝ (x - p) (uVec (φ r₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap r₂) < inner ℝ (x - p) (uVec (φ r₂))} := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [(hα_props r₁ hr₁).2.2.1, (hα_props r₂ hr₂).2.2.1]
    have hK_out : ∀ j ∈ Jmax, ∀ x : Plane,
        dist x p < R → 1 / 2 + h j < inner ℝ (x - p) (uVec (αS j)) →
        ∀ y ∈ K, (1 / 2 : ℝ) < dist x y := by
      intro j _ x _ hxin y hyK
      rw [hαS_uVec j] at hxin
      have hsup := hsup_K j y hyK
      have hsub : x - y = (x - p) - (P.v j - p) - (y - P.v j) := by abel
      have hgt : (1 / 2 : ℝ) < inner ℝ (x - y) (uVec (α j.castSucc)) := by
        rw [hsub, inner_sub_left, inner_sub_left]; dsimp [h] at hxin; linarith
      have hcs := real_inner_le_norm (x - y) (uVec (α j.castSucc))
      rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
    rcases Finset.mem_union.1 hr₁ with h1 | h1 <;> rcases Finset.mem_union.1 hr₂ with h2 | h2
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1; have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hd := voronoi_caps_disjoint (hdist p hpA q₁ (Finset.mem_erase.1 hq₁_er).2 hq₁_ne)
        (hdist p hpA q₂ (Finset.mem_erase.1 hq₂_er).2 hq₂_ne)
        (hdist q₁ (Finset.mem_erase.1 hq₁_er).2 q₂ (Finset.mem_erase.1 hq₂_er).2 (fun heq => hne (by rw [heq])))
      refine Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd
        ⟨hx1.1, ((dist_lt_iff_inner_angle2 hq₁_ne).2 (by simpa [φ, hshiftQ_uVec] using hx1.2)).le⟩
        ⟨hx2.1, ((dist_lt_iff_inner_angle2 hq₂_ne).2 (by simpa [φ, hshiftQ_uVec] using hx2.2)).le⟩
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₁A : q₁ ∈ A := (Finset.mem_erase.1 hq₁_er).2
      have hq₁K : q₁ ∈ K := by
        have : q₁ ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hq₁A
        rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 : dist x q₁ < dist x p :=
        (dist_lt_iff_inner_angle2 hq₁_ne).2 (by simpa [φ, hshiftQ_uVec] using hx1.2)
      have hlt2 : dist x p < dist x q₁ :=
        parallelogram_cap_disjoint_outside (convex_convexHull ℝ _) hpK hq₁K
          (hdist p hpA q₁ hq₁A hq₁_ne) hx1.1 (hK_out j₂ hj₂ x hx2.1 hx2.2)
      linarith
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hq₂A : q₂ ∈ A := (Finset.mem_erase.1 hq₂_er).2
      have hq₂K : q₂ ∈ K := by
        have : q₂ ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hq₂A
        rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 : dist x q₂ < dist x p :=
        (dist_lt_iff_inner_angle2 hq₂_ne).2 (by simpa [φ, hshiftQ_uVec] using hx2.2)
      have hlt2 : dist x p < dist x q₂ :=
        parallelogram_cap_disjoint_outside (convex_convexHull ℝ _) hpK hq₂K
          (hdist p hpA q₂ hq₂A hq₂_ne) hx1.1 (hK_out j₁ hj₁ x hx1.1 hx1.2)
      linarith
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      simp only [Function.Embedding.coeFn_mk, φ, dcap, hαS_uVec]
      exact hJmax_disj j₁ hj₁ j₂ hj₂ (fun heq => hne (by rw [heq]))
  have hsum_α : ∑ r ∈ S, αcap r ≤ (4 * Real.pi / 3 - β) / 2 := by
    have h := sum_halfAngles_le_of_disjoint_in_Ioo S hR_pos (by dsimp [β] at hβ_lt; linarith [Real.pi_pos])
      φ αcap (fun r hr => (hα_props r hr).1) (fun r hr => by linarith [(hα_props r hr).2.1, Real.pi_pos])
      hS_arc_sub hS_disj
    have heq : (α₁ + 5 * Real.pi / 3 - (α₂ + Real.pi / 3)) / 2 = (4 * Real.pi / 3 - β) / 2 := by
      dsimp [β]; ring
    rwa [heq] at h
  -- Part 7: Cover `S_i ⊆ Wp_int ∪ H_minus ∪ H_plus ∪ ⋃ r ∈ S, CapCl r`!
  let CapCl : Plane ⊕ Fin m → Set Plane := fun r =>
    {x : Plane | dist x p < R ∧ dcap r ≤ inner ℝ (x - p) (uVec (φ r))}
  have hSi_cov : S_i ⊆ Wp_int ∪ (H_minus ∪ H_plus) ∪ ⋃ r ∈ S, CapCl r := by
    intro x hxSi
    have hxR : dist x p < R := Metric.mem_ball.1 hxSi.1
    by_cases hxW : x ∈ Wp
    · exact Or.inl (Or.inl ⟨hxW, hxSi.2⟩)
    · by_cases hxQ : x ∈ Q
      · right
        have hex : ∃ q ∈ A, q ≠ p ∧ dist x q ≤ dist x p := by
          by_contra hall; push Not at hall; exact hxW ⟨hxR, hxQ, hall⟩
        obtain ⟨q, hqA, hqp, hxq⟩ := hex
        have hq_lt : dist p q < 2 * R := by
          have htri := dist_triangle p x q; rw [dist_comm p x] at htri; linarith
        have hq_act : q ∈ Qact := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hqp, hqA⟩, hq_lt⟩
        have hrS : Sum.inl q ∈ S := Finset.mem_union_left _ (Finset.mem_map.2 ⟨q, hq_act, rfl⟩)
        exact Set.mem_biUnion hrS ⟨hxR, by
          dsimp [φ, dcap]; rw [hshiftQ_uVec q]; exact (dist_le_iff_inner_angle2 hqp.symm).1 hxq⟩
      · have hx_out : ∀ y ∈ K, (1 / 2 : ℝ) < dist x y := by
          intro y hyK; by_contra hle; push Not at hle; exact hxQ ⟨y, hyK, hle⟩
        rcases mem_edge_cap_or_ext_cone_of_not_mem_Q P hα_step hα_wrap ht_edge
            hpK hp_sep_E hxR hx_out with ⟨j, hj⟩ | ⟨j, hpj, ht1, ht2⟩
        · by_cases hji : j = i
          · rw [hji] at hj
            change 1 / 2 + h i < inner ℝ (x - p) (uVec α₁) at hj
            rw [hh_i, add_zero] at hj
            exact Or.inl (Or.inr (hinc_absorb x hxSi (Or.inl hj)))
          · by_cases hji' : j = i'
            · rw [hji'] at hj
              change 1 / 2 + h i' < inner ℝ (x - p) (uVec (α i'.castSucc)) at hj
              rw [hh_i', add_zero, huVec_i'] at hj
              exact Or.inl (Or.inr (hinc_absorb x hxSi (Or.inr hj)))
            · by_cases hjM : j ∈ Jmid
              · right
                have hmem := hJmax_cov j hjM ⟨hxR, hj⟩
                simp only [Set.mem_iUnion] at hmem
                obtain ⟨r, hrJ, hxr⟩ := hmem
                have hrS : Sum.inr r ∈ S := Finset.mem_union_right _ (Finset.mem_map.2 ⟨r, hrJ, rfl⟩)
                exact Set.mem_biUnion hrS ⟨hxr.1, by dsimp [φ, dcap]; rw [hαS_uVec r]; exact hxr.2.le⟩
              · exact Or.inl (Or.inr (hinc_absorb x hxSi (hflank_absorb j hji hji' hjM x hxR hj)))
        · -- `p = P.v (cyclicNext j)` ⇒ `j = i`, contradicting `x ∉ C_ext_cl`!
          exfalso
          have hjeq : j = i := cyclicNext_inj hm0 (P.v_inj hpj.symm)
          subst hjeq
          exact hxSi.2 ⟨hxR.le, ht1.le, ht2.le⟩
  -- Part 8: Combine all volume bounds into the final corner lower bound!
  have hc_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi := by
    have hpi3 := Real.pi_gt_three
    have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
    exact div_nonneg (by linarith) Real.pi_pos.le
  have hbad_le : volume (⋃ r ∈ S, CapCl r) ≤
      ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) := by
    calc volume (⋃ r ∈ S, CapCl r)
        ≤ ∑ r ∈ S, volume (CapCl r) := measure_biUnion_finset_le S CapCl
      _ ≤ ∑ r ∈ S, ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap r) :=
          Finset.sum_le_sum fun r hr => (hα_props r hr).2.2.2
      _ = ENNReal.ofReal (∑ r ∈ S, ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap r) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r hr => mul_nonneg hc_nn (hα_props r hr).1.le)]
      _ ≤ ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have h1 := mul_le_mul_of_nonneg_left hsum_α hc_nn
          have heq : ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * ((4 * Real.pi / 3 - β) / 2) =
              ((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β) := by ring
          linarith
  have hH_le : volume (H_minus ∪ H_plus) ≤ ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 6) := by
    have hnn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / 12 := by
      have hpi3 := Real.pi_gt_three
      have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
      linarith
    calc volume (H_minus ∪ H_plus) ≤ volume H_minus + volume H_plus := measure_union_le _ _
      _ = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) +
            ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) := by rw [hH_vol_eq.1, hH_vol_eq.2]
      _ = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 6) := by
            rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
  have hWp_fin : volume Wp ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := p) (r := R)).ne
      (measure_mono fun x hx => by rw [Metric.mem_ball]; exact hx.1)
  have hWint_fin : volume Wp_int ≠ ⊤ := ne_top_of_le_ne_top hWp_fin (measure_mono Set.sdiff_subset)
  have hineq1 : ENNReal.ofReal ((2 * Real.pi - β) / 6) ≤
      volume Wp_int + ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 6) +
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) := by
    calc ENNReal.ofReal ((2 * Real.pi - β) / 6) ≤ volume S_i := hSi_vol
      _ ≤ volume (Wp_int ∪ (H_minus ∪ H_plus) ∪ ⋃ r ∈ S, CapCl r) := measure_mono hSi_cov
      _ ≤ volume (Wp_int ∪ (H_minus ∪ H_plus)) + volume (⋃ r ∈ S, CapCl r) := measure_union_le _ _
      _ ≤ (volume Wp_int + volume (H_minus ∪ H_plus)) + volume (⋃ r ∈ S, CapCl r) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ volume Wp_int + ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 6) +
            ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) :=
          add_le_add (add_le_add le_rfl hH_le) hbad_le
  have htr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨hWint_fin, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩) hineq1
  have htr2 := ENNReal.toReal_mono hWp_fin hWp_split
  have hpi3 := Real.pi_gt_three
  have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
  rw [ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hWint_fin, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hWint_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith))] at htr1
  rw [ENNReal.toReal_add hWint_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at htr2
  change ENNReal.ofReal _ ≤ volume Wp
  rw [← ENNReal.ofReal_toReal hWp_fin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Universal Planar Voronoi–Cap Packing Inequality (Groemer–Oler Type, Avoiding Full Point-Set
Triangulation):**
For every finite unit-separated planar set `A` (`IsSeparated' 1 (A : Set Plane)`) and convex
`m`-gon hull `P : CyclicPoly (extremePts A) m` (`3 ≤ m`),
```
  (A.card : ℝ) ≤ (2 / √3) * polyArea P + (1 / √3) * polyPerim P + 1.
``` -/
public theorem card_le_voronoi_packing {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m) :
    (A.card : ℝ) ≤ (2 / Real.sqrt 3) * polyArea P + (1 / Real.sqrt 3) * polyPerim P + 1 := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles P
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ 1 / 2}
  let R : ℝ := 1 / Real.sqrt 3
  let W : Plane → Set Plane := fun p =>
    {x : Plane | dist x p < R ∧ x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}
  -- Step 1: `Q` is compact (hence closed, hence measurable), so every `W p` is measurable!
  have hQ_meas : MeasurableSet Q := by
    have hQ_eq : Q = (fun z : Plane × Plane => z.1 + z.2) '' (K ×ˢ Metric.closedBall (0 : Plane) (1 / 2)) := by
      ext x; simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Metric.mem_closedBall,
        dist_zero_right, Prod.exists]
      constructor
      · rintro ⟨y, hyK, hxy⟩
        exact ⟨y, x - y, ⟨hyK, by rw [← dist_eq_norm]; exact hxy⟩, by abel⟩
      · rintro ⟨y, z, ⟨hyK, hz⟩, rfl⟩
        exact ⟨y, hyK, by rw [dist_eq_norm, show y + z - y = z by abel]; exact hz⟩
    rw [hQ_eq]
    have hK_comp : IsCompact K := E.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hB_comp : IsCompact (Metric.closedBall (0 : Plane) (1 / 2)) := isCompact_closedBall 0 (1 / 2)
    exact ((hK_comp.prod hB_comp).image continuous_add).isClosed.measurableSet
  have hW_meas : ∀ p : Plane, MeasurableSet (W p) := fun p => by
    have heq : W p = Metric.ball p R ∩ (Q ∩ ⋂ q ∈ A.erase p, {x : Plane | dist x p < dist x q}) := by
      ext x; simp only [W, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_ball, Set.mem_iInter,
        Finset.mem_erase]
      tauto
    rw [heq]
    refine Metric.isOpen_ball.measurableSet.inter (hQ_meas.inter ?_)
    exact MeasurableSet.biInter (A.erase p).countable_toSet fun q _ =>
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).measurableSet
  -- Step 2: `{W p | p ∈ A}` are pairwise disjoint subsets of `Q`, so `∑ p ∈ A, volume (W p) ≤ volume Q`!
  have hW_disj : Set.PairwiseDisjoint (A : Set Plane) W := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    have h1 := hx1.2.2 p₂ hp₂ hne.symm
    have h2 := hx2.2.2 p₁ hp₁ hne
    linarith
  have hsum_le_Q : ∑ p ∈ A, volume (W p) ≤ ENNReal.ofReal (polyArea P + polyPerim P / 2 + Real.pi / 4) := by
    calc ∑ p ∈ A, volume (W p)
        = volume (⋃ p ∈ A, W p) := (measure_biUnion_finset hW_disj (fun p _ => hW_meas p)).symm
      _ ≤ volume Q := measure_mono (Set.iUnion₂_subset fun _ _ _ hx => hx.2.1)
      _ ≤ ENNReal.ofReal (polyArea P + polyPerim P / 2 + Real.pi / 4) := volume_parallel_body_le P
  -- Step 3: Split `∑ p ∈ A = ∑ p ∈ A \ E + ∑ p ∈ E`, with `E = image (fun i => P.v (cyclicNext i)) univ`!
  have hE_sub : E ⊆ A := extremePts_subset A
  have hsplit : ∑ p ∈ A, volume (W p) = (∑ p ∈ A \ E, volume (W p)) + ∑ p ∈ E, volume (W p) := by
    rw [← Finset.sum_sdiff hE_sub]
  have hE_img : E = Finset.univ.image (fun i : Fin m => P.v (cyclicNext hm0 i)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hxE
      obtain ⟨j, rfl⟩ := P.v_surj x hxE
      obtain ⟨i, hi⟩ := cyclicPrev_local hm0 j
      exact ⟨i, by rw [hi]⟩
    · rintro ⟨i, rfl⟩; exact P.v_mem _
  have hE_inj : Function.Injective (fun i : Fin m => P.v (cyclicNext hm0 i)) :=
    P.v_inj.comp (cyclicNext_inj hm0)
  have hE_card : E.card = m := by
    rw [hE_img, Finset.card_image_of_injective _ hE_inj, Finset.card_fin]
  -- Step 4: Lower-bound both sums and sum exterior angles `∑ β_i = 2 π`!
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hint_lb : ENNReal.ofReal (((A.card - m : ℕ) : ℝ) * (Real.sqrt 3 / 2)) ≤ ∑ p ∈ A \ E, volume (W p) := by
    have hcard_sdiff : (A \ E).card = A.card - m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hE_sub, hE_card]
    calc ENNReal.ofReal (((A.card - m : ℕ) : ℝ) * (Real.sqrt 3 / 2))
        = ∑ _p ∈ A \ E, ENNReal.ofReal (Real.sqrt 3 / 2) := by
          rw [Finset.sum_const, hcard_sdiff, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ p ∈ A \ E, volume (W p) := Finset.sum_le_sum fun p hp =>
          cell_volume_interior hsep P hα_strict hα_step hα_wrap ht_edge
            (Finset.mem_sdiff.1 hp).1 (Finset.mem_sdiff.1 hp).2
  have htel : ∀ n (f : Fin (n + 1) → ℝ),
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [ih (fun j => f j.castSucc)]
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
      simp only [Fin.castSucc_zero, h2]; ring
  have hβ_sum : ∑ i : Fin m, (α i.succ - α i.castSucc) = 2 * Real.pi := by
    rw [htel m α, hα_wrap]; ring
  let c_ext : Fin m → ℝ := fun i =>
    let β := α i.succ - α i.castSucc
    β / 8 + (2 * Real.pi - β) / 6 - (Real.pi / 3 - Real.sqrt 3 / 2) / 6 -
      ((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)
  have hc_ext_sum : ∑ i : Fin m, c_ext i =
      (m : ℝ) * (Real.sqrt 3 / 2) + (Real.pi / 4 - Real.sqrt 3 / 2) +
        (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) := by
    have hrew : ∀ i : Fin m, c_ext i =
        (Real.pi / 18 + 5 * Real.sqrt 3 / 12) +
          (1 / 8 - Real.sqrt 3 / (4 * Real.pi)) * (α i.succ - α i.castSucc) := fun i => by
      dsimp [c_ext]; field_simp [Real.pi_pos.ne']; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hβ_sum]
    field_simp [Real.pi_pos.ne']; ring
  have hc_ext_nn : ∀ i : Fin m, 0 ≤ c_ext i := fun i => by
    have hβ_pos : 0 < α i.succ - α i.castSucc := sub_pos.2 (hα_strict (Fin.castSucc_lt_succ (i := i)))
    have hβ_lt : α i.succ - α i.castSucc < Real.pi := hα_step i
    have hpi3 := Real.pi_gt_three
    have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
    have hrew : c_ext i =
        (Real.pi / 18 + 5 * Real.sqrt 3 / 12) +
          (1 / 8 - Real.sqrt 3 / (4 * Real.pi)) * (α i.succ - α i.castSucc) := by
      dsimp [c_ext]; field_simp [Real.pi_pos.ne']; ring
    rw [hrew]
    -- Even if `1/8 - √3/(4π) < 0`, `√3/(4π) < 2/12 = 1/6`, so `-(1/6 - 1/8) * π = -π/24`,
    -- while `π/18 + 5√3/12 > π/24`!
    have hcoef : -(1 / 24 : ℝ) < 1 / 8 - Real.sqrt 3 / (4 * Real.pi) := by
      have h1 : Real.sqrt 3 / (4 * Real.pi) < 1 / 6 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hprod : -(Real.pi / 24) < (1 / 8 - Real.sqrt 3 / (4 * Real.pi)) * (α i.succ - α i.castSucc) := by
      nlinarith only [hcoef, hβ_pos, hβ_lt]
    linarith [hrt3_pos]
  have hext_lb : ENNReal.ofReal ((m : ℝ) * (Real.sqrt 3 / 2) + (Real.pi / 4 - Real.sqrt 3 / 2) +
        (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) ≤ ∑ p ∈ E, volume (W p) := by
    rw [hE_img, Finset.sum_image (fun a _ b _ h => hE_inj h), ← hc_ext_sum,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hc_ext_nn i)]
    exact Finset.sum_le_sum fun i _ => cell_volume_extreme hsep P hα_strict hα_step hα_wrap ht_edge i
  -- Step 5: Combine and cancel `Real.pi / 4`!
  have hsurplus : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
    have hpi3 := Real.pi_gt_three
    have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
    linarith
  have hm_le_A : m ≤ A.card := by rw [← hE_card]; exact Finset.card_le_card hE_sub
  have htot_eq : ((A.card - m : ℕ) : ℝ) * (Real.sqrt 3 / 2) +
      ((m : ℝ) * (Real.sqrt 3 / 2) + (Real.pi / 4 - Real.sqrt 3 / 2) +
        (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) =
      ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + Real.pi / 4 +
        (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) := by
    rw [Nat.cast_sub hm_le_A]; ring
  have hcomb : ENNReal.ofReal (((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + Real.pi / 4 +
        (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12)) ≤
      ENNReal.ofReal (polyArea P + polyPerim P / 2 + Real.pi / 4) := by
    rw [← htot_eq, ENNReal.ofReal_add (by positivity) (by
      rw [← hc_ext_sum]; exact Finset.sum_nonneg fun i _ => hc_ext_nn i)]
    exact (add_le_add hint_lb hext_lb).trans (by rw [← hsplit]; exact hsum_le_Q)
  have hreal_le : ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + Real.pi / 4 +
        (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      polyArea P + polyPerim P / 2 + Real.pi / 4 := by
    have harea_nn : 0 ≤ polyArea P := by
      refine Finset.sum_nonneg fun k _ => ?_
      have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
      have hre : det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                      (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) =
          det2 (P.v (cyclicNext hm0 ⟨k.1 + 1, by omega⟩) - P.v ⟨k.1 + 1, by omega⟩)
               (P.v ⟨0, hm0⟩ - P.v ⟨k.1 + 1, by omega⟩) := by
        rw [hnext]; simp only [det2, PiLp.sub_apply]; ring
      rw [hre]
      exact div_nonneg (P.support_nonneg ⟨k.1 + 1, by omega⟩ (P.v ⟨0, hm0⟩)
        (subset_convexHull ℝ _ (P.v_mem _))) (by norm_num)
    have hperim_nn : 0 ≤ polyPerim P / 2 :=
      div_nonneg (Finset.sum_nonneg fun i _ => dist_nonneg) (by norm_num)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_ofReal (by
      have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
      nlinarith [hrt3_pos, Real.pi_pos, hsurplus]),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at htr
    exact htr
  have hm_surplus : 0 ≤ (m : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) :=
    mul_nonneg (Nat.cast_nonneg m) hsurplus
  have hcancel : ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) ≤ polyArea P + polyPerim P / 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcancel (show (0 : ℝ) ≤ 2 / Real.sqrt 3 by positivity)
  have hlhs_eq : (2 / Real.sqrt 3) * (((A.card : ℝ) - 1) * (Real.sqrt 3 / 2)) = (A.card : ℝ) - 1 := by
    field_simp [hrt3_pos.ne']
  have hrhs_eq : (2 / Real.sqrt 3) * (polyArea P + polyPerim P / 2) =
      (2 / Real.sqrt 3) * polyArea P + (1 / Real.sqrt 3) * polyPerim P := by ring
  linarith

end Erdos103.VoronoiPacking
