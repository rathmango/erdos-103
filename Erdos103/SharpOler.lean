module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.HullDefectScaling
public import Erdos103.SecondOrderBounds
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
# Erdős Problem 103 — Sharp Oler (1961) / Folkman–Graham (1969) Packing Inequality & Sharp Asymptotic Defect Bound (`limsup ≤ √3 / 2`)

Self-contained `sorry`-free measure-theoretic proof — requiring no triangulation of the point
set (Subcase I.3 and Regime E.2 use two-triangle area decompositions of an explicit convex
quadrilateral) — of Oler's (1961) sharp planar packing inequality (settling a conjecture of
Zassenhaus; cf. Folkman–Graham 1969, Groemer 1960):
for every finite unit-separated planar set `A ⊂ ℝ²` (`IsSeparated' 1 (A : Set Plane)`) whose extreme
points form a convex `m`-gon `P : CyclicPoly (extremePts A) m` (`3 ≤ m`),
```
  (A.card : ℝ) ≤ (2 / √3) * polyArea P + (1 / 2) * polyPerim P + 1.
```
Combined with the isodiametric inequality (Bieberbach 1915, `polyArea P ≤ (π / 4) * D²`) and
Barbier's (1860) perimeter bound (`polyPerim P ≤ π * D`; cf. Böröczky Jr. 2004), this yields the
sharp asymptotic upper bound on the second-order Erdős #103 diameter defect:
- `secondOrderDefect_le_sqrt3_div_two_add_inv`: `∀ n ≥ 3, secondOrderDefect n ≤ √3 / 2 + 3 / (16 * minDiam n)`
- `eventually_secondOrderDefect_lt_sqrt3_div_two_add`: `∀ ε > 0, ∀ᶠ n, secondOrderDefect n < √3 / 2 + ε`
  (i.e. `limsup_{n → ∞} secondOrderDefect n ≤ √3 / 2`).

## Proof Architecture (`Q_{√3/4}(K)` Parallel Body, No Point-Set Triangulation)
Let `K := convexHull ℝ (A : Set Plane)`, `Q := {x | ∃ y ∈ K, dist x y ≤ √3 / 4}`, `R := 1 / √3`,
and `thr := 1 / 2 - √3 / 4`.
1. **Parallel-body upper bound:** `volume Q ≤ ENNReal.ofReal (polyArea P + (√3 / 4) * polyPerim P + 3 * π / 16)`.
2. **Closed/open Voronoi cells `W p := {x ∈ Q | ∀ q ∈ A, q ≠ p → dist x p < dist x q}`:**
   Since bisector lines have measure `0`, `volume (W p) = volume (W_closed p)` where `W_closed p` is
   convex and monotone in `K`.
3. **Interior points `p ∈ A \ E` (`volume (W p) ≥ √3 / 2`):**
   - `Jmax` maximal-disjoint `√3 / 4`-edge caps with straddle lemma (`s_L, s_R > 1 / √3 > 1 / 2`).
   - Subcase I.1 (all `h_j ≥ thr`): linear cap bound inside `B(p, 1 / √3)`.
   - Subcase I.2 (unique shallow `j₁`, `h₁ < thr`): ear rectangle `R_ear(h₁) ⊆ W_closed p` +
     lower half-disc + two side `30°`-half-caps + linear cap bound (`arcsin h ≤ 2 h`).
   - Subcase I.3 (two shallow `j₁ ≠ j₂`): 4-corner convex quadrilateral in `W_closed p` via
     two-triangle decomposition (`≥ √3 / 2`).
4. **Extreme vertices `v_i ∈ E` (`volume (W v_i) ≥ √3 / 2 - (√3 / (4 * π) - 3 / 32) * β_i`):**
   - Regime E.1 (all effective opposite `J_eff` edges have `h_j ≥ thr`): G-region decomposition
     `ExtSector (3β/32) ⊔ R₁ ⊔ R₂ (√3/4) ⊔ (G \ caps)` gives the exact target `f(β_i)` identically.
   - Regime E.2 (some `j ∈ J_eff` has `h_j < thr`): 4-corner convex quadrilateral `conv{C₁, C₂, T_R, T_L}`
     inside `W_closed v_i` via two-triangle decomposition (`≥ √3 / 2 ≥ f(β_i)`).
5. Summing over `A` cancels `3 * π / 16` identically and yields Oler's sharp inequality.
-/

open scoped BigOperators Real ENNReal Classical
open MeasureTheory

namespace Erdos103.SharpOler

open Erdos103.BezdekFodor8
open Erdos103.VoronoiPacking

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


/-! ### 2. `Q_{√3/4}(K)` Parallel Body, Depth-`√3/4` Cap Engine, Straddle Lemma, & Convex Quad Volume -/

/-- **Parallelogram Disjointness at Depth `√3 / 4`:**
If `K` is convex, `p, q ∈ K`, `1 ≤ dist p q`, `dist x p < 1 / √3`, and `∀ y ∈ K, √3 / 4 < dist x y`,
then `dist x p < dist x q` (since `(√3 / 4)² = 3 / 16 > 1 / 12 = (1 / √3)² - 1 / 4`). -/
private lemma parallelogram_cap_disjoint_outside_r {K : Set Plane} (hK : Convex ℝ K)
    {p q x : Plane} (hpK : p ∈ K) (hqK : q ∈ K) (hpq : 1 ≤ dist p q)
    (hxR : dist x p < 1 / Real.sqrt 3) (hx_out : ∀ y ∈ K, Real.sqrt 3 / 4 < dist x y) :
    dist x p < dist x q := by
  by_contra hle; push Not at hle
  set m : Plane := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmK : m ∈ K := hK hpK hqK (by norm_num) (by norm_num) (by norm_num)
  have hxm : Real.sqrt 3 / 4 < dist x m := hx_out m hmK
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxp_sq : dist x p ^ 2 < 1 / 3 := by
    have hsq : dist x p ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      nlinarith only [hxR, dist_nonneg (x := x) (y := p), div_pos one_pos hrt3_pos]
    rwa [div_pow, one_pow, hrt3_sq] at hsq
  have hxq_sq : dist x q ^ 2 ≤ dist x p ^ 2 := by
    nlinarith only [hle, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
  have hxm_sq : (3 / 16 : ℝ) < dist x m ^ 2 := by
    have h1 : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, hrt3_sq]; norm_num
    nlinarith only [hxm, h1, hrt3_pos]
  have hpq_sq : (1 : ℝ) ≤ dist p q ^ 2 := by nlinarith only [hpq]
  have hpar : dist x p ^ 2 + dist x q ^ 2 = 2 * dist x m ^ 2 + (1 / 2 : ℝ) * dist p q ^ 2 := by
    rw [dist_sq_plane, dist_sq_plane, dist_sq_plane, dist_sq_plane]
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  linarith

/-- **Parallel-Body Upper Bound at Radius `r = √3 / 4` (`Steiner's Formula ≤`):**
For `K = convexHull ℝ E` and `Q = {x | ∃ y ∈ K, dist x y ≤ √3 / 4}`,
`volume Q ≤ ENNReal.ofReal (polyArea P + (√3 / 4) * polyPerim P + 3 * π / 16)`. -/
private lemma volume_parallel_body_r_le {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    volume ({x : Plane | ∃ y ∈ convexHull ℝ (E : Set Plane), dist x y ≤ Real.sqrt 3 / 4}) ≤
      ENNReal.ofReal (polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
  set r : ℝ := Real.sqrt 3 / 4
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  set K : Set Plane := convexHull ℝ (E : Set Plane)
  set Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ r}
  let L : Fin m → ℝ := fun i => dist (P.v i) (P.v (cyclicNext hm0 i))
  let rect : Fin m → Set Plane := fun i =>
    {x : Plane | inner ℝ (x - P.v i) (uVec (α i.castSucc)) ∈ Set.Icc 0 r ∧
                 inner ℝ (x - P.v i) (tVec (α i.castSucc)) ∈ Set.Icc 0 (L i)}
  let extSec : Fin m → Set Plane := fun i =>
    {x : Plane | dist x (P.v (cyclicNext hm0 i)) ≤ r ∧
                 0 ≤ inner ℝ (x - P.v (cyclicNext hm0 i)) (tVec (α i.castSucc)) ∧
                 inner ℝ (x - P.v (cyclicNext hm0 i)) (tVec (α i.succ)) ≤ 0}
  have hK_ne : K.Nonempty := ⟨P.v ⟨0, hm0⟩, subset_convexHull ℝ _ (P.v_mem _)⟩
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsComplete K := (E.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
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
  have hcover : Q ⊆ K ∪ (⋃ i : Fin m, rect i) ∪ (⋃ i : Fin m, extSec i) := by
    intro x ⟨y₀, hy₀K, hxy₀⟩
    by_cases hxK : x ∈ K
    · exact Or.inl (Or.inl hxK)
    · obtain ⟨y, hyK, hy_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x
      have hxy_le : ‖x - y‖ ≤ r := by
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
      set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => α i.castSucc ≤ θ
      have h0S : (⟨0, hm0⟩ : Fin m) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hθ_lo⟩
      set i : Fin m := S.max' ⟨⟨0, hm0⟩, h0S⟩
      have hi_lo : α i.castSucc ≤ θ := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
      have hi_hi : θ < α i.succ := by
        by_cases hlast : i.1 + 1 = m
        · have : i.succ = Fin.last m := Fin.ext (by simp [hlast]); rwa [this]
        · let i' : Fin m := ⟨i.1 + 1, by omega⟩
          have hi'_not : i' ∉ S := fun hm' => by
            have hle : i' ≤ i := Finset.le_max' S i' hm'
            have : i'.1 ≤ i.1 := hle; dsimp [i'] at this; omega
          have hlt : θ < α i'.castSucc := by
            by_contra hge; push Not at hge
            exact hi'_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
          have : i'.castSucc = i.succ := Fin.ext rfl
          rwa [this] at hlt
      rcases eq_or_lt_of_le hi_lo with hθ_eq | hθ_gt
      · left; right; refine Set.mem_iUnion.2 ⟨i, ?_⟩
        rw [← hθ_eq] at hxy_eq hvar_u
        have hLi_pos : 0 < L i := dist_pos.2 fun h =>
          cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
        have hsup_K : ∀ z ∈ K, inner ℝ (z - P.v i) (uVec (α i.castSucc)) ≤ 0 := fun z hz => by
          have h := P.support_nonneg i z hz
          rw [ht_edge i, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at h
          nlinarith only [h, hLi_pos]
        have hy_on_line : inner ℝ (y - P.v i) (uVec (α i.castSucc)) = 0 := by
          have hle1 := hsup_K y hyK
          have hle2 := hvar_u (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
          have hneg : inner ℝ (P.v i - y) (uVec (α i.castSucc)) =
              -inner ℝ (y - P.v i) (uVec (α i.castSucc)) := by
            rw [← inner_neg_left]; congr 1; abel
          linarith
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
      · right; refine Set.mem_iUnion.2 ⟨i, ?_⟩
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
  have hrect_vol : volume (⋃ i : Fin m, rect i) ≤ ENNReal.ofReal (r * polyPerim P) := by
    calc volume (⋃ i : Fin m, rect i)
        ≤ ∑ i : Fin m, volume (rect i) := measure_iUnion_fintype_le _ _
      _ = ∑ i : Fin m, ENNReal.ofReal (r * L i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have horth : inner ℝ (uVec (α i.castSucc)) (tVec (α i.castSucc)) = 0 := by
            rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          exact volume_oriented_rect_plane (P.v i) (uVec (α i.castSucc)) (tVec (α i.castSucc))
            (norm_uVec _) (norm_tVec _) horth hr_pos.le
      _ = ENNReal.ofReal (r * polyPerim P) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hr_pos.le dist_nonneg)]
          congr 1; simp only [polyPerim, Finset.mul_sum]
  have hsec_vol : volume (⋃ i : Fin m, extSec i) ≤ ENNReal.ofReal (3 * Real.pi / 16) := by
    calc volume (⋃ i : Fin m, extSec i)
        ≤ ∑ i : Fin m, volume (extSec i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin m, ENNReal.ofReal (r ^ 2 * (α i.succ - α i.castSucc) / 2) := by
          refine Finset.sum_le_sum fun i _ =>
            volume_closed_sector_le (P.v (cyclicNext hm0 i)) hr_pos
              (hα_strict (Fin.castSucc_lt_succ (i := i))) (hα_step i)
      _ = ENNReal.ofReal (3 * Real.pi / 16) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have hlt := hα_strict (Fin.castSucc_lt_succ (i := i))
            have hnn : 0 ≤ α i.succ - α i.castSucc := sub_nonneg.2 hlt.le
            positivity)]
          congr 1
          have htel : ∀ n (f : Fin (n + 1) → ℝ),
              ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
            intro n; induction n with
            | zero => intro f; simp
            | succ n ih =>
              intro f; rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
              rw [ih (fun j => f j.castSucc)]
              have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
              simp only [Fin.castSucc_zero, h2]; ring
          have hr2 : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
          have hfac : ∑ i : Fin m, (r ^ 2 * (α i.succ - α i.castSucc) / 2) =
              (3 / 32 : ℝ) * ∑ i : Fin m, (α i.succ - α i.castSucc) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hr2]; ring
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
  have hperim_nn : 0 ≤ r * polyPerim P :=
    mul_nonneg hr_pos.le (Finset.sum_nonneg fun i _ => dist_nonneg)
  calc volume Q
      ≤ volume (K ∪ (⋃ i : Fin m, rect i) ∪ (⋃ i : Fin m, extSec i)) := measure_mono hcover
    _ ≤ volume (K ∪ (⋃ i : Fin m, rect i)) + volume (⋃ i : Fin m, extSec i) := measure_union_le _ _
    _ ≤ (volume K + volume (⋃ i : Fin m, rect i)) + volume (⋃ i : Fin m, extSec i) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal (polyArea P) + ENNReal.ofReal (r * polyPerim P)) +
          ENNReal.ofReal (3 * Real.pi / 16) :=
        add_le_add (add_le_add (volume_convexHull_le_polyArea P) hrect_vol) hsec_vol
    _ = ENNReal.ofReal (polyArea P + r * polyPerim P + 3 * Real.pi / 16) := by
        rw [← ENNReal.ofReal_add harea_nn hperim_nn,
          ← ENNReal.ofReal_add (add_nonneg harea_nn hperim_nn) (by positivity)]

/-- **Classification of `B(p, 1/√3) \ Q_{√3/4}(K)`:**
Any `x ∈ B(p, 1/√3)` with `∀ y ∈ K, √3/4 < dist x y` lies either in a depth-`√3/4` edge cap
`Kcap_r j` or (only when `p = P.v (cyclicNext i)`) in the open exterior normal cone at `p`. -/
private lemma mem_edge_cap_or_ext_cone_r {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {α : Fin (m + 1) → ℝ}
    (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p x : Plane} (hpK : p ∈ convexHull ℝ (E : Set Plane))
    (hp_sep : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v)
    (hxR : dist x p < 1 / Real.sqrt 3)
    (hx_out : ∀ y ∈ convexHull ℝ (E : Set Plane), Real.sqrt 3 / 4 < dist x y) :
    (∃ j : Fin m, Real.sqrt 3 / 4 + inner ℝ (P.v j - p) (uVec (α j.castSucc)) <
        inner ℝ (x - p) (uVec (α j.castSucc))) ∨
    (∃ i : Fin m, p = P.v (cyclicNext (by have := P.hm; omega) i) ∧
      0 < inner ℝ (x - p) (tVec (α i.castSucc)) ∧ inner ℝ (x - p) (tVec (α i.succ)) < 0) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set K : Set Plane := convexHull ℝ (E : Set Plane)
  have hK_ne : K.Nonempty := ⟨P.v ⟨0, hm0⟩, subset_convexHull ℝ _ (P.v_mem _)⟩
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsComplete K := (E.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
  obtain ⟨y, hyK, hy_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x
  have hxy_gt : Real.sqrt 3 / 4 < ‖x - y‖ := by rw [← dist_eq_norm]; exact hx_out y hyK
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw_pos : 0 < ‖x - y‖ := by linarith [div_pos hrt3_pos (by norm_num : (0 : ℝ) < 4)]
  have hvar : ∀ z ∈ K, inner ℝ (x - y) (z - y) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hyK).1 hy_min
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
  · left; refine ⟨j, ?_⟩
    rw [← hθ_eq] at hxy_eq hvar_u
    have hLj_pos : 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := dist_pos.2 fun h =>
      cyclicNext_ne_self (by omega) j (P.v_inj h.symm)
    have hy_le : inner ℝ (y - P.v j) (uVec (α j.castSucc)) ≤ 0 := by
      have h := P.support_nonneg j y hyK
      rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at h
      nlinarith only [h, hLj_pos]
    have hy_ge : 0 ≤ inner ℝ (y - P.v j) (uVec (α j.castSucc)) := by
      have h := hvar_u (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
      have hneg : inner ℝ (P.v j - y) (uVec (α j.castSucc)) =
          -inner ℝ (y - P.v j) (uVec (α j.castSucc)) := by
        rw [← inner_neg_left]; congr 1; abel
      linarith
    have hxy_in : inner ℝ (x - y) (uVec (α j.castSucc)) = ‖x - y‖ := by
      conv_lhs => rw [hxy_eq]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_uVec, one_pow, mul_one]
    have hsub : x - p = (x - y) + (y - P.v j) + (P.v j - p) := by abel
    rw [hsub, inner_add_left, inner_add_left, hxy_in]; linarith
  · have ht_next : P.v (cyclicNext hm0 (cyclicNext hm0 j)) - P.v (cyclicNext hm0 j) =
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
    · exfalso
      have hdv : 1 ≤ dist p v₁ := hp_sep v₁ (P.v_mem _) (Ne.symm hpv)
      rw [hy_eq_v1] at hxy_gt hvar
      have hvp := hvar p hpK
      have hexp : ‖x - p‖ ^ 2 = ‖x - v₁‖ ^ 2 + ‖p - v₁‖ ^ 2 - 2 * inner ℝ (x - v₁) (p - v₁) := by
        have hsub : x - p = (x - v₁) - (p - v₁) := by abel
        rw [hsub, norm_sub_sq_real]; ring
      have hxp_sq : ‖x - p‖ ^ 2 < 1 / 3 := by
        have hlt : ‖x - p‖ < 1 / Real.sqrt 3 := by rwa [← dist_eq_norm]
        have hsq : ‖x - p‖ ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
          nlinarith only [hlt, norm_nonneg (x - p), div_pos one_pos hrt3_pos]
        rwa [div_pow, one_pow, hrt3_sq] at hsq
      have hpv_sq : 1 ≤ ‖p - v₁‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith only [hdv]
      nlinarith only [hexp, hxp_sq, hpv_sq, hvp, sq_nonneg ‖x - v₁‖]

/-- Cauchy–Schwarz Cap-Nesting Lemma (CCW Direction `+φ`, arbitrary positive base depth `d > 0`). -/
private lemma edge_cap_subset_ccw_r {p : Plane} {d θ φ h₁ h₂ s : ℝ}
    (hd : 0 < d) (hφ_pos : 0 < φ) (hφ_le : φ ≤ Real.pi / 2) (hs : 1 / Real.sqrt 3 < s)
    (hh₂ : h₁ * Real.cos φ + s * Real.sin φ ≤ h₂) :
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ d + h₂ < inner ℝ (x - p) (uVec (θ + φ))} ⊆
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ d + h₁ < inner ℝ (x - p) (uVec θ)} := by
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
  have hstrict : d < Real.cos φ * (inner ℝ (x - p) (uVec θ) - h₁) := by
    nlinarith only [hx_in, hexp, hh₂, hcs, hsin_pos, hs]
  have hdiff_pos : 0 < inner ℝ (x - p) (uVec θ) - h₁ := by
    by_contra hle; push Not at hle; nlinarith only [hstrict, hcos_nn, hle, hd]
  nlinarith only [hstrict, hcos_le1, hdiff_pos]

/-- Cauchy–Schwarz Cap-Nesting Lemma (CW Direction `-ψ`, arbitrary positive base depth `d > 0`). -/
private lemma edge_cap_subset_cw_r {p : Plane} {d θ ψ h₁ h₂ s : ℝ}
    (hd : 0 < d) (hψ_pos : 0 < ψ) (hψ_le : ψ ≤ Real.pi / 2) (hs : 1 / Real.sqrt 3 < s)
    (hh₂ : h₁ * Real.cos ψ + s * Real.sin ψ ≤ h₂) :
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ d + h₂ < inner ℝ (x - p) (uVec (θ - ψ))} ⊆
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ d + h₁ < inner ℝ (x - p) (uVec θ)} := by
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
  have hstrict : d < Real.cos ψ * (inner ℝ (x - p) (uVec θ) - h₁) := by
    nlinarith only [hx_in, hexp, hh₂, hcs, hsin_pos, hs]
  have hdiff_pos : 0 < inner ℝ (x - p) (uVec θ) - h₁ := by
    by_contra hle; push Not at hle; nlinarith only [hstrict, hcos_nn, hle, hd]
  nlinarith only [hstrict, hcos_le1, hdiff_pos]

private lemma depth_strict_increase_r {φ h₁ s : ℝ} (hφ_pos : 0 < φ) (hφ_le : φ ≤ Real.pi / 2)
    (hh₁ : 0 ≤ h₁) (hlt : h₁ < s) : h₁ < h₁ * Real.cos φ + s * Real.sin φ := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
  have hsc1 : 1 ≤ Real.sin φ + Real.cos φ := by
    have hsq : 1 ≤ (Real.sin φ + Real.cos φ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq φ; nlinarith only [this, hsin_pos, hcos_nn]
    nlinarith only [hsq, hsin_pos, hcos_nn]
  nlinarith only [hsc1, hsin_pos, hh₁, hlt]

/-- Re-parametrized tangent bound (`N1.0`): if `0 ≤ h < 1 / √3 - √3 / 4 = 1 / (4 √3)` and
`1 ≤ h² + s²` with `0 ≤ s`, then `1 / √3 < s` (since `1 - 1 / 48 = 47 / 48 > 1 / 3`). -/
private lemma tangent_gt_inv_sqrt3_r {h s : ℝ} (hh0 : 0 ≤ h)
    (hh_lt : h < 1 / Real.sqrt 3 - Real.sqrt 3 / 4) (hs0 : 0 ≤ s) (hsq : 1 ≤ h ^ 2 + s ^ 2) :
    1 / Real.sqrt 3 < s := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff_eq : 1 / Real.sqrt 3 - Real.sqrt 3 / 4 = 1 / (4 * Real.sqrt 3) := by
    field_simp [hrt3_pos.ne']; nlinarith only [hrt3_sq]
  rw [hdiff_eq] at hh_lt
  have hh_sq : h ^ 2 < 1 / 48 := by
    have h1 : h ^ 2 < (1 / (4 * Real.sqrt 3)) ^ 2 := by
      nlinarith only [hh0, hh_lt, div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hrt3_pos)]
    have h2 : (1 / (4 * Real.sqrt 3)) ^ 2 = 1 / 48 := by
      rw [div_pow, one_pow, mul_pow, hrt3_sq]; norm_num
    linarith
  have hs_sq : (1 / Real.sqrt 3) ^ 2 < s ^ 2 := by
    rw [div_pow, one_pow, hrt3_sq]; linarith
  nlinarith only [hs_sq, hs0, div_pos one_pos hrt3_pos]

/-- **3-Line Intersecting-Cap Cosine Bound at Depth `√3 / 4` (`N1.0`):**
If two caps in `B(p, 1 / √3)` at depths `d₁, d₂ ≥ √3 / 4` intersect, then `0 < cos (φ₁ - φ₂)`
(so the angular gap is strictly less than `π / 2`, because `(√3 / 4)² = 9 / 48 > 7 / 48 = 1/3 - 3/16`). -/
private lemma cos_pos_of_caps_inter_r {p : Plane} {φ₁ φ₂ d₁ d₂ : ℝ}
    (hd₁ : Real.sqrt 3 / 4 ≤ d₁) (hd₂ : Real.sqrt 3 / 4 ≤ d₂)
    {x : Plane} (hxR : dist x p < 1 / Real.sqrt 3)
    (hx1 : d₁ < inner ℝ (x - p) (uVec φ₁)) (hx2 : d₂ < inner ℝ (x - p) (uVec φ₂)) :
    (0 : ℝ) < Real.cos (φ₁ - φ₂) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set w : Plane := x - p
  have hw_sq : ‖w‖ ^ 2 < 1 / 3 := by
    have hlt : ‖w‖ < 1 / Real.sqrt 3 := by rwa [← dist_eq_norm]
    have hsq : ‖w‖ ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      nlinarith only [hlt, norm_nonneg w, div_pos one_pos hrt3_pos]
    rwa [div_pow, one_pow, hrt3_sq] at hsq
  set a : ℝ := inner ℝ w (uVec φ₁)
  set b : ℝ := inner ℝ w (tVec φ₁)
  have ha_gt : Real.sqrt 3 / 4 < a := by linarith
  have h2 : Real.sqrt 3 / 4 < inner ℝ w (uVec φ₂) := by linarith
  have hab_sq : a ^ 2 + b ^ 2 = ‖w‖ ^ 2 := by
    have h := inner_sq_add_det2_sq (uVec φ₁) w
    rw [norm_uVec, one_pow, one_mul, real_inner_comm] at h
    have hdet : det2 (uVec φ₁) w = b := by
      dsimp [b]; rw [inner_plane_eq]; simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hdet] at h; exact h
  have ha_sq : (3 / 16 : ℝ) < a ^ 2 := by
    have hr2 : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, hrt3_sq]; norm_num
    nlinarith only [ha_gt, hr2, hrt3_pos]
  have hb_sq : b ^ 2 < 7 / 48 := by linarith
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
  have hc_eq : Real.cos (φ₂ - φ₁) = Real.cos (φ₁ - φ₂) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [hc_eq] at h2
  have ha_pos : 0 < a := by linarith [div_pos hrt3_pos (by norm_num : (0 : ℝ) < 4)]
  have hlt_bs : Real.sqrt 3 / 4 < b * Real.sin (φ₂ - φ₁) := by nlinarith only [h2, ha_pos, hle]
  have hsq_gt : (3 / 16 : ℝ) < (b * Real.sin (φ₂ - φ₁)) ^ 2 := by
    have hr2 : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, hrt3_sq]; norm_num
    nlinarith only [hlt_bs, hr2, hrt3_pos]
  have hsin_le1 : Real.sin (φ₂ - φ₁) ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (φ₂ - φ₁); nlinarith only [this, sq_nonneg (Real.cos (φ₂ - φ₁))]
  have hprod_le : (b * Real.sin (φ₂ - φ₁)) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow]; nlinarith only [hsin_le1, sq_nonneg b]
  linarith

/-- **Universal Maximal-Edge-Cap Disjointness & Covering Theorem at Depth `√3 / 4` (`N1.0`):** -/
private lemma edge_caps_maximal_disjoint_r {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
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
        inner ℝ (P.v j - p) (uVec (α j.castSucc)) < 1 / Real.sqrt 3 - Real.sqrt 3 / 4) ∧
      (∀ j ∈ Jmax, ∀ r ∈ J,
        inner ℝ (P.v r - p) (uVec (α r.castSucc)) < inner ℝ (P.v j - p) (uVec (α j.castSucc)) →
        ¬ ({x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            Real.sqrt 3 / 4 + inner ℝ (P.v j - p) (uVec (α j.castSucc)) < inner ℝ (x - p) (uVec (α j.castSucc))} ⊆
           {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            Real.sqrt 3 / 4 + inner ℝ (P.v r - p) (uVec (α r.castSucc)) < inner ℝ (x - p) (uVec (α r.castSucc))})) ∧
      (∀ j ∈ J,
        {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
          Real.sqrt 3 / 4 + inner ℝ (P.v j - p) (uVec (α j.castSucc)) < inner ℝ (x - p) (uVec (α j.castSucc))} ⊆
        ⋃ r ∈ Jmax,
          {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            Real.sqrt 3 / 4 + inner ℝ (P.v r - p) (uVec (α r.castSucc)) < inner ℝ (x - p) (uVec (α r.castSucc))}) ∧
      (∀ j₁ ∈ Jmax, ∀ j₂ ∈ Jmax, j₁ ≠ j₂ →
        Disjoint
          {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            Real.sqrt 3 / 4 + inner ℝ (P.v j₁ - p) (uVec (α j₁.castSucc)) < inner ℝ (x - p) (uVec (α j₁.castSucc))}
          {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
            Real.sqrt 3 / 4 + inner ℝ (P.v j₂ - p) (uVec (α j₂.castSucc)) < inner ℝ (x - p) (uVec (α j₂.castSucc))}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hr_pos : 0 < Real.sqrt 3 / 4 := by positivity
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  let Kcap : Fin m → Set Plane := fun j =>
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ Real.sqrt 3 / 4 + h j < inner ℝ (x - p) (uVec (α j.castSucc))}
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
  have hh_lt_of_ne : ∀ j : Fin m, (Kcap j).Nonempty → h j < 1 / Real.sqrt 3 - Real.sqrt 3 / 4 := by
    rintro j ⟨x, hxR, hxin⟩
    have hcs := real_inner_le_norm (x - p) (uVec (α j.castSucc))
    rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
  let Jact : Finset (Fin m) := J.filter fun j => (Kcap j).Nonempty
  let Jmax : Finset (Fin m) := Jact.filter fun j => ¬ ∃ r ∈ Jact, h r < h j ∧ Kcap j ⊆ Kcap r
  have hJmax_sub : Jmax ⊆ J := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hJmax_h : ∀ j ∈ Jmax, 0 ≤ h j ∧ h j < 1 / Real.sqrt 3 - Real.sqrt 3 / 4 := fun j hj =>
    ⟨hh_nn j, hh_lt_of_ne j (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2⟩
  have hJmax_nodom : ∀ j ∈ Jmax, ∀ r ∈ J, h r < h j → ¬ Kcap j ⊆ Kcap r := by
    intro j hj r hr hlt hsub
    have hj_ne : (Kcap j).Nonempty := (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
    have hr_act : r ∈ Jact := Finset.mem_filter.2 ⟨hr, hj_ne.mono hsub⟩
    exact (Finset.mem_filter.1 hj).2 ⟨r, hr_act, hlt, hsub⟩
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
    have hαw_0 : αw 0 = α j₁.castSucc := by simp only [αw, add_zero, j₁.2, ↓reduceDIte]; rfl
    have hαw_tot : αw s - αw 0 < Real.pi / 2 := by rw [hαw_0]; exact hangle_lt
    have hαw_uVec : ∀ t : ℕ, uVec (αw t) = uVec (α (walk t).castSucc) := fun t => by
      dsimp only [αw, walk]; split_ifs with hlt
      · congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
      · rw [uVec_add_two_pi']
    have hαw_tVec : ∀ t : ℕ, tVec (αw t) = tVec (α (walk t).castSucc) := fun t => by
      dsimp only [αw, walk]; split_ifs with hlt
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
    have hwalk_J : ∀ t : ℕ, t ≤ s → walk t ∈ J := fun t ht =>
      hJ_closed j₁ hj₁ j₂ hj₂ s hs_pos hs_lt hwalk_end hαw_tot t ht
    let Rng : Finset ℕ := Finset.range (s + 1)
    have h0Rng : 0 ∈ Rng := Finset.mem_range.2 (by omega)
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image Rng (fun t => h (walk t)) ⟨0, h0Rng⟩
    have ht₀_le : t₀ ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₀_mem)
    set r₀ : Fin m := walk t₀
    have hr₀_J : r₀ ∈ J := hwalk_J t₀ ht₀_le
    have hr₀_h_le : h r₀ ≤ h j₁ := by
      have h0 := ht₀_min 0 h0Rng
      have hw0 : walk 0 = j₁ := Fin.ext (by simp [walk, Nat.mod_eq_of_lt j₁.2])
      rwa [hw0] at h0
    have hr₀_h_lt : h r₀ < 1 / Real.sqrt 3 - Real.sqrt 3 / 4 :=
      lt_of_le_of_lt hr₀_h_le (hh_lt_of_ne j₁ hne₁)
    have habsorb : ∀ a : ℕ, a ≤ s → a ≠ t₀ → Kcap (walk a) ⊆ Kcap r₀ ∧ h r₀ < h (walk a) := by
      intro a ha_le ha_ne
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · set tprev : ℕ := t₀ - 1
        have htprev_eq : tprev + 1 = t₀ := by omega
        have hprev_next : cyclicNext hm0 (walk tprev) = r₀ := by rw [hwalk_next, htprev_eq]
        set w : Plane := P.v r₀
        have hw_dist : 1 ≤ dist p w := (hJ_dist r₀ hr₀_J).1
        set s' : ℝ := -inner ℝ (w - p) (tVec (αw t₀))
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
          have h1 := hh_next_eq (walk tprev); rw [hprev_next] at h1
          rw [← h1, ← hαw_uVec tprev, show αw tprev = αw t₀ - β' by dsimp [β']; ring,
            uVec_sub_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hαw_uVec t₀]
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
          exact tangent_gt_inv_sqrt3_r (hh_nn r₀) hr₀_h_lt hs'_nn hsq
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
              uVec_sub_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hαw_uVec t₀]
            dsimp [h, s']; ring
          dsimp [h]; linarith
        have hsub_cap : Kcap (walk a) ⊆ Kcap r₀ := by
          have hc := edge_cap_subset_cw_r (p := p) (d := Real.sqrt 3 / 4) (θ := αw t₀)
            hr_pos hψ_pos hψ_lt.le hs'_gt ha_ge
          have heq1 : αw t₀ - ψ = αw a := by dsimp [ψ]; ring
          rw [heq1, hαw_uVec a, hαw_uVec t₀] at hc; exact hc
        have hh_lt' : h r₀ < h (walk a) :=
          lt_of_lt_of_le (depth_strict_increase_r hψ_pos hψ_lt.le (hh_nn r₀) (by linarith)) ha_ge
        exact ⟨hsub_cap, hh_lt'⟩
      · set v : Plane := P.v (cyclicNext hm0 r₀)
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
          exact tangent_gt_inv_sqrt3_r (hh_nn r₀) hr₀_h_lt hs'_nn hsq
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
          have hc := edge_cap_subset_ccw_r (p := p) (d := Real.sqrt 3 / 4) (θ := αw t₀)
            hr_pos hφ_pos hφ_lt.le hs'_gt ha_ge
          have heq1 : αw t₀ + φ = αw a := by dsimp [φ]; ring
          rw [heq1, hαw_uVec a, hαw_uVec t₀] at hc; exact hc
        have hh_lt' : h r₀ < h (walk a) :=
          lt_of_lt_of_le (depth_strict_increase_r hφ_pos hφ_lt.le (hh_nn r₀) (by linarith)) ha_ge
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
  have hdisj : ∀ j₁ ∈ Jmax, ∀ j₂ ∈ Jmax, j₁ ≠ j₂ → Disjoint (Kcap j₁) (Kcap j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    have hj₁_act := (Finset.mem_filter.1 hj₁).1
    have hj₂_act := (Finset.mem_filter.1 hj₂).1
    have hj₁_max := (Finset.mem_filter.1 hj₁).2
    have hj₂_max := (Finset.mem_filter.1 hj₂).2
    have hj₁_J := (Finset.mem_filter.1 hj₁_act).1
    have hj₂_J := (Finset.mem_filter.1 hj₂_act).1
    have hcos : (0 : ℝ) < Real.cos (α j₁.castSucc - α j₂.castSucc) :=
      cos_pos_of_caps_inter_r (by linarith [hh_nn j₁]) (by linarith [hh_nn j₂]) hx1.1 hx1.2 hx2.2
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
  exact ⟨Jmax, hJmax_sub, hJmax_h, hJmax_nodom, hcover, hdisj⟩

/-- **Straddle Lemma (`N1.1`):**
For any edge `j` with `0 ≤ h j < 1 / √3 - √3 / 4` whose endpoints `v_L = P.v j` and
`v_R = P.v (cyclicNext j)` are at distance `≥ 1` from `p ∈ K`:
- if `j` fails to straddle on the CCW side (`⟪v_R - p, t_j⟫ ≤ 1 / √3`), then the next CCW edge
  `j₁ = cyclicNext j` strictly dominates `j` (`h j₁ < h j` and `Kcap_r j ⊆ Kcap_r j₁`);
- if `j` fails to straddle on the CW side (`-⟪v_L - p, t_j⟫ ≤ 1 / √3`), then the previous CW edge
  `j₀` (`cyclicNext j₀ = j`) strictly dominates `j` (`h j₀ < h j` and `Kcap_r j ⊆ Kcap_r j₀`). -/
private lemma straddle_or_adjacent_dominates_r {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p : Plane} (hpK : p ∈ convexHull ℝ (E : Set Plane))
    (j : Fin m)
    (hdL : 1 ≤ dist p (P.v j))
    (hdR : 1 ≤ dist p (P.v (cyclicNext (by have := P.hm; omega) j)))
    (hh_lt : inner ℝ (P.v j - p) (uVec (α j.castSucc)) < 1 / Real.sqrt 3 - Real.sqrt 3 / 4) :
    let hm0 : 0 < m := by have := P.hm; omega
    let h : Fin m → ℝ := fun k => inner ℝ (P.v k - p) (uVec (α k.castSucc))
    let Kcap : Fin m → Set Plane := fun k =>
      {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ Real.sqrt 3 / 4 + h k < inner ℝ (x - p) (uVec (α k.castSucc))}
    (1 / Real.sqrt 3 < inner ℝ (P.v (cyclicNext hm0 j) - p) (tVec (α j.castSucc)) ∨
      (h (cyclicNext hm0 j) < h j ∧ Kcap j ⊆ Kcap (cyclicNext hm0 j))) ∧
    (1 / Real.sqrt 3 < -inner ℝ (P.v j - p) (tVec (α j.castSucc)) ∨
      ∃ j₀ : Fin m, cyclicNext hm0 j₀ = j ∧ h j₀ < h j ∧ Kcap j ⊆ Kcap j₀) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hr_pos : 0 < Real.sqrt 3 / 4 := by positivity
  let h : Fin m → ℝ := fun k => inner ℝ (P.v k - p) (uVec (α k.castSucc))
  let Kcap : Fin m → Set Plane := fun k =>
    {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ Real.sqrt 3 / 4 + h k < inner ℝ (x - p) (uVec (α k.castSucc))}
  have hL_pos : ∀ k : Fin m, 0 < dist (P.v k) (P.v (cyclicNext hm0 k)) := fun k =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) k (P.v_inj heq.symm)
  have hh_nn : ∀ k : Fin m, 0 ≤ h k := fun k => by
    have hs := P.support_nonneg k p hpK
    rw [ht_edge k, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    have hneg : inner ℝ (p - P.v k) (uVec (α k.castSucc)) = -h k := by
      dsimp [h]; rw [← inner_neg_left]; congr 1; abel
    nlinarith only [hs, hL_pos k, hneg]
  have hh_next_eq : ∀ k : Fin m, inner ℝ (P.v (cyclicNext hm0 k) - p) (uVec (α k.castSucc)) = h k := fun k => by
    have hsub : P.v (cyclicNext hm0 k) - p = (P.v (cyclicNext hm0 k) - P.v k) + (P.v k - p) := by abel
    rw [hsub, inner_add_left, ht_edge k, real_inner_smul_left]
    have horth : inner ℝ (tVec (α k.castSucc)) (uVec (α k.castSucc)) = 0 := by
      rw [inner_tVec_uVec, sub_self, Real.sin_zero]
    rw [horth, mul_zero, zero_add]
  have huVec_next : ∀ k : Fin m, uVec (α (cyclicNext hm0 k).castSucc) = uVec (α k.succ) := fun k => by
    by_cases hk : k.1 + 1 < m
    · congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hk]
    · have hkm : k.1 + 1 = m := by omega
      have h1 : (cyclicNext hm0 k).castSucc = 0 := Fin.ext (by simp [cyclicNext, hkm])
      have h2 : k.succ = Fin.last m := Fin.ext (by simp [hkm])
      rw [h1, h2, hα_wrap, uVec_add_two_pi']
  have htVec_next : ∀ k : Fin m, tVec (α (cyclicNext hm0 k).castSucc) = tVec (α k.succ) := fun k => by
    by_cases hk : k.1 + 1 < m
    · congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hk]
    · have hkm : k.1 + 1 = m := by omega
      have h1 : (cyclicNext hm0 k).castSucc = 0 := Fin.ext (by simp [cyclicNext, hkm])
      have h2 : k.succ = Fin.last m := Fin.ext (by simp [hkm])
      rw [h1, h2, hα_wrap, tVec_add_two_pi]
  constructor
  · -- CCW side (`v_R = P.v (cyclicNext hm0 j)`):
    set sR : ℝ := inner ℝ (P.v (cyclicNext hm0 j) - p) (tVec (α j.castSucc))
    by_cases hsR : 1 / Real.sqrt 3 < sR
    · exact Or.inl hsR
    · right
      set j₁ : Fin m := cyclicNext hm0 j
      set β : ℝ := α j.succ - α j.castSucc
      have hβ_pos : 0 < β := sub_pos.2 (hα_strict (Fin.castSucc_lt_succ (i := j)))
      have hβ_lt_pi : β < Real.pi := hα_step j
      have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt_pi
      -- Since `h j² + sR² ≥ 1` and `sR ≤ 1/√3`, we MUST have `sR < -1/√3 < 0`!
      have hsqR : 1 ≤ h j ^ 2 + sR ^ 2 := by
        have hid := inner_sq_add_det2_sq (uVec (α j.castSucc)) (P.v j₁ - p)
        rw [norm_uVec, one_pow, one_mul, real_inner_comm, hh_next_eq j] at hid
        have hdet : det2 (uVec (α j.castSucc)) (P.v j₁ - p) = sR := by
          dsimp [sR, j₁]; rw [inner_plane_eq]
          simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [hdet] at hid
        have hdn : 1 ≤ ‖P.v j₁ - p‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith only [hdR]
        linarith
      have hsR_neg : sR < 0 := by
        by_contra hnn; push Not at hnn
        exact hsR (tangent_gt_inv_sqrt3_r (hh_nn j) hh_lt hnn hsqR)
      have hj1_eq : h j₁ = h j * Real.cos β + sR * Real.sin β := by
        dsimp [h, j₁]; rw [huVec_next j, show α j.succ = α j.castSucc + β by dsimp [β]; ring,
          uVec_add_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hh_next_eq j]
        dsimp [h, sR]; ring
      have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
      have hh1_lt : h j₁ < h j := by nlinarith only [hj1_eq, hcos_le1, hh_nn j, hsR_neg, hsin_pos]
      have hcos_pos : 0 < Real.cos β := by
        by_contra hle; push Not at hle
        nlinarith only [hj1_eq, hh_nn j₁, hh_nn j, hle, hsR_neg, hsin_pos]
      have hβ_le_half : β ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hnp : Real.cos β ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [hβ_lt_pi])
        linarith
      -- Express `h j` in terms of `h j₁` and `s' := -⟪v_R - p, tVec α_{j₁}⟫`!
      set s' : ℝ := -inner ℝ (P.v j₁ - p) (tVec (α j.succ))
      have hs'_pos : 0 ≤ s' := by
        have ht_exp : tVec (α j.succ) = (-Real.sin β) • uVec (α j.castSucc) + Real.cos β • tVec (α j.castSucc) := by
          rw [show α j.succ = α j.castSucc + β by dsimp [β]; ring]
          apply plane_ext
          · simp only [tVec, uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Real.sin_add]; ring
          · simp only [tVec, uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_add]; ring
        have hs'_eq : s' = h j * Real.sin β - sR * Real.cos β := by
          dsimp [s']; rw [ht_exp, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, hh_next_eq j]
          dsimp [h, sR]; ring
        nlinarith only [hs'_eq, hh_nn j, hsin_pos, hsR_neg, hcos_pos]
      have hs'_gt : 1 / Real.sqrt 3 < s' := by
        have hsq' : 1 ≤ h j₁ ^ 2 + s' ^ 2 := by
          have hid := inner_sq_add_det2_sq (uVec (α j.succ)) (P.v j₁ - p)
          rw [norm_uVec, one_pow, one_mul, real_inner_comm, ← huVec_next j] at hid
          have hdet : det2 (uVec (α j₁.castSucc)) (P.v j₁ - p) = -s' := by
            dsimp [s']; rw [huVec_next j, inner_plane_eq]
            simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
          rw [hdet, neg_sq] at hid
          have hdn : 1 ≤ ‖P.v j₁ - p‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith only [hdR]
          dsimp [h]; linarith
        exact tangent_gt_inv_sqrt3_r (hh_nn j₁) (lt_trans hh1_lt hh_lt) hs'_pos hsq'
      have hj_from_j1 : h j = h j₁ * Real.cos β + s' * Real.sin β := by
        have h1 := hh_next_eq j
        rw [show α j.castSucc = α j.succ - β by dsimp [β]; ring, uVec_sub_eq, inner_sub_right,
          real_inner_smul_right, real_inner_smul_right, ← huVec_next j] at h1
        dsimp [h, j₁, s'] at h1 ⊢; linarith
      have hsub : Kcap j ⊆ Kcap j₁ := by
        have hc := edge_cap_subset_cw_r (p := p) (d := Real.sqrt 3 / 4) (θ := α j.succ)
          hr_pos hβ_pos hβ_le_half hs'_gt hj_from_j1.ge
        rw [show α j.succ - β = α j.castSucc by dsimp [β]; ring, ← huVec_next j] at hc
        exact hc
      exact ⟨hh1_lt, hsub⟩
  · -- CW side (`v_L = P.v j`):
    set sL : ℝ := -inner ℝ (P.v j - p) (tVec (α j.castSucc))
    by_cases hsL : 1 / Real.sqrt 3 < sL
    · exact Or.inl hsL
    · right
      obtain ⟨j₀, hj₀_next⟩ := cyclicPrev_local hm0 j
      refine ⟨j₀, hj₀_next, ?_⟩
      set β : ℝ := α j₀.succ - α j₀.castSucc
      have hβ_pos : 0 < β := sub_pos.2 (hα_strict (Fin.castSucc_lt_succ (i := j₀)))
      have hβ_lt_pi : β < Real.pi := hα_step j₀
      have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt_pi
      have hu_j : uVec (α j.castSucc) = uVec (α j₀.succ) := by rw [← hj₀_next, huVec_next j₀]
      have ht_j : tVec (α j.castSucc) = tVec (α j₀.succ) := by rw [← hj₀_next, htVec_next j₀]
      have hsqL : 1 ≤ h j ^ 2 + sL ^ 2 := by
        have hid := inner_sq_add_det2_sq (uVec (α j.castSucc)) (P.v j - p)
        rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
        have hdet : det2 (uVec (α j.castSucc)) (P.v j - p) = -sL := by
          dsimp [sL]; rw [inner_plane_eq]
          simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [hdet, neg_sq] at hid
        have hdn : 1 ≤ ‖P.v j - p‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith only [hdL]
        dsimp [h]; linarith
      have hsL_neg : sL < 0 := by
        by_contra hnn; push Not at hnn
        exact hsL (tangent_gt_inv_sqrt3_r (hh_nn j) hh_lt hnn hsqL)
      have hj0_eq : h j₀ = h j * Real.cos β + sL * Real.sin β := by
        have h1 := hh_next_eq j₀; rw [hj₀_next] at h1
        rw [← h1, show α j₀.castSucc = α j₀.succ - β by dsimp [β]; ring, uVec_sub_eq,
          inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hu_j, ← ht_j]
        dsimp [h, sL]; ring
      have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
      have hh0_lt : h j₀ < h j := by nlinarith only [hj0_eq, hcos_le1, hh_nn j, hsL_neg, hsin_pos]
      have hcos_pos : 0 < Real.cos β := by
        by_contra hle; push Not at hle
        nlinarith only [hj0_eq, hh_nn j₀, hh_nn j, hle, hsL_neg, hsin_pos]
      have hβ_le_half : β ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hnp : Real.cos β ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [hβ_lt_pi])
        linarith
      set s' : ℝ := inner ℝ (P.v j - p) (tVec (α j₀.castSucc))
      have hs'_pos : 0 ≤ s' := by
        have ht_exp : tVec (α j₀.castSucc) = Real.sin β • uVec (α j₀.succ) + Real.cos β • tVec (α j₀.succ) := by
          rw [show α j₀.castSucc = α j₀.succ - β by dsimp [β]; ring]
          apply plane_ext
          · simp only [tVec, uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Real.sin_sub]; ring
          · simp only [tVec, uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_sub]; ring
        have hs'_eq : s' = h j * Real.sin β - sL * Real.cos β := by
          dsimp [s']; rw [ht_exp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            ← hu_j, ← ht_j]
          dsimp [h, sL]; ring
        nlinarith only [hs'_eq, hh_nn j, hsin_pos, hsL_neg, hcos_pos]
      have hs'_gt : 1 / Real.sqrt 3 < s' := by
        have hsq' : 1 ≤ h j₀ ^ 2 + s' ^ 2 := by
          have hid := inner_sq_add_det2_sq (uVec (α j₀.castSucc)) (P.v j - p)
          rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
          have h1 := hh_next_eq j₀; rw [hj₀_next] at h1
          rw [h1] at hid
          have hdet : det2 (uVec (α j₀.castSucc)) (P.v j - p) = s' := by
            dsimp [s']; rw [inner_plane_eq]
            simp only [det2, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
          rw [hdet] at hid
          have hdn : 1 ≤ ‖P.v j - p‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; nlinarith only [hdL]
          linarith
        exact tangent_gt_inv_sqrt3_r (hh_nn j₀) (lt_trans hh0_lt hh_lt) hs'_pos hsq'
      have hj_from_j0 : h j = h j₀ * Real.cos β + s' * Real.sin β := by
        dsimp [h]; rw [hu_j, show α j₀.succ = α j₀.castSucc + β by dsimp [β]; ring, uVec_add_eq,
          inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h1 := hh_next_eq j₀; rw [hj₀_next] at h1
        rw [h1]; dsimp [s']; ring
      have hsub : Kcap j ⊆ Kcap j₀ := by
        have hc := edge_cap_subset_ccw_r (p := p) (d := Real.sqrt 3 / 4) (θ := α j₀.castSucc)
          hr_pos hβ_pos hβ_le_half hs'_gt hj_from_j0.ge
        rw [show α j₀.castSucc + β = α j₀.succ by dsimp [β]; ring, ← hu_j] at hc
        exact hc
      exact ⟨hh0_lt, hsub⟩

/-- Exact volume of an open half-disc `{x | dist x p < R ∧ inner ℝ (x - p) u < 0}` (`‖u‖ = 1`). -/
private lemma volume_open_halfDisc_plane (p u : Plane) (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    volume ({x : Plane | dist x p < R ∧ inner ℝ (x - p) u < 0}) =
      ENNReal.ofReal (Real.pi * R ^ 2 / 2) := by
  let v : Plane := !₂[-(u 1), u 0]
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [norm_sq_plane]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rw [norm_sq_plane] at hu2; linarith
    nlinarith only [hsq, norm_nonneg v]
  have horth : inner ℝ u v = 0 := by
    rw [inner_plane_eq]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let iso := orthoFrameIsometry p u v hu hv horth
  have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h22 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h21 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact horth
  have hiso0 : iso 0 = p := by rw [orthoFrameIsometry_apply]; simp
  set Hneg : Set Plane := {z : Plane | ‖z‖ < R ∧ z 0 < 0}
  set Hpos : Set Plane := {z : Plane | ‖z‖ < R ∧ 0 < z 0}
  set Hz : Set Plane := {z : Plane | ‖z‖ < R ∧ z 0 = 0}
  have hImg : {x : Plane | dist x p < R ∧ inner ℝ (x - p) u < 0} = iso '' Hneg := by
    ext x; constructor
    · rintro ⟨hd, hu_lt⟩
      refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
      have hnorm : ‖iso.symm x‖ < R := by
        rw [← dist_zero_right, ← iso.dist_eq, iso.apply_symm_apply, hiso0]; exact hd
      set z := iso.symm x
      have hsub : x - p = (z 0) • u + (z 1) • v := by
        have hax : p + (z 0) • u + (z 1) • v = x := by
          rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
        rw [← hax]; abel
      have hc0 : z 0 = inner ℝ (x - p) u := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      exact ⟨hnorm, by rw [hc0]; exact hu_lt⟩
    · rintro ⟨z, ⟨hzR, hz0⟩, rfl⟩
      have hd : dist (iso z) p < R := by rw [← hiso0, iso.dist_eq, dist_zero_right]; exact hzR
      have hsub : iso z - p = (z 0) • u + (z 1) • v := by rw [orthoFrameIsometry_apply]; abel
      have hc0 : inner ℝ (iso z - p) u = z 0 := by
        rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
      exact ⟨hd, by rw [hc0]; exact hz0⟩
  have hneg_eq_pos : volume Hneg = volume Hpos := by
    have himg : Hpos = (fun z : Plane => -z) '' Hneg := by
      ext z; simp only [Hpos, Hneg, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro ⟨hR', hz⟩; exact ⟨-z, ⟨by simpa using hR', by simp; linarith⟩, by simp⟩
      · rintro ⟨w, ⟨hR', hw⟩, rfl⟩; exact ⟨by simpa using hR', by simp; linarith⟩
    rw [himg, show (fun z : Plane => -z) '' Hneg = (fun z : Plane => -z) ⁻¹' Hneg by
      ext z; simp only [Set.mem_image, Set.mem_preimage]; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨-z, hz, by simp⟩, Measure.measure_preimage_neg]
  have hHz0 : volume Hz = 0 := by
    have hsub : Hz ⊆ {z : Plane | inner ℝ (z - 0) (uVec 0) = 0} := by
      intro z ⟨_, hz0⟩
      simp only [Set.mem_ofPred_eq, sub_zero, inner_plane_eq, uVec, Real.cos_zero, Real.sin_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    exact measure_mono_null hsub (volume_affine_line_zero 0 (uVec 0) (norm_uVec 0) 0)
  have hball_eq : Metric.ball (0 : Plane) R = Hneg ∪ Hpos ∪ Hz := by
    ext z; simp only [Metric.mem_ball, dist_zero_right, Hneg, Hpos, Hz, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hR'; rcases lt_trichotomy (z 0) 0 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hR', h1⟩)
      · exact Or.inr ⟨hR', h2⟩
      · exact Or.inl (Or.inr ⟨hR', h3⟩)
    · rintro ((⟨hR', _⟩ | ⟨hR', _⟩) | ⟨hR', _⟩) <;> exact hR'
  have hcont0 : Continuous (fun z : Plane => z 0) :=
    (continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hHpos_meas : MeasurableSet Hpos :=
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hcont0)).measurableSet
  have hHneg_meas : MeasurableSet Hneg :=
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hcont0 continuous_const)).measurableSet
  have hHz_meas : MeasurableSet Hz :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isClosed_eq hcont0 continuous_const).measurableSet
  have hdisj1 : Disjoint Hneg Hpos := Set.disjoint_left.2 fun z h1 h2 => by linarith [h1.2, h2.2]
  have hdisj2 : Disjoint (Hneg ∪ Hpos) Hz :=
    Set.disjoint_left.2 fun z h1 h2 => by
      rcases h1 with h1 | h1 <;> linarith [h1.2, h2.2]
  have hvol_ball : volume (Metric.ball (0 : Plane) R) = volume Hneg + volume Hneg := by
    rw [hball_eq, measure_union hdisj2 hHz_meas, hHz0, add_zero,
      measure_union hdisj1 hHpos_meas, hneg_eq_pos]
  rw [volume_ball_plane 0 hR] at hvol_ball
  have hHneg_fin : volume Hneg ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := 0) (r := R)).ne
      (measure_mono fun z hz => by rw [Metric.mem_ball, dist_zero_right]; exact hz.1)
  have htr := congrArg ENNReal.toReal hvol_ball
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hHneg_fin hHneg_fin] at htr
  rw [hImg, volume_orthoFrameIsometry_image, ← ENNReal.ofReal_toReal hHneg_fin]
  congr 1; linarith

/-- Exact volume of an open oriented rectangle
`{x | inner ℝ (x - p₀) u ∈ Ioo a b ∧ inner ℝ (x - p₀) v ∈ Ioo c d}`. -/
private lemma volume_oriented_open_rect_plane (p₀ u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : inner ℝ u v = 0) {a b c d : ℝ} (hab : a ≤ b) :
    volume ({x : Plane | inner ℝ (x - p₀) u ∈ Set.Ioo a b ∧ inner ℝ (x - p₀) v ∈ Set.Ioo c d}) =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let iso := orthoFrameIsometry p₀ u v hu hv horth
  have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h22 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h21 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact horth
  have hImg : {x : Plane | inner ℝ (x - p₀) u ∈ Set.Ioo a b ∧ inner ℝ (x - p₀) v ∈ Set.Ioo c d} =
      iso '' {z : Plane | z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo c d} := by
    ext x; constructor
    · rintro ⟨hu_m, hv_m⟩
      refine ⟨iso.symm x, ?_, iso.apply_symm_apply x⟩
      set z := iso.symm x
      have hsub : x - p₀ = (z 0) • u + (z 1) • v := by
        have hax : p₀ + (z 0) • u + (z 1) • v = x := by
          rw [← orthoFrameIsometry_apply]; exact iso.apply_symm_apply x
        rw [← hax]; abel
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
  rw [hImg, volume_orthoFrameIsometry_image, volume_plane_eq_prod]
  have hprod : planeToProd '' {z : Plane | z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo c d} =
      Set.Ioo a b ×ˢ Set.Ioo c d := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, planeToProd_apply]
    constructor
    · rintro ⟨z, hz, heq⟩; injection heq with h1 h2; rw [← h1, ← h2]; exact hz
    · intro h; exact ⟨!₂[x, y], h, by simp⟩
  rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]

/-- The closed Voronoi cell `W_closed p = {x ∈ Q | ∀ q ∈ A, dist x p ≤ dist x q}` is convex and has
the exact same Lebesgue measure as the strict Voronoi cell `W_open p`. -/
private lemma convex_W_closed_and_volume_eq {A : Finset Plane} {K : Set Plane} (hK : Convex ℝ K)
    {r : ℝ} (p : Plane) :
    let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ r}
    let W_open : Set Plane := {x : Plane | x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}
    let W_closed : Set Plane := {x : Plane | x ∈ Q ∧ ∀ q ∈ A, dist x p ≤ dist x q}
    Convex ℝ W_closed ∧ volume W_open = volume W_closed := by
  intro Q W_open W_closed
  have hQ_conv : Convex ℝ Q := by
    intro x₁ ⟨y₁, hy₁, h1⟩ x₂ ⟨y₂, hy₂, h2⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hK hy₁ hy₂ ha hb hab, ?_⟩
    have hsub : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
      rw [smul_sub, smul_sub]; abel
    calc dist (a • x₁ + b • x₂) (a • y₁ + b • y₂)
        = ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ := by rw [dist_eq_norm, hsub]
      _ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
      _ = a * dist x₁ y₁ + b * dist x₂ y₂ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
              abs_of_nonneg hb, dist_eq_norm, dist_eq_norm]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]
  have hW_conv : Convex ℝ W_closed := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    refine ⟨hQ_conv hx₁.1 hx₂.1 ha hb hab, fun q hq => ?_⟩
    by_cases hqp : q = p
    · rw [hqp]
    · -- Direct half-space check via `2⟪x - p, q - p⟫ ≤ ‖q - p‖²`:
      have hiff : ∀ x : Plane, dist x p ≤ dist x q ↔ 2 * inner ℝ (x - p) (q - p) ≤ ‖q - p‖ ^ 2 := by
        intro x
        have hexp : dist x q ^ 2 - dist x p ^ 2 = ‖q - p‖ ^ 2 - 2 * inner ℝ (x - p) (q - p) := by
          rw [dist_eq_norm, dist_eq_norm, show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real]; ring
        constructor
        · intro h
          have hsq : dist x p ^ 2 ≤ dist x q ^ 2 := by
            nlinarith only [h, dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]
          linarith
        · intro h
          have hsq : dist x p ^ 2 ≤ dist x q ^ 2 := by linarith
          nlinarith only [hsq, dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]
      rw [hiff]
      have hle1 := (hiff x₁).1 (hx₁.2 q hq)
      have hle2 := (hiff x₂).1 (hx₂.2 q hq)
      have hsub : (a • x₁ + b • x₂) - p = a • (x₁ - p) + b • (x₂ - p) := by
        rw [smul_sub, smul_sub]
        have : p = a • p + b • p := by rw [← add_smul, hab, one_smul]
        conv_lhs => rw [this]
        abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith only [hle1, hle2, ha, hb, hab]
  refine ⟨hW_conv, le_antisymm (measure_mono fun x hx => ⟨hx.1, fun q hq => by
    by_cases hqp : q = p
    · rw [hqp]
    · exact (hx.2 q hq hqp).le⟩) ?_⟩
  -- `W_closed \ W_open ⊆ ⋃ q ∈ A.erase p, {x | dist x p = dist x q}`, a finite union of measure-0 lines!
  have hdiff_sub : W_closed ⊆ W_open ∪ ⋃ q ∈ A.erase p, {x : Plane | dist x p = dist x q} := by
    intro x hx
    by_cases hopen : ∀ q ∈ A, q ≠ p → dist x p < dist x q
    · exact Or.inl ⟨hx.1, hopen⟩
    · push Not at hopen
      obtain ⟨q, hqA, hqp, hle⟩ := hopen
      exact Or.inr (Set.mem_biUnion (Finset.mem_erase.2 ⟨hqp, hqA⟩) (le_antisymm (hx.2 q hqA) hle))
  have hline_zero : ∀ q ∈ A.erase p, volume ({x : Plane | dist x p = dist x q}) = 0 := by
    intro q hq
    have hqp : p ≠ q := (Finset.mem_erase.1 hq).1.symm
    have hsub : {x : Plane | dist x p = dist x q} ⊆
        {x : Plane | inner ℝ (x - p) (uVec (angle2 (q - p))) = dist p q / 2} := by
      intro x hx
      have hxeq : dist x p = dist x q := hx
      exact le_antisymm
        (by by_contra hgt; push Not at hgt
            exact absurd ((dist_lt_iff_inner_angle2 hqp).2 hgt) (by linarith))
        ((dist_le_iff_inner_angle2 hqp).1 hxeq.ge)
    exact measure_mono_null hsub (volume_affine_line_zero p _ (norm_uVec _) _)
  calc volume W_closed
      ≤ volume (W_open ∪ ⋃ q ∈ A.erase p, {x : Plane | dist x p = dist x q}) := measure_mono hdiff_sub
    _ ≤ volume W_open + volume (⋃ q ∈ A.erase p, {x : Plane | dist x p = dist x q}) := measure_union_le _ _
    _ ≤ volume W_open + ∑ q ∈ A.erase p, volume ({x : Plane | dist x p = dist x q}) :=
        add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ = volume W_open := by rw [Finset.sum_eq_zero hline_zero, add_zero]

/-- **Two-Triangle Convex Quadrilateral Volume Lower Bound:**
If `W` is convex, `P₀, P₁, P₂, P₃ ∈ W`, and both triangles `(P₀, P₁, P₂)` and `(P₀, P₂, P₃)` are
positively oriented (`0 < det2 (P₁ - P₀) (P₂ - P₀)` and `0 < det2 (P₂ - P₀) (P₃ - P₀)`), then
`ENNReal.ofReal ((det2 (P₁ - P₀) (P₂ - P₀) + det2 (P₂ - P₀) (P₃ - P₀)) / 2) ≤ volume W`. -/
private lemma two_triangle_quad_vol {W : Set Plane} (hW : Convex ℝ W)
    {P₀ P₁ P₂ P₃ : Plane} (h0 : P₀ ∈ W) (h1 : P₁ ∈ W) (h2 : P₂ ∈ W) (h3 : P₃ ∈ W)
    (hd1 : 0 < det2 (P₁ - P₀) (P₂ - P₀)) (hd2 : 0 < det2 (P₂ - P₀) (P₃ - P₀)) :
    ENNReal.ofReal ((det2 (P₁ - P₀) (P₂ - P₀) + det2 (P₂ - P₀) (P₃ - P₀)) / 2) ≤ volume W := by
  set T₁ : Set Plane := convexHull ℝ ({P₀, P₁, P₂} : Set Plane)
  set T₂ : Set Plane := convexHull ℝ ({P₀, P₂, P₃} : Set Plane)
  have hT1_sub : T₁ ⊆ W := convexHull_min (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) hW
  have hT2_sub : T₂ ⊆ W := convexHull_min (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) hW
  -- Any `x ∈ T₁ ∩ T₂` lies on the diagonal line `{x | det2 (P₂ - P₀) (x - P₀) = 0}`, of measure `0`!
  have hP20_ne : P₂ - P₀ ≠ 0 := by
    intro h0'; rw [h0'] at hd1; simp [det2] at hd1
  set u : Plane := tVec (angle2 (P₂ - P₀))
  have hu : ‖u‖ = 1 := norm_tVec _
  have hdet_eq : ∀ x : Plane, det2 (P₂ - P₀) (x - P₀) = ‖P₂ - P₀‖ * inner ℝ (x - P₀) u := by
    intro x
    have h := eq_norm_smul_uVec_angle2 (P₂ - P₀)
    conv_lhs => rw [h]
    rw [det2_smul_left]
    congr 1
    dsimp [u]; rw [inner_plane_eq]
    simp only [det2, uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hT1_le : ∀ x ∈ T₁, det2 (P₂ - P₀) (x - P₀) ≤ 0 := by
    intro x hx
    dsimp only [T₁] at hx
    have hfin : ({P₀, P₁, P₂} : Set Plane) = (({P₀, P₁, P₂} : Finset Plane) : Set Plane) := by simp
    rw [hfin] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := mem_convexHull_finset_iff.1 hx
    have hsub : x - P₀ = ∑ z ∈ ({P₀, P₁, P₂} : Finset Plane), w z • (z - P₀) := by
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwx]
    have hdet_sum : ∀ (S : Finset Plane) (f : Plane → Plane),
        det2 (P₂ - P₀) (∑ z ∈ S, f z) = ∑ z ∈ S, det2 (P₂ - P₀) (f z) := by
      intro S f; induction S using Finset.induction_on with
      | empty => simp [det2]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det2_add_right, ih]
    rw [hsub, hdet_sum]
    refine Finset.sum_nonpos fun z hz => ?_
    rw [det2_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos (hw0 z hz) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h
    · rw [h]; simp [det2]
    · rw [h]
      have hswap : det2 (P₂ - P₀) (P₁ - P₀) = -det2 (P₁ - P₀) (P₂ - P₀) := by
        simp only [det2]; ring
      linarith
    · rw [h, det2_self]
  have hT2_ge : ∀ x ∈ T₂, 0 ≤ det2 (P₂ - P₀) (x - P₀) := by
    intro x hx
    dsimp only [T₂] at hx
    have hfin : ({P₀, P₂, P₃} : Set Plane) = (({P₀, P₂, P₃} : Finset Plane) : Set Plane) := by simp
    rw [hfin] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := mem_convexHull_finset_iff.1 hx
    have hsub : x - P₀ = ∑ z ∈ ({P₀, P₂, P₃} : Finset Plane), w z • (z - P₀) := by
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hwx]
    have hdet_sum : ∀ (S : Finset Plane) (f : Plane → Plane),
        det2 (P₂ - P₀) (∑ z ∈ S, f z) = ∑ z ∈ S, det2 (P₂ - P₀) (f z) := by
      intro S f; induction S using Finset.induction_on with
      | empty => simp [det2]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det2_add_right, ih]
    rw [hsub, hdet_sum]
    refine Finset.sum_nonneg fun z hz => ?_
    rw [det2_smul_right]
    refine mul_nonneg (hw0 z hz) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h
    · rw [h]; simp [det2]
    · rw [h, det2_self]
    · rw [h]; exact hd2.le
  have hinter_zero : volume (T₁ ∩ T₂) = 0 := by
    have hsub : T₁ ∩ T₂ ⊆ {x : Plane | inner ℝ (x - P₀) u = 0} := by
      intro x ⟨hx1, hx2⟩
      have h0' : det2 (P₂ - P₀) (x - P₀) = 0 := le_antisymm (hT1_le x hx1) (hT2_ge x hx2)
      rw [hdet_eq] at h0'
      exact (mul_eq_zero.1 h0').resolve_left (norm_ne_zero_iff.2 hP20_ne)
    exact measure_mono_null hsub (volume_affine_line_zero P₀ u hu 0)
  have hT2_meas : MeasurableSet T₂ := by
    have hfin : ({P₀, P₂, P₃} : Set Plane).Finite := by simp
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet
  have hT1_vol : volume T₁ = ENNReal.ofReal (det2 (P₁ - P₀) (P₂ - P₀) / 2) := by
    rw [volume_triangle_plane, abs_of_pos hd1]
  have hT2_vol : volume T₂ = ENNReal.ofReal (det2 (P₂ - P₀) (P₃ - P₀) / 2) := by
    rw [volume_triangle_plane, abs_of_pos hd2]
  have hunion_vol : volume (T₁ ∪ T₂) = volume T₁ + volume T₂ := by
    have h := measure_union_add_inter T₁ hT2_meas (μ := (volume : Measure Plane))
    rw [hinter_zero, add_zero] at h; exact h
  calc ENNReal.ofReal ((det2 (P₁ - P₀) (P₂ - P₀) + det2 (P₂ - P₀) (P₃ - P₀)) / 2)
      = ENNReal.ofReal (det2 (P₁ - P₀) (P₂ - P₀) / 2) +
          ENNReal.ofReal (det2 (P₂ - P₀) (P₃ - P₀) / 2) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    _ = volume (T₁ ∪ T₂) := by rw [hunion_vol, hT1_vol, hT2_vol]
    _ ≤ volume W := measure_mono (Set.union_subset hT1_sub hT2_sub)

/-- **Closed Ear Rectangle Inclusion (`R_ear(h) ⊆ W_closed p`):**
For any edge `j` of `P` with `0 ≤ h j ≤ 1 / 2 - √3 / 4` that straddles `p ∈ A` by `> 1 / 2` on
both sides (`⟪v_L - p, t_j⟫ < -1 / 2` and `1 / 2 < ⟪v_R - p, t_j⟫`), the entire closed ear rectangle
`R_ear(h j) = {x | ⟪x - p, u_j⟫ ∈ Icc 0 (√3/4 + h j) ∧ ⟪x - p, t_j⟫ ∈ Icc (-(1 - h j)/2) ((1 - h j)/2)}`
lies inside `W_closed p = V_closed(p) ∩ Q_{√3/4}(K)`! -/
private lemma R_ear_subset_W_closed {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ}
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p : Plane} (hpA : p ∈ A) (j : Fin m)
    (hh_nn : 0 ≤ inner ℝ (P.v j - p) (uVec (α j.castSucc)))
    (hh_le : inner ℝ (P.v j - p) (uVec (α j.castSucc)) ≤ 1 / 2 - Real.sqrt 3 / 4)
    (hsL : 1 / 2 < -inner ℝ (P.v j - p) (tVec (α j.castSucc)))
    (hsR : 1 / 2 < inner ℝ (P.v (cyclicNext (by have := P.hm; omega) j) - p) (tVec (α j.castSucc))) :
    let h₁ := inner ℝ (P.v j - p) (uVec (α j.castSucc))
    let K : Set Plane := convexHull ℝ ((extremePts A : Finset Plane) : Set Plane)
    {x : Plane | inner ℝ (x - p) (uVec (α j.castSucc)) ∈ Set.Icc 0 (Real.sqrt 3 / 4 + h₁) ∧
                 inner ℝ (x - p) (tVec (α j.castSucc)) ∈ Set.Icc (-(1 - h₁) / 2) ((1 - h₁) / 2)} ⊆
    {x : Plane | (∃ y ∈ K, dist x y ≤ Real.sqrt 3 / 4) ∧ ∀ q ∈ A, dist x p ≤ dist x q} := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set u₁ : Plane := uVec (α j.castSucc)
  set t₁ : Plane := tVec (α j.castSucc)
  set h₁ : ℝ := inner ℝ (P.v j - p) u₁
  set K : Set Plane := convexHull ℝ ((extremePts A : Finset Plane) : Set Plane)
  have hLj_pos : 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := dist_pos.2 fun h =>
    cyclicNext_ne_self (by omega) j (P.v_inj h.symm)
  have hsup_K : ∀ z ∈ K, inner ℝ (z - p) u₁ ≤ h₁ := fun z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    have hsub : z - P.v j = (z - p) - (P.v j - p) := by abel
    rw [hsub, inner_sub_left] at hs
    dsimp [h₁, u₁]; nlinarith only [hs, hLj_pos]
  have hcoord_eq : ∀ w : Plane, w = inner ℝ w u₁ • u₁ + inner ℝ w t₁ • t₁ := fun w => by
    have hd := plane_decomp_uVec_tVec (α j.castSucc) w
    have hdet : det2 u₁ w = inner ℝ w t₁ := by
      rw [inner_plane_eq]; simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [real_inner_comm] at hd
    rwa [← hdet]
  have hinner_decomp : ∀ w₁ w₂ : Plane,
      inner ℝ w₁ w₂ = inner ℝ w₁ u₁ * inner ℝ w₂ u₁ + inner ℝ w₁ t₁ * inner ℝ w₂ t₁ := fun w₁ w₂ => by
    have huu : inner ℝ u₁ u₁ = 1 := by rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
    have htt : inner ℝ t₁ t₁ = 1 := by rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
    have hut : inner ℝ u₁ t₁ = 0 := by
      rw [inner_plane_eq]; simp only [u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have htu : inner ℝ t₁ u₁ = 0 := by rw [real_inner_comm]; exact hut
    conv_lhs => rw [hcoord_eq w₁, hcoord_eq w₂]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, htt, hut, htu]; ring
  dsimp only
  intro x ⟨⟨hb0, hb1⟩, ⟨ha0, ha1⟩⟩
  set b : ℝ := inner ℝ (x - p) u₁
  set a : ℝ := inner ℝ (x - p) t₁
  constructor
  · -- Part 1: `x ∈ Q_{√3/4}(K)` via foot `y = p + h₁ • u₁ + a • t₁ ∈ seg[P.v j, P.v (cyclicNext j)] ⊆ K`!
    set y : Plane := p + h₁ • u₁ + a • t₁
    set tL : ℝ := inner ℝ (P.v j - p) t₁
    set tR : ℝ := inner ℝ (P.v (cyclicNext hm0 j) - p) t₁
    have htL_lt : tL < a := by dsimp [tL]; linarith
    have ha_lt_tR : a < tR := by dsimp [tR]; linarith
    have ht_diff_pos : 0 < tR - tL := by linarith
    set lam : ℝ := (a - tL) / (tR - tL)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) ht_diff_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one ht_diff_pos).2 (by linarith)
    have hh_next : inner ℝ (P.v (cyclicNext hm0 j) - p) u₁ = h₁ := by
      have hsub : P.v (cyclicNext hm0 j) - p = (P.v (cyclicNext hm0 j) - P.v j) + (P.v j - p) := by abel
      rw [hsub, inner_add_left, ht_edge j, real_inner_smul_left]
      have horth : inner ℝ t₁ u₁ = 0 := by rw [inner_tVec_uVec, sub_self, Real.sin_zero]
      rw [horth, mul_zero, zero_add]
    have hy_combo : y = (1 - lam) • P.v j + lam • P.v (cyclicNext hm0 j) := by
      have hsub1 : P.v j - p = h₁ • u₁ + tL • t₁ := hcoord_eq (P.v j - p)
      have hsub2 : P.v (cyclicNext hm0 j) - p = h₁ • u₁ + tR • t₁ := by
        have := hcoord_eq (P.v (cyclicNext hm0 j) - p); rwa [hh_next] at this
      have hcombo_t : (1 - lam) * tL + lam * tR = a := by
        dsimp [lam]; field_simp [ht_diff_pos.ne']; ring
      have hdiff : ((1 - lam) • P.v j + lam • P.v (cyclicNext hm0 j)) - p = h₁ • u₁ + a • t₁ := by
        have hp_eq : p = (1 - lam) • p + lam • p := by rw [← add_smul]; simp
        calc ((1 - lam) • P.v j + lam • P.v (cyclicNext hm0 j)) - p
            = (1 - lam) • (P.v j - p) + lam • (P.v (cyclicNext hm0 j) - p) := by module
          _ = (1 - lam) • (h₁ • u₁ + tL • t₁) + lam • (h₁ • u₁ + tR • t₁) := by rw [hsub1, hsub2]
          _ = ((1 - lam) * h₁ + lam * h₁) • u₁ + ((1 - lam) * tL + lam * tR) • t₁ := by module
          _ = h₁ • u₁ + a • t₁ := by rw [hcombo_t, show (1 - lam) * h₁ + lam * h₁ = h₁ by ring]
      have : y - p = h₁ • u₁ + a • t₁ := by dsimp [y]; abel
      exact sub_eq_zero.1 (by rw [show y - ((1 - lam) • P.v j + lam • P.v (cyclicNext hm0 j)) =
        (y - p) - (((1 - lam) • P.v j + lam • P.v (cyclicNext hm0 j)) - p) by abel, this, hdiff, sub_self])
    have hyK : y ∈ K := by
      rw [hy_combo]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (P.v_mem j))
        (subset_convexHull ℝ _ (P.v_mem _)) (sub_nonneg.2 hlam1) hlam0 (by ring)
    refine ⟨y, hyK, ?_⟩
    have hxy : x - y = (b - h₁) • u₁ := by
      have hx_sub : x - p = b • u₁ + a • t₁ := hcoord_eq (x - p)
      have hy_sub : y - p = h₁ • u₁ + a • t₁ := by dsimp [y]; abel
      calc x - y = (x - p) - (y - p) := by abel
        _ = (b • u₁ + a • t₁) - (h₁ • u₁ + a • t₁) := by rw [hx_sub, hy_sub]
        _ = (b - h₁) • u₁ := by module
    rw [dist_eq_norm, hxy, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs, abs_le]
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3_gt : (1 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
    constructor <;> linarith
  · -- Part 2: `x ∈ V_closed(p)` via 3-line `nlinarith` (`r² - (1 - h₁) r - h₁ = (r - 1)(r + h₁) ≥ 0`)!
    intro q hqA
    by_cases hqp : q = p
    · rw [hqp]
    · have hqK : q ∈ K := by
        have : q ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hqA
        rwa [convexHull_extremePts A] at this
      have h1 : 1 ≤ dist p q := one_le_dist_of_isSeparated' hsep hpA hqA (Ne.symm hqp)
      set r_q : ℝ := ‖q - p‖
      have hrq_ge1 : 1 ≤ r_q := by dsimp [r_q]; rw [← dist_eq_norm, dist_comm]; exact h1
      set uq : ℝ := inner ℝ (q - p) u₁
      set tq : ℝ := inner ℝ (q - p) t₁
      have huq_le : uq ≤ h₁ := hsup_K q hqK
      have htq_abs : |tq| ≤ r_q := by
        have h := abs_real_inner_le_norm (q - p) t₁
        rwa [norm_tVec, mul_one] at h
      have ha_abs : |a| ≤ (1 - h₁) / 2 := abs_le.2 ⟨by linarith, ha1⟩
      have h2at : 2 * (a * tq) ≤ (1 - h₁) * r_q := by
        have hmul : |a| * |tq| ≤ ((1 - h₁) / 2) * r_q :=
          mul_le_mul ha_abs htq_abs (abs_nonneg tq) (by linarith)
        have hle := le_abs_self (a * tq)
        rw [abs_mul] at hle; linarith
      have h2in : 2 * inner ℝ (x - p) (q - p) ≤ r_q ^ 2 := by
        rw [hinner_decomp (x - p) (q - p)]
        change 2 * (b * uq + a * tq) ≤ r_q ^ 2
        by_cases huq0 : uq ≤ 0
        · have hbu : b * uq ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0 huq0
          nlinarith only [hbu, h2at, hrq_ge1, hh_nn]
        · push Not at huq0
          have hbu : 2 * (b * uq) ≤ (Real.sqrt 3 / 2 + 2 * h₁) * h₁ := by
            nlinarith only [hb0, hb1, huq0, huq_le, hh_nn, Real.sqrt_nonneg 3]
          have hfac : h₁ ≤ r_q ^ 2 - (1 - h₁) * r_q := by
            nlinarith only [hrq_ge1, hh_nn]
          nlinarith only [hbu, h2at, hfac, hh_nn, hh_le]
      have hexp : dist x q ^ 2 - dist x p ^ 2 = r_q ^ 2 - 2 * inner ℝ (x - p) (q - p) := by
        dsimp [r_q]; rw [dist_eq_norm, dist_eq_norm, show x - q = (x - p) - (q - p) by abel,
          norm_sub_sq_real]; ring
      nlinarith only [hexp, h2in, dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]

/-! ### 3. Sharp Interior Voronoi Cell Lower Bound (`p ∈ A \ E`, `volume (W p) ≥ √3 / 2`) -/

/-- Subcase I.2 helper: unique shallow `√3 / 4`-edge `j₁ ∈ Jmax` (`h j₁ < 1 / 2 - √3 / 4`,
all other `j ∈ Jmax` have `1 / 2 - √3 / 4 ≤ h j`). -/
private lemma cell_volume_interior_subcase_I2 {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ}
    (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    {p : Plane} (hpA : p ∈ A) (hpE : p ∉ extremePts A)
    {Jmax : Finset (Fin m)}
    (hJmax_h : ∀ j ∈ Jmax, 0 ≤ inner ℝ (P.v j - p) (uVec (α j.castSucc)) ∧
      inner ℝ (P.v j - p) (uVec (α j.castSucc)) < 1 / Real.sqrt 3 - Real.sqrt 3 / 4)
    (hJmax_cov : ∀ j : Fin m,
      {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
        Real.sqrt 3 / 4 + inner ℝ (P.v j - p) (uVec (α j.castSucc)) < inner ℝ (x - p) (uVec (α j.castSucc))} ⊆
      ⋃ r ∈ Jmax, {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
        Real.sqrt 3 / 4 + inner ℝ (P.v r - p) (uVec (α r.castSucc)) < inner ℝ (x - p) (uVec (α r.castSucc))})
    (hJmax_disj : ∀ j₁ ∈ Jmax, ∀ j₂ ∈ Jmax, j₁ ≠ j₂ →
      Disjoint
        {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
          Real.sqrt 3 / 4 + inner ℝ (P.v j₁ - p) (uVec (α j₁.castSucc)) < inner ℝ (x - p) (uVec (α j₁.castSucc))}
        {x : Plane | dist x p < 1 / Real.sqrt 3 ∧
          Real.sqrt 3 / 4 + inner ℝ (P.v j₂ - p) (uVec (α j₂.castSucc)) < inner ℝ (x - p) (uVec (α j₂.castSucc))})
    {j₁ : Fin m} (hj₁_max : j₁ ∈ Jmax)
    (hh1_lt : inner ℝ (P.v j₁ - p) (uVec (α j₁.castSucc)) < 1 / 2 - Real.sqrt 3 / 4)
    (hJmax_other_ge : ∀ j ∈ Jmax, j ≠ j₁ →
      1 / 2 - Real.sqrt 3 / 4 ≤ inner ℝ (P.v j - p) (uVec (α j.castSucc)))
    (hstr1 : 1 / Real.sqrt 3 < inner ℝ (P.v (cyclicNext (by have := P.hm; omega) j₁) - p) (tVec (α j₁.castSucc)) ∧
      1 / Real.sqrt 3 < -inner ℝ (P.v j₁ - p) (tVec (α j₁.castSucc)))
    (hopp : ∀ j ∈ Jmax, j ≠ j₁ → inner ℝ (uVec (α j₁.castSucc)) (uVec (α j.castSucc)) ≤ 0) :
    ENNReal.ofReal (Real.sqrt 3 / 2) ≤
      volume ({x : Plane |
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ Real.sqrt 3 / 4) ∧
        ∀ q ∈ A, dist x p ≤ dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  set r : ℝ := Real.sqrt 3 / 4
  set R : ℝ := 1 / Real.sqrt 3
  set thr : ℝ := 1 / 2 - r
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ r}
  let W_closed : Set Plane := {x : Plane | x ∈ Q ∧ ∀ q ∈ A, dist x p ≤ dist x q}
  change ENNReal.ofReal (Real.sqrt 3 / 2) ≤ volume W_closed
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hR_gt_half : (1 / 2 : ℝ) < R := by
    dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hpK : p ∈ K := by
    have : p ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hpA
    rwa [convexHull_extremePts A] at this
  have hp_sep_E : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v := fun v hvE hvp =>
    hdist p hpA v (extremePts_subset A hvE) hvp.symm
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  let Kcap : Fin m → Set Plane := fun j =>
    {x : Plane | dist x p < R ∧ r + h j < inner ℝ (x - p) (uVec (α j.castSucc))}
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  set α₁ : ℝ := α j₁.castSucc
  set u₁ := uVec α₁; set t₁ := tVec α₁
  set h₁ : ℝ := h j₁
  have hh1_nn : 0 ≤ h₁ := (hJmax_h j₁ hj₁_max).1
  have hu1t1 : inner ℝ u₁ t₁ = 0 := by
    rw [inner_plane_eq]; simp only [u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have ht1u1 : inner ℝ t₁ u₁ = 0 := by rw [real_inner_comm]; exact hu1t1
  -- Piece 1: Open ear rectangle `R_ear_open ⊆ R_ear ⊆ W_closed` of volume `(1 - h₁) * (r + h₁)`!
  set R_ear : Set Plane := {x : Plane |
    inner ℝ (x - p) u₁ ∈ Set.Icc 0 (r + h₁) ∧
    inner ℝ (x - p) t₁ ∈ Set.Icc (-(1 - h₁) / 2) ((1 - h₁) / 2)}
  set R_ear_open : Set Plane := {x : Plane |
    inner ℝ (x - p) u₁ ∈ Set.Ioo 0 (r + h₁) ∧
    inner ℝ (x - p) t₁ ∈ Set.Ioo (-(1 - h₁) / 2) ((1 - h₁) / 2)}
  have hR_ear_sub : R_ear ⊆ W_closed :=
    R_ear_subset_W_closed hsep P ht_edge hpA j₁ hh1_nn hh1_lt.le
      (lt_trans hR_gt_half hstr1.2) (lt_trans hR_gt_half hstr1.1)
  have hR_open_sub : R_ear_open ⊆ W_closed :=
    fun _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => hR_ear_sub ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hR_open_vol : volume R_ear_open = ENNReal.ofReal ((1 - h₁) * (r + h₁)) := by
    rw [volume_oriented_open_rect_plane p u₁ t₁ (norm_uVec _) (norm_tVec _) hu1t1 (by linarith)]
    congr 1; ring
  -- Piece 2: Disjoint complement pieces `B_lo ⊔ B_sideR ⊔ B_sideL` inside `B(p, R) \ R_ear_open`!
  set B_lo : Set Plane := {x : Plane | dist x p < R ∧ inner ℝ (x - p) u₁ < 0}
  set B_sideR : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) t₁ ∧ 0 < inner ℝ (x - p) u₁}
  set B_sideL : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) (-t₁) ∧ 0 < inner ℝ (x - p) u₁}
  set D_set : Set Plane := B_lo ∪ B_sideR ∪ B_sideL
  have hD_disj_R : Disjoint D_set R_ear_open := by
    refine Set.disjoint_left.2 fun x hxD hxR => ?_
    rcases hxD with (hlo | hsr) | hsl
    · linarith [hlo.2, hxR.1.1]
    · linarith [hsr.2.1, hxR.2.2, hh1_nn]
    · have h1 := hsl.2.1; rw [inner_neg_right] at h1; linarith [h1, hxR.2.1, hh1_nn]
  have hcont_dist : Continuous (fun x : Plane => dist x p) :=
    continuous_id.dist continuous_const
  have hcont_lin : ∀ v : Plane, Continuous (fun x : Plane => inner ℝ (x - p) v) :=
    fun v => (continuous_sub_right p).inner continuous_const
  have hB_lo_open : IsOpen B_lo :=
    (isOpen_lt hcont_dist continuous_const).inter (isOpen_lt (hcont_lin u₁) continuous_const)
  have hB_sideR_open : IsOpen B_sideR :=
    (isOpen_lt hcont_dist continuous_const).inter
      ((isOpen_lt continuous_const (hcont_lin t₁)).inter
        (isOpen_lt continuous_const (hcont_lin u₁)))
  have hB_sideL_open : IsOpen B_sideL :=
    (isOpen_lt hcont_dist continuous_const).inter
      ((isOpen_lt continuous_const (hcont_lin (-t₁))).inter
        (isOpen_lt continuous_const (hcont_lin u₁)))
  have hR_open_open : IsOpen R_ear_open :=
    ((isOpen_lt continuous_const (hcont_lin u₁)).inter
      (isOpen_lt (hcont_lin u₁) continuous_const)).inter
    ((isOpen_lt continuous_const (hcont_lin t₁)).inter
      (isOpen_lt (hcont_lin t₁) continuous_const))
  have hhalf_cap_eq : ((R ^ 2 * (Real.arccos ((1 / 2) / R) -
      Real.sin (Real.arccos ((1 / 2) / R)) * ((1 / 2) / R))) / 2) =
      (Real.pi / 3 - Real.sqrt 3 / 2) / 12 := by
    have hrat : (1 / 2 : ℝ) / R = Real.sqrt 3 / 2 := by dsimp [R]; field_simp [hrt3_pos.ne']
    rw [hrat, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos]),
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
  have hB_lo_vol : volume B_lo = ENNReal.ofReal (Real.pi / 6) := by
    rw [volume_open_halfDisc_plane p u₁ (norm_uVec _) hR_pos.le]
    congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
  have hB_sideR_vol : volume B_sideR = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) := by
    rw [volume_oriented_halfCap_plane p t₁ u₁ (norm_tVec _) (norm_uVec _) ht1u1 (by norm_num) hR_gt_half,
      hhalf_cap_eq]
  have hB_sideL_vol : volume B_sideL = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) := by
    have hnt1 : ‖-t₁‖ = 1 := by rw [norm_neg]; exact norm_tVec _
    have hnt1_orth : inner ℝ (-t₁) u₁ = 0 := by rw [inner_neg_left, ht1u1, neg_zero]
    rw [volume_oriented_halfCap_plane p (-t₁) u₁ hnt1 (norm_uVec _) hnt1_orth (by norm_num) hR_gt_half,
      hhalf_cap_eq]
  have hD_vol : volume D_set = ENNReal.ofReal (Real.pi / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6) := by
    have hd1 : Disjoint B_lo B_sideR := Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.2.2]
    have hd2 : Disjoint (B_lo ∪ B_sideR) B_sideL := Set.disjoint_left.2 fun x h1 h2 => by
      rcases h1 with h1 | h1
      · linarith [h1.2, h2.2.2]
      · have h2' := h2.2.1; rw [inner_neg_right] at h2'; linarith [h1.2.1, h2']
    rw [measure_union hd2 hB_sideL_open.measurableSet, measure_union hd1 hB_sideR_open.measurableSet,
      hB_lo_vol, hB_sideR_vol, hB_sideL_vol]
    have hc12_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / 12 := by linarith [Real.pi_gt_three]
    rw [← ENNReal.ofReal_add (by positivity) hc12_nn, ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) hc12_nn]
    congr 1; ring
  have hD_disj_K1 : ∀ x ∈ D_set, x ∉ Kcap j₁ := by
    intro x hxD hxK1
    rcases hxD with (hlo | hsr) | hsl
    · linarith [hlo.2, hxK1.2, hr_pos, hh1_nn]
    · have hid := inner_sq_add_det2_sq u₁ (x - p)
      rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
      have hdet : det2 u₁ (x - p) = inner ℝ (x - p) t₁ := by
        rw [inner_plane_eq]; simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet] at hid
      have hxn_sq : ‖x - p‖ ^ 2 < 1 / 3 := by
        have hlt : ‖x - p‖ < R := by rw [← dist_eq_norm]; exact hsr.1
        have hsq : ‖x - p‖ ^ 2 < R ^ 2 := by nlinarith only [hlt, norm_nonneg (x - p), hR_pos]
        dsimp [R] at hsq; rwa [div_pow, one_pow, hrt3_sq] at hsq
      have hu_sq : (3 / 16 : ℝ) < inner ℝ (x - p) u₁ ^ 2 := by
        have hr2 : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
        nlinarith only [hxK1.2, hr2, hr_pos, hh1_nn]
      nlinarith only [hid, hxn_sq, hu_sq, hsr.2.1]
    · have hid := inner_sq_add_det2_sq u₁ (x - p)
      rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
      have hdet : det2 u₁ (x - p) = inner ℝ (x - p) t₁ := by
        rw [inner_plane_eq]; simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet] at hid
      have hxn_sq : ‖x - p‖ ^ 2 < 1 / 3 := by
        have hlt : ‖x - p‖ < R := by rw [← dist_eq_norm]; exact hsl.1
        have hsq : ‖x - p‖ ^ 2 < R ^ 2 := by nlinarith only [hlt, norm_nonneg (x - p), hR_pos]
        dsimp [R] at hsq; rwa [div_pow, one_pow, hrt3_sq] at hsq
      have hu_sq : (3 / 16 : ℝ) < inner ℝ (x - p) u₁ ^ 2 := by
        have hr2 : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
        nlinarith only [hxK1.2, hr2, hr_pos, hh1_nn]
      have hsl' := hsl.2.1; rw [inner_neg_right] at hsl'
      nlinarith only [hid, hxn_sq, hu_sq, hsl']
  let Qact : Finset Plane := (A.erase p).filter fun q => dist p q < 2 * R
  let Jrest : Finset (Fin m) := Jmax.erase j₁
  let S : Finset (Plane ⊕ Fin m) := Qact.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Jrest.map ⟨Sum.inr, Sum.inr_injective⟩
  let shiftTo : ℝ → ℝ := fun φ₀ =>
    let k := Int.floor ((φ₀ - α₁) / (2 * Real.pi))
    φ₀ - (k : ℝ) * (2 * Real.pi)
  have hshift_uVec : ∀ φ₀ : ℝ, uVec (shiftTo φ₀) = uVec φ₀ := fun φ₀ => by
    dsimp [shiftTo]; set k := Int.floor ((φ₀ - α₁) / (2 * Real.pi))
    have h := uVec_add_int_two_pi φ₀ (-k)
    have heq : φ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = φ₀ - (k : ℝ) * (2 * Real.pi) := by push_cast; ring
    rwa [heq] at h
  have hshift_rng : ∀ φ₀ : ℝ, α₁ ≤ shiftTo φ₀ ∧ shiftTo φ₀ < α₁ + 2 * Real.pi := fun φ₀ => by
    dsimp [shiftTo]; have h2pi : 0 < 2 * Real.pi := by positivity
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((φ₀ - α₁) / (2 * Real.pi))) h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at h1; linarith
    · have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((φ₀ - α₁) / (2 * Real.pi))) h2pi
      rw [div_mul_cancel₀ _ h2pi.ne'] at h1; linarith
  let φ : Plane ⊕ Fin m → ℝ := fun e => match e with
    | Sum.inl q => shiftTo (angle2 (q - p))
    | Sum.inr j => shiftTo (α j.castSucc)
  let dcap : Plane ⊕ Fin m → ℝ := fun e => match e with
    | Sum.inl q => dist p q / 2
    | Sum.inr j => r + h j
  let αcap : Plane ⊕ Fin m → ℝ := fun e => Real.arccos (dcap e / R)
  have hdcap_bnd : ∀ e ∈ S, 1 / 2 ≤ dcap e ∧ dcap e < R := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
      have hq_er := (Finset.mem_filter.1 hq).1; have hq_lt := (Finset.mem_filter.1 hq).2
      have hd1 := hdist p hpA q (Finset.mem_erase.1 hq_er).2 (Finset.mem_erase.1 hq_er).1.symm
      exact ⟨by dsimp [dcap]; linarith, by dsimp [dcap]; linarith⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
      have hj_ne : j ≠ j₁ := (Finset.mem_erase.1 hj).1
      have hj_max : j ∈ Jmax := (Finset.mem_erase.1 hj).2
      have hge := hJmax_other_ge j hj_max hj_ne; have hlt := (hJmax_h j hj_max).2
      dsimp only [thr, r, R] at hge hlt
      simp only [Function.Embedding.coeFn_mk, dcap, h, r, R]
      exact ⟨by linarith, by linarith⟩
  have hα_props : ∀ e ∈ S, 0 < αcap e ∧ αcap e ≤ Real.pi / 6 ∧ R * Real.cos (αcap e) = dcap e ∧
      volume ({x : Plane | dist x p < R ∧ dcap e ≤ inner ℝ (x - p) (uVec (φ e))}) ≤
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) := fun e he =>
    volume_cap_le_linear_halfAngle p (uVec (φ e)) (norm_uVec _) (hdcap_bnd e he).1 (hdcap_bnd e he).2
  have hh1_lt_thr : h₁ < thr := hh1_lt
  have hsin_2h1 : h₁ ≤ Real.sin (2 * h₁) := by
    have h2h_le : 2 * h₁ ≤ Real.pi / 2 := by
      dsimp [thr, r] at hh1_lt_thr; linarith [Real.pi_gt_three]
    have hmul := Real.mul_le_sin (by linarith : 0 ≤ 2 * h₁) h2h_le
    have hpi_lt4 : Real.pi < 4 := by linarith [Real.pi_lt_four]
    have hcoeff : (1 : ℝ) ≤ 2 / Real.pi * 2 := by
      have : 2 / Real.pi * 2 = 4 / Real.pi := by ring
      rw [this, one_le_div Real.pi_pos]; exact hpi_lt4.le
    nlinarith only [hmul, hcoeff, hh1_nn]
  have hS_arc_sub : ∀ e ∈ S,
      α₁ + Real.pi / 3 - 2 * h₁ ≤ φ e - αcap e ∧
      φ e + αcap e ≤ α₁ + 5 * Real.pi / 3 + 2 * h₁ := by
    intro e he
    have hα6 := (hα_props e he).2.1
    have hcos_le : Real.cos (φ e - α₁) ≤ h₁ := by
      rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
        have hq_er := (Finset.mem_filter.1 hq).1
        have hqp : q ≠ p := (Finset.mem_erase.1 hq_er).1
        have hqA : q ∈ A := (Finset.mem_erase.1 hq_er).2
        have hqK : q ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hqA; rwa [convexHull_extremePts A] at this
        have hnorm_ge1 : 1 ≤ ‖q - p‖ := by rw [← dist_eq_norm, dist_comm]; exact hdist p hpA q hqA hqp.symm
        have hsup := hsup_K j₁ q hqK
        have hsub : q - P.v j₁ = (q - p) - (P.v j₁ - p) := by abel
        rw [hsub, inner_sub_left] at hsup
        have hqp_in : inner ℝ (q - p) u₁ ≤ h₁ := by dsimp [h₁, h, u₁]; linarith
        rw [← inner_uVec_uVec]
        simp only [Function.Embedding.coeFn_mk, φ, hshift_uVec]
        have hnorm_eq := eq_norm_smul_uVec_angle2 (q - p)
        have hlin : ‖q - p‖ * inner ℝ (uVec (angle2 (q - p))) u₁ = inner ℝ (q - p) u₁ := by
          conv_rhs => rw [hnorm_eq]
          rw [real_inner_smul_left]
        nlinarith only [hlin, hqp_in, hnorm_ge1, hh1_nn]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
        have hj_ne : j ≠ j₁ := (Finset.mem_erase.1 hj).1
        have hj_max : j ∈ Jmax := (Finset.mem_erase.1 hj).2
        have hnp := hopp j hj_max hj_ne
        rw [← inner_uVec_uVec]
        simp only [Function.Embedding.coeFn_mk, φ, hshift_uVec]
        rw [real_inner_comm]; linarith
    have hrng : α₁ ≤ φ e ∧ φ e < α₁ + 2 * Real.pi := by
      rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 h1; exact hshift_rng _
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 h2; exact hshift_rng _
    have hφ_lo : α₁ + Real.pi / 2 - 2 * h₁ ≤ φ e := by
      by_contra hlt; push Not at hlt
      have hcos_gt : Real.cos (Real.pi / 2 - 2 * h₁) < Real.cos (φ e - α₁) :=
        Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨by linarith [hrng.1], by linarith [Real.pi_pos, hh1_nn]⟩)
          (Set.mem_Icc.2 ⟨by dsimp [thr, r] at hh1_lt_thr; linarith [Real.pi_gt_three], by linarith [hh1_nn]⟩)
          (by linarith)
      rw [Real.cos_pi_div_two_sub] at hcos_gt
      linarith
    have hφ_hi : φ e ≤ α₁ + 3 * Real.pi / 2 + 2 * h₁ := by
      by_contra hgt; push Not at hgt
      have hcos_eq : Real.cos (φ e - α₁) = Real.cos (α₁ + 2 * Real.pi - φ e) := by
        rw [show α₁ + 2 * Real.pi - φ e = 2 * Real.pi - (φ e - α₁) by ring, Real.cos_two_pi_sub]
      have hcos_gt : Real.cos (Real.pi / 2 - 2 * h₁) < Real.cos (α₁ + 2 * Real.pi - φ e) :=
        Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨by linarith [hrng.2], by linarith [Real.pi_pos, hh1_nn]⟩)
          (Set.mem_Icc.2 ⟨by dsimp [thr, r] at hh1_lt_thr; linarith [Real.pi_gt_three], by linarith [hh1_nn]⟩)
          (by linarith)
      rw [Real.cos_pi_div_two_sub] at hcos_gt
      linarith
    exact ⟨by linarith, by linarith⟩
  have hS_disj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap e₁) < inner ℝ (x - p) (uVec (φ e₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap e₂) < inner ℝ (x - p) (uVec (φ e₂))} := by
    intro e₁ he₁ e₂ he₂ hne
    rw [(hα_props e₁ he₁).2.2.1, (hα_props e₂ he₂).2.2.1]
    have hK_out : ∀ j ∈ Jmax, ∀ x : Plane, dist x p < R →
        r + h j < inner ℝ (x - p) (uVec (α j.castSucc)) → ∀ y ∈ K, r < dist x y := by
      intro j _ x _ hxin y hyK
      have hsub : x - y = (x - p) - (P.v j - p) - (y - P.v j) := by abel
      have hgt : r < inner ℝ (x - y) (uVec (α j.castSucc)) := by
        rw [hsub, inner_sub_left, inner_sub_left]; dsimp [h] at hxin; linarith [hsup_K j y hyK]
      have hcs := real_inner_le_norm (x - y) (uVec (α j.castSucc))
      rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
    rcases Finset.mem_union.1 he₁ with h1 | h1 <;> rcases Finset.mem_union.1 he₂ with h2 | h2
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1; have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hd := voronoi_caps_disjoint (hdist p hpA q₁ (Finset.mem_erase.1 hq₁_er).2 hq₁_ne)
        (hdist p hpA q₂ (Finset.mem_erase.1 hq₂_er).2 hq₂_ne)
        (hdist q₁ (Finset.mem_erase.1 hq₁_er).2 q₂ (Finset.mem_erase.1 hq₂_er).2 (fun heq => hne (by rw [heq])))
      refine Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd
        ⟨hx1.1, ((dist_lt_iff_inner_angle2 hq₁_ne).2 (by simpa [φ, hshift_uVec] using hx1.2)).le⟩
        ⟨hx2.1, ((dist_lt_iff_inner_angle2 hq₂_ne).2 (by simpa [φ, hshift_uVec] using hx2.2)).le⟩
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₁A : q₁ ∈ A := (Finset.mem_erase.1 hq₁_er).2
      have hq₁K : q₁ ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hq₁A; rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 := (dist_lt_iff_inner_angle2 hq₁_ne).2 (by simpa [φ, hshift_uVec] using hx1.2)
      have hlt2 := parallelogram_cap_disjoint_outside_r (convex_convexHull ℝ _) hpK hq₁K
        (hdist p hpA q₁ hq₁A hq₁_ne) hx1.1 (hK_out j₂ (Finset.mem_erase.1 hj₂).2 x hx2.1
          (by simpa [φ, hshift_uVec] using hx2.2))
      linarith
    · obtain ⟨j₁', hj₁', rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hq₂A : q₂ ∈ A := (Finset.mem_erase.1 hq₂_er).2
      have hq₂K : q₂ ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hq₂A; rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 := (dist_lt_iff_inner_angle2 hq₂_ne).2 (by simpa [φ, hshift_uVec] using hx2.2)
      have hlt2 := parallelogram_cap_disjoint_outside_r (convex_convexHull ℝ _) hpK hq₂K
        (hdist p hpA q₂ hq₂A hq₂_ne) hx1.1 (hK_out j₁' (Finset.mem_erase.1 hj₁').2 x hx1.1
          (by simpa [φ, hshift_uVec] using hx1.2))
      linarith
    · obtain ⟨j₁', hj₁', rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨j₂', hj₂', rfl⟩ := Finset.mem_map.1 h2
      simp only [Function.Embedding.coeFn_mk, φ, dcap, hshift_uVec]
      exact hJmax_disj j₁' (Finset.mem_erase.1 hj₁').2 j₂' (Finset.mem_erase.1 hj₂').2
        (fun heq => hne (by rw [heq]))
  have hsum_α : ∑ e ∈ S, αcap e ≤ 2 * Real.pi / 3 + 2 * h₁ := by
    have h1 := sum_halfAngles_le_of_disjoint_in_Ioo S hR_pos
      (show α₁ + Real.pi / 3 - 2 * h₁ ≤ α₁ + 5 * Real.pi / 3 + 2 * h₁ by linarith [Real.pi_pos, hh1_nn])
      φ αcap (fun e he => (hα_props e he).1) (fun e he => by linarith [(hα_props e he).2.1, Real.pi_pos])
      hS_arc_sub hS_disj
    linarith
  let CapCl : Plane ⊕ Fin m → Set Plane := fun e =>
    {x : Plane | dist x p < R ∧ dcap e ≤ inner ℝ (x - p) (uVec (φ e))}
  have hD_cov : D_set ⊆ (W_closed \ R_ear_open) ∪ ⋃ e ∈ S, CapCl e := by
    intro x hxD
    have hxR : dist x p < R := by
      rcases hxD with (hlo | hsr) | hsl
      · exact hlo.1
      · exact hsr.1
      · exact hsl.1
    by_cases hxW : x ∈ W_closed
    · exact Or.inl ⟨hxW, Set.disjoint_left.1 hD_disj_R hxD⟩
    · right
      by_cases hxQ : x ∈ Q
      · have hex : ∃ q ∈ A, q ≠ p ∧ dist x q < dist x p := by
          by_contra hall; push Not at hall
          exact hxW ⟨hxQ, fun q hq => by
            by_cases hqp : q = p
            · rw [hqp]
            · exact hall q hq hqp⟩
        obtain ⟨q, hqA, hqp, hxq⟩ := hex
        have hq_lt : dist p q < 2 * R := by
          have htri := dist_triangle p x q; rw [dist_comm p x] at htri; linarith
        have hrS : Sum.inl q ∈ S := Finset.mem_union_left _
          (Finset.mem_map.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hqp, hqA⟩, hq_lt⟩, rfl⟩)
        exact Set.mem_biUnion hrS ⟨hxR, by
          dsimp [φ, dcap]; rw [hshift_uVec]; exact (dist_le_iff_inner_angle2 hqp.symm).1 hxq.le⟩
      · have hx_out : ∀ y ∈ K, r < dist x y := fun y hyK => by
          by_contra hle; push Not at hle; exact hxQ ⟨y, hyK, hle⟩
        rcases mem_edge_cap_or_ext_cone_r P hα_step hα_wrap ht_edge hpK hp_sep_E hxR hx_out with ⟨j, hj⟩ | ⟨i, hpi, _, _⟩
        · have hmem := hJmax_cov j ⟨hxR, hj⟩
          simp only [Set.mem_iUnion] at hmem
          obtain ⟨r₀, hrJ, hxr⟩ := hmem
          have hr_ne : r₀ ≠ j₁ := fun heq => hD_disj_K1 x hxD (heq ▸ hxr)
          have hrS : Sum.inr r₀ ∈ S := Finset.mem_union_right _
            (Finset.mem_map.2 ⟨r₀, Finset.mem_erase.2 ⟨hr_ne, hrJ⟩, rfl⟩)
          exact Set.mem_biUnion hrS ⟨hxr.1, by dsimp [φ, dcap]; rw [hshift_uVec]; exact hxr.2.le⟩
        · exfalso; exact hpE (hpi ▸ P.v_mem _)
  have hc_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi :=
    div_nonneg (by linarith [Real.pi_gt_three]) Real.pi_pos.le
  have hbad_le : volume (⋃ e ∈ S, CapCl e) ≤
      ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (2 * Real.pi / 3 + 2 * h₁)) := by
    calc volume (⋃ e ∈ S, CapCl e)
        ≤ ∑ e ∈ S, volume (CapCl e) := measure_biUnion_finset_le S CapCl
      _ ≤ ∑ e ∈ S, ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) :=
          Finset.sum_le_sum fun e he => (hα_props e he).2.2.2
      _ = ENNReal.ofReal (∑ e ∈ S, ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => mul_nonneg hc_nn (hα_props e he).1.le)]
      _ ≤ ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (2 * Real.pi / 3 + 2 * h₁)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_α hc_nn
  have hW_fin : volume W_closed ≠ ⊤ := by
    have hQ_fin : volume Q < ⊤ :=
      lt_of_le_of_lt (volume_parallel_body_r_le P) ENNReal.ofReal_lt_top
    exact ne_top_of_le_ne_top hQ_fin.ne (measure_mono fun x hx => hx.1)
  have hW_rem_fin : volume (W_closed \ R_ear_open) ≠ ⊤ :=
    ne_top_of_le_ne_top hW_fin (measure_mono Set.sdiff_subset)
  have hW_split : volume (W_closed \ R_ear_open) + volume R_ear_open ≤ volume W_closed := by
    rw [← measure_union disjoint_sdiff_self_left hR_open_open.measurableSet]
    exact measure_mono (Set.union_subset Set.sdiff_subset hR_open_sub)
  have hineq1 : ENNReal.ofReal (Real.pi / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6) ≤
      volume (W_closed \ R_ear_open) +
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (2 * Real.pi / 3 + 2 * h₁)) := by
    calc ENNReal.ofReal (Real.pi / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6)
        = volume D_set := hD_vol.symm
      _ ≤ volume ((W_closed \ R_ear_open) ∪ ⋃ e ∈ S, CapCl e) := measure_mono hD_cov
      _ ≤ volume (W_closed \ R_ear_open) + volume (⋃ e ∈ S, CapCl e) := measure_union_le _ _
      _ ≤ volume (W_closed \ R_ear_open) +
            ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (2 * Real.pi / 3 + 2 * h₁)) :=
          add_le_add le_rfl hbad_le
  have htr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hW_rem_fin, ENNReal.ofReal_ne_top⟩) hineq1
  rw [hR_open_vol] at hW_split
  have htr2 := ENNReal.toReal_mono hW_fin hW_split
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_gt_three]),
    ENNReal.toReal_add hW_rem_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hc_nn (by linarith [Real.pi_pos, hh1_nn]))] at htr1
  rw [ENNReal.toReal_add hW_rem_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by dsimp [thr, r] at hh1_lt_thr ⊢; nlinarith only [hh1_nn, hh1_lt_thr, hrt3_pos])] at htr2
  have hfinal : Real.sqrt 3 / 2 ≤
      Real.pi / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6 + (1 - h₁) * (r + h₁) -
        ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (2 * Real.pi / 3 + 2 * h₁) := by
    have h2c : ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (2 * Real.pi / 3 + 2 * h₁) =
        (2 / 3 : ℝ) * (Real.pi / 3 - Real.sqrt 3 / 2) +
          (2 * (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * h₁ := by
      field_simp [Real.pi_pos.ne']
    rw [h2c]
    have h0_id : Real.pi / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6 + r -
        (2 / 3 : ℝ) * (Real.pi / 3 - Real.sqrt 3 / 2) = Real.sqrt 3 / 2 := by
      dsimp [r]; ring
    have hslope : 2 * (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi < 1 - r - h₁ := by
      have hrt_over_pi : (1 / 2 : ℝ) < Real.sqrt 3 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_d2]
      have h1 : 2 * (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi = 2 / 3 - Real.sqrt 3 / Real.pi := by
        field_simp [Real.pi_pos.ne']
      rw [h1]; dsimp [thr, r] at hh1_lt_thr ⊢; linarith
    nlinarith only [h0_id, hslope, hh1_nn]
  rw [← ENNReal.ofReal_toReal hW_fin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Interior Cell Lower Bound at Depth `√3 / 4` (`Subcases I.1, I.2, I.3`):**
For every unit-separated interior point `p ∈ A \ extremePts A`,
`ENNReal.ofReal (Real.sqrt 3 / 2) ≤ volume (W_open p)`. -/
private lemma cell_volume_interior_sharp {A : Finset Plane} {m : ℕ}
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
      volume ({x : Plane |
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ Real.sqrt 3 / 4) ∧
        ∀ q ∈ A, q ≠ p → dist x p < dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  set r : ℝ := Real.sqrt 3 / 4
  set R : ℝ := 1 / Real.sqrt 3
  set thr : ℝ := 1 / 2 - r
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ r}
  let W_open : Set Plane := {x : Plane | x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}
  let W_closed : Set Plane := {x : Plane | x ∈ Q ∧ ∀ q ∈ A, dist x p ≤ dist x q}
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hR_gt_half : (1 / 2 : ℝ) < R := by
    dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
  have hconv_eq := convex_W_closed_and_volume_eq (A := A) (convex_convexHull ℝ (E : Set Plane)) (r := r) p
  have hW_conv : Convex ℝ W_closed := hconv_eq.1
  have hW_vol_eq : volume W_open = volume W_closed := hconv_eq.2
  rw [show volume ({x : Plane | (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      dist x y ≤ Real.sqrt 3 / 4) ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}) = volume W_closed from hW_vol_eq]
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hpK : p ∈ K := by
    have : p ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hpA
    rwa [convexHull_extremePts A] at this
  have hp_sep_E : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v := fun v hvE hvp =>
    hdist p hpA v (extremePts_subset A hvE) hvp.symm
  have hJ_dist : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      1 ≤ dist p (P.v j) ∧ 1 ≤ dist p (P.v (cyclicNext hm0 j)) := fun j _ =>
    ⟨hdist p hpA (P.v j) (extremePts_subset A (P.v_mem j)) (fun h => hpE (h ▸ P.v_mem j)),
     hdist p hpA _ (extremePts_subset A (P.v_mem _)) (fun h => hpE (h ▸ P.v_mem _))⟩
  obtain ⟨Jmax, _, hJmax_h, hJmax_nodom, hJmax_cov, hJmax_disj⟩ :=
    edge_caps_maximal_disjoint_r P hα_strict hα_wrap ht_edge hpK Finset.univ hJ_dist
      (fun _ _ _ _ _ _ _ _ _ _ _ => Finset.mem_univ _)
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  let Kcap : Fin m → Set Plane := fun j =>
    {x : Plane | dist x p < R ∧ r + h j < inner ℝ (x - p) (uVec (α j.castSucc))}
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  have hh_next_eq : ∀ j : Fin m, inner ℝ (P.v (cyclicNext hm0 j) - p) (uVec (α j.castSucc)) = h j := fun j => by
    have hsub : P.v (cyclicNext hm0 j) - p = (P.v (cyclicNext hm0 j) - P.v j) + (P.v j - p) := by abel
    rw [hsub, inner_add_left, ht_edge j, real_inner_smul_left, inner_tVec_uVec, sub_self,
      Real.sin_zero, mul_zero, zero_add]
  -- Straddle property for EVERY `j ∈ Jmax` via `straddle_or_adjacent_dominates_r` (`N1.1`)!
  have hJmax_straddle : ∀ j ∈ Jmax,
      1 / Real.sqrt 3 < inner ℝ (P.v (cyclicNext hm0 j) - p) (tVec (α j.castSucc)) ∧
      1 / Real.sqrt 3 < -inner ℝ (P.v j - p) (tVec (α j.castSucc)) := by
    intro j hj
    have hst := straddle_or_adjacent_dominates_r P hα_strict hα_step hα_wrap ht_edge hpK j
      (hJ_dist j (Finset.mem_univ j)).1 (hJ_dist j (Finset.mem_univ j)).2 (hJmax_h j hj).2
    refine ⟨hst.1.resolve_right (fun ⟨hlt, hsub⟩ => hJmax_nodom j hj _ (Finset.mem_univ _) hlt hsub),
      hst.2.resolve_right (fun ⟨j₀, _, hlt, hsub⟩ => hJmax_nodom j hj j₀ (Finset.mem_univ _) hlt hsub)⟩
  -- For any shallow `j₁ ∈ Jmax` (`h j₁ < thr`) and any OTHER `j₂ ∈ Jmax` (`j₂ ≠ j₁`):
  -- `⟪tVec α₁, uVec α₂⟫² * (1 - h₁²) ≤ (h₁ + h₂)²` AND `⟪uVec α₁, uVec α₂⟫ ≤ 0`!
  have hshallow_opp : ∀ j₁ ∈ Jmax, h j₁ < thr → ∀ j₂ ∈ Jmax, j₂ ≠ j₁ →
      inner ℝ (tVec (α j₁.castSucc)) (uVec (α j₂.castSucc)) ^ 2 * (1 - h j₁ ^ 2) ≤ (h j₁ + h j₂) ^ 2 ∧
      inner ℝ (uVec (α j₁.castSucc)) (uVec (α j₂.castSucc)) ≤ 0 := by
    intro j₁ hj₁ hh1 j₂ hj₂ hne
    set u₁ := uVec (α j₁.castSucc); set t₁ := tVec (α j₁.castSucc)
    set u₂ := uVec (α j₂.castSucc)
    set sL : ℝ := -inner ℝ (P.v j₁ - p) t₁
    set sR : ℝ := inner ℝ (P.v (cyclicNext hm0 j₁) - p) t₁
    have hsL_pos : 0 < sL := lt_trans hR_pos (hJmax_straddle j₁ hj₁).2
    have hsR_pos : 0 < sR := lt_trans hR_pos (hJmax_straddle j₁ hj₁).1
    have hcoord : ∀ w : Plane, w = inner ℝ w u₁ • u₁ + inner ℝ w t₁ • t₁ := fun w => by
      have hd := plane_decomp_uVec_tVec (α j₁.castSucc) w
      have hdet : det2 u₁ w = inner ℝ w t₁ := by
        rw [inner_plane_eq]; simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [real_inner_comm] at hd; rwa [← hdet]
    have hsL_sq : 1 - h j₁ ^ 2 ≤ sL ^ 2 := by
      have hid := inner_sq_add_det2_sq u₁ (P.v j₁ - p)
      rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
      have hdet : det2 u₁ (P.v j₁ - p) = -sL := by
        dsimp [sL]; rw [inner_plane_eq]
        simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet, neg_sq] at hid
      have hdn : 1 ≤ ‖P.v j₁ - p‖ ^ 2 := by
        rw [← dist_eq_norm, dist_comm]; nlinarith only [(hJ_dist j₁ (Finset.mem_univ _)).1]
      dsimp [h]; linarith
    have hsR_sq : 1 - h j₁ ^ 2 ≤ sR ^ 2 := by
      have hid := inner_sq_add_det2_sq u₁ (P.v (cyclicNext hm0 j₁) - p)
      rw [norm_uVec, one_pow, one_mul, real_inner_comm, hh_next_eq j₁] at hid
      have hdet : det2 u₁ (P.v (cyclicNext hm0 j₁) - p) = sR := by
        dsimp [sR]; rw [inner_plane_eq]
        simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet] at hid
      have hdn : 1 ≤ ‖P.v (cyclicNext hm0 j₁) - p‖ ^ 2 := by
        rw [← dist_eq_norm, dist_comm]; nlinarith only [(hJ_dist j₁ (Finset.mem_univ _)).2]
      linarith
    -- Support of `j₂` at `P.v j₁` and `P.v (cyclicNext j₁)`:
    have hsupL : h j₁ * inner ℝ u₁ u₂ - sL * inner ℝ t₁ u₂ ≤ h j₂ := by
      have hs := hsup_K j₂ (P.v j₁) (subset_convexHull ℝ _ (P.v_mem j₁))
      have hsub : P.v j₁ - P.v j₂ = (P.v j₁ - p) - (P.v j₂ - p) := by abel
      rw [hsub, inner_sub_left] at hs
      have hvL : P.v j₁ - p = h j₁ • u₁ + (-sL) • t₁ := by
        have := hcoord (P.v j₁ - p); dsimp [h, sL, u₁, t₁] at this ⊢; simpa using this
      rw [hvL, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hs
      dsimp [h, u₂]; linarith
    have hsupR : h j₁ * inner ℝ u₁ u₂ + sR * inner ℝ t₁ u₂ ≤ h j₂ := by
      have hs := hsup_K j₂ (P.v (cyclicNext hm0 j₁)) (subset_convexHull ℝ _ (P.v_mem _))
      have hsub : P.v (cyclicNext hm0 j₁) - P.v j₂ = (P.v (cyclicNext hm0 j₁) - p) - (P.v j₂ - p) := by abel
      rw [hsub, inner_sub_left] at hs
      have hvR : P.v (cyclicNext hm0 j₁) - p = h j₁ • u₁ + sR • t₁ := by
        have := hcoord (P.v (cyclicNext hm0 j₁) - p); rw [hh_next_eq j₁] at this; exact this
      rw [hvR, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hs
      dsimp [h, u₂]; linarith
    have hu12_ge : -1 ≤ inner ℝ u₁ u₂ := by
      have := abs_real_inner_le_norm u₁ u₂; rw [norm_uVec, norm_uVec, mul_one] at this
      exact (abs_le.1 this).1
    have h1_nn : 0 ≤ h j₁ := (hJmax_h j₁ hj₁).1
    have h2_nn : 0 ≤ h j₂ := (hJmax_h j₂ hj₂).1
    have hrhs_le : h j₂ - h j₁ * inner ℝ u₁ u₂ ≤ h j₁ + h j₂ := by nlinarith only [h1_nn, hu12_ge]
    have hsin_bnd : inner ℝ t₁ u₂ ^ 2 * (1 - h j₁ ^ 2) ≤ (h j₁ + h j₂) ^ 2 := by
      by_cases ht_nn : 0 ≤ inner ℝ t₁ u₂
      · have h1 : sR * inner ℝ t₁ u₂ ≤ h j₁ + h j₂ := by linarith
        have hnn : 0 ≤ sR * inner ℝ t₁ u₂ := mul_nonneg hsR_pos.le ht_nn
        have h2 : (sR * inner ℝ t₁ u₂) ^ 2 ≤ (h j₁ + h j₂) ^ 2 := by
          nlinarith only [h1, hnn, h1_nn, h2_nn]
        rw [mul_pow] at h2
        nlinarith only [h2, hsR_sq, sq_nonneg (inner ℝ t₁ u₂)]
      · push Not at ht_nn
        have h1 : sL * (-inner ℝ t₁ u₂) ≤ h j₁ + h j₂ := by linarith
        have hnn : 0 ≤ sL * (-inner ℝ t₁ u₂) := mul_nonneg hsL_pos.le (by linarith)
        have h2 : (sL * (-inner ℝ t₁ u₂)) ^ 2 ≤ (h j₁ + h j₂) ^ 2 := by
          nlinarith only [h1, hnn, h1_nn, h2_nn]
        rw [mul_pow, neg_sq] at h2
        nlinarith only [h2, hsL_sq, sq_nonneg (inner ℝ t₁ u₂)]
    refine ⟨hsin_bnd, ?_⟩
    -- Prove `⟪u₁, u₂⟫ ≤ 0` by contradiction: if `> 0`, then `⟪u₁, u₂⟫ > 0.97` and `p + ρ • u₂ ∈ Kcap j₁ ∩ Kcap j₂`!
    by_contra hpos; push Not at hpos
    have h2_lt : h j₂ < 1 / Real.sqrt 3 - Real.sqrt 3 / 4 := (hJmax_h j₂ hj₂).2
    have h1_lt_num : h j₁ < 7 / 100 := by dsimp [thr, r] at hh1; linarith
    have h2_lt_num : h j₂ < 15 / 100 := by
      have hinv : 1 / Real.sqrt 3 < 58 / 100 := by
        rw [div_lt_div_iff₀ hrt3_pos (by norm_num)]; linarith
      linarith
    have hsin_sq_lt : inner ℝ t₁ u₂ ^ 2 < 1 / 18 := by
      have h1_sq : 99 / 100 ≤ 1 - h j₁ ^ 2 := by nlinarith only [h1_nn, h1_lt_num]
      have hsum_sq : (h j₁ + h j₂) ^ 2 < 5 / 100 := by nlinarith only [h1_nn, h2_nn, h1_lt_num, h2_lt_num]
      nlinarith only [hsin_bnd, h1_sq, hsum_sq, sq_nonneg (inner ℝ t₁ u₂)]
    have hpyth : inner ℝ u₁ u₂ ^ 2 + inner ℝ t₁ u₂ ^ 2 = 1 := by
      have hid := inner_sq_add_det2_sq u₁ u₂
      rw [norm_uVec, norm_uVec, one_pow, mul_one] at hid
      have hdet : det2 u₁ u₂ = inner ℝ t₁ u₂ := by
        rw [inner_plane_eq]; simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet] at hid; exact hid
    have hu12_gt : (97 / 100 : ℝ) < inner ℝ u₁ u₂ := by nlinarith only [hpyth, hsin_sq_lt, hpos]
    set ρ : ℝ := max ((R + (r + h j₂)) / 2) (R * (98 / 100))
    have hρ_lt_R : ρ < R := max_lt (by dsimp [R, r]; linarith) (by nlinarith only [hR_pos])
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hρ_gt_d2 : r + h j₂ < ρ := lt_of_lt_of_le (by dsimp [R, r]; linarith) (le_max_left _ _)
    have hρ_ge_98 : R * (98 / 100) ≤ ρ := le_max_right _ _
    set x₀ : Plane := p + ρ • u₂
    have hx₀_dist : dist x₀ p < R := by
      dsimp [x₀]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_uVec, mul_one,
        Real.norm_eq_abs, abs_of_pos hρ_pos]; exact hρ_lt_R
    have hx₀_in2 : x₀ ∈ Kcap j₂ := by
      refine ⟨hx₀_dist, ?_⟩
      dsimp [x₀]; rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_uVec, one_pow, mul_one]; exact hρ_gt_d2
    have hx₀_in1 : x₀ ∈ Kcap j₁ := by
      refine ⟨hx₀_dist, ?_⟩
      dsimp [x₀]; rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm]
      have hR_gt_57 : (57 / 100 : ℝ) < R := by
        dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
      have hprod : (1 / 2 : ℝ) < ρ * inner ℝ u₁ u₂ := by
        nlinarith only [hρ_ge_98, hR_gt_57, hu12_gt, hρ_pos]
      dsimp [thr] at hh1; linarith
    exact Set.disjoint_left.1 (hJmax_disj j₁ hj₁ j₂ hj₂ hne.symm) hx₀_in1 hx₀_in2
  -- Filter shallow `Jmax` edges `h j < thr` and split into Subcases I.1, I.2, I.3!
  let Jsh : Finset (Fin m) := Jmax.filter fun j => h j < thr
  by_cases hJsh_emp : Jsh = ∅
  · -- **SUBCASE I.1:** All `j ∈ Jmax` satisfy `h j ≥ thr` (depth `r + h j ≥ 1/2`), linear cap bound!
    have hJmax_ge : ∀ j ∈ Jmax, thr ≤ h j := by
      intro j hj; by_contra hlt; push Not at hlt
      have : j ∈ Jsh := Finset.mem_filter.2 ⟨hj, hlt⟩
      rw [hJsh_emp] at this; exact Finset.notMem_empty j this
    let Qact : Finset Plane := (A.erase p).filter fun q => dist p q < 2 * R
    let S : Finset (Plane ⊕ Fin m) := Qact.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        Jmax.map ⟨Sum.inr, Sum.inr_injective⟩
    let φ : Plane ⊕ Fin m → ℝ := fun e => match e with
      | Sum.inl q => angle2 (q - p)
      | Sum.inr j => α j.castSucc
    let dcap : Plane ⊕ Fin m → ℝ := fun e => match e with
      | Sum.inl q => dist p q / 2
      | Sum.inr j => r + h j
    let αcap : Plane ⊕ Fin m → ℝ := fun e => Real.arccos (dcap e / R)
    have hdcap_bnd : ∀ e ∈ S, 1 / 2 ≤ dcap e ∧ dcap e < R := by
      intro e he
      rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
        have hq_er := (Finset.mem_filter.1 hq).1; have hq_lt := (Finset.mem_filter.1 hq).2
        have hd1 := hdist p hpA q (Finset.mem_erase.1 hq_er).2 (Finset.mem_erase.1 hq_er).1.symm
        exact ⟨by dsimp [dcap]; linarith, by dsimp [dcap]; linarith⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
        have hge := hJmax_ge j hj; have hlt := (hJmax_h j hj).2
        exact ⟨by dsimp [dcap, thr] at *; linarith, by dsimp [dcap, R, r] at *; linarith⟩
    have hα_props : ∀ e ∈ S, 0 < αcap e ∧ αcap e ≤ Real.pi / 6 ∧ R * Real.cos (αcap e) = dcap e ∧
        volume ({x : Plane | dist x p < R ∧ dcap e ≤ inner ℝ (x - p) (uVec (φ e))}) ≤
          ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) := fun e he =>
      volume_cap_le_linear_halfAngle p (uVec (φ e)) (norm_uVec _) (hdcap_bnd e he).1 (hdcap_bnd e he).2
    have hS_disj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
        Disjoint
          {x : Plane | dist x p < R ∧ R * Real.cos (αcap e₁) < inner ℝ (x - p) (uVec (φ e₁))}
          {x : Plane | dist x p < R ∧ R * Real.cos (αcap e₂) < inner ℝ (x - p) (uVec (φ e₂))} := by
      intro e₁ he₁ e₂ he₂ hne
      rw [(hα_props e₁ he₁).2.2.1, (hα_props e₂ he₂).2.2.1]
      have hK_out : ∀ j ∈ Jmax, ∀ x : Plane, dist x p < R →
          r + h j < inner ℝ (x - p) (uVec (α j.castSucc)) → ∀ y ∈ K, r < dist x y := by
        intro j _ x _ hxin y hyK
        have hsub : x - y = (x - p) - (P.v j - p) - (y - P.v j) := by abel
        have hgt : r < inner ℝ (x - y) (uVec (α j.castSucc)) := by
          rw [hsub, inner_sub_left, inner_sub_left]; dsimp [h] at hxin; linarith [hsup_K j y hyK]
        have hcs := real_inner_le_norm (x - y) (uVec (α j.castSucc))
        rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
      rcases Finset.mem_union.1 he₁ with h1 | h1 <;> rcases Finset.mem_union.1 he₂ with h2 | h2
      · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
        have hq₁_er := (Finset.mem_filter.1 hq₁).1; have hq₂_er := (Finset.mem_filter.1 hq₂).1
        have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
        have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
        have hd := voronoi_caps_disjoint (hdist p hpA q₁ (Finset.mem_erase.1 hq₁_er).2 hq₁_ne)
          (hdist p hpA q₂ (Finset.mem_erase.1 hq₂_er).2 hq₂_ne)
          (hdist q₁ (Finset.mem_erase.1 hq₁_er).2 q₂ (Finset.mem_erase.1 hq₂_er).2 (fun heq => hne (by rw [heq])))
        refine Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd
          ⟨hx1.1, ((dist_lt_iff_inner_angle2 hq₁_ne).2 hx1.2).le⟩
          ⟨hx2.1, ((dist_lt_iff_inner_angle2 hq₂_ne).2 hx2.2).le⟩
      · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
        have hq₁_er := (Finset.mem_filter.1 hq₁).1
        have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
        have hq₁A : q₁ ∈ A := (Finset.mem_erase.1 hq₁_er).2
        have hq₁K : q₁ ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hq₁A; rwa [convexHull_extremePts A] at this
        refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
        have hlt1 := (dist_lt_iff_inner_angle2 hq₁_ne).2 hx1.2
        have hlt2 := parallelogram_cap_disjoint_outside_r (convex_convexHull ℝ _) hpK hq₁K
          (hdist p hpA q₁ hq₁A hq₁_ne) hx1.1 (hK_out j₂ hj₂ x hx2.1 hx2.2)
        linarith
      · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
        have hq₂_er := (Finset.mem_filter.1 hq₂).1
        have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
        have hq₂A : q₂ ∈ A := (Finset.mem_erase.1 hq₂_er).2
        have hq₂K : q₂ ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hq₂A; rwa [convexHull_extremePts A] at this
        refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
        have hlt1 := (dist_lt_iff_inner_angle2 hq₂_ne).2 hx2.2
        have hlt2 := parallelogram_cap_disjoint_outside_r (convex_convexHull ℝ _) hpK hq₂K
          (hdist p hpA q₂ hq₂A hq₂_ne) hx1.1 (hK_out j₁ hj₁ x hx1.1 hx1.2)
        linarith
      · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
        exact hJmax_disj j₁ hj₁ j₂ hj₂ (fun heq => hne (by rw [heq]))
    have hsum_α : ∑ e ∈ S, αcap e ≤ Real.pi :=
      sum_halfAngles_le_pi_of_disjoint S hR_pos φ αcap
        (fun e he => (hα_props e he).1) (fun e he => (hα_props e he).2.1) hS_disj
    let CapCl : Plane ⊕ Fin m → Set Plane := fun e =>
      {x : Plane | dist x p < R ∧ dcap e ≤ inner ℝ (x - p) (uVec (φ e))}
    have hball_cov : Metric.ball p R ⊆ (W_closed ∩ Metric.ball p R) ∪ ⋃ e ∈ S, CapCl e := by
      intro x hx; rw [Metric.mem_ball] at hx
      by_cases hxW : x ∈ W_closed
      · exact Or.inl ⟨hxW, hx⟩
      · right
        by_cases hxQ : x ∈ Q
        · have hex : ∃ q ∈ A, q ≠ p ∧ dist x q < dist x p := by
            by_contra hall; push Not at hall
            exact hxW ⟨hxQ, fun q hq => by
              by_cases hqp : q = p
              · rw [hqp]
              · exact hall q hq hqp⟩
          obtain ⟨q, hqA, hqp, hxq⟩ := hex
          have hq_lt : dist p q < 2 * R := by
            have htri := dist_triangle p x q; rw [dist_comm p x] at htri; linarith
          have hrS : Sum.inl q ∈ S := Finset.mem_union_left _
            (Finset.mem_map.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hqp, hqA⟩, hq_lt⟩, rfl⟩)
          exact Set.mem_biUnion hrS ⟨hx, (dist_le_iff_inner_angle2 hqp.symm).1 hxq.le⟩
        · have hx_out : ∀ y ∈ K, r < dist x y := fun y hyK => by
            by_contra hle; push Not at hle; exact hxQ ⟨y, hyK, hle⟩
          rcases mem_edge_cap_or_ext_cone_r P hα_step hα_wrap ht_edge hpK hp_sep_E hx hx_out with ⟨j, hj⟩ | ⟨i, hpi, _, _⟩
          · have hmem := hJmax_cov j (Finset.mem_univ j) ⟨hx, hj⟩
            simp only [Set.mem_iUnion] at hmem
            obtain ⟨r₀, hrJ, hxr⟩ := hmem
            have hrS : Sum.inr r₀ ∈ S := Finset.mem_union_right _ (Finset.mem_map.2 ⟨r₀, hrJ, rfl⟩)
            exact Set.mem_biUnion hrS ⟨hxr.1, hxr.2.le⟩
          · exfalso; exact hpE (hpi ▸ P.v_mem _)
    have hc_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi :=
      div_nonneg (by linarith [Real.pi_gt_three]) Real.pi_pos.le
    have hbad_le : volume (⋃ e ∈ S, CapCl e) ≤ ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
      calc volume (⋃ e ∈ S, CapCl e)
          ≤ ∑ e ∈ S, volume (CapCl e) := measure_biUnion_finset_le S CapCl
        _ ≤ ∑ e ∈ S, ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) :=
            Finset.sum_le_sum fun e he => (hα_props e he).2.2.2
        _ = ENNReal.ofReal (∑ e ∈ S, ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => mul_nonneg hc_nn (hα_props e he).1.le)]
        _ ≤ ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            have h1 := mul_le_mul_of_nonneg_left hsum_α hc_nn
            rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at h1
    have hball_vol : volume (Metric.ball p R) = ENNReal.ofReal (Real.pi / 3) := by
      rw [volume_ball_plane p hR_pos.le]; congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
    have hWB_fin : volume (W_closed ∩ Metric.ball p R) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := p) (r := R)).ne
        (measure_mono Set.inter_subset_right)
    have hineq : ENNReal.ofReal (Real.pi / 3) ≤
        volume (W_closed ∩ Metric.ball p R) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
      calc ENNReal.ofReal (Real.pi / 3) = volume (Metric.ball p R) := hball_vol.symm
        _ ≤ volume ((W_closed ∩ Metric.ball p R) ∪ ⋃ e ∈ S, CapCl e) := measure_mono hball_cov
        _ ≤ volume (W_closed ∩ Metric.ball p R) + volume (⋃ e ∈ S, CapCl e) := measure_union_le _ _
        _ ≤ volume (W_closed ∩ Metric.ball p R) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) :=
            add_le_add le_rfl hbad_le
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hWB_fin, ENNReal.ofReal_ne_top⟩) hineq
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hWB_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith [Real.pi_gt_three])] at htr
    calc ENNReal.ofReal (Real.sqrt 3 / 2)
        ≤ volume (W_closed ∩ Metric.ball p R) := by
          rw [← ENNReal.ofReal_toReal hWB_fin]; exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ volume W_closed := measure_mono Set.inter_subset_left
  · -- `Jsh.Nonempty`: split into **SUBCASE I.2** (`Jsh.card = 1`) vs **SUBCASE I.3** (`∃ j₁ ≠ j₂ ∈ Jsh`)!
    obtain ⟨j₁, hj₁_sh⟩ := Finset.nonempty_iff_ne_empty.2 hJsh_emp
    have hj₁_max : j₁ ∈ Jmax := (Finset.mem_filter.1 hj₁_sh).1
    have hh1_lt : h j₁ < thr := (Finset.mem_filter.1 hj₁_sh).2
    have hh1_nn : 0 ≤ h j₁ := (hJmax_h j₁ hj₁_max).1
    by_cases hJsh_two : ∃ j₂ ∈ Jsh, j₂ ≠ j₁
    · -- **SUBCASE I.3:** Two distinct shallow edges `j₁ ≠ j₂` in `Jmax` — 4-corner convex quad!
      obtain ⟨j₂, hj₂_sh, hne12⟩ := hJsh_two
      have hj₂_max : j₂ ∈ Jmax := (Finset.mem_filter.1 hj₂_sh).1
      have hh2_lt : h j₂ < thr := (Finset.mem_filter.1 hj₂_sh).2
      have hh2_nn : 0 ≤ h j₂ := (hJmax_h j₂ hj₂_max).1
      set h₁ : ℝ := h j₁; set h₂ : ℝ := h j₂
      set a₁ : ℝ := (1 - h₁) / 2; set b₁ : ℝ := r + h₁
      set a₂ : ℝ := (1 - h₂) / 2; set b₂ : ℝ := r + h₂
      set u₁ := uVec (α j₁.castSucc); set t₁ := tVec (α j₁.castSucc)
      set u₂ := uVec (α j₂.castSucc); set t₂ := tVec (α j₂.castSucc)
      have hstr1 := hJmax_straddle j₁ hj₁_max
      have hstr2 := hJmax_straddle j₂ hj₂_max
      have hR1_sub := R_ear_subset_W_closed hsep P ht_edge hpA j₁ hh1_nn hh1_lt.le
        (lt_trans hR_gt_half hstr1.2) (lt_trans hR_gt_half hstr1.1)
      have hR2_sub := R_ear_subset_W_closed hsep P ht_edge hpA j₂ hh2_nn hh2_lt.le
        (lt_trans hR_gt_half hstr2.2) (lt_trans hR_gt_half hstr2.1)
      set BL : Plane := p + b₁ • u₁ + (-a₁) • t₁
      set BR : Plane := p + b₁ • u₁ + a₁ • t₁
      set TR : Plane := p + b₂ • u₂ + (-a₂) • t₂
      set TL : Plane := p + b₂ • u₂ + a₂ • t₂
      have hu1u1 : inner ℝ u₁ u₁ = 1 := by rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
      have ht1t1 : inner ℝ t₁ t₁ = 1 := by rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
      have hu1t1 : inner ℝ u₁ t₁ = 0 := by
        rw [inner_plane_eq]; simp only [u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      have ht1u1 : inner ℝ t₁ u₁ = 0 := by rw [real_inner_comm]; exact hu1t1
      have hu2u2 : inner ℝ u₂ u₂ = 1 := by rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
      have ht2t2 : inner ℝ t₂ t₂ = 1 := by rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
      have hu2t2 : inner ℝ u₂ t₂ = 0 := by
        rw [inner_plane_eq]; simp only [u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      have ht2u2 : inner ℝ t₂ u₂ = 0 := by rw [real_inner_comm]; exact hu2t2
      have hBL_mem : BL ∈ W_closed := hR1_sub (by
        have hsub : BL - p = b₁ • u₁ + (-a₁) • t₁ := by dsimp [BL]; abel
        refine ⟨?_, ?_⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu1u1, ht1u1]
          exact ⟨by dsimp [b₁, r]; linarith [hr_pos], by dsimp [b₁, r]; linarith⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu1t1, ht1t1]
          exact ⟨by dsimp [a₁]; linarith, by dsimp [a₁, thr, r] at *; linarith⟩)
      have hBR_mem : BR ∈ W_closed := hR1_sub (by
        have hsub : BR - p = b₁ • u₁ + a₁ • t₁ := by dsimp [BR]; abel
        refine ⟨?_, ?_⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu1u1, ht1u1]
          exact ⟨by dsimp [b₁, r]; linarith [hr_pos], by dsimp [b₁, r]; linarith⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu1t1, ht1t1]
          exact ⟨by dsimp [a₁, thr, r] at *; linarith, by dsimp [a₁]; linarith⟩)
      have hTR_mem : TR ∈ W_closed := hR2_sub (by
        have hsub : TR - p = b₂ • u₂ + (-a₂) • t₂ := by dsimp [TR]; abel
        refine ⟨?_, ?_⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2u2, ht2u2]
          exact ⟨by dsimp [b₂, r]; linarith [hr_pos], by dsimp [b₂, r]; linarith⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2t2, ht2t2]
          exact ⟨by dsimp [a₂]; linarith, by dsimp [a₂, thr, r] at *; linarith⟩)
      have hTL_mem : TL ∈ W_closed := hR2_sub (by
        have hsub : TL - p = b₂ • u₂ + a₂ • t₂ := by dsimp [TL]; abel
        refine ⟨?_, ?_⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2u2, ht2u2]
          exact ⟨by dsimp [b₂, r]; linarith [hr_pos], by dsimp [b₂, r]; linarith⟩
        · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2t2, ht2t2]
          exact ⟨by dsimp [a₂, thr, r] at *; linarith, by dsimp [a₂]; linarith⟩)
      obtain ⟨hsin_bnd, hu12_np⟩ := hshallow_opp j₁ hj₁_max hh1_lt j₂ hj₂_max hne12
      set cd : ℝ := -inner ℝ u₁ u₂
      set sd : ℝ := inner ℝ t₁ u₂
      have hcd_nn : 0 ≤ cd := by dsimp [cd]; linarith
      have hpyth : cd ^ 2 + sd ^ 2 = 1 := by
        have hid := inner_sq_add_det2_sq u₁ u₂
        rw [norm_uVec, norm_uVec, one_pow, mul_one] at hid
        have hdet : det2 u₁ u₂ = sd := by
          dsimp [sd]; rw [inner_plane_eq]
          simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [hdet] at hid; dsimp [cd]; linarith
      have hu2_decomp : u₂ = (-cd) • u₁ + sd • t₁ := by
        have hd := plane_decomp_uVec_tVec (α j₁.castSucc) u₂
        have hdet : det2 u₁ u₂ = sd := by
          dsimp [sd]; rw [inner_plane_eq]
          simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        rw [hdet] at hd; dsimp [cd, u₁, t₁] at hd ⊢; simpa using hd
      have ht2_decomp : t₂ = (-sd) • u₁ + (-cd) • t₁ := by
        have h1 : inner ℝ u₁ t₂ = -sd := by
          dsimp [sd]; rw [inner_plane_eq, inner_plane_eq]
          simp only [u₁, t₁, u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        have h2 : det2 u₁ t₂ = -cd := by
          dsimp [cd]; rw [inner_plane_eq]
          simp only [det2, u₁, u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        have hd := plane_decomp_uVec_tVec (α j₁.castSucc) t₂
        rw [h1, h2] at hd; exact hd
      have hdet_u1t1 : det2 u₁ t₁ = 1 := by
        simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]
        have := Real.sin_sq_add_cos_sq (α j₁.castSucc); linarith
      have hdet_lin : ∀ c₁ d₁ c₂ d₂ : ℝ,
          det2 (c₁ • u₁ + d₁ • t₁) (c₂ • u₁ + d₂ • t₁) = c₁ * d₂ - d₁ * c₂ := by
        intro c₁ d₁ c₂ d₂
        rw [det2_add_left, det2_add_right, det2_add_right, det2_smul_left, det2_smul_left,
          det2_smul_left, det2_smul_left, det2_smul_right, det2_smul_right, det2_smul_right,
          det2_smul_right, det2_self, det2_self, hdet_u1t1,
          show det2 t₁ u₁ = -det2 u₁ t₁ by simp only [det2]; ring, hdet_u1t1]
        ring
      have hd1_eq : det2 (BR - BL) (TR - BL) = 2 * a₁ * (b₁ + b₂ * cd - a₂ * sd) := by
        have h1 : BR - BL = (0 : ℝ) • u₁ + (2 * a₁) • t₁ := by dsimp [BR, BL]; module
        have h2 : TR - BL = (-b₁ - b₂ * cd + a₂ * sd) • u₁ + (a₁ + b₂ * sd + a₂ * cd) • t₁ := by
          dsimp [TR, BL]; rw [hu2_decomp, ht2_decomp]; module
        rw [h1, h2, hdet_lin]; ring
      have hd2_eq : det2 (TR - BL) (TL - BL) = 2 * a₂ * (b₂ + b₁ * cd + a₁ * sd) := by
        have h1 : TR - BL = (-b₁ - b₂ * cd + a₂ * sd) • u₁ + (a₁ + b₂ * sd + a₂ * cd) • t₁ := by
          dsimp [TR, BL]; rw [hu2_decomp, ht2_decomp]; module
        have h2 : TL - BL = (-b₁ - b₂ * cd - a₂ * sd) • u₁ + (a₁ + b₂ * sd - a₂ * cd) • t₁ := by
          dsimp [TL, BL]; rw [hu2_decomp, ht2_decomp]; module
        rw [h1, h2, hdet_lin]
        linear_combination 2 * a₂ * b₂ * hpyth
      -- Bound `sd² ≤ (101/100) * (h₁ + h₂)²` and `cd ≥ 1 - (3/5) * (h₁ + h₂)²`!
      set s : ℝ := h₁ + h₂
      have hs_nn : 0 ≤ s := add_nonneg hh1_nn hh2_nn
      have hs_le : s ≤ 2 * thr := by dsimp [s]; linarith
      have hsd_sq : sd ^ 2 ≤ (101 / 100 : ℝ) * s ^ 2 := by
        have h1_sq : 100 / 101 ≤ 1 - h₁ ^ 2 := by
          dsimp [thr, r] at hh1_lt; nlinarith only [hh1_nn, hh1_lt, hrt3_gt]
        nlinarith only [hsin_bnd, h1_sq, sq_nonneg sd]
      have hsd_sq_small : sd ^ 2 ≤ 9 / 25 := by
        have hs_num : s ≤ 14 / 100 := by dsimp [thr, r] at hs_le; linarith
        nlinarith only [hsd_sq, hs_nn, hs_num]
      have hcd_ge : 1 - (3 / 5 : ℝ) * s ^ 2 ≤ cd := by
        have h59 : 1 - (5 / 9 : ℝ) * sd ^ 2 ≤ cd := by
          have hsq : (1 - (5 / 9 : ℝ) * sd ^ 2) ^ 2 ≤ cd ^ 2 := by
            nlinarith only [hpyth, hsd_sq_small, sq_nonneg sd]
          nlinarith only [hsq, hcd_nn, hsd_sq_small]
        nlinarith only [h59, hsd_sq]
      have hcd_gt_9 : (9 / 10 : ℝ) < cd := by
        have hs_num : s ≤ 14 / 100 := by dsimp [thr, r] at hs_le; linarith
        nlinarith only [hcd_ge, hs_nn, hs_num]
      have hsd_abs : |sd| < 15 / 100 := by
        have hs_num : s ≤ 14 / 100 := by dsimp [thr, r] at hs_le; linarith
        have h2 : sd ^ 2 < (15 / 100 : ℝ) ^ 2 := by nlinarith only [hsd_sq, hs_nn, hs_num]
        rw [← sq_abs] at h2; nlinarith only [h2, abs_nonneg sd]
      have hd1_pos : 0 < det2 (BR - BL) (TR - BL) := by
        rw [hd1_eq]
        have ha1_pos : 0 < a₁ := by dsimp [a₁, thr, r] at *; linarith
        have ha2_lt : a₂ ≤ 1 / 2 := by dsimp [a₂]; linarith
        have ha2_pos : 0 < a₂ := by dsimp [a₂, thr, r] at *; linarith
        have hsd_le := (abs_lt.1 hsd_abs).2
        have hfac : 0 < b₁ + b₂ * cd - a₂ * sd := by
          dsimp [b₁, b₂, r]; nlinarith only [hrt3_gt, hh1_nn, hh2_nn, hcd_gt_9, ha2_pos, ha2_lt, hsd_le]
        exact mul_pos (mul_pos (by norm_num) ha1_pos) hfac
      have hd2_pos : 0 < det2 (TR - BL) (TL - BL) := by
        rw [hd2_eq]
        have ha2_pos : 0 < a₂ := by dsimp [a₂, thr, r] at *; linarith
        have ha1_lt : a₁ ≤ 1 / 2 := by dsimp [a₁]; linarith
        have ha1_pos : 0 < a₁ := by dsimp [a₁, thr, r] at *; linarith
        have hsd_ge := (abs_lt.1 hsd_abs).1
        have hfac : 0 < b₂ + b₁ * cd + a₁ * sd := by
          dsimp [b₁, b₂, r]; nlinarith only [hrt3_gt, hh1_nn, hh2_nn, hcd_gt_9, ha1_pos, ha1_lt, hsd_ge]
        exact mul_pos (mul_pos (by norm_num) ha2_pos) hfac
      have harea_ge : Real.sqrt 3 / 2 ≤ (det2 (BR - BL) (TR - BL) + det2 (TR - BL) (TL - BL)) / 2 := by
        rw [hd1_eq, hd2_eq]
        have hsum_eq : (2 * a₁ * (b₁ + b₂ * cd - a₂ * sd) + 2 * a₂ * (b₂ + b₁ * cd + a₁ * sd)) / 2 =
            (a₁ + a₂) * (b₁ + b₂) - (a₁ * b₂ + a₂ * b₁) * (1 - cd) := by ring
        rw [hsum_eq]
        have hcross_le : a₁ * b₂ + a₂ * b₁ ≤ 1 / 2 := by
          have hcb : a₁ * b₂ + a₂ * b₁ = r + (1 / 2 - r / 2) * s - h₁ * h₂ := by
            dsimp [a₁, a₂, b₁, b₂, s]; ring
          have h12 : 0 ≤ h₁ * h₂ := mul_nonneg hh1_nn hh2_nn
          dsimp [thr, r] at hs_le hcb ⊢; nlinarith only [hcb, h12, hs_le, hs_nn, hrt3_gt, hrt3_lt]
        have hcross_nn : 0 ≤ a₁ * b₂ + a₂ * b₁ := by
          dsimp [a₁, a₂, b₁, b₂, thr, r] at *; nlinarith only [hh1_nn, hh2_nn, hh1_lt, hh2_lt, hrt3_pos]
        have hpen : (a₁ * b₂ + a₂ * b₁) * (1 - cd) ≤ (3 / 10 : ℝ) * s ^ 2 := by
          have h1cd : 1 - cd ≤ (3 / 5 : ℝ) * s ^ 2 := by linarith
          have h1cd_nn : 0 ≤ 1 - cd := by nlinarith only [hpyth, hcd_nn, sq_nonneg sd]
          nlinarith only [hcross_le, hcross_nn, h1cd, h1cd_nn, sq_nonneg s]
        have hmain : (a₁ + a₂) * (b₁ + b₂) = Real.sqrt 3 / 2 + (1 - r) * s - s ^ 2 / 2 := by
          dsimp [a₁, a₂, b₁, b₂, s, r]; ring
        have hlin_pos : (4 / 5 : ℝ) * s ≤ 1 - r := by
          dsimp [thr, r] at hs_le ⊢; linarith [hrt3_gt]
        nlinarith only [hmain, hpen, hlin_pos, hs_nn]
      exact (ENNReal.ofReal_le_ofReal harea_ge).trans
        (two_triangle_quad_vol hW_conv hBL_mem hBR_mem hTR_mem hTL_mem hd1_pos hd2_pos)
    · -- **SUBCASE I.2:** Unique shallow edge `j₁ ∈ Jmax` (`∀ j ∈ Jmax, j ≠ j₁ → thr ≤ h j`)!
      push Not at hJsh_two
      have hJmax_other_ge : ∀ j ∈ Jmax, j ≠ j₁ → thr ≤ h j := by
        intro j hj hne; by_contra hlt; push Not at hlt
        exact hne (hJsh_two j (Finset.mem_filter.2 ⟨hj, hlt⟩))
      exact cell_volume_interior_subcase_I2 hsep P hα_step hα_wrap ht_edge hpA hpE
        hJmax_h (fun j => hJmax_cov j (Finset.mem_univ j)) hJmax_disj hj₁_max hh1_lt hJmax_other_ge
        (hJmax_straddle j₁ hj₁_max) (fun j hj hne => (hshallow_opp j₁ hj₁_max hh1_lt j hj hne).2)

/-! ### 4. Sharp Extreme Vertex Voronoi Cell Lower Bound (`v_i ∈ E`, `volume (W v_i) ≥ √3 / 2 - (√3 / (4 π) - 3 / 32) β_i`) -/

private lemma tVec_add_two_pi' (θ : ℝ) : tVec (θ + 2 * Real.pi) = tVec θ := by
  ext k; fin_cases k <;> simp [tVec, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma tVec_add_eq (θ φ : ℝ) :
    tVec (θ + φ) = -(Real.sin φ) • uVec θ + Real.cos φ • tVec θ := by
  ext k; fin_cases k
  · simp [tVec, uVec, Real.sin_add]; ring
  · simp [tVec, uVec, Real.cos_add]; ring

/-- The two closed flanking rectangles `R₁_closed`, `R₂_closed` at an extreme vertex
`p = P.v (cyclicNext hm0 i)` lie inside `W_closed p`. -/
private lemma flank_rects_subset_W_closed {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ j : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) j) - P.v j =
        dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) • tVec (α j.castSucc))
    (i : Fin m) :
    let hm0 : 0 < m := by have := P.hm; omega
    let i' : Fin m := cyclicNext hm0 i
    let p : Plane := P.v i'
    let α₁ : ℝ := α i.castSucc
    let α₂ : ℝ := α i.succ
    let K : Set Plane := convexHull ℝ ((extremePts A : Finset Plane) : Set Plane)
    let W_closed : Set Plane := {x : Plane | (∃ y ∈ K, dist x y ≤ Real.sqrt 3 / 4) ∧ ∀ q ∈ A, dist x p ≤ dist x q}
    {x : Plane | inner ℝ (x - p) (uVec α₁) ∈ Set.Icc 0 (Real.sqrt 3 / 4) ∧
      inner ℝ (x - p) (-tVec α₁) ∈ Set.Icc 0 (1 / 2)} ⊆ W_closed ∧
    {x : Plane | inner ℝ (x - p) (uVec α₂) ∈ Set.Icc 0 (Real.sqrt 3 / 4) ∧
      inner ℝ (x - p) (tVec α₂) ∈ Set.Icc 0 (1 / 2)} ⊆ W_closed := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set i' : Fin m := cyclicNext hm0 i
  set p : Plane := P.v i'
  set α₁ : ℝ := α i.castSucc
  set α₂ : ℝ := α i.succ
  set u₁ := uVec α₁; set t₁ := tVec α₁
  set u₂ := uVec α₂; set t₂ := tVec α₂
  set r : ℝ := Real.sqrt 3 / 4
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  have hpE : p ∈ E := P.v_mem i'
  have hpA : p ∈ A := extremePts_subset A hpE
  have hpK : p ∈ K := subset_convexHull ℝ _ hpE
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  have huVec_i' : uVec (α i'.castSucc) = u₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [u₂, α₂]; rw [h1, h2, hα_wrap, uVec_add_two_pi']
  have htVec_i' : tVec (α i'.castSucc) = t₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [t₂, α₂]; rw [h1, h2, hα_wrap, tVec_add_two_pi']
  constructor
  · -- `R₁_closed ⊆ W_closed`
    intro x ⟨⟨hb_nn, hb_le⟩, ⟨ha_nn, ha_le⟩⟩
    set b : ℝ := inner ℝ (x - p) u₁
    set a : ℝ := inner ℝ (x - p) (-t₁)
    have hx_decomp : x - p = b • u₁ + (-a) • t₁ := by
      have hd := plane_decomp_uVec_tVec α₁ (x - p)
      have hdet : det2 u₁ (x - p) = -a := by
        dsimp [a]; rw [inner_neg_right, inner_plane_eq]
        simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [real_inner_comm] at hd; rwa [hdet] at hd
    set L₁ : ℝ := dist (P.v i) p
    have hL1_ge1 : 1 ≤ L₁ := hdist (P.v i) (extremePts_subset A (P.v_mem i)) p hpA
      (fun heq => cyclicNext_ne_self (by omega) i (P.v_inj heq.symm))
    have hL1_pos : 0 < L₁ := by linarith
    refine ⟨?_, ?_⟩
    · -- `x ∈ Q` via `y := p + (-a) • t₁ ∈ segment ℝ p (P.v i) ⊆ K`
      set y : Plane := p + (-a) • t₁
      have hyK : y ∈ K := by
        have hcomb : y = (1 - a / L₁) • p + (a / L₁) • P.v i := by
          have hedge : p - P.v i = L₁ • t₁ := ht_edge i
          have hpi : P.v i - p = (-L₁) • t₁ := by
            have := congrArg Neg.neg hedge; simpa [neg_smul] using this
          have h1 : (1 - a / L₁) • p + (a / L₁) • P.v i = p + (a / L₁) • (P.v i - p) := by module
          rw [h1, hpi, smul_smul]
          have hcoeff : a / L₁ * -L₁ = -a := by field_simp [hL1_pos.ne']
          rw [hcoeff]
        rw [hcomb]
        exact (convex_convexHull ℝ (E : Set Plane)) hpK (subset_convexHull ℝ _ (P.v_mem i))
          (by rw [sub_nonneg, div_le_one hL1_pos]; linarith) (div_nonneg ha_nn hL1_pos.le) (by ring)
      refine ⟨y, hyK, ?_⟩
      have hxy : x - y = b • u₁ := by dsimp [y]; rw [show x - (p + (-a) • t₁) = (x - p) - (-a) • t₁ by abel, hx_decomp]; abel
      rw [dist_eq_norm, hxy, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hb_nn]
      exact hb_le
    · -- `∀ q ∈ A, dist x p ≤ dist x q`
      intro q hqA
      by_cases hqp : q = p
      · rw [hqp]
      · have hqK : q ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hqA; rwa [convexHull_extremePts A] at this
        have hnorm_ge1 : 1 ≤ ‖q - p‖ := by rw [← dist_eq_norm, dist_comm]; exact hdist p hpA q hqA (Ne.symm hqp)
        have hqu1 : inner ℝ (q - p) u₁ ≤ 0 := by
          have hs := hsup_K i q hqK
          have hsub : q - P.v i = (q - p) + (p - P.v i) := by abel
          rw [hsub, inner_add_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
            Real.sin_zero, mul_zero, add_zero] at hs
          exact hs
        have hqt1 : inner ℝ (q - p) (-t₁) ≤ ‖q - p‖ := by
          have h := real_inner_le_norm (q - p) (-t₁)
          rwa [norm_neg, norm_tVec, mul_one] at h
        have hin : 2 * inner ℝ (x - p) (q - p) ≤ ‖q - p‖ ^ 2 := by
          have h1 : inner ℝ (x - p) (q - p) = b * inner ℝ (q - p) u₁ + a * inner ℝ (q - p) (-t₁) := by
            rw [hx_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_comm (q - p) u₁, real_inner_comm (q - p) t₁, inner_neg_right]; ring
          nlinarith only [h1, hb_nn, hqu1, ha_nn, ha_le, hqt1, hnorm_ge1]
        have hexp : dist x q ^ 2 - dist x p ^ 2 = ‖q - p‖ ^ 2 - 2 * inner ℝ (x - p) (q - p) := by
          rw [dist_eq_norm, dist_eq_norm, show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real]; ring
        nlinarith only [hexp, hin, dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]
  · -- `R₂_closed ⊆ W_closed`
    intro x ⟨⟨hb_nn, hb_le⟩, ⟨ha_nn, ha_le⟩⟩
    set b : ℝ := inner ℝ (x - p) u₂
    set a : ℝ := inner ℝ (x - p) t₂
    have hx_decomp : x - p = b • u₂ + a • t₂ := by
      have hd := plane_decomp_uVec_tVec α₂ (x - p)
      have hdet : det2 u₂ (x - p) = a := by
        dsimp [a]; rw [inner_plane_eq]
        simp only [det2, u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [real_inner_comm] at hd; rwa [hdet] at hd
    set v₂ : Plane := P.v (cyclicNext hm0 i')
    set L₂ : ℝ := dist p v₂
    have hL2_ge1 : 1 ≤ L₂ := hdist p hpA v₂ (extremePts_subset A (P.v_mem _))
      (fun heq => cyclicNext_ne_self (by omega) i' (P.v_inj heq.symm))
    have hL2_pos : 0 < L₂ := by linarith
    refine ⟨?_, ?_⟩
    · set y : Plane := p + a • t₂
      have hyK : y ∈ K := by
        have hcomb : y = (1 - a / L₂) • p + (a / L₂) • v₂ := by
          have hedge : v₂ - p = L₂ • t₂ := by simpa [v₂, p, L₂, htVec_i'] using ht_edge i'
          have h1 : (1 - a / L₂) • p + (a / L₂) • v₂ = p + (a / L₂) • (v₂ - p) := by module
          rw [h1, hedge, smul_smul]
          have hcoeff : a / L₂ * L₂ = a := by field_simp [hL2_pos.ne']
          rw [hcoeff]
        rw [hcomb]
        exact (convex_convexHull ℝ (E : Set Plane)) hpK (subset_convexHull ℝ _ (P.v_mem _))
          (by rw [sub_nonneg, div_le_one hL2_pos]; linarith) (div_nonneg ha_nn hL2_pos.le) (by ring)
      refine ⟨y, hyK, ?_⟩
      have hxy : x - y = b • u₂ := by dsimp [y]; rw [show x - (p + a • t₂) = (x - p) - a • t₂ by abel, hx_decomp]; abel
      rw [dist_eq_norm, hxy, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hb_nn]
      exact hb_le
    · intro q hqA
      by_cases hqp : q = p
      · rw [hqp]
      · have hqK : q ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hqA; rwa [convexHull_extremePts A] at this
        have hnorm_ge1 : 1 ≤ ‖q - p‖ := by rw [← dist_eq_norm, dist_comm]; exact hdist p hpA q hqA (Ne.symm hqp)
        have hqu2 : inner ℝ (q - p) u₂ ≤ 0 := by
          have hs := hsup_K i' q hqK; rwa [huVec_i'] at hs
        have hqt2 : inner ℝ (q - p) t₂ ≤ ‖q - p‖ := by
          have h := real_inner_le_norm (q - p) t₂; rwa [norm_tVec, mul_one] at h
        have hin : 2 * inner ℝ (x - p) (q - p) ≤ ‖q - p‖ ^ 2 := by
          have h1 : inner ℝ (x - p) (q - p) = b * inner ℝ (q - p) u₂ + a * inner ℝ (q - p) t₂ := by
            rw [hx_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_comm u₂, real_inner_comm t₂]
          nlinarith only [h1, hb_nn, hqu2, ha_nn, ha_le, hqt2, hnorm_ge1]
        have hexp : dist x q ^ 2 - dist x p ^ 2 = ‖q - p‖ ^ 2 - 2 * inner ℝ (x - p) (q - p) := by
          rw [dist_eq_norm, dist_eq_norm, show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real]; ring
        nlinarith only [hexp, hin, dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]

/-- Shifted Voronoi-neighbor angle range at an extreme vertex `p = P.v (cyclicNext hm0 i)`:
every `q ∈ A \ {p}` has `shiftQ q ∈ [α₂ + π/2, α₁ + 3π/2]`. -/
private lemma shiftQ_range_at_extreme {A : Finset Plane} {m : ℕ}
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ j : Fin m, α j.succ - α j.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ j : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) j) - P.v j =
        dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) • tVec (α j.castSucc))
    (i : Fin m) {q : Plane} (hqA : q ∈ A) (hqp : q ≠ P.v (cyclicNext (by have := P.hm; omega) i)) :
    let hm0 : 0 < m := by have := P.hm; omega
    let p : Plane := P.v (cyclicNext hm0 i)
    let φ₀ := angle2 (q - p)
    let k := Int.floor ((φ₀ - α i.succ) / (2 * Real.pi))
    let sh := φ₀ - (k : ℝ) * (2 * Real.pi)
    α i.succ + Real.pi / 2 ≤ sh ∧ sh ≤ α i.castSucc + 3 * Real.pi / 2 := by
  have hm := P.hm; have hm0 : 0 < m := by omega
  set i' : Fin m := cyclicNext hm0 i
  set p : Plane := P.v i'
  set α₁ : ℝ := α i.castSucc; set α₂ : ℝ := α i.succ
  set β : ℝ := α₂ - α₁
  have hβ_pos : 0 < β := sub_pos.2 (hα_strict Fin.castSucc_lt_succ)
  have hβ_lt : β < Real.pi := hα_step i
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  let K : Set Plane := convexHull ℝ ((extremePts A : Finset Plane) : Set Plane)
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  have huVec_i' : uVec (α i'.castSucc) = uVec α₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [α₂]; rw [h1, h2, hα_wrap, uVec_add_two_pi']
  have hqK : q ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hqA; rwa [convexHull_extremePts A] at this
  have h2pi : 0 < 2 * Real.pi := by positivity
  set φ₀ := angle2 (q - p)
  set k := Int.floor ((φ₀ - α₂) / (2 * Real.pi))
  set sh := φ₀ - (k : ℝ) * (2 * Real.pi)
  have hsh_uVec : uVec sh = uVec φ₀ := by
    have h := uVec_add_int_two_pi φ₀ (-k)
    have heq : φ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = sh := by dsimp [sh]; push_cast; ring
    rwa [heq] at h
  have hlo : α₂ ≤ sh := by
    have hmul := mul_le_mul_of_nonneg_right (Int.floor_le ((φ₀ - α₂) / (2 * Real.pi))) h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [sh]; linarith
  have hhi : sh < α₂ + 2 * Real.pi := by
    have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((φ₀ - α₂) / (2 * Real.pi))) h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul; dsimp [sh]; linarith
  have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
  have hu_in1 : inner ℝ (uVec sh) (uVec α₁) ≤ 0 := by
    have hs := hsup_K i q hqK
    have hsub : q - P.v i = (q - p) + (p - P.v i) := by abel
    rw [hsub, inner_add_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
      Real.sin_zero, mul_zero, add_zero] at hs
    rw [hsh_uVec]
    have hqp_eq := eq_norm_smul_uVec_angle2 (q - p)
    rw [hqp_eq, real_inner_smul_left] at hs; nlinarith only [hs, hnorm_pos]
  have hu_in2 : inner ℝ (uVec sh) (uVec α₂) ≤ 0 := by
    have hs := hsup_K i' q hqK; rw [huVec_i'] at hs; rw [hsh_uVec]
    have hqp_eq := eq_norm_smul_uVec_angle2 (q - p)
    rw [hqp_eq, real_inner_smul_left] at hs; nlinarith only [hs, hnorm_pos]
  rw [inner_uVec_uVec] at hu_in1 hu_in2
  change α₂ + Real.pi / 2 ≤ sh ∧ sh ≤ α₁ + 3 * Real.pi / 2
  constructor
  · by_contra hlt; push Not at hlt
    have hcos_pos : 0 < Real.cos (sh - α₂) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  · by_contra hgt; push Not at hgt
    by_cases hle2 : sh ≤ α₁ + 2 * Real.pi
    · have hcos_pos : 0 < Real.cos (sh - α₁) := by
        rw [show Real.cos (sh - α₁) = Real.cos (α₁ + 2 * Real.pi - sh) by
          rw [show α₁ + 2 * Real.pi - sh = 2 * Real.pi - (sh - α₁) by ring, Real.cos_two_pi_sub]]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    · push Not at hle2
      set ψ := sh - 2 * Real.pi
      have hcomb := uVec_between_combo (α₁ := α₁) (θ := ψ) (α₂ := α₂)
      have hψ_u : uVec ψ = uVec sh := by
        have h := uVec_add_int_two_pi sh (-1)
        have heq : sh + ((-1 : ℤ) : ℝ) * (2 * Real.pi) = ψ := by dsimp [ψ]; push_cast; ring
        rwa [heq] at h
      rw [hψ_u] at hcomb
      have hdot := congrArg (fun w => inner ℝ (uVec sh) w) hcomb
      simp only [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, norm_uVec,
        one_pow, mul_one, inner_uVec_uVec] at hdot
      have hs0 : 0 < Real.sin (α₂ - α₁) := hsinβ_pos
      have hs1 : 0 < Real.sin (α₂ - ψ) :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [ψ]; linarith) (by dsimp [ψ, β] at hβ_lt ⊢; linarith)
      have hs2 : 0 < Real.sin (ψ - α₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [ψ]; linarith) (by dsimp [ψ, β] at hβ_lt ⊢; linarith)
      nlinarith only [hdot, hs0, hs1, hs2, hu_in1, hu_in2]

/-- Standalone geometric measures & disjointness of `Core := ExtSector ∪ R₁ ∪ R₂` and
`G := G_cone ∪ SP₁ ∪ SP₂` at an exterior corner with normals `α₁ < α₂` (`0 < α₂ - α₁ < π`). -/
private lemma corner_Core_G_props (p : Plane) {α₁ α₂ : ℝ}
    (hβ_pos : 0 < α₂ - α₁) (hβ_lt : α₂ - α₁ < Real.pi) :
    let r : ℝ := Real.sqrt 3 / 4
    let R : ℝ := 1 / Real.sqrt 3
    let u₁ := uVec α₁; let t₁ := tVec α₁
    let u₂ := uVec α₂; let t₂ := tVec α₂
    let ExtSector : Set Plane := {x : Plane | dist x p < r ∧ 0 < inner ℝ (x - p) t₁ ∧ inner ℝ (x - p) t₂ < 0}
    let R₁ : Set Plane := {x : Plane | inner ℝ (x - p) u₁ ∈ Set.Ioo 0 r ∧ inner ℝ (x - p) (-t₁) ∈ Set.Ioo 0 (1 / 2)}
    let R₂ : Set Plane := {x : Plane | inner ℝ (x - p) u₂ ∈ Set.Ioo 0 r ∧ inner ℝ (x - p) t₂ ∈ Set.Ioo 0 (1 / 2)}
    let Core : Set Plane := ExtSector ∪ R₁ ∪ R₂
    let G_cone : Set Plane := {x : Plane | dist x p < R ∧ inner ℝ (x - p) u₁ < 0 ∧ inner ℝ (x - p) u₂ < 0}
    let SP₁ : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) (-t₁) ∧ 0 < inner ℝ (x - p) u₁}
    let SP₂ : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) t₂ ∧ 0 < inner ℝ (x - p) u₂}
    let G : Set Plane := G_cone ∪ SP₁ ∪ SP₂
    IsOpen Core ∧ Disjoint G Core ∧
      volume Core = ENNReal.ofReal (3 * (α₂ - α₁) / 32 + Real.sqrt 3 / 4) ∧
      volume G = ENNReal.ofReal ((Real.pi - (α₂ - α₁)) / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6) ∧
      (∀ x : Plane, inner ℝ (x - p) u₁ < 0 → inner ℝ (x - p) u₂ < 0 →
        0 < inner ℝ (x - p) t₁ → inner ℝ (x - p) t₂ < 0 → False) := by
  set β : ℝ := α₂ - α₁
  set r : ℝ := Real.sqrt 3 / 4; set R : ℝ := 1 / Real.sqrt 3
  set u₁ := uVec α₁; set t₁ := tVec α₁
  set u₂ := uVec α₂; set t₂ := tVec α₂
  set ExtSector : Set Plane := {x : Plane | dist x p < r ∧ 0 < inner ℝ (x - p) t₁ ∧ inner ℝ (x - p) t₂ < 0}
  set R₁ : Set Plane := {x : Plane | inner ℝ (x - p) u₁ ∈ Set.Ioo 0 r ∧ inner ℝ (x - p) (-t₁) ∈ Set.Ioo 0 (1 / 2)}
  set R₂ : Set Plane := {x : Plane | inner ℝ (x - p) u₂ ∈ Set.Ioo 0 r ∧ inner ℝ (x - p) t₂ ∈ Set.Ioo 0 (1 / 2)}
  set Core : Set Plane := ExtSector ∪ R₁ ∪ R₂
  set G_cone : Set Plane := {x : Plane | dist x p < R ∧ inner ℝ (x - p) u₁ < 0 ∧ inner ℝ (x - p) u₂ < 0}
  set SP₁ : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) (-t₁) ∧ 0 < inner ℝ (x - p) u₁}
  set SP₂ : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) t₂ ∧ 0 < inner ℝ (x - p) u₂}
  set G : Set Plane := G_cone ∪ SP₁ ∪ SP₂
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hR_gt_half : (1 / 2 : ℝ) < R := by dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  have hu2_rot : ∀ x : Plane, inner ℝ (x - p) u₂ =
      Real.cos β * inner ℝ (x - p) u₁ + Real.sin β * inner ℝ (x - p) t₁ := fun x => by
    have heq : α₂ = α₁ + β := by dsimp [β]; ring
    dsimp [u₂]; rw [heq, uVec_add_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ht2_rot : ∀ x : Plane, inner ℝ (x - p) t₂ =
      -Real.sin β * inner ℝ (x - p) u₁ + Real.cos β * inner ℝ (x - p) t₁ := fun x => by
    have heq : α₂ = α₁ + β := by dsimp [β]; ring
    dsimp [t₂]; rw [heq, tVec_add_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcont_dist : Continuous (fun x : Plane => dist x p) := continuous_id.dist continuous_const
  have hcont_lin : ∀ v : Plane, Continuous (fun x : Plane => inner ℝ (x - p) v) :=
    fun v => (continuous_sub_right p).inner continuous_const
  have hExt_open : IsOpen ExtSector :=
    (isOpen_lt hcont_dist continuous_const).inter
      ((isOpen_lt continuous_const (hcont_lin t₁)).inter (isOpen_lt (hcont_lin t₂) continuous_const))
  have hR1_open : IsOpen R₁ :=
    ((isOpen_lt continuous_const (hcont_lin u₁)).inter (isOpen_lt (hcont_lin u₁) continuous_const)).inter
    ((isOpen_lt continuous_const (hcont_lin (-t₁))).inter (isOpen_lt (hcont_lin (-t₁)) continuous_const))
  have hR2_open : IsOpen R₂ :=
    ((isOpen_lt continuous_const (hcont_lin u₂)).inter (isOpen_lt (hcont_lin u₂) continuous_const)).inter
    ((isOpen_lt continuous_const (hcont_lin t₂)).inter (isOpen_lt (hcont_lin t₂) continuous_const))
  have hCore_open : IsOpen Core := (hExt_open.union hR1_open).union hR2_open
  have hSP1_open : IsOpen SP₁ :=
    (isOpen_lt hcont_dist continuous_const).inter
      ((isOpen_lt continuous_const (hcont_lin (-t₁))).inter (isOpen_lt continuous_const (hcont_lin u₁)))
  have hSP2_open : IsOpen SP₂ :=
    (isOpen_lt hcont_dist continuous_const).inter
      ((isOpen_lt continuous_const (hcont_lin t₂)).inter (isOpen_lt continuous_const (hcont_lin u₂)))
  have h12_disj : ∀ x : Plane, 0 < inner ℝ (x - p) u₁ → 0 < inner ℝ (x - p) (-t₁) →
      0 < inner ℝ (x - p) u₂ → 0 < inner ℝ (x - p) t₂ → False := by
    intro x hu1 hnt1 hu2 ht2
    rw [inner_neg_right] at hnt1
    have hu2e := hu2_rot x; have ht2e := ht2_rot x
    have hcos_pos : 0 < Real.cos β := by
      by_contra hle; push Not at hle; nlinarith only [hu2e, hu1, hnt1, hu2, hsinβ_pos, hle]
    nlinarith only [ht2e, hu1, hnt1, ht2, hsinβ_pos, hcos_pos]
  have hGcone_ext_disj : ∀ x : Plane, inner ℝ (x - p) u₁ < 0 → inner ℝ (x - p) u₂ < 0 →
      0 < inner ℝ (x - p) t₁ → inner ℝ (x - p) t₂ < 0 → False := by
    intro x hu1 hu2 ht1 ht2
    have hu2e := hu2_rot x; have ht2e := ht2_rot x
    have hcos_pos : 0 < Real.cos β := by
      by_contra hle; push Not at hle; nlinarith only [hu2e, hu1, hu2, ht1, hsinβ_pos, hle]
    nlinarith only [ht2e, hu1, ht1, ht2, hsinβ_pos, hcos_pos]
  have hG_disj_Core : Disjoint G Core := by
    refine Set.disjoint_left.2 fun x hxG hxC => ?_
    rcases hxG with (hgc | hsp1) | hsp2 <;> rcases hxC with (hext | hr1) | hr2
    · exact hGcone_ext_disj x hgc.2.1 hgc.2.2 hext.2.1 hext.2.2
    · linarith [hgc.2.1, hr1.1.1]
    · linarith [hgc.2.2, hr2.1.1]
    · have h1 := hsp1.2.1; rw [inner_neg_right] at h1; linarith [h1, hext.2.1]
    · linarith [hsp1.2.1, hr1.2.2]
    · exact h12_disj x hsp1.2.2 (by linarith [hsp1.2.1]) hr2.1.1 hr2.2.1
    · linarith [hsp2.2.1, hext.2.2]
    · exact h12_disj x hr1.1.1 hr1.2.1 hsp2.2.2 (by linarith [hsp2.2.1])
    · linarith [hsp2.2.1, hr2.2.2]
  have hCore_vol : volume Core = ENNReal.ofReal (3 * β / 32 + Real.sqrt 3 / 4) := by
    have hd1 : Disjoint ExtSector R₁ := Set.disjoint_left.2 fun x h1 h2 => by
      have := h2.2.1; rw [inner_neg_right] at this; linarith [h1.2.1]
    have hd2 : Disjoint (ExtSector ∪ R₁) R₂ := Set.disjoint_left.2 fun x h1 h2 => by
      rcases h1 with h1 | h1
      · linarith [h1.2.2, h2.2.1]
      · exact h12_disj x h1.1.1 h1.2.1 h2.1.1 h2.2.1
    have hExt_vol : volume ExtSector = ENNReal.ofReal (3 * β / 32) := by
      rw [volume_open_sector_plane p hr_pos (by dsimp [β] at hβ_pos; linarith) hβ_lt]
      congr 1; dsimp [r, β]; rw [div_pow, hrt3_sq]; ring
    have hu1nt1 : inner ℝ u₁ (-t₁) = 0 := by
      rw [inner_neg_right, inner_plane_eq]
      simp only [u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have hu2t2 : inner ℝ u₂ t₂ = 0 := by
      rw [inner_plane_eq]; simp only [u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have hR1_vol : volume R₁ = ENNReal.ofReal (Real.sqrt 3 / 8) := by
      rw [volume_oriented_open_rect_plane p u₁ (-t₁) (norm_uVec _) (by rw [norm_neg]; exact norm_tVec _) hu1nt1 hr_pos.le]
      congr 1; dsimp [r]; ring
    have hR2_vol : volume R₂ = ENNReal.ofReal (Real.sqrt 3 / 8) := by
      rw [volume_oriented_open_rect_plane p u₂ t₂ (norm_uVec _) (norm_tVec _) hu2t2 hr_pos.le]
      congr 1; dsimp [r]; ring
    rw [measure_union hd2 hR2_open.measurableSet, measure_union hd1 hR1_open.measurableSet,
      hExt_vol, hR1_vol, hR2_vol,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hG_vol : volume G = ENNReal.ofReal ((Real.pi - β) / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6) := by
    have hd1 : Disjoint G_cone SP₁ := Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2.1, h2.2.2]
    have hd2 : Disjoint (G_cone ∪ SP₁) SP₂ := Set.disjoint_left.2 fun x h1 h2 => by
      rcases h1 with h1 | h1
      · linarith [h1.2.2, h2.2.2]
      · exact h12_disj x h1.2.2 (by linarith [h1.2.1]) h2.2.2 (by linarith [h2.2.1])
    have hGcone_eq : G_cone = {x : Plane | dist x p < R ∧
        0 < inner ℝ (x - p) (tVec (α₂ + Real.pi / 2)) ∧
        inner ℝ (x - p) (tVec (α₁ + 3 * Real.pi / 2)) < 0} := by
      have htA : tVec (α₂ + Real.pi / 2) = -u₂ := by
        ext k; fin_cases k <;> simp [tVec, u₂, uVec, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      have htB : tVec (α₁ + 3 * Real.pi / 2) = u₁ := by
        ext k; fin_cases k
        · simp [tVec, u₁, uVec, show α₁ + 3 * Real.pi / 2 = (α₁ + Real.pi / 2) + Real.pi by ring,
            Real.sin_add_pi, Real.sin_add_pi_div_two]
        · simp [tVec, u₁, uVec, show α₁ + 3 * Real.pi / 2 = (α₁ + Real.pi / 2) + Real.pi by ring,
            Real.cos_add_pi, Real.cos_add_pi_div_two]
      ext x; simp only [G_cone, Set.mem_ofPred_eq, htA, htB, inner_neg_right, neg_pos]; tauto
    have hGcone_vol : volume G_cone = ENNReal.ofReal ((Real.pi - β) / 6) := by
      rw [hGcone_eq, volume_open_sector_plane p hR_pos (by dsimp [β] at hβ_lt; linarith) (by dsimp [β] at hβ_pos; linarith)]
      congr 1; dsimp [R, β]; rw [div_pow, one_pow, hrt3_sq]; ring
    have hhalf_cap_eq : ((R ^ 2 * (Real.arccos ((1 / 2) / R) -
        Real.sin (Real.arccos ((1 / 2) / R)) * ((1 / 2) / R))) / 2) =
        (Real.pi / 3 - Real.sqrt 3 / 2) / 12 := by
      have hrat : (1 / 2 : ℝ) / R = Real.sqrt 3 / 2 := by dsimp [R]; field_simp [hrt3_pos.ne']
      rw [hrat, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos]),
        Real.sin_pi_div_six, Real.cos_pi_div_six]
      dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
    have hnt1u1 : inner ℝ (-t₁) u₁ = 0 := by
      rw [inner_neg_left, inner_plane_eq]
      simp only [u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have ht2u2 : inner ℝ t₂ u₂ = 0 := by
      rw [inner_plane_eq]; simp only [u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    have hSP1_vol : volume SP₁ = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) := by
      rw [volume_oriented_halfCap_plane p (-t₁) u₁ (by rw [norm_neg]; exact norm_tVec _) (norm_uVec _)
        hnt1u1 (by norm_num) hR_gt_half, hhalf_cap_eq]
    have hSP2_vol : volume SP₂ = ENNReal.ofReal ((Real.pi / 3 - Real.sqrt 3 / 2) / 12) := by
      rw [volume_oriented_halfCap_plane p t₂ u₂ (norm_tVec _) (norm_uVec _)
        ht2u2 (by norm_num) hR_gt_half, hhalf_cap_eq]
    have hc12_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / 12 := by linarith [Real.pi_gt_three]
    rw [measure_union hd2 hSP2_open.measurableSet, measure_union hd1 hSP1_open.measurableSet,
      hGcone_vol, hSP1_vol, hSP2_vol,
      ← ENNReal.ofReal_add (by linarith) hc12_nn,
      ← ENNReal.ofReal_add (by linarith [Real.pi_gt_three]) hc12_nn]
    congr 1; ring
  exact ⟨hCore_open, hG_disj_Core, hCore_vol, hG_vol, hGcone_ext_disj⟩

/-- **Regime E.1 (Opus G-Region Route):** When every effective opposite edge `j ∈ J_eff` has
depth `h j ≥ 1 / 2 - √3 / 4`, the disjoint union `ExtSector ⊔ R₁ ⊔ R₂ ⊔ (G \ caps)` yields the
exact sharp corner bound `√3 / 2 - (√3 / (4 π) - 3 / 32) β`. -/
private lemma cell_volume_extreme_regime_E1 {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ j : Fin m, α j.succ - α j.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ j : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) j) - P.v j =
        dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) • tVec (α j.castSucc))
    (i : Fin m)
    {Jmid Jmax J_eff : Finset (Fin m)}
    (hJmid_def : ∀ j : Fin m, j ∈ Jmid ↔ j ≠ i ∧ j ≠ cyclicNext (by have := P.hm; omega) i ∧
      α i.succ + Real.pi / 2 < (if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi) ∧
      (if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi) < α i.castSucc + 3 * Real.pi / 2)
    (hflank_absorb_r : ∀ j : Fin m, j ≠ i → j ≠ cyclicNext (by have := P.hm; omega) i → j ∉ Jmid →
      ∀ x : Plane, dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < 1 / Real.sqrt 3 →
      Real.sqrt 3 / 4 + inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) <
        inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) →
      Real.sqrt 3 / 4 < inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α i.castSucc)) ∨
      Real.sqrt 3 / 4 < inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α i.succ)))
    (hJmax_sub : Jmax ⊆ Jmid)
    (hJmax_h : ∀ j ∈ Jmax, 0 ≤ inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) ∧
      inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) <
        1 / Real.sqrt 3 - Real.sqrt 3 / 4)
    (hJmax_cov : ∀ j ∈ Jmid,
      {x : Plane | dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < 1 / Real.sqrt 3 ∧
        Real.sqrt 3 / 4 + inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) <
          inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc))} ⊆
      ⋃ r ∈ Jmax, {x : Plane | dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < 1 / Real.sqrt 3 ∧
        Real.sqrt 3 / 4 + inner ℝ (P.v r - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α r.castSucc)) <
          inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α r.castSucc))})
    (hJmax_disj : ∀ j₁ ∈ Jmax, ∀ j₂ ∈ Jmax, j₁ ≠ j₂ →
      Disjoint
        {x : Plane | dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < 1 / Real.sqrt 3 ∧
          Real.sqrt 3 / 4 + inner ℝ (P.v j₁ - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j₁.castSucc)) <
            inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j₁.castSucc))}
        {x : Plane | dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < 1 / Real.sqrt 3 ∧
          Real.sqrt 3 / 4 + inner ℝ (P.v j₂ - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j₂.castSucc)) <
            inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j₂.castSucc))})
    (hJeff_sub : J_eff ⊆ Jmax)
    (hJeff_cov : ∀ j ∈ Jmax, j ∉ J_eff →
      ∀ x : Plane, dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < 1 / Real.sqrt 3 →
      Real.sqrt 3 / 4 + inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) <
        inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) →
      Real.sqrt 3 / 4 < inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α i.castSucc)) ∨
      Real.sqrt 3 / 4 < inner ℝ (x - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α i.succ)))
    (hJeff_ge : ∀ j ∈ J_eff,
      1 / 2 - Real.sqrt 3 / 4 ≤ inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc))) :
    ENNReal.ofReal (Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc)) ≤
      volume ({x : Plane |
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ Real.sqrt 3 / 4) ∧
        ∀ q ∈ A, dist x (P.v (cyclicNext (by have := P.hm; omega) i)) ≤ dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set i' : Fin m := cyclicNext hm0 i
  set p : Plane := P.v i'
  set α₁ : ℝ := α i.castSucc
  set α₂ : ℝ := α i.succ
  set β : ℝ := α₂ - α₁
  set u₁ := uVec α₁; set t₁ := tVec α₁
  set u₂ := uVec α₂; set t₂ := tVec α₂
  set r : ℝ := Real.sqrt 3 / 4
  set R : ℝ := 1 / Real.sqrt 3
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ r}
  let W_closed : Set Plane := {x : Plane | x ∈ Q ∧ ∀ q ∈ A, dist x p ≤ dist x q}
  change ENNReal.ofReal (Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * β) ≤ volume W_closed
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  have hR_gt_half : (1 / 2 : ℝ) < R := by
    dsimp [R]; rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
  have hR_lt1 : R < 1 := by dsimp [R]; rw [div_lt_one hrt3_pos]; linarith
  have hβ_pos : 0 < β := sub_pos.2 (hα_strict Fin.castSucc_lt_succ)
  have hβ_lt : β < Real.pi := hα_step i
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  have hpE : p ∈ E := P.v_mem i'
  have hpA : p ∈ A := extremePts_subset A hpE
  have hpK : p ∈ K := subset_convexHull ℝ _ hpE
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hp_sep_E : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v := fun v hvE hvp =>
    hdist p hpA v (extremePts_subset A hvE) hvp.symm
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  have huVec_i' : uVec (α i'.castSucc) = u₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [u₂, α₂]; rw [h1, h2, hα_wrap, uVec_add_two_pi']
  have htVec_i' : tVec (α i'.castSucc) = t₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [t₂, α₂]; rw [h1, h2, hα_wrap, tVec_add_two_pi']
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  have hh_i : h i = 0 := by
    dsimp [h]
    have hsub : P.v i - p = -(p - P.v i) := by abel
    rw [hsub, inner_neg_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
      Real.sin_zero, mul_zero, neg_zero]
  have hh_i' : h i' = 0 := by dsimp [h, p]; rw [sub_self, inner_zero_left]
  -- Six pairwise-disjoint open pieces: `ExtSector, R₁, R₂` (⊆ `W_closed`) and `G := G_cone ∪ SP₁ ∪ SP₂`!
  set ExtSector : Set Plane := {x : Plane | dist x p < r ∧ 0 < inner ℝ (x - p) t₁ ∧ inner ℝ (x - p) t₂ < 0}
  set R₁ : Set Plane := {x : Plane | inner ℝ (x - p) u₁ ∈ Set.Ioo 0 r ∧ inner ℝ (x - p) (-t₁) ∈ Set.Ioo 0 (1 / 2)}
  set R₂ : Set Plane := {x : Plane | inner ℝ (x - p) u₂ ∈ Set.Ioo 0 r ∧ inner ℝ (x - p) t₂ ∈ Set.Ioo 0 (1 / 2)}
  set Core : Set Plane := ExtSector ∪ R₁ ∪ R₂
  set G_cone : Set Plane := {x : Plane | dist x p < R ∧ inner ℝ (x - p) u₁ < 0 ∧ inner ℝ (x - p) u₂ < 0}
  set SP₁ : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) (-t₁) ∧ 0 < inner ℝ (x - p) u₁}
  set SP₂ : Set Plane := {x : Plane | dist x p < R ∧ 1 / 2 < inner ℝ (x - p) t₂ ∧ 0 < inner ℝ (x - p) u₂}
  set G : Set Plane := G_cone ∪ SP₁ ∪ SP₂
  obtain ⟨hCore_open, hG_disj_Core, hCore_vol, hG_vol, hGcone_ext_disj⟩ :=
    corner_Core_G_props p hβ_pos hβ_lt
  -- `Core ⊆ W_closed`
  have hflanks := flank_rects_subset_W_closed hsep P hα_wrap ht_edge i
  have hCore_sub : Core ⊆ W_closed := by
    intro x hx
    rcases hx with (hE | h1) | h2
    · refine ⟨⟨p, hpK, hE.1.le⟩, fun q hqA => ?_⟩
      by_cases hqp : q = p
      · rw [hqp]
      · have h1 := hdist p hpA q hqA (Ne.symm hqp)
        have htri := dist_triangle p x q; rw [dist_comm p x] at htri
        have hE1 : dist x p < r := hE.1
        dsimp [r] at hE1; linarith
    · exact hflanks.1 ⟨⟨h1.1.1.le, h1.1.2.le⟩, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    · exact hflanks.2 ⟨⟨h2.1.1.le, h2.1.2.le⟩, ⟨h2.2.1.le, h2.2.2.le⟩⟩
  -- `SP₁ ⊆ Q` and `SP₂ ⊆ Q`!
  have hSP1_sub_Q : SP₁ ⊆ Q := by
    intro x ⟨hxR, ha_gt, hb_pos⟩
    set a : ℝ := inner ℝ (x - p) (-t₁); set b : ℝ := inner ℝ (x - p) u₁
    have hx_decomp : x - p = b • u₁ + (-a) • t₁ := by
      have hd := plane_decomp_uVec_tVec α₁ (x - p)
      have hdet : det2 u₁ (x - p) = -a := by
        dsimp [a]; rw [inner_neg_right, inner_plane_eq]
        simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [real_inner_comm] at hd; rwa [hdet] at hd
    have hpyth : b ^ 2 + a ^ 2 = ‖x - p‖ ^ 2 := by
      have hid := inner_sq_add_det2_sq u₁ (x - p)
      rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
      have hdet : det2 u₁ (x - p) = -a := by
        dsimp [a]; rw [inner_neg_right, inner_plane_eq]
        simp only [det2, u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet, neg_sq] at hid; exact hid
    have hxn_sq : ‖x - p‖ ^ 2 < 1 / 3 := by
      have hlt : ‖x - p‖ < R := by rw [← dist_eq_norm]; exact hxR
      have hsq : ‖x - p‖ ^ 2 < R ^ 2 := by nlinarith only [hlt, norm_nonneg (x - p), hR_pos]
      dsimp [R] at hsq; rwa [div_pow, one_pow, hrt3_sq] at hsq
    have hb_le_r : b ≤ r := by
      have hr2 : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
      nlinarith only [hpyth, hxn_sq, ha_gt, hb_pos, hr2, hr_pos]
    have ha_lt_R : a < R := by
      have hle : a ≤ ‖x - p‖ := by
        have h := real_inner_le_norm (x - p) (-t₁); rwa [norm_neg, norm_tVec, mul_one] at h
      rw [dist_eq_norm] at hxR; linarith
    set L₁ : ℝ := dist (P.v i) p
    have hL1_ge1 : 1 ≤ L₁ := hdist (P.v i) (extremePts_subset A (P.v_mem i)) p hpA
      (fun heq => cyclicNext_ne_self (by omega) i (P.v_inj heq.symm))
    have hL1_pos : 0 < L₁ := by linarith
    set y : Plane := p + (-a) • t₁
    have hyK : y ∈ K := by
      have hcomb : y = (1 - a / L₁) • p + (a / L₁) • P.v i := by
        have hpi : P.v i - p = (-L₁) • t₁ := by
          have := congrArg Neg.neg (ht_edge i); simpa [neg_smul] using this
        have h1 : (1 - a / L₁) • p + (a / L₁) • P.v i = p + (a / L₁) • (P.v i - p) := by module
        rw [h1, hpi, smul_smul, show a / L₁ * -L₁ = -a by field_simp [hL1_pos.ne']]
      rw [hcomb]
      exact (convex_convexHull ℝ (E : Set Plane)) hpK (subset_convexHull ℝ _ (P.v_mem i))
        (by rw [sub_nonneg, div_le_one hL1_pos]; linarith) (div_nonneg (by linarith) hL1_pos.le) (by ring)
    refine ⟨y, hyK, ?_⟩
    have hxy : x - y = b • u₁ := by dsimp [y]; rw [show x - (p + (-a) • t₁) = (x - p) - (-a) • t₁ by abel, hx_decomp]; abel
    rw [dist_eq_norm, hxy, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs, abs_of_pos hb_pos]
    exact hb_le_r
  have hSP2_sub_Q : SP₂ ⊆ Q := by
    intro x ⟨hxR, ha_gt, hb_pos⟩
    set a : ℝ := inner ℝ (x - p) t₂; set b : ℝ := inner ℝ (x - p) u₂
    have hx_decomp : x - p = b • u₂ + a • t₂ := by
      have hd := plane_decomp_uVec_tVec α₂ (x - p)
      have hdet : det2 u₂ (x - p) = a := by
        dsimp [a]; rw [inner_plane_eq]
        simp only [det2, u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [real_inner_comm] at hd; rwa [hdet] at hd
    have hpyth : b ^ 2 + a ^ 2 = ‖x - p‖ ^ 2 := by
      have hid := inner_sq_add_det2_sq u₂ (x - p)
      rw [norm_uVec, one_pow, one_mul, real_inner_comm] at hid
      have hdet : det2 u₂ (x - p) = a := by
        dsimp [a]; rw [inner_plane_eq]
        simp only [det2, u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hdet] at hid; exact hid
    have hxn_sq : ‖x - p‖ ^ 2 < 1 / 3 := by
      have hlt : ‖x - p‖ < R := by rw [← dist_eq_norm]; exact hxR
      have hsq : ‖x - p‖ ^ 2 < R ^ 2 := by nlinarith only [hlt, norm_nonneg (x - p), hR_pos]
      dsimp [R] at hsq; rwa [div_pow, one_pow, hrt3_sq] at hsq
    have hb_le_r : b ≤ r := by
      have hr2 : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
      nlinarith only [hpyth, hxn_sq, ha_gt, hb_pos, hr2, hr_pos]
    have ha_lt_R : a < R := by
      have hle : a ≤ ‖x - p‖ := by
        have h := real_inner_le_norm (x - p) t₂; rwa [norm_tVec, mul_one] at h
      rw [dist_eq_norm] at hxR; linarith
    set v₂ : Plane := P.v (cyclicNext hm0 i')
    set L₂ : ℝ := dist p v₂
    have hL2_ge1 : 1 ≤ L₂ := hdist p hpA v₂ (extremePts_subset A (P.v_mem _))
      (fun heq => cyclicNext_ne_self (by omega) i' (P.v_inj heq.symm))
    have hL2_pos : 0 < L₂ := by linarith
    set y : Plane := p + a • t₂
    have hyK : y ∈ K := by
      have hcomb : y = (1 - a / L₂) • p + (a / L₂) • v₂ := by
        have hedge : v₂ - p = L₂ • t₂ := by simpa [v₂, p, L₂, htVec_i'] using ht_edge i'
        have h1 : (1 - a / L₂) • p + (a / L₂) • v₂ = p + (a / L₂) • (v₂ - p) := by module
        rw [h1, hedge, smul_smul, show a / L₂ * L₂ = a by field_simp [hL2_pos.ne']]
      rw [hcomb]
      exact (convex_convexHull ℝ (E : Set Plane)) hpK (subset_convexHull ℝ _ (P.v_mem _))
        (by rw [sub_nonneg, div_le_one hL2_pos]; linarith) (div_nonneg (by linarith) hL2_pos.le) (by ring)
    refine ⟨y, hyK, ?_⟩
    have hxy : x - y = b • u₂ := by dsimp [y]; rw [show x - (p + a • t₂) = (x - p) - a • t₂ by abel, hx_decomp]; abel
    rw [dist_eq_norm, hxy, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs, abs_of_pos hb_pos]
    exact hb_le_r
  -- `G` is disjoint from `K_i ∪ K_{i'}` (`u₁ > r ∨ u₂ > r`)!
  have hG_disj_Ki : ∀ x ∈ G, ¬ (r < inner ℝ (x - p) u₁ ∨ r < inner ℝ (x - p) u₂) := by
    intro x hxG hinc
    rcases hxG with (hgc | hsp1) | hsp2
    · rcases hinc with h1 | h2
      · linarith [hgc.2.1, hr_pos]
      · linarith [hgc.2.2, hr_pos]
    · obtain ⟨y, hyK, hxy⟩ := hSP1_sub_Q hsp1
      rcases hinc with h1 | h2
      · have hs := hsup_K i y hyK
        have hsub : y - P.v i = (y - p) + (p - P.v i) := by abel
        rw [hsub, inner_add_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
          Real.sin_zero, mul_zero, add_zero] at hs
        have hgt : r < inner ℝ (x - y) u₁ := by rw [show x - y = (x - p) - (y - p) by abel, inner_sub_left]; linarith
        have hcs := real_inner_le_norm (x - y) u₁; rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
      · have hs := hsup_K i' y hyK; rw [huVec_i'] at hs
        have hgt : r < inner ℝ (x - y) u₂ := by rw [show x - y = (x - p) - (y - p) by abel, inner_sub_left]; linarith
        have hcs := real_inner_le_norm (x - y) u₂; rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
    · obtain ⟨y, hyK, hxy⟩ := hSP2_sub_Q hsp2
      rcases hinc with h1 | h2
      · have hs := hsup_K i y hyK
        have hsub : y - P.v i = (y - p) + (p - P.v i) := by abel
        rw [hsub, inner_add_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
          Real.sin_zero, mul_zero, add_zero] at hs
        have hgt : r < inner ℝ (x - y) u₁ := by rw [show x - y = (x - p) - (y - p) by abel, inner_sub_left]; linarith
        have hcs := real_inner_le_norm (x - y) u₁; rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
      · have hs := hsup_K i' y hyK; rw [huVec_i'] at hs
        have hgt : r < inner ℝ (x - y) u₂ := by rw [show x - y = (x - p) - (y - p) by abel, inner_sub_left]; linarith
        have hcs := real_inner_le_norm (x - y) u₂; rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
  -- Cap family `S := Qact ∪ J_eff` inside `[α₂ + π/3, α₁ + 5π/3]`!
  let αS : Fin m → ℝ := fun j => if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi
  have hαS_uVec : ∀ j : Fin m, uVec (αS j) = uVec (α j.castSucc) := fun j => by
    dsimp [αS]; split_ifs
    · rfl
    · exact uVec_add_two_pi' _
  let Qact : Finset Plane := (A.erase p).filter fun q => dist p q < 2 * R
  let shiftQ : Plane → ℝ := fun q =>
    let φ₀ := angle2 (q - p)
    let k := Int.floor ((φ₀ - α₂) / (2 * Real.pi))
    φ₀ - (k : ℝ) * (2 * Real.pi)
  have hshiftQ_uVec : ∀ q : Plane, uVec (shiftQ q) = uVec (angle2 (q - p)) := fun q => by
    dsimp [shiftQ]; set φ₀ := angle2 (q - p); set k := Int.floor ((φ₀ - α₂) / (2 * Real.pi))
    have h := uVec_add_int_two_pi φ₀ (-k)
    have heq : φ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = φ₀ - (k : ℝ) * (2 * Real.pi) := by push_cast; ring
    rwa [heq] at h
  have hshiftQ_range : ∀ q ∈ Qact, α₂ + Real.pi / 2 ≤ shiftQ q ∧ shiftQ q ≤ α₁ + 3 * Real.pi / 2 := fun q hq => by
    have hq_er := (Finset.mem_filter.1 hq).1
    exact shiftQ_range_at_extreme P hα_strict hα_step hα_wrap ht_edge i
      (Finset.mem_erase.1 hq_er).2 (Finset.mem_erase.1 hq_er).1
  let S : Finset (Plane ⊕ Fin m) := Qact.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      J_eff.map ⟨Sum.inr, Sum.inr_injective⟩
  let φ : Plane ⊕ Fin m → ℝ := fun e => match e with
    | Sum.inl q => shiftQ q
    | Sum.inr j => αS j
  let dcap : Plane ⊕ Fin m → ℝ := fun e => match e with
    | Sum.inl q => dist p q / 2
    | Sum.inr j => r + h j
  let αcap : Plane ⊕ Fin m → ℝ := fun e => Real.arccos (dcap e / R)
  have hdcap_bnd : ∀ e ∈ S, 1 / 2 ≤ dcap e ∧ dcap e < R := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
      have hq_er := (Finset.mem_filter.1 hq).1; have hq_lt := (Finset.mem_filter.1 hq).2
      have hd1 := hdist p hpA q (Finset.mem_erase.1 hq_er).2 (Finset.mem_erase.1 hq_er).1.symm
      exact ⟨by dsimp [dcap]; linarith, by dsimp [dcap]; linarith⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
      have hge := hJeff_ge j hj; have hlt := (hJmax_h j (hJeff_sub hj)).2
      exact ⟨by dsimp [dcap, h, r] at *; linarith, by dsimp [dcap, h, R, r] at *; linarith⟩
  have hα_props : ∀ e ∈ S, 0 < αcap e ∧ αcap e ≤ Real.pi / 6 ∧ R * Real.cos (αcap e) = dcap e ∧
      volume ({x : Plane | dist x p < R ∧ dcap e ≤ inner ℝ (x - p) (uVec (φ e))}) ≤
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) := fun e he =>
    volume_cap_le_linear_halfAngle p (uVec (φ e)) (norm_uVec _) (hdcap_bnd e he).1 (hdcap_bnd e he).2
  have hS_arc_sub : ∀ e ∈ S, α₂ + Real.pi / 3 ≤ φ e - αcap e ∧ φ e + αcap e ≤ α₁ + 5 * Real.pi / 3 := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 h1
      have hα6 := (hα_props (Sum.inl q) he).2.1; have hrng := hshiftQ_range q hq
      exact ⟨by dsimp [φ]; linarith [hrng.1, hα6], by dsimp [φ]; linarith [hrng.2, hα6]⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h2
      have hα6 := (hα_props (Sum.inr j) he).2.1
      have hjf := (hJmid_def j).1 (hJmax_sub (hJeff_sub hj))
      exact ⟨by dsimp [φ, αS, α₂]; linarith [hjf.2.2.1, hα6], by dsimp [φ, αS, α₁]; linarith [hjf.2.2.2, hα6]⟩
  have hS_disj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap e₁) < inner ℝ (x - p) (uVec (φ e₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (αcap e₂) < inner ℝ (x - p) (uVec (φ e₂))} := by
    intro e₁ he₁ e₂ he₂ hne
    rw [(hα_props e₁ he₁).2.2.1, (hα_props e₂ he₂).2.2.1]
    have hK_out : ∀ j ∈ J_eff, ∀ x : Plane, dist x p < R →
        r + h j < inner ℝ (x - p) (uVec (αS j)) → ∀ y ∈ K, r < dist x y := by
      intro j _ x _ hxin y hyK
      rw [hαS_uVec j] at hxin
      have hsub : x - y = (x - p) - (P.v j - p) - (y - P.v j) := by abel
      have hgt : r < inner ℝ (x - y) (uVec (α j.castSucc)) := by
        rw [hsub, inner_sub_left, inner_sub_left]; dsimp [h] at hxin; linarith [hsup_K j y hyK]
      have hcs := real_inner_le_norm (x - y) (uVec (α j.castSucc))
      rw [norm_uVec, mul_one, ← dist_eq_norm] at hcs; linarith
    rcases Finset.mem_union.1 he₁ with h1 | h1 <;> rcases Finset.mem_union.1 he₂ with h2 | h2
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1; obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1; have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hd := voronoi_caps_disjoint (hdist p hpA q₁ (Finset.mem_erase.1 hq₁_er).2 hq₁_ne)
        (hdist p hpA q₂ (Finset.mem_erase.1 hq₂_er).2 hq₂_ne)
        (hdist q₁ (Finset.mem_erase.1 hq₁_er).2 q₂ (Finset.mem_erase.1 hq₂_er).2 (fun heq => hne (by rw [heq])))
      refine Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd
        ⟨hx1.1, ((dist_lt_iff_inner_angle2 hq₁_ne).2 (by simpa [φ, hshiftQ_uVec] using hx1.2)).le⟩
        ⟨hx2.1, ((dist_lt_iff_inner_angle2 hq₂_ne).2 (by simpa [φ, hshiftQ_uVec] using hx2.2)).le⟩
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.1 h1; obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₁_er := (Finset.mem_filter.1 hq₁).1
      have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
      have hq₁A : q₁ ∈ A := (Finset.mem_erase.1 hq₁_er).2
      have hq₁K : q₁ ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hq₁A; rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 := (dist_lt_iff_inner_angle2 hq₁_ne).2 (by simpa [φ, hshiftQ_uVec] using hx1.2)
      have hlt2 := parallelogram_cap_disjoint_outside_r (convex_convexHull ℝ _) hpK hq₁K
        (hdist p hpA q₁ hq₁A hq₁_ne) hx1.1 (hK_out j₂ hj₂ x hx2.1 hx2.2)
      linarith
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1; obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.1 h2
      have hq₂_er := (Finset.mem_filter.1 hq₂).1
      have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
      have hq₂A : q₂ ∈ A := (Finset.mem_erase.1 hq₂_er).2
      have hq₂K : q₂ ∈ K := by have := subset_convexHull ℝ (A : Set Plane) hq₂A; rwa [convexHull_extremePts A] at this
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      have hlt1 := (dist_lt_iff_inner_angle2 hq₂_ne).2 (by simpa [φ, hshiftQ_uVec] using hx2.2)
      have hlt2 := parallelogram_cap_disjoint_outside_r (convex_convexHull ℝ _) hpK hq₂K
        (hdist p hpA q₂ hq₂A hq₂_ne) hx1.1 (hK_out j₁ hj₁ x hx1.1 hx1.2)
      linarith
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.1 h1; obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.1 h2
      simp only [Function.Embedding.coeFn_mk, φ, dcap, hαS_uVec]
      exact hJmax_disj j₁ (hJeff_sub hj₁) j₂ (hJeff_sub hj₂) (fun heq => hne (by rw [heq]))
  have hsum_α : ∑ e ∈ S, αcap e ≤ (4 * Real.pi / 3 - β) / 2 := by
    have h1 := sum_halfAngles_le_of_disjoint_in_Ioo S hR_pos (by dsimp [β] at hβ_lt; linarith [Real.pi_pos])
      φ αcap (fun e he => (hα_props e he).1) (fun e he => by linarith [(hα_props e he).2.1, Real.pi_pos])
      hS_arc_sub hS_disj
    have heq : (α₁ + 5 * Real.pi / 3 - (α₂ + Real.pi / 3)) / 2 = (4 * Real.pi / 3 - β) / 2 := by
      dsimp [β]; ring
    rwa [heq] at h1
  let CapCl : Plane ⊕ Fin m → Set Plane := fun e =>
    {x : Plane | dist x p < R ∧ dcap e ≤ inner ℝ (x - p) (uVec (φ e))}
  have hG_cov : G ⊆ (W_closed \ Core) ∪ ⋃ e ∈ S, CapCl e := by
    intro x hxG
    have hxR : dist x p < R := by
      rcases hxG with (hgc | hsp1) | hsp2
      · exact hgc.1
      · exact hsp1.1
      · exact hsp2.1
    by_cases hxW : x ∈ W_closed
    · exact Or.inl ⟨hxW, Set.disjoint_left.1 hG_disj_Core hxG⟩
    · right
      by_cases hxQ : x ∈ Q
      · have hex : ∃ q ∈ A, q ≠ p ∧ dist x q < dist x p := by
          by_contra hall; push Not at hall
          exact hxW ⟨hxQ, fun q hq => by
            by_cases hqp : q = p
            · rw [hqp]
            · exact hall q hq hqp⟩
        obtain ⟨q, hqA, hqp, hxq⟩ := hex
        have hq_lt : dist p q < 2 * R := by
          have htri := dist_triangle p x q; rw [dist_comm p x] at htri; linarith
        have hrS : Sum.inl q ∈ S := Finset.mem_union_left _
          (Finset.mem_map.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hqp, hqA⟩, hq_lt⟩, rfl⟩)
        exact Set.mem_biUnion hrS ⟨hxR, by
          dsimp [φ, dcap]; rw [hshiftQ_uVec q]; exact (dist_le_iff_inner_angle2 hqp.symm).1 hxq.le⟩
      · have hx_out : ∀ y ∈ K, r < dist x y := fun y hyK => by
          by_contra hle; push Not at hle; exact hxQ ⟨y, hyK, hle⟩
        rcases mem_edge_cap_or_ext_cone_r P hα_step hα_wrap ht_edge hpK hp_sep_E hxR hx_out with
            ⟨j, hj⟩ | ⟨j, hpj, ht1, ht2⟩
        · by_cases hji : j = i
          · exfalso; subst hji
            change r + h j < inner ℝ (x - p) u₁ at hj; rw [hh_i, add_zero] at hj
            exact hG_disj_Ki x hxG (Or.inl hj)
          · by_cases hji' : j = i'
            · exfalso; subst hji'
              change r + h i' < inner ℝ (x - p) (uVec (α i'.castSucc)) at hj
              rw [hh_i', add_zero, huVec_i'] at hj
              exact hG_disj_Ki x hxG (Or.inr hj)
            · by_cases hjM : j ∈ Jmid
              · have hmem := hJmax_cov j hjM ⟨hxR, hj⟩
                simp only [Set.mem_iUnion] at hmem
                obtain ⟨j', hj'max, hxj'⟩ := hmem
                have hj'_eff : j' ∈ J_eff := by
                  by_contra hnot
                  exact hG_disj_Ki x hxG (hJeff_cov j' hj'max hnot x hxj'.1 hxj'.2)
                have hrS : Sum.inr j' ∈ S := Finset.mem_union_right _ (Finset.mem_map.2 ⟨j', hj'_eff, rfl⟩)
                exact Set.mem_biUnion hrS ⟨hxj'.1, by dsimp [φ, dcap]; rw [hαS_uVec j']; exact hxj'.2.le⟩
              · exfalso; exact hG_disj_Ki x hxG (hflank_absorb_r j hji hji' hjM x hxR hj)
        · exfalso
          have hjeq : j = i := cyclicNext_inj hm0 (P.v_inj hpj.symm)
          subst hjeq
          rcases hxG with (hgc | hsp1) | hsp2
          · exact hGcone_ext_disj x hgc.2.1 hgc.2.2 ht1 ht2
          · exact hxQ (hSP1_sub_Q hsp1)
          · exact hxQ (hSP2_sub_Q hsp2)
  have hc_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi :=
    div_nonneg (by linarith [Real.pi_gt_three]) Real.pi_pos.le
  have hbad_le : volume (⋃ e ∈ S, CapCl e) ≤
      ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) := by
    calc volume (⋃ e ∈ S, CapCl e)
        ≤ ∑ e ∈ S, volume (CapCl e) := measure_biUnion_finset_le S CapCl
      _ ≤ ∑ e ∈ S, ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) :=
          Finset.sum_le_sum fun e he => (hα_props e he).2.2.2
      _ = ENNReal.ofReal (∑ e ∈ S, ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * αcap e) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => mul_nonneg hc_nn (hα_props e he).1.le)]
      _ ≤ ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have h1 := mul_le_mul_of_nonneg_left hsum_α hc_nn
          have heq : ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * ((4 * Real.pi / 3 - β) / 2) =
              ((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β) := by ring
          linarith
  have hW_fin : volume W_closed ≠ ⊤ := by
    have hQ_fin : volume Q < ⊤ :=
      lt_of_le_of_lt (volume_parallel_body_r_le P) ENNReal.ofReal_lt_top
    exact ne_top_of_le_ne_top hQ_fin.ne (measure_mono fun x hx => hx.1)
  have hW_rem_fin : volume (W_closed \ Core) ≠ ⊤ :=
    ne_top_of_le_ne_top hW_fin (measure_mono Set.sdiff_subset)
  have hW_split : volume (W_closed \ Core) + volume Core ≤ volume W_closed := by
    rw [← measure_union disjoint_sdiff_self_left hCore_open.measurableSet]
    exact measure_mono (Set.union_subset Set.sdiff_subset hCore_sub)
  have hineq1 : ENNReal.ofReal ((Real.pi - β) / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6) ≤
      volume (W_closed \ Core) +
        ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) := by
    calc ENNReal.ofReal ((Real.pi - β) / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6)
        = volume G := hG_vol.symm
      _ ≤ volume ((W_closed \ Core) ∪ ⋃ e ∈ S, CapCl e) := measure_mono hG_cov
      _ ≤ volume (W_closed \ Core) + volume (⋃ e ∈ S, CapCl e) := measure_union_le _ _
      _ ≤ volume (W_closed \ Core) +
            ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β)) :=
          add_le_add le_rfl hbad_le
  have htr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hW_rem_fin, ENNReal.ofReal_ne_top⟩) hineq1
  rw [hCore_vol] at hW_split
  have htr2 := ENNReal.toReal_mono hW_fin hW_split
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_gt_three]),
    ENNReal.toReal_add hW_rem_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by linarith [Real.pi_gt_three]) (by positivity))
      (by linarith [Real.pi_pos]))] at htr1
  rw [ENNReal.toReal_add hW_rem_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at htr2
  have hid : (Real.pi - β) / 6 + (Real.pi / 3 - Real.sqrt 3 / 2) / 6 + (3 * β / 32 + Real.sqrt 3 / 4) -
      ((Real.pi / 3 - Real.sqrt 3 / 2) / (2 * Real.pi)) * (4 * Real.pi / 3 - β) =
      Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * β := by
    field_simp [Real.pi_pos.ne']; ring
  rw [← ENNReal.ofReal_toReal hW_fin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Pure algebraic two-triangle area lower bound for Regime E.2 (`h ∈ [0, 1/2 - √3/4)`). -/
private lemma quad_area_ge_sqrt3_E2 {h s₁ c₁ s₂ c₂ sb cb : ℝ}
    (hh_nn : 0 ≤ h) (hh_lt : h < 1 / 2 - Real.sqrt 3 / 4)
    (hc1_pos : 0 < c₁) (hc2_pos : 0 < c₂) (hsb_pos : 0 < sb)
    (hpyth1 : s₁ ^ 2 + c₁ ^ 2 = 1) (hpyth2 : s₂ ^ 2 + c₂ ^ 2 = 1)
    (hsb_eq : sb = s₁ * c₂ + c₁ * s₂) (hcb_eq : cb = c₁ * c₂ - s₁ * s₂)
    (hs2_rot : s₂ = sb * c₁ - cb * s₁) (hc2_rot : c₂ = cb * c₁ + sb * s₁)
    (hs1_le : s₁ ≤ h) (hs2_le : s₂ ≤ h) (hs1_ge : -h ≤ s₁) (hs2_ge : -h ≤ s₂)
    (hc1_le1 : c₁ ≤ 1) (hc2_le1 : c₂ ≤ 1) (hcb_le1 : cb ≤ 1) :
    let r : ℝ := Real.sqrt 3 / 4
    let a : ℝ := (1 - h) / 2
    let B : ℝ := r + h
    let d1 : ℝ := (1 / 2 * (cb + 1) + r * sb) * (r + B * c₁ + a * s₁) -
        (1 / 2 * sb + r * (1 - cb)) * (1 / 2 - B * s₁ + a * c₁)
    let d2 : ℝ := 2 * a * (B + r * c₁ - s₁ / 2)
    0 < d1 ∧ 0 < d2 ∧ Real.sqrt 3 / 2 ≤ (d1 + d2) / 2 := by
  set r : ℝ := Real.sqrt 3 / 4
  set a : ℝ := (1 - h) / 2
  set B : ℝ := r + h
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
  have hh_num : h < 7 / 100 := by dsimp [r] at hh_lt; linarith
  have hh2_le : h ^ 2 ≤ 1 / 100 := by nlinarith only [hh_nn, hh_num]
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hs1_sq : s₁ ^ 2 ≤ h ^ 2 := by nlinarith only [hs1_le, hs1_ge, hh_nn]
  have hs2_sq : s₂ ^ 2 ≤ h ^ 2 := by nlinarith only [hs2_le, hs2_ge, hh_nn]
  have hc1_ge : 1 - (5 / 9 : ℝ) * h ^ 2 ≤ c₁ := by
    nlinarith only [hpyth1, hs1_sq, hc1_pos, hh2_le, sq_nonneg h]
  have hc2_ge : 1 - (5 / 9 : ℝ) * h ^ 2 ≤ c₂ := by
    nlinarith only [hpyth2, hs2_sq, hc2_pos, hh2_le, sq_nonneg h]
  have hsb_le : sb ≤ 2 * h := by nlinarith only [hsb_eq, hs1_le, hs2_le, hc1_pos, hc2_pos, hc1_le1, hc2_le1, hh_nn]
  have hcb_ge : 1 - (20 / 9 : ℝ) * h ^ 2 ≤ cb := by
    have hprod_c : (1 - (5 / 9 : ℝ) * h ^ 2) ^ 2 ≤ c₁ * c₂ := by
      nlinarith only [hc1_ge, hc2_ge, hc1_pos, hc2_pos, hh2_le, sq_nonneg h]
    have hprod_s : s₁ * s₂ ≤ h ^ 2 := by nlinarith only [hs1_le, hs1_ge, hs2_le, hs2_ge, hh_nn]
    nlinarith only [hcb_eq, hprod_c, hprod_s, hh2_le, sq_nonneg h]
  have hd1_pos : 0 < (1 / 2 * (cb + 1) + r * sb) * (r + B * c₁ + a * s₁) -
      (1 / 2 * sb + r * (1 - cb)) * (1 / 2 - B * s₁ + a * c₁) := by
    have hx1_ge : (95 / 100 : ℝ) ≤ 1 / 2 * (cb + 1) + r * sb := by
      nlinarith only [hcb_ge, hsb_pos, hr_pos, hh2_le, sq_nonneg h]
    have hy2_ge : (80 / 100 : ℝ) ≤ r + B * c₁ + a * s₁ := by
      dsimp [B, a, r]; nlinarith only [hrt3_gt, hh_nn, hh_num, hc1_ge, hs1_ge, hh2_le]
    have hy1_nn : 0 ≤ 1 / 2 * sb + r * (1 - cb) := by nlinarith only [hsb_pos, hr_pos, hcb_le1]
    have hy1_le : 1 / 2 * sb + r * (1 - cb) ≤ 1 / 10 := by
      have h1cb : 1 - cb ≤ 20 / 9 * (1 / 100 : ℝ) := by linarith
      dsimp [r]; nlinarith only [hsb_le, h1cb, hcb_le1, hrt3_pos, hrt3_lt, hh_nn, hh_num]
    have hx2_le : 1 / 2 - B * s₁ + a * c₁ ≤ 11 / 10 := by
      have ha_le : a ≤ 1 / 2 := by dsimp [a]; linarith
      have hB_pos : 0 < B := by dsimp [B]; linarith
      have hB_le : B ≤ 51 / 100 := by dsimp [B, r]; linarith
      nlinarith only [ha_pos, ha_le, hB_pos, hB_le, hc1_le1, hs1_ge, hh_num]
    nlinarith only [hx1_ge, hy2_ge, hy1_nn, hy1_le, hx2_le]
  have hd2_pos : 0 < 2 * a * (B + r * c₁ - s₁ / 2) := by
    have hfac : 0 < B + r * c₁ - s₁ / 2 := by
      dsimp [B, r]; nlinarith only [hrt3_gt, hh_nn, hh_num, hc1_ge, hs1_le, hh2_le]
    exact mul_pos (mul_pos (by norm_num) ha_pos) hfac
  refine ⟨hd1_pos, hd2_pos, ?_⟩
  have hsum_eq :
      ((1 / 2 * (cb + 1) + r * sb) * (r + B * c₁ + a * s₁) -
        (1 / 2 * sb + r * (1 - cb)) * (1 / 2 - B * s₁ + a * c₁)) +
      2 * a * (B + r * c₁ - s₁ / 2) =
      r * cb - (1 / 4 - r ^ 2) * sb + 2 * a * B +
      (B / 2 + r * a) * (c₁ + c₂) + (r * B - a / 2) * (s₁ + s₂) := by
    rw [hc2_rot, hs2_rot]; ring
  rw [hsum_eq]
  have hB2ra_pos : 0 ≤ B / 2 + r * a := by dsimp [B]; nlinarith only [hr_pos, hh_nn, ha_pos]
  have hrBma_le : r * B - a / 2 ≤ 0 := by
    have heq : r * B - a / 2 = -1 / 16 + (r + 1 / 4) * h := by dsimp [B, a]; nlinarith only [hr_sq]
    dsimp [r] at heq ⊢; nlinarith only [heq, hrt3_lt, hh_nn, hh_num]
  have hstep1 : r * (1 - (20 / 9 : ℝ) * h ^ 2) - (1 / 16 : ℝ) * (2 * h) + 2 * a * B +
      (B / 2 + r * a) * (2 - (10 / 9 : ℝ) * h ^ 2) + (r * B - a / 2) * (2 * h) ≤
      r * cb - (1 / 4 - r ^ 2) * sb + 2 * a * B +
      (B / 2 + r * a) * (c₁ + c₂) + (r * B - a / 2) * (s₁ + s₂) := by
    have h1 : r * (1 - (20 / 9 : ℝ) * h ^ 2) ≤ r * cb := mul_le_mul_of_nonneg_left hcb_ge hr_pos.le
    have h2 : (1 / 4 - r ^ 2) * sb ≤ (1 / 16 : ℝ) * (2 * h) := by rw [hr_sq]; linarith [hsb_le]
    have h3 : (B / 2 + r * a) * (2 - (10 / 9 : ℝ) * h ^ 2) ≤ (B / 2 + r * a) * (c₁ + c₂) :=
      mul_le_mul_of_nonneg_left (by linarith) hB2ra_pos
    have h4 : (r * B - a / 2) * (2 * h) ≤ (r * B - a / 2) * (s₁ + s₂) := by
      nlinarith only [hrBma_le, hs1_le, hs2_le]
    linarith
  have hstep2 : Real.sqrt 3 ≤ r * (1 - (20 / 9 : ℝ) * h ^ 2) - (1 / 16 : ℝ) * (2 * h) + 2 * a * B +
      (B / 2 + r * a) * (2 - (10 / 9 : ℝ) * h ^ 2) + (r * B - a / 2) * (2 * h) := by
    have hexp : r * (1 - (20 / 9 : ℝ) * h ^ 2) - (1 / 16 : ℝ) * (2 * h) + 2 * a * B +
        (B / 2 + r * a) * (2 - (10 / 9 : ℝ) * h ^ 2) + (r * B - a / 2) * (2 * h) - Real.sqrt 3 =
        h * ((7 / 4 - 2 * r) + (2 * r - 1 / 2 - 20 / 9 * r - 10 / 9 * r) * h -
          (5 / 9 : ℝ) * (1 - r) * h ^ 2) := by
      dsimp [a, B]; rw [show Real.sqrt 3 = 4 * r by dsimp [r]; ring]
      linear_combination (2 * h) * hr_sq
    have hpoly_pos : 0 ≤ (7 / 4 - 2 * r) + (2 * r - 1 / 2 - 20 / 9 * r - 10 / 9 * r) * h -
        (5 / 9 : ℝ) * (1 - r) * h ^ 2 := by
      dsimp [r]; nlinarith only [hrt3_gt, hrt3_lt, hh_nn, hh_num, hh2_le]
    nlinarith only [hexp, hpoly_pos, hh_nn]
  linarith

/-- **Regime E.2 (Shallow Opposite Edge at Extreme Vertex, Opus `N2.1`):** When some effective
opposite edge `j ∈ J_eff ⊆ Jmid` has depth `h j < 1 / 2 - √3 / 4`, the 4-corner convex
quadrilateral `conv{C₁, C₂, T_R, T_L} ⊆ W_closed p` has area `≥ √3 / 2 ≥ f(β)`. -/
private lemma cell_volume_extreme_regime_E2 {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ j : Fin m, α j.succ - α j.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ j : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) j) - P.v j =
        dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) • tVec (α j.castSucc))
    (i j : Fin m)
    (hj_mid : α i.succ + Real.pi / 2 < (if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi) ∧
      (if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi) < α i.castSucc + 3 * Real.pi / 2)
    (hh_nn : 0 ≤ inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)))
    (hh_lt : inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec (α j.castSucc)) <
      1 / 2 - Real.sqrt 3 / 4)
    (hstr : 1 / Real.sqrt 3 < inner ℝ (P.v (cyclicNext (by have := P.hm; omega) j) -
        P.v (cyclicNext (by have := P.hm; omega) i)) (tVec (α j.castSucc)) ∧
      1 / Real.sqrt 3 < -inner ℝ (P.v j - P.v (cyclicNext (by have := P.hm; omega) i)) (tVec (α j.castSucc))) :
    ENNReal.ofReal (Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc)) ≤
      volume ({x : Plane |
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ Real.sqrt 3 / 4) ∧
        ∀ q ∈ A, dist x (P.v (cyclicNext (by have := P.hm; omega) i)) ≤ dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set i' : Fin m := cyclicNext hm0 i
  set p : Plane := P.v i'
  set α₁ : ℝ := α i.castSucc
  set α₂ : ℝ := α i.succ
  set β : ℝ := α₂ - α₁
  set αj : ℝ := if i.1 < j.1 then α j.castSucc else α j.castSucc + 2 * Real.pi
  set u₁ := uVec α₁; set t₁ := tVec α₁
  set u₂ := uVec α₂; set t₂ := tVec α₂
  set uj := uVec (α j.castSucc); set tj := tVec (α j.castSucc)
  set r : ℝ := Real.sqrt 3 / 4
  set h : ℝ := inner ℝ (P.v j - p) uj
  set a : ℝ := (1 - h) / 2
  set B : ℝ := r + h
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  let W_closed : Set Plane := {x : Plane | (∃ y ∈ K, dist x y ≤ r) ∧ ∀ q ∈ A, dist x p ≤ dist x q}
  change ENNReal.ofReal (Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * β) ≤ volume W_closed
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = 3 / 16 := by dsimp [r]; rw [div_pow, hrt3_sq]; norm_num
  have hR_gt_half : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hrt3_pos]; linarith
  have hβ_pos : 0 < β := sub_pos.2 (hα_strict Fin.castSucc_lt_succ)
  have hβ_lt : β < Real.pi := hα_step i
  have hpA : p ∈ A := extremePts_subset A (P.v_mem i')
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hW_conv : Convex ℝ W_closed :=
    (convex_W_closed_and_volume_eq (A := A) (convex_convexHull ℝ (E : Set Plane)) (r := r) p).1
  have hL_pos : ∀ k : Fin m, 0 < dist (P.v k) (P.v (cyclicNext hm0 k)) := fun k =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) k (P.v_inj heq.symm)
  have hsup_K : ∀ (k : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v k) (uVec (α k.castSucc)) ≤ 0 := fun k z hz => by
    have hs := P.support_nonneg k z hz
    rw [ht_edge k, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos k]
  have htVec_i' : tVec (α i'.castSucc) = t₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [t₂, α₂]; rw [h1, h2, hα_wrap, tVec_add_two_pi']
  have huj_eq : uVec αj = uj := by
    dsimp [αj, uj]; split_ifs
    · rfl
    · exact uVec_add_two_pi' _
  have htj_eq : tVec αj = tj := by
    dsimp [αj, tj]; split_ifs
    · rfl
    · exact tVec_add_two_pi' _
  -- Four corners `C₁, C₂, T_R, T_L ∈ W_closed`!
  set C₁ : Plane := p + r • u₁ + (-1 / 2 : ℝ) • t₁
  set C₂ : Plane := p + r • u₂ + (1 / 2 : ℝ) • t₂
  set T_R : Plane := p + B • uj + (-a) • tj
  set T_L : Plane := p + B • uj + a • tj
  have hflanks := flank_rects_subset_W_closed hsep P hα_wrap ht_edge i
  have hRear := R_ear_subset_W_closed hsep P ht_edge hpA j hh_nn hh_lt.le
    (lt_trans hR_gt_half hstr.2) (lt_trans hR_gt_half hstr.1)
  have hu1u1 : inner ℝ u₁ u₁ = 1 := by rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
  have ht1t1 : inner ℝ t₁ t₁ = 1 := by rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
  have hu2u2 : inner ℝ u₂ u₂ = 1 := by rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
  have ht2t2 : inner ℝ t₂ t₂ = 1 := by rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
  have hujuj : inner ℝ uj uj = 1 := by rw [real_inner_self_eq_norm_sq, norm_uVec, one_pow]
  have htjtj : inner ℝ tj tj = 1 := by rw [real_inner_self_eq_norm_sq, norm_tVec, one_pow]
  have hu1t1 : inner ℝ u₁ t₁ = 0 := by
    rw [inner_plane_eq]; simp only [u₁, t₁, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have ht1u1 : inner ℝ t₁ u₁ = 0 := by rw [real_inner_comm]; exact hu1t1
  have hu2t2 : inner ℝ u₂ t₂ = 0 := by
    rw [inner_plane_eq]; simp only [u₂, t₂, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have ht2u2 : inner ℝ t₂ u₂ = 0 := by rw [real_inner_comm]; exact hu2t2
  have hujtj : inner ℝ uj tj = 0 := by
    rw [inner_plane_eq]; simp only [uj, tj, uVec, tVec, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have htjuj : inner ℝ tj uj = 0 := by rw [real_inner_comm]; exact hujtj
  have hC1_mem : C₁ ∈ W_closed := hflanks.1 (by
    have hsub : C₁ - p = r • u₁ + (-1 / 2 : ℝ) • t₁ := by dsimp [C₁]; abel
    have h1 : inner ℝ (C₁ - p) u₁ = r := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu1u1, ht1u1]; ring
    have h2 : inner ℝ (C₁ - p) (-t₁) = 1 / 2 := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_neg_right, hu1t1, inner_neg_right, ht1t1]; ring
    exact ⟨⟨by rw [h1]; exact hr_pos.le, by rw [h1]⟩, ⟨by rw [h2]; norm_num, by rw [h2]⟩⟩)
  have hC2_mem : C₂ ∈ W_closed := hflanks.2 (by
    have hsub : C₂ - p = r • u₂ + (1 / 2 : ℝ) • t₂ := by dsimp [C₂]; abel
    have h1 : inner ℝ (C₂ - p) u₂ = r := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2u2, ht2u2]; ring
    have h2 : inner ℝ (C₂ - p) t₂ = 1 / 2 := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2t2, ht2t2]; ring
    exact ⟨⟨by rw [h1]; exact hr_pos.le, by rw [h1]⟩, ⟨by rw [h2]; norm_num, by rw [h2]⟩⟩)
  have hh_lt' : h < 1 / 2 - r := hh_lt
  have hh_nn' : 0 ≤ h := hh_nn
  have ha_pos : 0 < a := by dsimp [a, r] at hh_lt' ⊢; linarith
  have hTR_mem : T_R ∈ W_closed := hRear (by
    have hsub : T_R - p = B • uj + (-a) • tj := by dsimp [T_R]; abel
    have h1 : inner ℝ (T_R - p) uj = B := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hujuj, htjuj]; ring
    have h2 : inner ℝ (T_R - p) tj = -a := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hujtj, htjtj]; ring
    refine ⟨⟨by change 0 ≤ inner ℝ (T_R - p) uj; rw [h1]; dsimp [B]; linarith,
             by change inner ℝ (T_R - p) uj ≤ r + h; rw [h1]⟩,
      ⟨by change -(1 - h) / 2 ≤ inner ℝ (T_R - p) tj; rw [h2]; dsimp [a]; linarith,
       by change inner ℝ (T_R - p) tj ≤ (1 - h) / 2; rw [h2]; dsimp [a] at ha_pos ⊢; linarith⟩⟩)
  have hTL_mem : T_L ∈ W_closed := hRear (by
    have hsub : T_L - p = B • uj + a • tj := by dsimp [T_L]; abel
    have h1 : inner ℝ (T_L - p) uj = B := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hujuj, htjuj]; ring
    have h2 : inner ℝ (T_L - p) tj = a := by
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hujtj, htjtj]; ring
    refine ⟨⟨by change 0 ≤ inner ℝ (T_L - p) uj; rw [h1]; dsimp [B]; linarith,
             by change inner ℝ (T_L - p) uj ≤ r + h; rw [h1]⟩,
      ⟨by change -(1 - h) / 2 ≤ inner ℝ (T_L - p) tj; rw [h2]; dsimp [a] at ha_pos ⊢; linarith,
       by change inner ℝ (T_L - p) tj ≤ (1 - h) / 2; rw [h2]⟩⟩)
  -- Angles `δ := αj - (α₁ + π)` and `γ := β - δ`: both lie in `(-π/2, π/2)`, with `|sin δ|, |sin γ| ≤ h`!
  set δ : ℝ := αj - (α₁ + Real.pi)
  set γ : ℝ := β - δ
  have hδ_lo : -Real.pi / 2 < δ := by dsimp [δ, β] at hβ_pos ⊢; linarith [hj_mid.1]
  have hδ_hi : δ < Real.pi / 2 := by dsimp [δ]; linarith [hj_mid.2]
  have hγ_lo : -Real.pi / 2 < γ := by dsimp [γ, δ, β] at hβ_pos ⊢; linarith [hj_mid.2]
  have hγ_hi : γ < Real.pi / 2 := by dsimp [γ, δ, β]; linarith [hj_mid.1]
  set s₁ : ℝ := Real.sin δ; set c₁ : ℝ := Real.cos δ
  set s₂ : ℝ := Real.sin γ; set c₂ : ℝ := Real.cos γ
  set sb : ℝ := Real.sin β; set cb : ℝ := Real.cos β
  have hc1_pos : 0 < c₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_hi⟩
  have hc2_pos : 0 < c₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_hi⟩
  have hpyth1 : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
  have hpyth2 : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  have hsb_pos : 0 < sb := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  have hsb_eq : sb = s₁ * c₂ + c₁ * s₂ := by
    dsimp [sb, s₁, c₁, s₂, c₂]; rw [show β = δ + γ by dsimp [γ]; ring, Real.sin_add]
  have hcb_eq : cb = c₁ * c₂ - s₁ * s₂ := by
    dsimp [cb, s₁, c₁, s₂, c₂]; rw [show β = δ + γ by dsimp [γ]; ring, Real.cos_add]
  have hs2_rot : s₂ = sb * c₁ - cb * s₁ := by
    dsimp [s₂, sb, cb, s₁, c₁]; rw [show γ = β - δ by rfl, Real.sin_sub]
  have hc2_rot : c₂ = cb * c₁ + sb * s₁ := by
    dsimp [c₂, sb, cb, s₁, c₁]; rw [show γ = β - δ by rfl, Real.cos_sub]
  -- Support of `j` at `P.v i` (`L₁ ≥ 1`) gives `s₁ ≤ h`, and at `P.v (cyclicNext i')` (`L₂ ≥ 1`) gives `s₂ ≤ h`!
  have hs1_le : s₁ ≤ h := by
    set L₁ : ℝ := dist (P.v i) p
    have hL1 : 1 ≤ L₁ := hdist (P.v i) (extremePts_subset A (P.v_mem i)) p hpA
      (fun heq => cyclicNext_ne_self (by omega) i (P.v_inj heq.symm))
    have hs := hsup_K j (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
    have hsub : P.v i - P.v j = (P.v i - p) - (P.v j - p) := by abel
    rw [hsub, inner_sub_left] at hs
    have hpi : P.v i - p = (-L₁) • t₁ := by
      have := congrArg Neg.neg (ht_edge i); simpa [neg_smul] using this
    have hin : inner ℝ (P.v i - p) uj = L₁ * s₁ := by
      rw [hpi, real_inner_smul_left, ← huj_eq, inner_tVec_uVec,
        show αj - α₁ = δ + Real.pi by dsimp [δ]; ring, Real.sin_add_pi]; ring
    have hprod : L₁ * s₁ ≤ h := by dsimp [h, uj]; linarith
    by_cases hs_nn : 0 ≤ s₁
    · nlinarith only [hprod, hL1, hs_nn]
    · linarith
  have hs2_le : s₂ ≤ h := by
    set v₂ : Plane := P.v (cyclicNext hm0 i')
    set L₂ : ℝ := dist p v₂
    have hL2 : 1 ≤ L₂ := hdist p hpA v₂ (extremePts_subset A (P.v_mem _))
      (fun heq => cyclicNext_ne_self (by omega) i' (P.v_inj heq.symm))
    have hs := hsup_K j v₂ (subset_convexHull ℝ _ (P.v_mem _))
    have hsub : v₂ - P.v j = (v₂ - p) - (P.v j - p) := by abel
    rw [hsub, inner_sub_left] at hs
    have hv2 : v₂ - p = L₂ • t₂ := by simpa [v₂, p, L₂, htVec_i'] using ht_edge i'
    have hin : inner ℝ (v₂ - p) uj = L₂ * s₂ := by
      rw [hv2, real_inner_smul_left, ← huj_eq, inner_tVec_uVec,
        show αj - α₂ = Real.pi - γ by dsimp [γ, δ, β]; ring, Real.sin_pi_sub]
    have hprod : L₂ * s₂ ≤ h := by dsimp [h, uj]; linarith
    by_cases hs_nn : 0 ≤ s₂
    · nlinarith only [hprod, hL2, hs_nn]
    · linarith
  have hs1_ge : -h ≤ s₁ := by
    by_cases hneg : δ < 0
    · have hlt : -δ < γ := by dsimp [γ]; linarith
      have hsin_lt : Real.sin (-δ) < Real.sin γ :=
        Real.strictMonoOn_sin (Set.mem_Icc.2 ⟨by linarith, by linarith⟩)
          (Set.mem_Icc.2 ⟨by linarith, by linarith⟩) hlt
      rw [Real.sin_neg] at hsin_lt; dsimp [s₁, s₂] at *; linarith
    · push Not at hneg
      have hnn : 0 ≤ s₁ := Real.sin_nonneg_of_nonneg_of_le_pi hneg (by linarith [Real.pi_pos])
      linarith
  have hs2_ge : -h ≤ s₂ := by
    by_cases hneg : γ < 0
    · have hlt : -γ < δ := by dsimp [γ]; linarith
      have hsin_lt : Real.sin (-γ) < Real.sin δ :=
        Real.strictMonoOn_sin (Set.mem_Icc.2 ⟨by linarith, by linarith⟩)
          (Set.mem_Icc.2 ⟨by linarith, by linarith⟩) hlt
      rw [Real.sin_neg] at hsin_lt; dsimp [s₁, s₂] at *; linarith
    · push Not at hneg
      have hnn : 0 ≤ s₂ := Real.sin_nonneg_of_nonneg_of_le_pi hneg (by linarith [Real.pi_pos])
      linarith
  have hh_num : h < 7 / 100 := by dsimp [r] at hh_lt'; linarith
  have hh2_le : h ^ 2 ≤ 1 / 100 := by nlinarith only [hh_nn', hh_num]
  have hs1_sq : s₁ ^ 2 ≤ h ^ 2 := by nlinarith only [hs1_le, hs1_ge, hh_nn']
  have hs2_sq : s₂ ^ 2 ≤ h ^ 2 := by nlinarith only [hs2_le, hs2_ge, hh_nn']
  have hc1_ge : 1 - (5 / 9 : ℝ) * h ^ 2 ≤ c₁ := by
    nlinarith only [hpyth1, hs1_sq, hc1_pos, hh2_le, sq_nonneg h]
  have hc2_ge : 1 - (5 / 9 : ℝ) * h ^ 2 ≤ c₂ := by
    nlinarith only [hpyth2, hs2_sq, hc2_pos, hh2_le, sq_nonneg h]
  have hc1_le1 : c₁ ≤ 1 := Real.cos_le_one δ
  have hc2_le1 : c₂ ≤ 1 := Real.cos_le_one γ
  have hsb_le : sb ≤ 2 * h := by nlinarith only [hsb_eq, hs1_le, hs2_le, hc1_pos, hc2_pos, hc1_le1, hc2_le1, hh_nn']
  have hcb_ge : 1 - (20 / 9 : ℝ) * h ^ 2 ≤ cb := by
    have hprod_c : (1 - (5 / 9 : ℝ) * h ^ 2) ^ 2 ≤ c₁ * c₂ := by
      nlinarith only [hc1_ge, hc2_ge, hc1_pos, hc2_pos, hh2_le, sq_nonneg h]
    have hprod_s : s₁ * s₂ ≤ h ^ 2 := by nlinarith only [hs1_le, hs1_ge, hs2_le, hs2_ge, hh_nn']
    nlinarith only [hcb_eq, hprod_c, hprod_s, hh2_le, sq_nonneg h]
  have hcb_le1 : cb ≤ 1 := Real.cos_le_one β
  -- Express `C₂ - C₁, T_R - C₁, T_L - C₁` in orthonormal positively-oriented frame `(e_x, e_y) := (t₁, -u₁)`!
  set ex : Plane := t₁
  set ey : Plane := -u₁
  have hdet_exey : det2 ex ey = 1 := by
    simp only [det2, ex, ey, t₁, u₁, tVec, uVec, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := Real.sin_sq_add_cos_sq α₁; nlinarith only [h]
  have hdet_eyex : det2 ey ex = -1 := by
    have : det2 ey ex = -det2 ex ey := by dsimp [det2]; ring
    linarith
  have hdet_lin : ∀ c₁' d₁' c₂' d₂' : ℝ, det2 (c₁' • ex + d₁' • ey) (c₂' • ex + d₂' • ey) = c₁' * d₂' - d₁' * c₂' := by
    intro c₁' d₁' c₂' d₂'
    simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right,
      det2_self, hdet_eyex, hdet_exey]
    ring
  have hu1_f : u₁ = (-1 : ℝ) • ey := by dsimp [ey]; module
  have ht1_f : t₁ = (1 : ℝ) • ex := by dsimp [ex]; module
  have hu2_f : u₂ = sb • ex + (-cb) • ey := by
    have h1 : u₂ = cb • u₁ + sb • t₁ := by
      dsimp [u₂, cb, sb]; rw [show α₂ = α₁ + β by dsimp [β]; ring]; exact uVec_add_eq α₁ β
    rw [h1, hu1_f, ht1_f]; module
  have ht2_f : t₂ = cb • ex + sb • ey := by
    have h1 : t₂ = (-sb) • u₁ + cb • t₁ := by
      dsimp [t₂, cb, sb]; rw [show α₂ = α₁ + β by dsimp [β]; ring]; exact tVec_add_eq α₁ β
    rw [h1, hu1_f, ht1_f]; module
  have huj_f : uj = (-s₁) • ex + c₁ • ey := by
    have h1 : uj = (-c₁) • u₁ + (-s₁) • t₁ := by
      rw [← huj_eq, show αj = α₁ + (δ + Real.pi) by dsimp [δ]; ring, uVec_add_eq,
        Real.cos_add_pi, Real.sin_add_pi]
    rw [h1, hu1_f, ht1_f]; module
  have htj_f : tj = (-c₁) • ex + (-s₁) • ey := by
    have h1 : tj = s₁ • u₁ + (-c₁) • t₁ := by
      rw [← htj_eq, show αj = α₁ + (δ + Real.pi) by dsimp [δ]; ring, tVec_add_eq,
        Real.sin_add_pi, Real.cos_add_pi, neg_neg]
    rw [h1, hu1_f, ht1_f]; module
  have hC21 : C₂ - C₁ = (1 / 2 * (cb + 1) + r * sb) • ex + (1 / 2 * sb + r * (1 - cb)) • ey := by
    have hsub : C₂ - C₁ = r • u₂ + (1 / 2 : ℝ) • t₂ - (r • u₁ + (-1 / 2 : ℝ) • t₁) := by dsimp [C₁, C₂]; abel
    rw [hsub, hu2_f, ht2_f, hu1_f, ht1_f]; module
  have hTR1 : T_R - C₁ = (1 / 2 - B * s₁ + a * c₁) • ex + (r + B * c₁ + a * s₁) • ey := by
    have hsub : T_R - C₁ = B • uj + (-a) • tj - (r • u₁ + (-1 / 2 : ℝ) • t₁) := by dsimp [T_R, C₁]; abel
    rw [hsub, huj_f, htj_f, hu1_f, ht1_f]; module
  have hTL1 : T_L - C₁ = (1 / 2 - B * s₁ - a * c₁) • ex + (r + B * c₁ - a * s₁) • ey := by
    have hsub : T_L - C₁ = B • uj + a • tj - (r • u₁ + (-1 / 2 : ℝ) • t₁) := by dsimp [T_L, C₁]; abel
    rw [hsub, huj_f, htj_f, hu1_f, ht1_f]; module
  have hd1_eq : det2 (C₂ - C₁) (T_R - C₁) =
      (1 / 2 * (cb + 1) + r * sb) * (r + B * c₁ + a * s₁) -
      (1 / 2 * sb + r * (1 - cb)) * (1 / 2 - B * s₁ + a * c₁) := by
    rw [hC21, hTR1, hdet_lin]
  have hd2_eq : det2 (T_R - C₁) (T_L - C₁) = 2 * a * (B + r * c₁ - s₁ / 2) := by
    rw [hTR1, hTL1, hdet_lin]
    linear_combination 2 * a * B * hpyth1
  obtain ⟨hd1_pos', hd2_pos', harea_ge'⟩ :=
    quad_area_ge_sqrt3_E2 hh_nn' hh_lt' hc1_pos hc2_pos hsb_pos hpyth1 hpyth2
      hsb_eq hcb_eq hs2_rot hc2_rot hs1_le hs2_le hs1_ge hs2_ge hc1_le1 hc2_le1 hcb_le1
  have hd1_pos : 0 < det2 (C₂ - C₁) (T_R - C₁) := by rw [hd1_eq]; exact hd1_pos'
  have hd2_pos : 0 < det2 (T_R - C₁) (T_L - C₁) := by rw [hd2_eq]; exact hd2_pos'
  have harea_ge : Real.sqrt 3 / 2 ≤ (det2 (C₂ - C₁) (T_R - C₁) + det2 (T_R - C₁) (T_L - C₁)) / 2 := by
    rw [hd1_eq, hd2_eq]; exact harea_ge'
  have hvol_ge_rt3 : ENNReal.ofReal (Real.sqrt 3 / 2) ≤ volume W_closed :=
    (ENNReal.ofReal_le_ofReal harea_ge).trans
      (two_triangle_quad_vol hW_conv hC1_mem hC2_mem hTR_mem hTL_mem hd1_pos hd2_pos)
  have hcoeff_pos : 0 ≤ Real.sqrt 3 / (4 * Real.pi) - 3 / 32 := by
    have h1 : (3 : ℝ) / 32 ≤ Real.sqrt 3 / (4 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.pi_lt_d2]
    linarith
  exact (ENNReal.ofReal_le_ofReal (by nlinarith only [hcoeff_pos, hβ_pos])).trans hvol_ge_rt3

/-- **Sharp Extreme Vertex Voronoi Cell Lower Bound (`v_i ∈ E`):**
For every extreme vertex `p = P.v (cyclicNext hm0 i)` with exterior turning angle `β_i = α i.succ - α i.castSucc`,
```
  ENNReal.ofReal (√3 / 2 - (√3 / (4 π) - 3 / 32) β_i) ≤ volume (W_open p).
``` -/
private lemma cell_volume_extreme_sharp {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m)
    {α : Fin (m + 1) → ℝ} (hα_strict : StrictMono α)
    (hα_step : ∀ j : Fin m, α j.succ - α j.castSucc < Real.pi)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ j : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) j) - P.v j =
        dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) • tVec (α j.castSucc))
    (i : Fin m) :
    ENNReal.ofReal (Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc)) ≤
      volume ({x : Plane |
        (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane), dist x y ≤ Real.sqrt 3 / 4) ∧
        ∀ q ∈ A, q ≠ P.v (cyclicNext (by have := P.hm; omega) i) →
          dist x (P.v (cyclicNext (by have := P.hm; omega) i)) < dist x q}) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set i' : Fin m := cyclicNext hm0 i
  set p : Plane := P.v i'
  set α₁ : ℝ := α i.castSucc
  set α₂ : ℝ := α i.succ
  set β : ℝ := α₂ - α₁
  set r : ℝ := Real.sqrt 3 / 4
  set R : ℝ := 1 / Real.sqrt 3
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  let W_closed : Set Plane := {x : Plane | (∃ y ∈ K, dist x y ≤ r) ∧ ∀ q ∈ A, dist x p ≤ dist x q}
  have hW_vol_eq := (convex_W_closed_and_volume_eq (A := A) (convex_convexHull ℝ (E : Set Plane)) (r := r) p).2
  rw [show volume ({x : Plane | (∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      dist x y ≤ Real.sqrt 3 / 4) ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}) = volume W_closed from hW_vol_eq]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hβ_pos : 0 < β := sub_pos.2 (hα_strict Fin.castSucc_lt_succ)
  have hβ_lt : β < Real.pi := hα_step i
  have hpA : p ∈ A := extremePts_subset A (P.v_mem i')
  have hpK : p ∈ K := subset_convexHull ℝ _ (P.v_mem i')
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun _ hx _ hy hxy =>
    one_le_dist_of_isSeparated' hsep hx hy hxy
  have hp_sep_E : ∀ v ∈ E, v ≠ p → 1 ≤ dist p v := fun v hvE hvp =>
    hdist p hpA v (extremePts_subset A hvE) hvp.symm
  have hL_pos : ∀ j : Fin m, 0 < dist (P.v j) (P.v (cyclicNext hm0 j)) := fun j =>
    dist_pos.2 fun heq => cyclicNext_ne_self (by omega) j (P.v_inj heq.symm)
  have hsup_K : ∀ (j : Fin m) (z : Plane), z ∈ K →
      inner ℝ (z - P.v j) (uVec (α j.castSucc)) ≤ 0 := fun j z hz => by
    have hs := P.support_nonneg j z hz
    rw [ht_edge j, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hs
    nlinarith only [hs, hL_pos j]
  have huVec_i' : uVec (α i'.castSucc) = uVec α₂ := by
    by_cases hlt : i.1 + 1 < m
    · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
      rw [heq]
    · have hlast : i.1 + 1 = m := by omega
      have h1 : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
      have h2 : i.succ = Fin.last m := Fin.ext (by simp [hlast])
      dsimp [α₂]; rw [h1, h2, hα_wrap, uVec_add_two_pi']
  have ht_next : P.v (cyclicNext hm0 i') - p = dist p (P.v (cyclicNext hm0 i')) • tVec α₂ := by
    have h1 := ht_edge i'
    have h2 : tVec (α i'.castSucc) = tVec α₂ := by
      by_cases hlt : i.1 + 1 < m
      · have heq : i'.castSucc = i.succ := Fin.ext (by simp [i', cyclicNext, Nat.mod_eq_of_lt hlt])
        rw [heq]
      · have hlast : i.1 + 1 = m := by omega
        have ha : i'.castSucc = 0 := Fin.ext (by simp [i', cyclicNext, hlast])
        have hb : i.succ = Fin.last m := Fin.ext (by simp [hlast])
        dsimp [α₂]; rw [ha, hb, hα_wrap, tVec_add_two_pi']
    rwa [h2] at h1
  let h : Fin m → ℝ := fun j => inner ℝ (P.v j - p) (uVec (α j.castSucc))
  have hh_i : h i = 0 := by
    dsimp [h]
    have hsub : P.v i - p = -(p - P.v i) := by abel
    rw [hsub, inner_neg_left, ht_edge i, real_inner_smul_left, inner_tVec_uVec, sub_self,
      Real.sin_zero, mul_zero, neg_zero]
  have hh_i' : h i' = 0 := by dsimp [h, p]; rw [sub_self, inner_zero_left]
  -- Shifted angles `αS`, opposite set `Jmid`, and flank absorption at depth `r = √3 / 4`!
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
  have hJmid_def : ∀ j : Fin m, j ∈ Jmid ↔ j ≠ i ∧ j ≠ i' ∧
      α₂ + Real.pi / 2 < αS j ∧ αS j < α₁ + 3 * Real.pi / 2 := fun j => by
    simp only [Jmid, Finset.mem_filter, Finset.mem_univ, true_and]
  have hflank_absorb_r : ∀ j : Fin m, j ≠ i → j ≠ i' → j ∉ Jmid →
      ∀ x : Plane, dist x p < R → r + h j < inner ℝ (x - p) (uVec (α j.castSucc)) →
      r < inner ℝ (x - p) (uVec α₁) ∨ r < inner ℝ (x - p) (uVec α₂) := by
    intro j hji hji' hj_not x hxR hxin
    have hrng := hαS_range j hji hji'
    have hor : αS j ≤ α₂ + Real.pi / 2 ∨ α₁ + 3 * Real.pi / 2 ≤ αS j := by
      by_contra hboth; push Not at hboth
      exact hj_not ((hJmid_def j).2 ⟨hji, hji', hboth.1, hboth.2⟩)
    rcases hor with hleft | hright
    · right
      set φ : ℝ := αS j - α₂
      have hφ_pos : 0 < φ := sub_pos.2 hrng.1
      have hφ_le : φ ≤ Real.pi / 2 := by dsimp [φ]; linarith
      set v₂ : Plane := P.v (cyclicNext hm0 i')
      have hL2 : 1 ≤ dist p v₂ := hp_sep_E v₂ (P.v_mem _) (fun heq =>
        cyclicNext_ne_self (by omega) i' (P.v_inj heq))
      have hL2_gt : 1 / Real.sqrt 3 < dist p v₂ := by
        have hlt : 1 / Real.sqrt 3 < 1 := by rw [div_lt_one hrt3_pos]; nlinarith only [hrt3_sq, hrt3_pos]
        linarith
      have hhj_ge : 0 * Real.cos φ + dist p v₂ * Real.sin φ ≤ h j := by
        have hs := hsup_K j v₂ (subset_convexHull ℝ _ (P.v_mem _))
        have hsub : v₂ - P.v j = (v₂ - p) - (P.v j - p) := by abel
        rw [hsub, inner_sub_left] at hs
        have hin : inner ℝ (v₂ - p) (uVec (α j.castSucc)) = dist p v₂ * Real.sin φ := by
          rw [ht_next, real_inner_smul_left, ← hαS_uVec j, inner_tVec_uVec]
        dsimp [h]; linarith
      have hc := edge_cap_subset_ccw_r (p := p) (d := r) (θ := α₂) hr_pos hφ_pos hφ_le hL2_gt hhj_ge
      have hx' : x ∈ {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ r + h j < inner ℝ (x - p) (uVec (α₂ + φ))} := by
        have heq : α₂ + φ = αS j := by dsimp [φ]; ring
        rw [heq, hαS_uVec j]; exact ⟨hxR, hxin⟩
      have hres := (hc hx').2; linarith
    · left
      set ψ : ℝ := α₁ + 2 * Real.pi - αS j
      have hψ_pos : 0 < ψ := by dsimp [ψ]; linarith [hrng.2]
      have hψ_le : ψ ≤ Real.pi / 2 := by dsimp [ψ]; linarith
      have hL1 : 1 ≤ dist (P.v i) p := by
        rw [dist_comm]; exact hp_sep_E (P.v i) (P.v_mem i) (fun heq =>
          cyclicNext_ne_self (by omega) i (P.v_inj heq.symm))
      have hL1_gt : 1 / Real.sqrt 3 < dist (P.v i) p := by
        have hlt : 1 / Real.sqrt 3 < 1 := by rw [div_lt_one hrt3_pos]; nlinarith only [hrt3_sq, hrt3_pos]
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
      have hc := edge_cap_subset_cw_r (p := p) (d := r) (θ := α₁) hr_pos hψ_pos hψ_le hL1_gt hhj_ge
      have hx' : x ∈ {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ r + h j < inner ℝ (x - p) (uVec (α₁ - ψ))} := by
        have heq : α₁ - ψ = αS j + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [ψ]; push_cast; ring
        rw [heq, uVec_add_int_two_pi, hαS_uVec j]; exact ⟨hxR, hxin⟩
      have hres := (hc hx').2; linarith
  have hJmid_dist : ∀ j ∈ Jmid, 1 ≤ dist p (P.v j) ∧ 1 ≤ dist p (P.v (cyclicNext hm0 j)) := by
    intro j hj
    have hjf := (hJmid_def j).1 hj
    exact ⟨hp_sep_E _ (P.v_mem _) (fun heq => hjf.2.1 (P.v_inj heq)),
      hp_sep_E _ (P.v_mem _) (fun heq => hjf.1 (cyclicNext_inj hm0 (P.v_inj heq)))⟩
  have hJmid_closed : ∀ j₁ ∈ Jmid, ∀ j₂ ∈ Jmid, ∀ s : ℕ,
      let walk : ℕ → Fin m := fun t => ⟨(j₁.1 + t) % m, Nat.mod_lt _ hm0⟩
      let αwalk : ℕ → ℝ := fun t =>
        if hlt : j₁.1 + t < m then α ⟨j₁.1 + t, by omega⟩
        else α (walk t).castSucc + 2 * Real.pi
      0 < s → s < m → walk s = j₂ → αwalk s - αwalk 0 < Real.pi / 2 →
      ∀ t : ℕ, t ≤ s → walk t ∈ Jmid := by
    intro j₁ hj₁ j₂ hj₂ s walk αwalk hs_pos hs_lt hws hang t ht
    have h1f := (hJmid_def j₁).1 hj₁; have h2f := (hJmid_def j₂).1 hj₂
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
    set c : ℝ := αS j₁ - αwalk 0
    have hc_cases : c = 0 ∨ c = 2 * Real.pi := by
      dsimp [c, αS]; rw [hαw_0]; split_ifs <;> [left; right] <;> ring
    have hshift_lo : αS j₁ ≤ αwalk t + c := by
      have := hαw_mono 0 t (Nat.zero_le t) ht; dsimp [c]; linarith
    have hmod_eq : ∀ u : ℕ, u ≤ s → ∃ k : ℤ, αwalk u + c = αS (walk u) + (k : ℝ) * (2 * Real.pi) := by
      intro u _
      have h1 : ∃ k₁ : ℤ, αwalk u = α (walk u).castSucc + (k₁ : ℝ) * (2 * Real.pi) := by
        dsimp only [αwalk, walk]; split_ifs with hlt
        · refine ⟨0, ?_⟩; simp only [Int.cast_zero, zero_mul, add_zero]
          congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
        · exact ⟨1, by simp⟩
      have h2 : ∃ k₂ : ℤ, αS (walk u) = α (walk u).castSucc + (k₂ : ℝ) * (2 * Real.pi) := by
        dsimp [αS]; split_ifs <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
      obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
      rcases hc_cases with hc0 | hc2
      · exact ⟨k₁ - k₂, by rw [hk₁, hk₂, hc0]; push_cast; ring⟩
      · exact ⟨k₁ + 1 - k₂, by rw [hk₁, hk₂, hc2]; push_cast; ring⟩
    have hwalk_s_eq : αwalk s + c = αS j₂ := by
      obtain ⟨k, hk⟩ := hmod_eq s le_rfl; rw [hws] at hk
      have hlo : α₂ + Real.pi / 2 < αwalk s + c := by
        have := hαw_mono 0 s (Nat.zero_le s) le_rfl; dsimp [c]; linarith [h1f.2.2.1]
      have hhi : αwalk s + c < α₁ + 2 * Real.pi := by dsimp [c]; linarith [hang, h1f.2.2.2]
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
    have hshift_hi2 : αwalk t + c ≤ αS j₂ := by have := hαw_mono t s ht le_rfl; linarith
    obtain ⟨kt, hkt⟩ := hmod_eq t ht
    have hkt_lo : α₂ + Real.pi / 2 < αwalk t + c := by linarith [h1f.2.2.1]
    have hkt_hi : αwalk t + c < α₁ + 3 * Real.pi / 2 := by linarith [h2f.2.2.2]
    have hwt_ne_i : walk t ≠ i := by
      intro heq; rw [heq] at hkt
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
      intro heq; rw [heq] at hkt
      have hαSi' : αS i' = α₂ := by
        dsimp [αS, α₂]
        by_cases hi : i.1 + 1 < m
        · have hlt' : i.1 < i'.1 := by simp [i', cyclicNext, Nat.mod_eq_of_lt hi]
          simp only [hlt', ↓reduceIte]; congr 1; apply Fin.ext; simp [i', cyclicNext, Nat.mod_eq_of_lt hi]
        · have him : i.1 + 1 = m := by omega
          have hi'0 : i' = ⟨0, hm0⟩ := Fin.ext (by simp [i', cyclicNext, him])
          rw [hi'0]; have hnot' : ¬ (i.1 < (⟨0, hm0⟩ : Fin m).1) := by simp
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
    exact (hJmid_def _).2 ⟨hwt_ne_i, hwt_ne_i', by linarith, by linarith⟩
  obtain ⟨Jmax, hJmax_sub, hJmax_h, hJmax_nodom, hJmax_cov, hJmax_disj⟩ :=
    edge_caps_maximal_disjoint_r P hα_strict hα_wrap ht_edge hpK Jmid hJmid_dist hJmid_closed
  -- Filter to effective opposite caps `J_eff` (NOT covered by `K_i ∪ K_{i'}`)!
  let J_eff : Finset (Fin m) := Jmax.filter fun j =>
    ¬ (∀ x : Plane, dist x p < R → r + h j < inner ℝ (x - p) (uVec (α j.castSucc)) →
      r < inner ℝ (x - p) (uVec α₁) ∨ r < inner ℝ (x - p) (uVec α₂))
  have hJeff_sub : J_eff ⊆ Jmax := Finset.filter_subset _ _
  have hJeff_cov : ∀ j ∈ Jmax, j ∉ J_eff →
      ∀ x : Plane, dist x p < R → r + h j < inner ℝ (x - p) (uVec (α j.castSucc)) →
      r < inner ℝ (x - p) (uVec α₁) ∨ r < inner ℝ (x - p) (uVec α₂) := by
    intro j hj hnot
    by_contra hneg
    exact hnot (Finset.mem_filter.2 ⟨hj, hneg⟩)
  -- Dispatch: Regime E.1 (all `j ∈ J_eff` have `h j ≥ thr`) vs Regime E.2 (`∃ j ∈ J_eff, h j < thr`)!
  by_cases hE1 : ∀ j ∈ J_eff, 1 / 2 - r ≤ h j
  · exact cell_volume_extreme_regime_E1 hsep P hα_strict hα_step hα_wrap ht_edge i
      hJmid_def hflank_absorb_r hJmax_sub hJmax_h hJmax_cov hJmax_disj hJeff_sub hJeff_cov hE1
  · push Not at hE1
    obtain ⟨j, hj_eff, hh_lt⟩ := hE1
    have hj_max : j ∈ Jmax := hJeff_sub hj_eff
    have hj_mid : j ∈ Jmid := hJmax_sub hj_max
    have hj_not_cov := (Finset.mem_filter.1 hj_eff).2
    -- Every `j ∈ J_eff` automatically straddles `p` by `> 1 / √3` on BOTH sides!
    have hno_dom_any : ∀ k : Fin m, h k < h j →
        ¬ ({x : Plane | dist x p < R ∧ r + h j < inner ℝ (x - p) (uVec (α j.castSucc))} ⊆
           {x : Plane | dist x p < R ∧ r + h k < inner ℝ (x - p) (uVec (α k.castSucc))}) := by
      intro k hk_lt hsub
      by_cases hkM : k ∈ Jmid
      · exact hJmax_nodom j hj_max k hkM hk_lt hsub
      · apply hj_not_cov
        intro x hxR hxj
        have hxk := hsub ⟨hxR, hxj⟩
        by_cases hki : k = i
        · subst hki; left; have h2 : r + h k < inner ℝ (x - p) (uVec α₁) := hxk.2; linarith [hh_i]
        · by_cases hki' : k = i'
          · subst hki'; right; have h2 : r + h i' < inner ℝ (x - p) (uVec (α i'.castSucc)) := hxk.2
            rw [hh_i', add_zero, huVec_i'] at h2; exact h2
          · exact hflank_absorb_r k hki hki' hkM x hxk.1 hxk.2
    have hstr_raw := straddle_or_adjacent_dominates_r P hα_strict hα_step hα_wrap ht_edge hpK j
      (hJmid_dist j hj_mid).1 (hJmid_dist j hj_mid).2 (hJmax_h j hj_max).2
    have hstr : 1 / Real.sqrt 3 < inner ℝ (P.v (cyclicNext hm0 j) - p) (tVec (α j.castSucc)) ∧
        1 / Real.sqrt 3 < -inner ℝ (P.v j - p) (tVec (α j.castSucc)) :=
      ⟨hstr_raw.1.resolve_right (fun ⟨hlt, hsub⟩ => hno_dom_any (cyclicNext hm0 j) hlt hsub),
       hstr_raw.2.resolve_right (fun ⟨j₀, _, hlt, hsub⟩ => hno_dom_any j₀ hlt hsub)⟩
    have hjf := (hJmid_def j).1 hj_mid
    exact cell_volume_extreme_regime_E2 hsep P hα_strict hα_step hα_wrap ht_edge i j
      ⟨hjf.2.2.1, hjf.2.2.2⟩ (hJmax_h j hj_max).1 hh_lt hstr

/-! ### 5. Main Public Theorems: Oler (1961) / Folkman–Graham (1969) Inequality & Sharp Defect Upper Bound -/

/-- **Sharp Planar Packing Inequality (Oler 1961; Folkman–Graham 1969; cf. Groemer 1960):**
For every finite unit-separated planar set `A` (`IsSeparated' 1 (A : Set Plane)`) whose extreme
points form a convex `m`-gon `P : CyclicPoly (extremePts A) m` (`3 ≤ m`),
```
  (A.card : ℝ) ≤ (2 / √3) * polyArea P + (1 / 2) * polyPerim P + 1.
```
Proved unconditionally (`sorry`-free, avoiding a triangulation of the full packing point set and
using only a hull fan-triangle area decomposition and local two-triangle quadrilateral splits) via
the `√3 / 4`-parallel body `Q_{√3/4}(K)` and Voronoi cell decomposition. -/
public theorem card_le_sharp_oler {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (P : CyclicPoly (extremePts A) m) :
    (A.card : ℝ) ≤ (2 / Real.sqrt 3) * polyArea P + (1 / 2) * polyPerim P + 1 := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
  let E := extremePts A
  let K : Set Plane := convexHull ℝ (E : Set Plane)
  set r : ℝ := Real.sqrt 3 / 4
  let Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y ≤ r}
  let W : Plane → Set Plane := fun p =>
    {x : Plane | x ∈ Q ∧ ∀ q ∈ A, q ≠ p → dist x p < dist x q}
  have hQ_meas : MeasurableSet Q := by
    have hQ_eq : Q = (fun z : Plane × Plane => z.1 + z.2) '' (K ×ˢ Metric.closedBall (0 : Plane) r) := by
      ext x; simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Metric.mem_closedBall,
        dist_zero_right, Prod.exists]
      constructor
      · rintro ⟨y, hyK, hxy⟩
        exact ⟨y, x - y, ⟨hyK, by rw [← dist_eq_norm]; exact hxy⟩, by abel⟩
      · rintro ⟨y, z, ⟨hyK, hz⟩, rfl⟩
        exact ⟨y, hyK, by rw [dist_eq_norm, show y + z - y = z by abel]; exact hz⟩
    rw [hQ_eq]
    have hK_comp : IsCompact K := E.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hB_comp : IsCompact (Metric.closedBall (0 : Plane) r) := isCompact_closedBall 0 r
    exact ((hK_comp.prod hB_comp).image continuous_add).isClosed.measurableSet
  have hW_meas : ∀ p : Plane, MeasurableSet (W p) := fun p => by
    have heq : W p = Q ∩ ⋂ q ∈ A.erase p, {x : Plane | dist x p < dist x q} := by
      ext x; simp only [W, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase]; tauto
    rw [heq]
    refine hQ_meas.inter (MeasurableSet.biInter (A.erase p).countable_toSet fun q _ => ?_)
    exact (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).measurableSet
  have hW_disj : Set.PairwiseDisjoint (A : Set Plane) W := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    have h1 := hx1.2 p₂ hp₂ hne.symm
    have h2 := hx2.2 p₁ hp₁ hne
    linarith
  have hsum_le_Q : ∑ p ∈ A, volume (W p) ≤
      ENNReal.ofReal (polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16) := by
    calc ∑ p ∈ A, volume (W p)
        = volume (⋃ p ∈ A, W p) := (measure_biUnion_finset hW_disj (fun p _ => hW_meas p)).symm
      _ ≤ volume Q := measure_mono (Set.iUnion₂_subset fun _ _ _ hx => hx.1)
      _ ≤ ENNReal.ofReal (polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16) :=
          volume_parallel_body_r_le P
  have hE_sub : E ⊆ A := extremePts_subset A
  have hsplit : ∑ p ∈ A, volume (W p) = (∑ p ∈ A \ E, volume (W p)) + ∑ p ∈ E, volume (W p) := by
    rw [← Finset.sum_sdiff hE_sub]
  have hE_img : E = Finset.univ.image (fun i : Fin m => P.v (cyclicNext hm0 i)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨j, rfl⟩ := P.v_surj x hx
      obtain ⟨i, hi⟩ := cyclicPrev_local hm0 j
      exact ⟨i, by rw [hi]⟩
    · rintro ⟨i, rfl⟩; exact P.v_mem _
  have hE_inj : Function.Injective (fun i : Fin m => P.v (cyclicNext hm0 i)) :=
    P.v_inj.comp (cyclicNext_inj hm0)
  have hsum_int : ENNReal.ofReal (((A \ E).card : ℝ) * (Real.sqrt 3 / 2)) ≤ ∑ p ∈ A \ E, volume (W p) := by
    calc ENNReal.ofReal (((A \ E).card : ℝ) * (Real.sqrt 3 / 2))
        = ENNReal.ofReal (∑ _p ∈ A \ E, Real.sqrt 3 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _p ∈ A \ E, ENNReal.ofReal (Real.sqrt 3 / 2) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ p ∈ A \ E, volume (W p) :=
            Finset.sum_le_sum fun p hp =>
              cell_volume_interior_sharp hsep P hα_strict hα_step hα_wrap ht_edge
                (Finset.mem_sdiff.1 hp).1 (Finset.mem_sdiff.1 hp).2
  have htel : ∀ k (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [ih (fun j => f j.castSucc)]
      have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
      simp only [Fin.castSucc_zero, h2]; ring
  have hβ_sum : ∑ i : Fin m, (α i.succ - α i.castSucc) = 2 * Real.pi := by
    rw [htel m α, hα_wrap]; ring
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hterm_nn : ∀ i : Fin m,
      0 ≤ Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc) := fun i => by
    have hβ_lt := hα_step i
    have hβ_pos : 0 < α i.succ - α i.castSucc := sub_pos.2 (hα_strict (Fin.castSucc_lt_succ (i := i)))
    have h1 : (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc) ≤
        (Real.sqrt 3 / (4 * Real.pi)) * Real.pi := by
      have hsub : Real.sqrt 3 / (4 * Real.pi) - 3 / 32 ≤ Real.sqrt 3 / (4 * Real.pi) := by linarith
      have h2 : (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc) ≤
          (Real.sqrt 3 / (4 * Real.pi)) * (α i.succ - α i.castSucc) :=
        mul_le_mul_of_nonneg_right hsub hβ_pos.le
      have h3 : (Real.sqrt 3 / (4 * Real.pi)) * (α i.succ - α i.castSucc) ≤
          (Real.sqrt 3 / (4 * Real.pi)) * Real.pi :=
        mul_le_mul_of_nonneg_left hβ_lt.le (by positivity)
      linarith
    have h4 : (Real.sqrt 3 / (4 * Real.pi)) * Real.pi = Real.sqrt 3 / 4 := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hsum_ext : ENNReal.ofReal ((m : ℝ) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 + 3 * Real.pi / 16) ≤
      ∑ p ∈ E, volume (W p) := by
    have hsum_id : ∑ i : Fin m, (Real.sqrt 3 / 2 - (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc)) =
        (m : ℝ) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 + 3 * Real.pi / 16 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hβ_sum]
      field_simp [Real.pi_pos.ne']; ring
    rw [hE_img, Finset.sum_image (fun a _ b _ h => hE_inj h)]
    calc ENNReal.ofReal ((m : ℝ) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 + 3 * Real.pi / 16)
        = ENNReal.ofReal (∑ i : Fin m, (Real.sqrt 3 / 2 -
            (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc))) := by rw [hsum_id]
      _ = ∑ i : Fin m, ENNReal.ofReal (Real.sqrt 3 / 2 -
            (Real.sqrt 3 / (4 * Real.pi) - 3 / 32) * (α i.succ - α i.castSucc)) :=
            ENNReal.ofReal_sum_of_nonneg fun i _ => hterm_nn i
      _ ≤ ∑ i : Fin m, volume (W (P.v (cyclicNext hm0 i))) :=
            Finset.sum_le_sum fun i _ =>
              cell_volume_extreme_sharp hsep P hα_strict hα_step hα_wrap ht_edge i
  have hE_card : E.card = m := by
    rw [hE_img, Finset.card_image_of_injective _ hE_inj, Finset.card_fin]
  have hcard_split : ((A \ E).card : ℝ) + (m : ℝ) = (A.card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hE_sub
    rw [hE_card] at this; exact_mod_cast this
  have hcomb : ENNReal.ofReal (((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + 3 * Real.pi / 16) ≤
      ENNReal.ofReal (polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16) := by
    have hnn1 : 0 ≤ ((A \ E).card : ℝ) * (Real.sqrt 3 / 2) := by positivity
    have hnn2 : 0 ≤ (m : ℝ) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 + 3 * Real.pi / 16 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith only [hm1, hrt3_pos, Real.pi_pos]
    have hadd_eq : ((A \ E).card : ℝ) * (Real.sqrt 3 / 2) +
        ((m : ℝ) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 + 3 * Real.pi / 16) =
        ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + 3 * Real.pi / 16 := by
      rw [← hcard_split]; ring
    calc ENNReal.ofReal (((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + 3 * Real.pi / 16)
        = ENNReal.ofReal (((A \ E).card : ℝ) * (Real.sqrt 3 / 2)) +
          ENNReal.ofReal ((m : ℝ) * (Real.sqrt 3 / 2) - Real.sqrt 3 / 2 + 3 * Real.pi / 16) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2, hadd_eq]
      _ ≤ (∑ p ∈ A \ E, volume (W p)) + ∑ p ∈ E, volume (W p) := add_le_add hsum_int hsum_ext
      _ = ∑ p ∈ A, volume (W p) := hsplit.symm
      _ ≤ ENNReal.ofReal (polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16) := hsum_le_Q
  have hreal : ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + 3 * Real.pi / 16 ≤
      polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16 := by
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
      have : 1 ≤ A.card := le_trans (by omega : 1 ≤ E.card) (Finset.card_le_card hE_sub)
      exact_mod_cast this
    have hlhs_pos : 0 < ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) + 3 * Real.pi / 16 := by
      nlinarith only [hA1, hrt3_pos, Real.pi_pos]
    have hrhs_nn : 0 ≤ polyArea P + (Real.sqrt 3 / 4) * polyPerim P + 3 * Real.pi / 16 := by
      by_contra hneg; push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le] at hcomb
      have := ENNReal.ofReal_eq_zero.1 (le_antisymm hcomb bot_le)
      linarith
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rwa [ENNReal.toReal_ofReal hlhs_pos.le, ENNReal.toReal_ofReal hrhs_nn] at htr
  have hmul := mul_le_mul_of_nonneg_left (show ((A.card : ℝ) - 1) * (Real.sqrt 3 / 2) ≤
      polyArea P + (Real.sqrt 3 / 4) * polyPerim P by linarith) (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
  have hlhs_id : (2 / Real.sqrt 3) * (((A.card : ℝ) - 1) * (Real.sqrt 3 / 2)) = (A.card : ℝ) - 1 := by
    field_simp [hrt3_pos.ne']
  have hrhs_id : (2 / Real.sqrt 3) * (polyArea P + (Real.sqrt 3 / 4) * polyPerim P) =
      (2 / Real.sqrt 3) * polyArea P + (1 / 2) * polyPerim P := by
    field_simp [hrt3_pos.ne']; ring
  linarith

/-- **Sharp Explicit `O(1 / minDiam n)` Upper Bound on `secondOrderDefect n` (`∀ n ≥ 3`):**
Combining `card_le_sharp_oler` with the isodiametric inequality (`polyArea P ≤ (π / 4) * D²`) and
Barbier's perimeter bound (`polyPerim P ≤ π * D`),
```
  secondOrderDefect n ≤ √3 / 2 + 3 / (16 * minDiam n).
``` -/
public theorem secondOrderDefect_le_sqrt3_div_two_add_inv {n : ℕ} (hn : 3 ≤ n) :
    secondOrderDefect n ≤ Real.sqrt 3 / 2 + 3 / (16 * minDiam n) := by
  obtain ⟨A, hA⟩ := exists_isMinimiser n
  have hD_eq : Metric.diam (A : Set Plane) = minDiam n := hA.diam_eq
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := by
    intro x hx y hy
    rw [← hD_eq]
    exact Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hpack := card_le_sharp_oler hA.1.2 P
  rw [hA.1.1] at hpack
  have harea : polyArea P ≤ (Real.pi / 4) * minDiam n ^ 2 := by
    have h1 := polyArea_le_isodiametric_deficit P hD_pos.le hdiam_E
    have hpos_def : 0 ≤ Real.pi ^ 3 / (32 * ((extremePts A).card : ℝ) ^ 2) * minDiam n ^ 2 := by positivity
    linarith
  have hperim : polyPerim P ≤ Real.pi * minDiam n := polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lt : Real.sqrt 3 < 174 / 100 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hn_bound : (n : ℝ) ≤
      (Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 + (Real.pi / 2) * minDiam n + 1 := by
    have h1 : (2 / Real.sqrt 3) * polyArea P ≤ (Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 := by
      have := mul_le_mul_of_nonneg_left harea (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
      have heq : (2 / Real.sqrt 3) * (Real.pi / 4 * minDiam n ^ 2) =
          (Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 := by ring
      linarith
    have h2 : (1 / 2 : ℝ) * polyPerim P ≤ (Real.pi / 2) * minDiam n := by linarith
    linarith
  have hscaled : (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) ≤
      (minDiam n + Real.sqrt 3 / 2) ^ 2 + (2 * Real.sqrt 3 / Real.pi - 3 / 4) := by
    have hmul := mul_le_mul_of_nonneg_left hn_bound (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3 / Real.pi)
    have hrhs : (2 * Real.sqrt 3 / Real.pi) *
        ((Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 + (Real.pi / 2) * minDiam n + 1) =
        (minDiam n + Real.sqrt 3 / 2) ^ 2 + (2 * Real.sqrt 3 / Real.pi - 3 / 4) := by
      field_simp [Real.pi_pos.ne', hrt3_pos.ne']
      linear_combination (-4 * Real.pi) * hrt3_sq
    linarith
  have hconst_lt : 2 * Real.sqrt 3 / Real.pi - 3 / 4 < 3 / 8 := by
    have h1 : 2 * Real.sqrt 3 < (9 / 8 : ℝ) * Real.pi := by linarith [Real.pi_gt_d2]
    have h2 : 2 * Real.sqrt 3 / Real.pi < 9 / 8 := (div_lt_iff₀ Real.pi_pos).2 h1
    linarith
  have hsq_lt : (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) ≤
      (minDiam n + Real.sqrt 3 / 2 + 3 / (16 * minDiam n)) ^ 2 := by
    have hexp : (minDiam n + Real.sqrt 3 / 2 + 3 / (16 * minDiam n)) ^ 2 -
        (minDiam n + Real.sqrt 3 / 2) ^ 2 =
        3 / 8 + (3 * Real.sqrt 3) / (16 * minDiam n) + 9 / (256 * minDiam n ^ 2) := by
      field_simp [hD_pos.ne']; ring
    have hpos1 : 0 < (3 * Real.sqrt 3) / (16 * minDiam n) := by positivity
    have hpos2 : 0 < 9 / (256 * minDiam n ^ 2) := by positivity
    linarith
  have hsqrt_le : Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) ≤
      minDiam n + Real.sqrt 3 / 2 + 3 / (16 * minDiam n) := by
    have hnn : 0 ≤ minDiam n + Real.sqrt 3 / 2 + 3 / (16 * minDiam n) := by positivity
    calc Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))
        ≤ Real.sqrt ((minDiam n + Real.sqrt 3 / 2 + 3 / (16 * minDiam n)) ^ 2) := Real.sqrt_le_sqrt hsq_lt
      _ = minDiam n + Real.sqrt 3 / 2 + 3 / (16 * minDiam n) := Real.sqrt_sq hnn
  unfold secondOrderDefect
  linarith

/-- **Sharp Asymptotic Upper Bound (`limsup secondOrderDefect n ≤ √3 / 2`):**
For every `ε > 0`, `secondOrderDefect n < √3 / 2 + ε` for all sufficiently large `n`. -/
public theorem eventually_secondOrderDefect_lt_sqrt3_div_two_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, secondOrderDefect n < Real.sqrt 3 / 2 + ε := by
  set D₀ : ℝ := 3 / (16 * ε) + 1
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  set N : ℕ := max 3 (Nat.ceil ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have h1 := secondOrderDefect_le_sqrt3_div_two_add_inv hn3
  have h2 := secondOrderDefect_le_eleven_tenths n
  have hn_gt : (D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3)) < (n : ℝ) := by
    have hceil := Nat.le_ceil ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3)))
    have hN : (Nat.ceil ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have hrt_gt : D₀ + 11 / 10 < Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsq : (D₀ + 11 / 10) ^ 2 < (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hn_gt (by positivity : (0 : ℝ) < 2 * Real.sqrt 3 / Real.pi)
      have heq : (2 * Real.sqrt 3 / Real.pi) * ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) =
          (D₀ + 11 / 10) ^ 2 := by
        field_simp [Real.pi_pos.ne', hrt3_pos.ne']
      linarith
    nlinarith [Real.sqrt_nonneg ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)),
      Real.sq_sqrt (show 0 ≤ (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) by positivity)]
  have hD_gt : D₀ < minDiam n := by unfold secondOrderDefect at h2; linarith
  have hinv_lt : 3 / (16 * minDiam n) < ε := by
    rw [div_lt_iff₀ (by linarith)]
    have h16 : 3 < 16 * ε * D₀ := by
      dsimp [D₀]
      have : 16 * ε * (3 / (16 * ε) + 1) = 3 + 16 * ε := by field_simp [hε.ne']
      linarith
    nlinarith
  linarith

end Erdos103.SharpOler
