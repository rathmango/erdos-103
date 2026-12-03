module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Eleven
public import Erdos103.HullDefectScaling
public import Erdos103.CircularityAndWidthStability
public import Erdos103.UnitContactAndDegreeBounds
public import Erdos103.InfinitesimalRigidityAndSharpMaxwell
public import Erdos103.ApproximateHexagonStability
public import Erdos103.NearPlanarityAndHarborthStability
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Unconditional `1 - O(n^{-1/2})` Bulk Hexagonal Crystallinity & Two-Sided `Θ(√n)` Defect / Edge Sandwiches

This module (Cycle 25 Track 25-1A) is strictly `sorry`-free (zero edits to any frozen module,
zero `native_decide`) and establishes unconditional two-sided `Θ(√n)` non-hexagonal defect
scaling and a `3n - Θ(√n)` micro-gap-immune near-unit edge sandwich for every planar diameter
minimiser (`∀ n ≥ 3`). Unlike 2D sticky-disk models (Heitmann–Radin 1980,
Au Yeung–Friesecke–Schmidt 2012, Schmidt 2013, and De Luca–Friesecke 2018 in the sticky-disk
limit), where the energy directly maximizes unit bonds and yields a hexagonal Wulff shape—or smooth
short-range Lennard-Jones-type pair-potential crystallization (Theil 2006; De Luca–Friesecke 2018
for soft pair potentials) and two-species ionic models whose Wulff shape depends on the interaction
energy (e.g., hexagonal dimers vs. square ionic compounds in Friedrich–Kreutz 2019, 2020)—Erdős
#103 has no attractive pair potential and minimizes only the diameter (forcing a circular
macroscopic hull), so bulk near-hexagonal crystallinity is derived here purely via quantitative
truncated-Voronoi area excess:

1. **8-Neighbor Exclusion Inside `B(p, 2 / √3)` (`∀ p ∈ A`, Zero Cubics; cf. Fejes Tóth 1953):**
   - `card_filter_dist_lt_two_div_sqrt_three_le_seven`: every point `p` in a `1`-separated
     planar set `A` has at most `7` neighbors at distance `< 2 / √3`, proved via the exact
     asymmetric-radius cosine bound `cos Δ ≤ 5 / 8` and disjoint open caps of half-angle
     `β₀ = (1 / 2) arccos (5 / 8) ∈ (π / 8, π / 6)`.
2. **Universal Truncated Voronoi Floor (Fejes Tóth 1940, 1953) & Strict Excess on Non-Hexagonal Sites (`∀ p ∈ A`):**
   - `truncatedVoronoiCell A p := {x | dist x p < 1 / √3 ∧ ∀ q ∈ A.erase p, dist x p < dist x q}`.
   - `sqrt_three_div_two_le_volume_truncatedVoronoiCell`: formalization of the classical truncated
     Voronoi area floor `volume (truncatedVoronoiCell A p) ≥ √3 / 2` (Fejes Tóth 1940, 1953;
     cf. Thue 1892, 1910, Böröczky Jr. 2004) for EVERY `p ∈ A` (including boundary and extreme
     points), via Jung's (1901) 3-line Voronoi-cap disjointness identity, cap-area convexity on
     `[0, π / 6]`, and the full-circle angle budget.
   - `volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth` (`+ 1 / 92`) and
     `volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh` (`+ 1 / 36`): combining
     `≤ 5` near neighbors (`card_nearNeighbors_le_six`) with `≤ 7` total Voronoi-active neighbors
     and oriented-rectangle cap bounds yields a strictly positive area excess on every site in
     `A \ nearDegSix A η`.
3. **Zero-Collar Parallel-Body `Q_{1/√3}` Cancellation & Unconditional Bulk Crystallinity (`∀ n ≥ 3`):**
   - `card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser` (`≤ 475 D`),
     `card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser` (`≤ 190 D`), and
     `card_nearDegSix_ge_sub_diam_of_isMinimiser`: covering `Q_{1/√3}` by `K` (`≤ (π / 4) D²`),
     `m` outward edge rectangles (`≤ (π / √3) D`), and `m` vertex balls (`≤ (π² / 3) D`) cancels
     `(√3 / 2) n = (π / 4) (D + c_n)²` identically with zero additive constant.
4. **Chebyshev `(1 - 3η)` Sharpening & Unconditional Two-Sided `Θ(√n)` Sandwiches (`∀ n ≥ 3`):**
   - `dist_nearDegSix_le_sub_sqrt_three_mul_one_sub_three_mul` (`0 ≤ η ≤ 1 / 7`):
     exact Chebyshev identity `cos(π - 5β) = cos β * (12 s² - 16 s⁴ - 1) ≥ (√3 / 2) (1 - 3η)`
     with `s = 1 / (2 (1 + η))`.
   - `card_sdiff_nearDegSix_ge_sharp_of_isMinimiser`, `card_sdiff_nearDegSix_sandwich_of_isMinimiser`,
     and `card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser`:
     `3 n - 1425 D ≤ |E_{1/10}| < 3 n - (π (2 √3 - 3) / 20 + (π / √3) c_n) D + 1`.
-/

open scoped BigOperators Real ENNReal Classical
open MeasureTheory
open Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

@[expose] public section

namespace Erdos103

/-! ### 0. Public Definition -/

/-- Truncated open Voronoi cell of `p ∈ A` inside `Metric.ball p (1 / √3)`. -/
noncomputable def truncatedVoronoiCell (A : Finset Plane) (p : Plane) : Set Plane :=
  {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ ∀ q ∈ A.erase p, dist x p < dist x q}

/-! ### 1. Local 2D Lebesgue Measure, Polar Cap, & Angle-Budget Primitives -/

private def planeToProd_bc : Plane ≃ᵐ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun x := !₂[x.1, x.2]
  left_inv p := by apply plane_ext <;> simp
  right_inv x := by ext <;> simp
  measurable_toFun :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurable.comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable
  measurable_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable

@[simp] private lemma planeToProd_bc_apply (p : Plane) : planeToProd_bc p = (p 0, p 1) := rfl

@[simp] private lemma planeToProd_bc_symm_apply (x : ℝ × ℝ) :
    planeToProd_bc.symm x = !₂[x.1, x.2] := rfl

private lemma volume_preserving_planeToProd_bc :
    MeasurePreserving planeToProd_bc (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) := by
  have h : (planeToProd_bc : Plane → ℝ × ℝ) =
      (MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ WithLp.ofLp := rfl
  rw [h]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_plane_eq_prod_bc (S : Set Plane) :
    volume S = volume (planeToProd_bc '' S) := by
  have h := volume_preserving_planeToProd_bc.measure_preimage_emb
    planeToProd_bc.measurableEmbedding (planeToProd_bc '' S)
  rw [Set.preimage_image_eq _ planeToProd_bc.injective] at h
  exact h

private lemma volume_image_add_left_bc (p₀ : Plane) (S : Set Plane) :
    volume ((fun y => p₀ + y) '' S) = volume S := by
  have heq : (fun y => p₀ + y) '' S = (fun y => (-p₀) + y) ⁻¹' S := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨(-p₀) + x, hx, by abel⟩
  rw [heq, MeasureTheory.measure_preimage_add]

private lemma volume_orthoFrameIsometry_image_bc (p₀ e₁ e₂ : Plane)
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
            rcases sq_eq_one_iff.1 hdet2 with hp | hm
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
              (e₁ 0 ^ 2 + e₂ 0 ^ 2) * (e₁ 1 ^ 2 + e₂ 1 ^ 2) - (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 := by
            ring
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
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [orthoFrameIsometry_apply]; change p₀ + (z 0 • e₁ + z 1 • e₂) = _; abel⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [orthoFrameIsometry_apply]; change _ = p₀ + (z 0 • e₁ + z 1 • e₂); abel⟩
  rw [hImg, volume_image_add_left_bc]
  have hmp := L.measurePreserving
  have hpre := hmp.measure_preimage_emb L.toHomeomorph.measurableEmbedding (L '' S)
  rw [Set.preimage_image_eq _ L.injective] at hpre
  exact hpre.symm

private lemma volume_ball_plane_bc (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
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

private lemma volume_rect_plane_bc {a b c d : ℝ} (hab : a ≤ b) :
    volume ({p : Plane | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d}) =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [volume_plane_eq_prod_bc]
  have himg : planeToProd_bc '' {p : Plane | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d} =
      Set.Icc a b ×ˢ Set.Icc c d := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, planeToProd_bc_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨p, ⟨hp0, hp1⟩, rfl, rfl⟩; exact ⟨hp0, hp1⟩
    · rintro ⟨hx, hy⟩; exact ⟨!₂[x, y], ⟨by simpa using hx, by simpa using hy⟩, by simp, by simp⟩
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]

private lemma volume_oriented_rect_Icc_bc (p₀ u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : inner ℝ u v = 0) {a b c d : ℝ} (hab : a ≤ b) :
    volume ({x : Plane | inner ℝ (x - p₀) u ∈ Set.Icc a b ∧ inner ℝ (x - p₀) v ∈ Set.Icc c d}) =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let iso := orthoFrameIsometry p₀ u v hu hv horth
  have h11 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h22 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h21 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact horth
  have hImg : {x : Plane | inner ℝ (x - p₀) u ∈ Set.Icc a b ∧ inner ℝ (x - p₀) v ∈ Set.Icc c d} =
      iso '' {z : Plane | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc c d} := by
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
  rw [hImg, volume_orthoFrameIsometry_image_bc, volume_rect_plane_bc hab]

private lemma volume_unitTriangle_plane_bc :
    volume ({p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}) = ENNReal.ofReal (1 / 2) := by
  rw [volume_plane_eq_prod_bc]
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have himg : planeToProd_bc '' {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} = T := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, planeToProd_bc_apply, Prod.mk.injEq, T]
    constructor
    · rintro ⟨p, hp, rfl, rfl⟩; exact hp
    · rintro h; exact ⟨!₂[x, y], by simpa using h, by simp, by simp⟩
  rw [himg]
  have hmeas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
      (isClosed_le continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2} :=
      (isClosed_le continuous_const continuous_snd).measurableSet
    have h3 : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ≤ 1} :=
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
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
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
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

private lemma volume_triangle_plane_bc (a b c : Plane) :
    volume (convexHull ℝ ({a, b, c} : Set Plane)) =
      ENNReal.ofReal (|det2 (b - a) (c - a)| / 2) := by
  let u : Plane := b - a
  let v : Plane := c - a
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => (z 0) • u + (z 1) • v
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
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
        have hfull : (1 - t) • a + t • ((z 0 / t) • b + (z 1 / t) • c) ∈
            convexHull ℝ ({a, b, c} : Set Plane) :=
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
  rw [himg, volume_image_add_left_bc, MeasureTheory.Measure.addHaar_image_linearMap,
    hdet, volume_unitTriangle_plane_bc, ← ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv,
    one_mul, ← div_eq_mul_inv]

private lemma volume_polar_region_bc {S : Set (ℝ × ℝ)} (hS_sub : S ⊆ polarCoord.target)
    (hS_open : IsOpen S) (hfin : volume (polarCoord.symm '' S) ≠ ⊤) :
    volume (planeToProd_bc.symm '' (polarCoord.symm '' S)) =
      ENNReal.ofReal (∫ p in S, p.1) := by
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  rw [volume_plane_eq_prod_bc]
  have himg : planeToProd_bc '' (planeToProd_bc.symm '' (polarCoord.symm '' S)) =
      polarCoord.symm '' S := by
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
    have heq : Set.EqOn
        (fun p : ℝ × ℝ => p.1 • (polarCoord.symm '' S).indicator (fun _ => (1 : ℝ)) (polarCoord.symm p))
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

private lemma volume_cap_plane_bc {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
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
      planeToProd_bc.symm '' (polarCoord.symm '' S) := by
    ext x
    constructor
    · rintro ⟨hxR, hxd⟩
      have hx0_pos : 0 < x 0 := lt_trans hd hxd
      have hsrc : planeToProd_bc x ∈ polarCoord.source := by
        rw [polarCoord_source]; left; exact hx0_pos
      set p := polarCoord (planeToProd_bc x)
      have hp_tgt : p ∈ polarCoord.target := polarCoord.map_source hsrc
      have hp_inv : polarCoord.symm p = planeToProd_bc x := polarCoord.left_inv hsrc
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
      exact ⟨planeToProd_bc x, ⟨p, hpS, hp_inv⟩, planeToProd_bc.symm_apply_apply x⟩
    · rintro ⟨_, ⟨⟨r, θ⟩, ⟨hθ, hrcos, hrR⟩, rfl⟩, rfl⟩
      have hc : 0 < Real.cos θ := hcos_pos_on θ ⟨hθ.1.le, hθ.2.le⟩
      have hr0 : 0 < r := by nlinarith only [hrcos, hc, hd]
      have hnorm : ‖planeToProd_bc.symm (polarCoord.symm (r, θ))‖ = r := by
        have hsq : ‖planeToProd_bc.symm (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
          rw [norm_sq_plane]; simp only [planeToProd_bc_symm_apply, polarCoord_symm_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcs := Real.sin_sq_add_cos_sq θ
          nlinarith only [hcs]
        nlinarith only [hsq, hr0, norm_nonneg (planeToProd_bc.symm (polarCoord.symm (r, θ)))]
      refine ⟨by rwa [hnorm], ?_⟩
      simpa [planeToProd_bc_symm_apply, polarCoord_symm_apply] using hrcos
  have hfin : volume (polarCoord.symm '' S) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure (ℝ × ℝ)))
      (x := (0 : ℝ × ℝ)) (r := R + 1)).ne ?_
    refine measure_mono fun x hx => ?_
    rcases hx with ⟨⟨r, θ⟩, ⟨hθ, hrcos, hrR⟩, rfl⟩
    have hc : 0 < Real.cos θ := hcos_pos_on θ ⟨hθ.1.le, hθ.2.le⟩
    have hr0 : 0 < r := by nlinarith only [hrcos, hc, hd]
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    simp only [polarCoord_symm_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    exact ⟨by nlinarith [Real.abs_cos_le_one θ], by nlinarith [Real.abs_sin_le_one θ]⟩
  rw [hcap_eq, volume_polar_region_bc hS_sub hS_open hfin]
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

private lemma volume_oriented_cap_plane_bc (p₀ u : Plane) (hu : ‖u‖ = 1) {R d : ℝ}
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
  rw [hImg, volume_orthoFrameIsometry_image_bc, volume_cap_plane_bc hd hdR]

private lemma volume_xaxis_zero_bc : volume ({x : Plane | x 1 = 0}) = 0 := by
  rw [volume_plane_eq_prod_bc]
  have himg : planeToProd_bc '' {x : Plane | x 1 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by
    ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      Set.mem_singleton_iff, true_and, planeToProd_bc_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨p, hp, rfl, rfl⟩; exact hp
    · rintro rfl; exact ⟨!₂[a, 0], by simp, by simp, by simp⟩
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma volume_affine_line_zero_bc (p₀ u : Plane) (hu : ‖u‖ = 1) (d : ℝ) :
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
  rw [hImg, volume_orthoFrameIsometry_image_bc, volume_xaxis_zero_bc]

private lemma uVec_add_int_two_pi_bc (φ : ℝ) (k : ℤ) :
    uVec (φ + (k : ℝ) * (2 * Real.pi)) = uVec φ := by
  apply plane_ext
  · simp only [uVec, Matrix.cons_val_zero]; exact Real.cos_add_int_mul_two_pi φ k
  · simp only [uVec, Matrix.cons_val_one, Matrix.cons_val_zero]; exact Real.sin_add_int_mul_two_pi φ k

private lemma inner_uVec_uVec_bc (φ₁ φ₂ : ℝ) :
    inner ℝ (uVec φ₁) (uVec φ₂) = Real.cos (φ₁ - φ₂) := by
  rw [inner_plane_eq]; simp only [uVec, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Real.cos_sub]

private lemma det2_tVec_eq_neg_inner_uVec_bc (θ : ℝ) (w : Plane) :
    det2 (tVec θ) w = -inner ℝ w (uVec θ) := by
  rw [inner_plane_eq]
  simp only [det2, tVec, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cap_area_le_linear_bc {α : ℝ} (h0 : 0 ≤ α) (h6 : α ≤ Real.pi / 6) :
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
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 - Real.cos (2 * x)) (2 * Real.sin (2 * t)) t :=
    fun t => by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * t) * 2) t :=
        (Real.hasDerivAt_cos (2 * t)).comp t h1
      have h3 := (hasDerivAt_const t (1 : ℝ)).sub h2
      convert h3 using 1; ring
  have hconv : ConvexOn ℝ (Set.Icc 0 (Real.pi / 6)) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 (Real.pi / 6)) ?_ ?_ ?_ ?_
    · exact (continuous_id.sub (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
    · intro x _; exact (hderiv1 x).differentiableAt.differentiableWithinAt
    · intro x _
      have heq : deriv g = fun t => 1 - Real.cos (2 * t) := funext fun t => (hderiv1 t).deriv
      rw [heq]; exact (hderiv2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have heq : deriv g = fun t => 1 - Real.cos (2 * t) := funext fun t => (hderiv1 t).deriv
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [heq, (hderiv2 x).deriv]
      exact mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))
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

private lemma volume_cap_le_linear_halfAngle_bc (p u : Plane) (hu : ‖u‖ = 1) {d : ℝ}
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
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 6) (by linarith [Real.pi_pos]),
      hcos6]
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
            rw [volume_affine_line_zero_bc p u hu d, add_zero,
              volume_oriented_cap_plane_bc p u hu hd_pos hd_hi]
      _ = ENNReal.ofReal ((1 / 3 : ℝ) * (α - Real.sin α * Real.cos α)) := by
            congr 1; rw [← hcos_α]; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]
      _ ≤ ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α) :=
            ENNReal.ofReal_le_ofReal (cap_area_le_linear_bc hα_pos.le hα_le6)
  exact ⟨hα_pos, hα_le6, hRcos, hvol_le⟩

private lemma disjoint_caps_imp_disjoint_arcs_bc {p : Plane} {R φ₁ φ₂ α₁ α₂ : ℝ} (hR : 0 < R)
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
    rw [show x - p = r • uVec θ by dsimp [x]; abel, real_inner_smul_left, inner_uVec_uVec_bc]
    have hr_gt : R * q₁ < r := by
      dsimp [r]; have := le_max_left q₁ q₂; nlinarith only [hR, hmax_lt, this]
    have hmul := mul_lt_mul_of_pos_right hr_gt hcos1_pos
    rwa [mul_assoc, div_mul_cancel₀ _ hcos1_pos.ne'] at hmul
  have hx2 : R * Real.cos α₂ < inner ℝ (x - p) (uVec φ₂) := by
    rw [show x - p = r • uVec θ by dsimp [x]; abel, real_inner_smul_left,
      ← uVec_add_int_two_pi_bc φ₂ k, inner_uVec_uVec_bc]
    have hr_gt : R * q₂ < r := by
      dsimp [r]; have := le_max_right q₁ q₂; nlinarith only [hR, hmax_lt, this]
    have hmul := mul_lt_mul_of_pos_right hr_gt hcos2_pos
    rwa [mul_assoc, div_mul_cancel₀ _ hcos2_pos.ne'] at hmul
  exact Set.disjoint_left.1 hdisj ⟨hx_dist, hx1⟩ ⟨hx_dist, hx2⟩

private lemma sum_halfAngles_le_pi_of_disjoint_bc {ι : Type*} (S : Finset ι) {p : Plane} {R : ℝ}
    (hR : 0 < R) (φ α : ι → ℝ)
    (hα_pos : ∀ r ∈ S, 0 < α r) (hα_le : ∀ r ∈ S, α r ≤ Real.pi / 6)
    (hdisj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₁) < inner ℝ (x - p) (uVec (φ r₁))}
        {x : Plane | dist x p < R ∧ R * Real.cos (α r₂) < inner ℝ (x - p) (uVec (φ r₂))}) :
    ∑ r ∈ S, α r ≤ Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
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
    have h := uVec_add_int_two_pi_bc (φ r) (-ksh r)
    have heq : φ r + ((-ksh r : ℤ) : ℝ) * (2 * Real.pi) = ψ r := by dsimp [ψ]; push_cast; ring
    rwa [heq] at h
  let J : ι → Set ℝ := fun r =>
    (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ico 0 (2 * Real.pi)) ∪
    ((fun t => t + 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0)) ∪
    ((fun t => t - 2 * Real.pi) '' (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)))
  have hJ_meas : ∀ r, MeasurableSet (J r) := fun r => by
    have h1 : MeasurableSet (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ico 0 (2 * Real.pi)) :=
      isOpen_Ioo.measurableSet.inter measurableSet_Ico
    have h2 : MeasurableSet ((fun t => t + 2 * Real.pi) ''
        (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0)) :=
      (measurableEmbedding_addRight (2 * Real.pi)).measurableSet_image.2
        (isOpen_Ioo.measurableSet.inter measurableSet_Iio)
    have h3 : MeasurableSet ((fun t => t - 2 * Real.pi) ''
        (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi))) :=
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
  have hJ_mem_shift : ∀ r t, t ∈ J r →
      ∃ m : ℤ, t + (m : ℝ) * (2 * Real.pi) ∈ Set.Ioo (ψ r - α r) (ψ r + α r) := by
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
    have harc := disjoint_caps_imp_disjoint_arcs_bc hR (hα_pos r₁ hr₁)
      (by linarith [hα_le r₁ hr₁, Real.pi_pos]) (hα_pos r₂ hr₂)
      (by linarith [hα_le r₂ hr₂, Real.pi_pos]) hdisj_ψ (m₁ - m₂)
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
    set A₃ : Set ℝ := (fun t => t - 2 * Real.pi) ''
      (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi))
    have hA₂_vol : volume A₂ = volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) := by
      have heq : A₂ = (fun t => t + -(2 * Real.pi)) ⁻¹'
          (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) := by
        ext t; simp only [A₂, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; convert hu using 1; ring
        · intro ht; exact ⟨t + -(2 * Real.pi), ht, by ring⟩
      rw [heq, MeasureTheory.measure_preimage_add_right]
    have hA₃_vol : volume A₃ = volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
      have heq : A₃ = (fun t => t + (2 * Real.pi)) ⁻¹'
          (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
        ext t; simp only [A₃, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; convert hu using 1; ring
        · intro ht; exact ⟨t + 2 * Real.pi, ht, by ring⟩
      rw [heq, MeasureTheory.measure_preimage_add_right]
    have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.2 fun t ht1 ⟨u, ⟨huI, hu0⟩, htu⟩ => by
      linarith [ht1.1.2, huI.1, htu, hα_lt]
    have hd13 : Disjoint A₁ A₃ := Set.disjoint_left.2 fun t ht1 ⟨u, ⟨huI, hu2⟩, htu⟩ => by
      linarith [ht1.1.1, huI.2, htu, hα_lt]
    have hd23 : Disjoint A₂ A₃ :=
      Set.disjoint_left.2 fun t ⟨u, ⟨huI, hu0⟩, htu⟩ ⟨v, ⟨hvI, hv2⟩, htv⟩ => by
        linarith [huI.1, hvI.2, htu, htv, hα_lt]
    have hm2 : MeasurableSet A₂ := (measurableEmbedding_addRight (2 * Real.pi)).measurableSet_image.2
      (isOpen_Ioo.measurableSet.inter measurableSet_Iio)
    have hm3 : MeasurableSet A₃ := (measurableEmbedding_subRight (2 * Real.pi)).measurableSet_image.2
      (isOpen_Ioo.measurableSet.inter measurableSet_Ici)
    have hsplit : volume (J r) = volume A₁ + volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Iio 0) +
        volume (Set.Ioo (ψ r - α r) (ψ r + α r) ∩ Set.Ici (2 * Real.pi)) := by
      dsimp only [J]
      rw [measure_union (Disjoint.union_left hd13 hd23) hm3, measure_union hd12 hm2,
        hA₂_vol, hA₃_vol]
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

private lemma voronoi_caps_disjoint_bc {p q₁ q₂ : Plane}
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
    have hsq : ‖a‖ ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      nlinarith only [hlt, norm_nonneg a, div_pos one_pos hrt3_pos]
    rwa [div_pow, one_pow, hrt3_sq] at hsq
  have hb_le : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have h : ‖b‖ ≤ ‖a‖ := by
      dsimp [a, b]; rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q₁, dist_comm p]; exact h1.2
    nlinarith only [h, norm_nonneg b, norm_nonneg a]
  have hc_le : ‖c‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have h : ‖c‖ ≤ ‖a‖ := by
      dsimp [a, c]; rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q₂, dist_comm p]; exact h2.2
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
    rw [norm_sq_plane, norm_sq_plane, norm_sq_plane, norm_sq_plane, norm_sq_plane,
      norm_sq_plane, norm_sq_plane]
    simp only [PiLp.sub_apply, PiLp.add_apply]; ring
  nlinarith only [hjung, ha_lt, hb_le, hc_le, hab, hbc, hca, sq_nonneg ‖a + b + c‖]

private lemma one_le_dist_of_isSeparated'_bc {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q : Plane}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) : 1 ≤ dist p q := by
  have he := hsep hp hq hpq
  dsimp only at he
  rw [edist_dist] at he
  exact ENNReal.one_le_ofReal.1 he

private lemma dist_le_iff_inner_angle2_bc {p q x : Plane} (hpq : p ≠ q) :
    dist x q ≤ dist x p ↔ dist p q / 2 ≤ inner ℝ (x - p) (uVec (angle2 (q - p))) := by
  have hd_pos : 0 < dist p q := dist_pos.2 hpq
  have hq : q - p = dist p q • uVec (angle2 (q - p)) := by
    have h := eq_norm_smul_uVec_angle2 (q - p)
    rwa [← dist_eq_norm, dist_comm] at h
  have hsq_eq : dist x q ^ 2 =
      dist x p ^ 2 - 2 * dist p q * inner ℝ (x - p) (uVec (angle2 (q - p))) + dist p q ^ 2 := by
    have hsub : x - q = (x - p) - (q - p) := by abel
    conv_lhs =>
      rw [dist_eq_norm x q, hsub, norm_sub_sq_real, ← dist_eq_norm x p, ← dist_eq_norm q p,
        dist_comm q p, hq, real_inner_smul_right]
    ring
  constructor
  · intro hle
    have hsq : dist x q ^ 2 ≤ dist x p ^ 2 := by
      nlinarith only [hle, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
    nlinarith only [hsq, hsq_eq, hd_pos]
  · intro hin
    have hsq : dist x q ^ 2 ≤ dist x p ^ 2 := by nlinarith only [hin, hsq_eq, hd_pos]
    nlinarith only [hsq, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]

private lemma dist_lt_iff_inner_angle2_bc {p q x : Plane} (hpq : p ≠ q) :
    dist x q < dist x p ↔ dist p q / 2 < inner ℝ (x - p) (uVec (angle2 (q - p))) := by
  have hd_pos : 0 < dist p q := dist_pos.2 hpq
  have hq : q - p = dist p q • uVec (angle2 (q - p)) := by
    have h := eq_norm_smul_uVec_angle2 (q - p)
    rwa [← dist_eq_norm, dist_comm] at h
  have hsq_eq : dist x q ^ 2 =
      dist x p ^ 2 - 2 * dist p q * inner ℝ (x - p) (uVec (angle2 (q - p))) + dist p q ^ 2 := by
    have hsub : x - q = (x - p) - (q - p) := by abel
    conv_lhs =>
      rw [dist_eq_norm x q, hsub, norm_sub_sq_real, ← dist_eq_norm x p, ← dist_eq_norm q p,
        dist_comm q p, hq, real_inner_smul_right]
    ring
  constructor
  · intro hlt
    have hsq : dist x q ^ 2 < dist x p ^ 2 := by
      nlinarith only [hlt, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]
    nlinarith only [hsq, hsq_eq, hd_pos]
  · intro hin
    have hsq : dist x q ^ 2 < dist x p ^ 2 := by nlinarith only [hin, hsq_eq, hd_pos]
    nlinarith only [hsq, dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]

/-- Exact asymmetric-radius concavity bound: for `1 ≤ r₁, r₂ ≤ M ≤ 3 / 2` and `dist ≥ 1`,
`cos Δ ≤ 1 - 1 / (2 M²)`. -/
private lemma cos_le_one_sub_inv_two_sq_bc {r₁ r₂ M c : ℝ}
    (h1l : 1 ≤ r₁) (h1u : r₁ ≤ M) (h2l : 1 ≤ r₂) (h2u : r₂ ≤ M) (hMu : M ≤ 3 / 2)
    (hcos : 2 * r₁ * r₂ * c ≤ r₁ ^ 2 + r₂ ^ 2 - 1) :
    c ≤ 1 - 1 / (2 * M ^ 2) := by
  have hM1 : 1 ≤ M := le_trans h1l h1u
  have hMpos : 0 < M := by linarith
  have hP_nn : 0 ≤ (2 * M ^ 2 - 1) * r₁ * r₂ - M ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1) := by
    rcases eq_or_lt_of_le hM1 with rfl | hMgt
    · have hr1 : r₁ = 1 := le_antisymm h1u h1l
      have hr2 : r₂ = 1 := le_antisymm h2u h2l
      rw [hr1, hr2]; norm_num
    · have hMsub : 0 < M - 1 := by linarith
      have hquad_pos : 0 < 1 + M - M ^ 2 := by nlinarith only [hM1, hMu]
      have hP1 : 0 ≤ (2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1) := by
        have h1 : (2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1) =
            r₂ * (2 * M ^ 2 - 1 - M ^ 2 * r₂) := by ring
        have h2 : (M - 1) * (1 + M - M ^ 2) ≤ 2 * M ^ 2 - 1 - M ^ 2 * r₂ := by
          nlinarith only [h2u, hMpos]
        rw [h1]
        exact mul_nonneg (by linarith) (le_trans (mul_nonneg hMsub.le hquad_pos.le) h2)
      have hPM : 0 ≤ (2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1) := by
        have h1 : (2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1) =
            M * (M - r₂) * (M * r₂ + 1 - M ^ 2) := by ring
        have h2 : 1 + M - M ^ 2 ≤ M * r₂ + 1 - M ^ 2 := by nlinarith only [h2l, hMpos]
        rw [h1]
        exact mul_nonneg (mul_nonneg hMpos.le (by linarith)) (le_trans hquad_pos.le h2)
      have hid : (M - 1) * ((2 * M ^ 2 - 1) * r₁ * r₂ - M ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1)) =
          (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) +
          (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) +
          M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by ring
      have hrhs_nn : 0 ≤ (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) +
          (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) +
          M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by
        have ht1 : 0 ≤ (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) :=
          mul_nonneg (by linarith) hP1
        have ht2 : 0 ≤ (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) :=
          mul_nonneg (by linarith) hPM
        have ht3 : 0 ≤ M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by
          have h1 : 0 ≤ M ^ 2 * (M - 1) := by positivity
          have h2 : 0 ≤ (r₁ - 1) * (M - r₁) := mul_nonneg (by linarith) (by linarith)
          nlinarith only [h1, h2]
        linarith
      nlinarith only [hid, hrhs_nn, hMsub]
  have hmul : 2 * M ^ 2 * (r₁ * r₂) * c ≤ (2 * M ^ 2 - 1) * (r₁ * r₂) := by
    have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith only [hcos, hP_nn, hM2_nn]
  have hr12 : 0 < r₁ * r₂ := by nlinarith only [h1l, h2l]
  have hmul' : 2 * M ^ 2 * c ≤ 2 * M ^ 2 - 1 := by nlinarith only [hmul, hr12]
  have h2M2 : 0 < 2 * M ^ 2 := by positivity
  rw [show 1 - 1 / (2 * M ^ 2) = (2 * M ^ 2 - 1) / (2 * M ^ 2) by field_simp [h2M2.ne']]
  exact (le_div_iff₀ h2M2).2 (by linarith)

/-! ### 2. 8-Neighbor Exclusion Inside `B(p, 2 / √3)` (Zero Cubics) -/

/-- **8-Neighbor Exclusion Inside `B(p, 2 / √3)` (`∀ p ∈ A`, Zero Cubics):**
Every point `p` in a `1`-separated planar set `A` has at most `7` other points of `A` at
distance strictly less than `2 / √3`. -/
theorem card_filter_dist_lt_two_div_sqrt_three_le_seven {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 7 := by
  set N : Finset Plane := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_cases hN0 : N.card = 0
  · omega
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M : ℝ := 2 / Real.sqrt 3
  have hM_le : M ≤ 3 / 2 := by
    have hsq : M ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      dsimp [M]; rw [div_pow, hrt3_sq]; norm_num
    have hM_nn : 0 ≤ M := by positivity
    nlinarith only [hsq, hM_nn]
  have h58 : 1 - 1 / (2 * M ^ 2) = 5 / 8 := by
    dsimp [M]; rw [div_pow, hrt3_sq]; norm_num
  set β₀ : ℝ := Real.arccos (5 / 8) / 2
  have hcos_2β : Real.cos (2 * β₀) = 5 / 8 := by
    rw [show 2 * β₀ = Real.arccos (5 / 8) by dsimp [β₀]; ring]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hβ₀_gt : Real.pi / 8 < β₀ := by
    have hlt : (5 / 8 : ℝ) < Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      nlinarith only [hrt2_sq, hrt2_pos]
    have h1 : Real.pi / 4 < Real.arccos (5 / 8) := by
      rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos])]
      exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hlt
    dsimp [β₀]; linarith
  have hβ₀_lt : β₀ < Real.pi / 6 := by
    have hgt : Real.cos (Real.pi / 3) < (5 / 8 : ℝ) := by
      rw [Real.cos_pi_div_three]; norm_num
    have h1 : Real.arccos (5 / 8) < Real.pi / 3 := by
      rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos])]
      exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
        ⟨by norm_num, by norm_num⟩ hgt
    dsimp [β₀]; linarith
  have hβ₀_pos : 0 < β₀ := lt_trans (by positivity) hβ₀_gt
  have hcosβ_pos : 0 < Real.cos β₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdisj : ∀ q₁ ∈ N, ∀ q₂ ∈ N, q₁ ≠ q₂ →
      Disjoint
        {x : Plane | dist x p < 1 ∧ 1 * Real.cos β₀ < inner ℝ (x - p) (uVec (angle2 (q₁ - p)))}
        {x : Plane | dist x p < 1 ∧ 1 * Real.cos β₀ < inner ℝ (x - p) (uVec (angle2 (q₂ - p)))} := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_filter.1 hq₁ with ⟨hq₁_er, hq₁_lt⟩
    rcases Finset.mem_filter.1 hq₂ with ⟨hq₂_er, hq₂_lt⟩
    have hq₁A : q₁ ∈ A := (Finset.mem_erase.1 hq₁_er).2
    have hq₂A : q₂ ∈ A := (Finset.mem_erase.1 hq₂_er).2
    have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
    have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
    set r₁ : ℝ := dist p q₁
    set r₂ : ℝ := dist p q₂
    set u₁ : Plane := uVec (angle2 (q₁ - p))
    set u₂ : Plane := uVec (angle2 (q₂ - p))
    have hr₁_ge : 1 ≤ r₁ := one_le_dist_of_isSeparated'_bc hsep hp hq₁A hq₁_ne
    have hr₂_ge : 1 ≤ r₂ := one_le_dist_of_isSeparated'_bc hsep hp hq₂A hq₂_ne
    have hd12 : 1 ≤ dist q₁ q₂ := one_le_dist_of_isSeparated'_bc hsep hq₁A hq₂A hne
    have hq₁_pol : q₁ - p = r₁ • u₁ := by
      have h := eq_norm_smul_uVec_angle2 (q₁ - p)
      rwa [← dist_eq_norm, dist_comm] at h
    have hq₂_pol : q₂ - p = r₂ • u₂ := by
      have h := eq_norm_smul_uVec_angle2 (q₂ - p)
      rwa [← dist_eq_norm, dist_comm] at h
    have hcos_ineq : 2 * r₁ * r₂ * inner ℝ u₁ u₂ ≤ r₁ ^ 2 + r₂ ^ 2 - 1 := by
      have hsub : q₁ - q₂ = r₁ • u₁ - r₂ • u₂ := by
        calc q₁ - q₂ = (q₁ - p) - (q₂ - p) := by abel
          _ = r₁ • u₁ - r₂ • u₂ := by rw [hq₁_pol, hq₂_pol]
      have hsq : dist q₁ q₂ ^ 2 = r₁ ^ 2 - 2 * r₁ * r₂ * inner ℝ u₁ u₂ + r₂ ^ 2 := by
        rw [dist_eq_norm, hsub, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, norm_uVec, norm_uVec, mul_one, mul_one,
          sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
        ring
      nlinarith only [hd12, hsq]
    have hinner_le : inner ℝ u₁ u₂ ≤ 5 / 8 := by
      have h := cos_le_one_sub_inv_two_sq_bc hr₁_ge hq₁_lt.le hr₂_ge hq₂_lt.le hM_le hcos_ineq
      rwa [h58] at h
    have hsum_norm : ‖u₁ + u₂‖ ≤ 2 * Real.cos β₀ := by
      have hsq : ‖u₁ + u₂‖ ^ 2 ≤ (2 * Real.cos β₀) ^ 2 := by
        rw [norm_add_sq_real, norm_uVec, norm_uVec]
        have hcos2 : Real.cos (2 * β₀) = 2 * Real.cos β₀ ^ 2 - 1 := Real.cos_two_mul β₀
        nlinarith only [hinner_le, hcos_2β, hcos2]
      nlinarith only [hsq, norm_nonneg (u₁ + u₂), hcosβ_pos]
    refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
    have h1 : Real.cos β₀ < inner ℝ (x - p) u₁ := by simpa using hx₁.2
    have h2 : Real.cos β₀ < inner ℝ (x - p) u₂ := by simpa using hx₂.2
    have hgt : 2 * Real.cos β₀ < inner ℝ (x - p) (u₁ + u₂) := by
      rw [inner_add_right]; linarith
    have hcs : inner ℝ (x - p) (u₁ + u₂) ≤ ‖x - p‖ * ‖u₁ + u₂‖ := real_inner_le_norm _ _
    have hxp_lt : ‖x - p‖ < 1 := by rw [← dist_eq_norm]; exact hx₁.1
    have hprod_le : ‖x - p‖ * ‖u₁ + u₂‖ ≤ 2 * Real.cos β₀ := by
      nlinarith only [hxp_lt, norm_nonneg (x - p), norm_nonneg (u₁ + u₂), hsum_norm, hcosβ_pos]
    linarith
  have hsum := sum_halfAngles_le_pi_of_disjoint_bc N zero_lt_one
    (fun q => angle2 (q - p)) (fun _ => β₀)
    (fun _ _ => hβ₀_pos) (fun _ _ => hβ₀_lt.le) hdisj
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hNpos : (0 : ℝ) < (N.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
  have hlt : (N.card : ℝ) * (Real.pi / 8) < Real.pi := by
    have := mul_lt_mul_of_pos_left hβ₀_gt hNpos
    linarith
  have hlt8 : (N.card : ℝ) < 8 := by nlinarith only [hlt, Real.pi_pos]
  have hnat : N.card < 8 := by exact_mod_cast hlt8
  omega

/-! ### 3. Universal Truncated Voronoi Floor & Strict Excess on Non-Hexagonal Sites -/

/-- **Universal Truncated Voronoi Cell Area Floor (Fejes Tóth 1940, 1953; `∀ p ∈ A`,
Including Boundary/Extreme Points):**
Every point `p` in a `1`-separated finite planar set `A` has truncated Voronoi cell measure
at least `√3 / 2` (cf. Thue 1892, 1910, Jung 1901, Böröczky Jr. 2004). -/
theorem sqrt_three_div_two_le_volume_truncatedVoronoiCell {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    ENNReal.ofReal (Real.sqrt 3 / 2) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set R : ℝ := 1 / Real.sqrt 3
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  set N : Finset Plane := (A.erase p).filter (fun q => dist p q < 2 * R)
  let capCl : Plane → Set Plane := fun q =>
    {x : Plane | dist x p < R ∧ dist p q / 2 ≤ inner ℝ (x - p) (uVec (angle2 (q - p)))}
  have hball_cover : Metric.ball p R ⊆ truncatedVoronoiCell A p ∪ (⋃ q ∈ N, capCl q) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    by_cases hcell : ∀ q ∈ A.erase p, dist x p < dist x q
    · exact Or.inl ⟨hx, hcell⟩
    · push Not at hcell
      rcases hcell with ⟨q, hq_er, hxq⟩
      have hq_ne : p ≠ q := (Finset.mem_erase.1 hq_er).1.symm
      have hpq_lt : dist p q < 2 * R := by
        have htri := dist_triangle p x q
        rw [dist_comm p x] at htri
        linarith
      have hqN : q ∈ N := Finset.mem_filter.2 ⟨hq_er, hpq_lt⟩
      exact Or.inr (Set.mem_biUnion hqN ⟨hx, (dist_le_iff_inner_angle2_bc hq_ne).1 hxq⟩)
  let α : Plane → ℝ := fun q => Real.arccos ((dist p q / 2) / R)
  have hcap_props : ∀ q ∈ N, 0 < α q ∧ α q ≤ Real.pi / 6 ∧ R * Real.cos (α q) = dist p q / 2 ∧
      volume (capCl q) ≤ ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α q) := by
    intro q hq
    rcases Finset.mem_filter.1 hq with ⟨hq_er, hq_lt⟩
    have hq_ne : p ≠ q := (Finset.mem_erase.1 hq_er).1.symm
    have hqA : q ∈ A := (Finset.mem_erase.1 hq_er).2
    have hd1 : 1 ≤ dist p q := one_le_dist_of_isSeparated'_bc hsep hp hqA hq_ne
    exact volume_cap_le_linear_halfAngle_bc p (uVec (angle2 (q - p))) (norm_uVec _)
      (by linarith) (by linarith)
  have hN_disj : ∀ q₁ ∈ N, ∀ q₂ ∈ N, q₁ ≠ q₂ →
      Disjoint
        {x : Plane | dist x p < R ∧ R * Real.cos (α q₁) < inner ℝ (x - p) (uVec (angle2 (q₁ - p)))}
        {x : Plane | dist x p < R ∧ R * Real.cos (α q₂) < inner ℝ (x - p) (uVec (angle2 (q₂ - p)))} := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [(hcap_props q₁ hq₁).2.2.1, (hcap_props q₂ hq₂).2.2.1]
    have hq₁_er := (Finset.mem_filter.1 hq₁).1
    have hq₂_er := (Finset.mem_filter.1 hq₂).1
    have hq₁_ne : p ≠ q₁ := (Finset.mem_erase.1 hq₁_er).1.symm
    have hq₂_ne : p ≠ q₂ := (Finset.mem_erase.1 hq₂_er).1.symm
    have hd := voronoi_caps_disjoint_bc
      (one_le_dist_of_isSeparated'_bc hsep hp (Finset.mem_erase.1 hq₁_er).2 hq₁_ne)
      (one_le_dist_of_isSeparated'_bc hsep hp (Finset.mem_erase.1 hq₂_er).2 hq₂_ne)
      (one_le_dist_of_isSeparated'_bc hsep (Finset.mem_erase.1 hq₁_er).2
        (Finset.mem_erase.1 hq₂_er).2 hne)
    refine Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd
      ⟨hx1.1, ((dist_lt_iff_inner_angle2_bc hq₁_ne).2 hx1.2).le⟩
      ⟨hx2.1, ((dist_lt_iff_inner_angle2_bc hq₂_ne).2 hx2.2).le⟩
  have hsum_α : ∑ q ∈ N, α q ≤ Real.pi :=
    sum_halfAngles_le_pi_of_disjoint_bc N hR_pos (fun q => angle2 (q - p)) α
      (fun q hq => (hcap_props q hq).1) (fun q hq => (hcap_props q hq).2.1) hN_disj
  have hgap_pos : 0 ≤ Real.pi / 3 - Real.sqrt 3 / 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hrt3_lt : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, hrt3_pos]
    linarith
  have hcaps_vol : volume (⋃ q ∈ N, capCl q) ≤ ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
    calc volume (⋃ q ∈ N, capCl q)
        ≤ ∑ q ∈ N, volume (capCl q) := measure_biUnion_finset_le N capCl
      _ ≤ ∑ q ∈ N, ENNReal.ofReal (((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α q) :=
          Finset.sum_le_sum fun q hq => (hcap_props q hq).2.2.2
      _ = ENNReal.ofReal (∑ q ∈ N, ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * α q) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun q hq =>
            mul_nonneg (div_nonneg hgap_pos Real.pi_pos.le) (hcap_props q hq).1.le)]
      _ ≤ ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum]
          have hmul := mul_le_mul_of_nonneg_left hsum_α (div_nonneg hgap_pos Real.pi_pos.le)
          rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at hmul
  have hball_vol : volume (Metric.ball p R) =
      ENNReal.ofReal (Real.sqrt 3 / 2) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
    rw [volume_ball_plane_bc p hR_pos.le, ← ENNReal.ofReal_add (by positivity) hgap_pos]
    congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
  have hineq : ENNReal.ofReal (Real.sqrt 3 / 2) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) ≤
      volume (truncatedVoronoiCell A p) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) := by
    calc ENNReal.ofReal (Real.sqrt 3 / 2) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2)
        = volume (Metric.ball p R) := hball_vol.symm
      _ ≤ volume (truncatedVoronoiCell A p ∪ (⋃ q ∈ N, capCl q)) := measure_mono hball_cover
      _ ≤ volume (truncatedVoronoiCell A p) + volume (⋃ q ∈ N, capCl q) := measure_union_le _ _
      _ ≤ volume (truncatedVoronoiCell A p) + ENNReal.ofReal (Real.pi / 3 - Real.sqrt 3 / 2) :=
          add_le_add le_rfl hcaps_vol
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hineq

/-- Generic strict Voronoi area excess on `p ∈ A \ nearDegSix A η` (`0 ≤ η ≤ 1 / 7`):
using `≤ 5` caps at depth `≥ 1 / 2` (each `≤ C₀ = π / 18 - √3 / 12`) and at most `7 - |N_≤|`
caps at depth `> h = (1 + η) / 2` (each bounded by the enclosing oriented rectangle of area
`C_η = 2 * (R - h) * √(R² - h²)`), if `2 * C_η + ε ≤ C₀` then
`volume (truncatedVoronoiCell A p) ≥ √3 / 2 + ε`. -/
private lemma volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_aux {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η ε : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    (hε0 : 0 ≤ ε)
    (hnum : let R : ℝ := 1 / Real.sqrt 3
            let h : ℝ := (1 + η) / 2
            2 * (2 * (R - h) * Real.sqrt (R ^ 2 - h ^ 2)) + ε ≤
              Real.pi / 18 - Real.sqrt 3 / 12)
    {p : Plane} (hp : p ∈ A \ nearDegSix A η) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + ε) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set R : ℝ := 1 / Real.sqrt 3
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  set h : ℝ := (1 + η) / 2
  have hh_lt_R : h < R := by
    have hsq : h ^ 2 < R ^ 2 := by
      dsimp [h, R]; rw [div_pow, div_pow, one_pow, hrt3_sq]
      nlinarith only [hη0, hη]
    have hh_nn : 0 ≤ h := by dsimp [h]; linarith
    nlinarith only [hsq, hh_nn, hR_pos]
  set C₀ : ℝ := Real.pi / 18 - Real.sqrt 3 / 12
  set Cη : ℝ := 2 * (R - h) * Real.sqrt (R ^ 2 - h ^ 2)
  have hCη_nn : 0 ≤ Cη := by
    dsimp [Cη]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hh_lt_R.le)) (Real.sqrt_nonneg _)
  have hCη_le_C₀ : Cη ≤ C₀ := by
    dsimp [C₀, Cη] at *
    linarith
  have hC₀_nn : 0 ≤ C₀ := le_trans hCη_nn hCη_le_C₀
  rcases Finset.mem_sdiff.1 hp with ⟨hpA, hpNot6⟩
  have hdeg_le6 : (nearNeighbors A η p).card ≤ 6 := card_nearNeighbors_le_six hsep hη0 hη hpA
  have hdeg_ne6 : (nearNeighbors A η p).card ≠ 6 := fun h6 =>
    hpNot6 (Finset.mem_filter.2 ⟨hpA, h6⟩)
  have hdeg_le5 : (nearNeighbors A η p).card ≤ 5 := by omega
  set N : Finset Plane := (A.erase p).filter (fun q => dist p q < 2 * R)
  have hN_eq : N = (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3) := by
    ext q
    simp only [N, R, Finset.mem_filter]
    have h2 : 2 * (1 / Real.sqrt 3) = 2 / Real.sqrt 3 := by ring
    rw [h2]
  have hN_le7 : N.card ≤ 7 := by
    rw [hN_eq]
    exact card_filter_dist_lt_two_div_sqrt_three_le_seven hsep hpA
  set Nle : Finset Plane := N.filter (fun q => dist p q ≤ 1 + η)
  set Ngt : Finset Plane := N.filter (fun q => ¬ dist p q ≤ 1 + η)
  have hNle_sub : Nle ⊆ nearNeighbors A η p := by
    intro q hq
    rcases Finset.mem_filter.1 hq with ⟨hqN, hq_le⟩
    rcases Finset.mem_filter.1 hqN with ⟨hq_er, _⟩
    rcases Finset.mem_erase.1 hq_er with ⟨hq_ne, hqA⟩
    exact Finset.mem_filter.2 ⟨hqA, hq_ne, hq_le⟩
  have hNle_le5 : Nle.card ≤ 5 := (Finset.card_le_card hNle_sub).trans hdeg_le5
  have hpart_disj : Disjoint Nle Ngt := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
  have hpart_union : Nle ∪ Ngt = N := by
    ext q
    simp only [Nle, Ngt, Finset.mem_union, Finset.mem_filter]
    by_cases hq : dist p q ≤ 1 + η <;> simp [hq]
  have hcard_sum : Nle.card + Ngt.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union]; exact hN_le7
  let capCl : Plane → Set Plane := fun q =>
    {x : Plane | dist x p < R ∧ dist p q / 2 ≤ inner ℝ (x - p) (uVec (angle2 (q - p)))}
  have hball_cover : Metric.ball p R ⊆ truncatedVoronoiCell A p ∪ (⋃ q ∈ N, capCl q) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    by_cases hcell : ∀ q ∈ A.erase p, dist x p < dist x q
    · exact Or.inl ⟨hx, hcell⟩
    · push Not at hcell
      rcases hcell with ⟨q, hq_er, hxq⟩
      have hq_ne : p ≠ q := (Finset.mem_erase.1 hq_er).1.symm
      have hpq_lt : dist p q < 2 * R := by
        have htri := dist_triangle p x q
        rw [dist_comm p x] at htri
        linarith
      have hqN : q ∈ N := Finset.mem_filter.2 ⟨hq_er, hpq_lt⟩
      exact Or.inr (Set.mem_biUnion hqN ⟨hx, (dist_le_iff_inner_angle2_bc hq_ne).1 hxq⟩)
  -- Bound each cap in `Nle` by `C₀`.
  have hvol_Nle : ∀ q ∈ Nle, volume (capCl q) ≤ ENNReal.ofReal C₀ := by
    intro q hq
    have hqN : q ∈ N := (Finset.mem_filter.1 hq).1
    rcases Finset.mem_filter.1 hqN with ⟨hq_er, hq_lt⟩
    have hq_ne : p ≠ q := (Finset.mem_erase.1 hq_er).1.symm
    have hqA : q ∈ A := (Finset.mem_erase.1 hq_er).2
    have hd1 : 1 ≤ dist p q := one_le_dist_of_isSeparated'_bc hsep hpA hqA hq_ne
    have hcap := volume_cap_le_linear_halfAngle_bc p (uVec (angle2 (q - p))) (norm_uVec _)
      (d := dist p q / 2) (by linarith) (by dsimp [R] at hq_lt; linarith)
    refine hcap.2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcoef_nn : 0 ≤ (Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi := by
      have hgap : 0 ≤ Real.pi / 3 - Real.sqrt 3 / 2 := by dsimp [C₀] at hC₀_nn; linarith
      exact div_nonneg hgap Real.pi_pos.le
    have hmul := mul_le_mul_of_nonneg_left hcap.2.1 hcoef_nn
    have heq : ((Real.pi / 3 - Real.sqrt 3 / 2) / Real.pi) * (Real.pi / 6) = C₀ := by
      dsimp [C₀]; field_simp [Real.pi_pos.ne']; ring
    linarith
  -- Bound each cap in `Ngt` by the enclosing oriented rectangle `[h, R] × [-√(R² - h²), √(R² - h²)]`.
  have hvol_Ngt : ∀ q ∈ Ngt, volume (capCl q) ≤ ENNReal.ofReal Cη := by
    intro q hq
    rcases Finset.mem_filter.1 hq with ⟨_, hq_gt_not⟩
    have hq_gt : 1 + η < dist p q := lt_of_not_ge hq_gt_not
    set θ : ℝ := angle2 (q - p)
    set u : Plane := uVec θ
    set v : Plane := tVec θ
    have hu : ‖u‖ = 1 := norm_uVec θ
    have hv : ‖v‖ = 1 := norm_tVec θ
    have horth : inner ℝ u v = 0 := by
      rw [inner_plane_eq]; simp only [u, v, uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    set b : ℝ := Real.sqrt (R ^ 2 - h ^ 2)
    have hsub : capCl q ⊆
        {x : Plane | inner ℝ (x - p) u ∈ Set.Icc h R ∧ inner ℝ (x - p) v ∈ Set.Icc (-b) b} := by
      intro x ⟨hxR, hxin⟩
      have hlo : h ≤ inner ℝ (x - p) u := by dsimp [h, u, θ]; linarith
      have hhi : inner ℝ (x - p) u ≤ R := by
        have hcs := real_inner_le_norm (x - p) u
        rw [hu, mul_one, ← dist_eq_norm] at hcs
        linarith
      have hpyth : inner ℝ (x - p) u ^ 2 + inner ℝ (x - p) v ^ 2 = dist x p ^ 2 := by
        have h1 := inner_sq_add_det2_sq u (x - p)
        rw [hu, one_pow, one_mul, real_inner_comm] at h1
        have hdet : det2 u (x - p) = inner ℝ (x - p) v := by
          rw [inner_plane_eq]
          simp only [det2, u, v, uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [hdet, ← dist_eq_norm] at h1
        exact h1
      have hv_sq : inner ℝ (x - p) v ^ 2 ≤ R ^ 2 - h ^ 2 := by
        have h1 : h ^ 2 ≤ inner ℝ (x - p) u ^ 2 := by
          have hh_nn : 0 ≤ h := by dsimp [h]; linarith
          nlinarith only [hlo, hh_nn]
        have h2 : dist x p ^ 2 ≤ R ^ 2 := by
          nlinarith only [hxR, dist_nonneg (x := x) (y := p), hR_pos]
        linarith
      have hv_abs : |inner ℝ (x - p) v| ≤ b := by
        have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
        have hsq : |inner ℝ (x - p) v| ^ 2 ≤ b ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (by nlinarith only [hh_lt_R, hR_pos, (show 0 ≤ h by dsimp [h]; linarith)])]
          exact hv_sq
        nlinarith only [hsq, abs_nonneg (inner ℝ (x - p) v), hb_nn]
      exact ⟨⟨hlo, hhi⟩, abs_le.1 hv_abs⟩
    calc volume (capCl q)
        ≤ volume {x : Plane | inner ℝ (x - p) u ∈ Set.Icc h R ∧
            inner ℝ (x - p) v ∈ Set.Icc (-b) b} := measure_mono hsub
      _ = ENNReal.ofReal ((R - h) * (b - -b)) :=
          volume_oriented_rect_Icc_bc p u v hu hv horth hh_lt_R.le
      _ = ENNReal.ofReal Cη := by congr 1; dsimp [Cη, b]; ring
  -- Combine `Nle` and `Ngt` via monotonicity `a * C₀ + b * Cη ≤ 5 * C₀ + 2 * Cη`.
  have hcaps_vol : volume (⋃ q ∈ N, capCl q) ≤ ENNReal.ofReal (5 * C₀ + 2 * Cη) := by
    have hsum_le : ∑ q ∈ N, volume (capCl q) ≤
        ENNReal.ofReal ((Nle.card : ℝ) * C₀ + (Ngt.card : ℝ) * Cη) := by
      rw [← hpart_union, Finset.sum_union hpart_disj]
      calc (∑ q ∈ Nle, volume (capCl q)) + (∑ q ∈ Ngt, volume (capCl q))
          ≤ (∑ _q ∈ Nle, ENNReal.ofReal C₀) + (∑ _q ∈ Ngt, ENNReal.ofReal Cη) :=
            add_le_add (Finset.sum_le_sum hvol_Nle) (Finset.sum_le_sum hvol_Ngt)
        _ = ENNReal.ofReal ((Nle.card : ℝ) * C₀) + ENNReal.ofReal ((Ngt.card : ℝ) * Cη) := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((Nle.card : ℝ) * C₀ + (Ngt.card : ℝ) * Cη) := by
            rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hC₀_nn)
              (mul_nonneg (Nat.cast_nonneg _) hCη_nn)]
    have hmono : (Nle.card : ℝ) * C₀ + (Ngt.card : ℝ) * Cη ≤ 5 * C₀ + 2 * Cη := by
      have ha : (Nle.card : ℝ) ≤ 5 := by exact_mod_cast hNle_le5
      have hab : (Nle.card : ℝ) + (Ngt.card : ℝ) ≤ 7 := by exact_mod_cast hcard_sum
      nlinarith only [ha, hab, hCη_nn, hCη_le_C₀]
    exact (measure_biUnion_finset_le N capCl).trans
      (hsum_le.trans (ENNReal.ofReal_le_ofReal hmono))
  have htot_le : 5 * C₀ + 2 * Cη ≤ Real.pi / 3 - (Real.sqrt 3 / 2 + ε) := by
    dsimp [C₀, Cη] at *
    linarith
  have hrem_nn : 0 ≤ Real.pi / 3 - (Real.sqrt 3 / 2 + ε) := by
    have : 0 ≤ 5 * C₀ + 2 * Cη := by linarith
    linarith
  have hball_vol : volume (Metric.ball p R) =
      ENNReal.ofReal (Real.sqrt 3 / 2 + ε) +
        ENNReal.ofReal (Real.pi / 3 - (Real.sqrt 3 / 2 + ε)) := by
    rw [volume_ball_plane_bc p hR_pos.le,
      ← ENNReal.ofReal_add (by positivity) hrem_nn]
    congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
  have hineq : ENNReal.ofReal (Real.sqrt 3 / 2 + ε) +
        ENNReal.ofReal (Real.pi / 3 - (Real.sqrt 3 / 2 + ε)) ≤
      volume (truncatedVoronoiCell A p) +
        ENNReal.ofReal (Real.pi / 3 - (Real.sqrt 3 / 2 + ε)) := by
    calc ENNReal.ofReal (Real.sqrt 3 / 2 + ε) +
            ENNReal.ofReal (Real.pi / 3 - (Real.sqrt 3 / 2 + ε))
        = volume (Metric.ball p R) := hball_vol.symm
      _ ≤ volume (truncatedVoronoiCell A p ∪ (⋃ q ∈ N, capCl q)) := measure_mono hball_cover
      _ ≤ volume (truncatedVoronoiCell A p) + volume (⋃ q ∈ N, capCl q) := measure_union_le _ _
      _ ≤ volume (truncatedVoronoiCell A p) +
            ENNReal.ofReal (Real.pi / 3 - (Real.sqrt 3 / 2 + ε)) :=
          add_le_add le_rfl (hcaps_vol.trans (ENNReal.ofReal_le_ofReal htot_le))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hineq

/-- **Strict Voronoi Area Excess on Non-Hexagonal Sites (`η = 1 / 10`):**
Every `p ∈ A \ nearDegSix A (1 / 10)` has `volume (truncatedVoronoiCell A p) ≥ √3 / 2 + 1 / 92`. -/
theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hp : p ∈ A \ nearDegSix A (1 / 10)) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + 1 / 92) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  refine volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_aux hsep (by norm_num) (by norm_num)
    (by norm_num) ?_ hp
  dsimp only
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_hi : Real.sqrt 3 < (17321 / 10000 : ℝ) := by nlinarith only [hrt3_sq, hrt3_pos]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hR_hi : 1 / Real.sqrt 3 < 10000 / 17320 := by
    rw [div_lt_div_iff₀ hrt3_pos (by norm_num)]; linarith
  have hrad_eq : (1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 10 : ℝ)) / 2) ^ 2 = 37 / 1200 := by
    rw [div_pow, one_pow, hrt3_sq]; norm_num
  have hsq_hi : Real.sqrt ((1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 10 : ℝ)) / 2) ^ 2) < 1756 / 10000 := by
    rw [hrad_eq]
    have h1 : Real.sqrt (37 / 1200) ^ 2 = 37 / 1200 := Real.sq_sqrt (by norm_num)
    nlinarith only [h1, Real.sqrt_nonneg (37 / 1200 : ℝ)]
  have hdiff_nn : 0 ≤ 1 / Real.sqrt 3 - (1 + (1 / 10 : ℝ)) / 2 := by
    have h1 : (11 / 20 : ℝ) < 1 / Real.sqrt 3 := by
      rw [lt_div_iff₀ hrt3_pos]; nlinarith only [hrt3_hi]
    linarith
  have hprod : (1 / Real.sqrt 3 - (1 + (1 / 10 : ℝ)) / 2) *
      Real.sqrt ((1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 10 : ℝ)) / 2) ^ 2) ≤
      (10000 / 17320 - 11 / 20) * (1756 / 10000) := by
    have hdiff_le : 1 / Real.sqrt 3 - (1 + (1 / 10 : ℝ)) / 2 ≤ 10000 / 17320 - 11 / 20 := by linarith
    nlinarith only [hdiff_nn, hdiff_le, hsq_hi, Real.sqrt_nonneg ((1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 10 : ℝ)) / 2) ^ 2)]
  nlinarith only [hprod, hpi_lo, hrt3_hi]

/-- **Strict Voronoi Area Excess on Non-Hexagonal Sites (`η = 1 / 7`):**
Every `p ∈ A \ nearDegSix A (1 / 7)` has `volume (truncatedVoronoiCell A p) ≥ √3 / 2 + 1 / 36`. -/
theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hp : p ∈ A \ nearDegSix A (1 / 7)) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + 1 / 36) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := by
  refine volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_aux hsep (by norm_num) (by norm_num)
    (by norm_num) ?_ hp
  dsimp only
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrt3_hi : Real.sqrt 3 < (17321 / 10000 : ℝ) := by nlinarith only [hrt3_sq, hrt3_pos]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hR_hi : 1 / Real.sqrt 3 < 10000 / 17320 := by
    rw [div_lt_div_iff₀ hrt3_pos (by norm_num)]; linarith
  have hrad_eq : (1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 7 : ℝ)) / 2) ^ 2 = 1 / 147 := by
    rw [div_pow, one_pow, hrt3_sq]; norm_num
  have hsq_hi : Real.sqrt ((1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 7 : ℝ)) / 2) ^ 2) < 83 / 1000 := by
    rw [hrad_eq]
    have h1 : Real.sqrt (1 / 147) ^ 2 = 1 / 147 := Real.sq_sqrt (by norm_num)
    nlinarith only [h1, Real.sqrt_nonneg (1 / 147 : ℝ)]
  have hdiff_nn : 0 ≤ 1 / Real.sqrt 3 - (1 + (1 / 7 : ℝ)) / 2 := by
    have h1 : (4 / 7 : ℝ) < 1 / Real.sqrt 3 := by
      rw [lt_div_iff₀ hrt3_pos]; nlinarith only [hrt3_hi]
    linarith
  have hprod : (1 / Real.sqrt 3 - (1 + (1 / 7 : ℝ)) / 2) *
      Real.sqrt ((1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 7 : ℝ)) / 2) ^ 2) ≤
      (10000 / 17320 - 4 / 7) * (83 / 1000) := by
    have hdiff_le : 1 / Real.sqrt 3 - (1 + (1 / 7 : ℝ)) / 2 ≤ 10000 / 17320 - 4 / 7 := by linarith
    nlinarith only [hdiff_nn, hdiff_le, hsq_hi, Real.sqrt_nonneg ((1 / Real.sqrt 3) ^ 2 - ((1 + (1 / 7 : ℝ)) / 2) ^ 2)]
  nlinarith only [hprod, hpi_lo, hrt3_hi]

/-! ### 4. Zero-Collar Open Thickening `Q_{1/√3}` & Unconditional `O(√n)` Defect Upper Bounds -/

private lemma convexHull_subset_fan_triangles_bc {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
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
    have hpos := Eleven.cyclicPoly_support_pos P ⟨k.1 + 1, by omega⟩ ⟨0, hm0⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by rw [hnext]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
    simpa [a, b, c, hnext] using hpos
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

private lemma volume_convexHull_le_polyArea_bc {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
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
    exact Eleven.cyclicPoly_support_pos P ⟨k.1 + 1, by omega⟩ ⟨0, hm0⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by rw [hnext]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
  calc volume (convexHull ℝ (E : Set Plane))
      ≤ volume (⋃ k : Fin (m - 2),
          convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩,
            P.v ⟨k.1 + 2, by omega⟩} : Set Plane)) :=
        measure_mono (convexHull_subset_fan_triangles_bc P)
    _ ≤ ∑ k : Fin (m - 2),
          volume (convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩,
            P.v ⟨k.1 + 2, by omega⟩} : Set Plane)) :=
        measure_iUnion_fintype_le _ _
    _ = ∑ k : Fin (m - 2),
          ENNReal.ofReal (det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                               (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) / 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [volume_triangle_plane_bc, abs_of_pos (htri_pos k)]
    _ = ENNReal.ofReal (polyArea P) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by linarith [htri_pos k])]
        rfl

private lemma uVec_between_combo_bc {α₁ θ α₂ : ℝ} :
    Real.sin (α₂ - α₁) • uVec θ =
      Real.sin (α₂ - θ) • uVec α₁ + Real.sin (θ - α₁) • uVec α₂ := by
  apply plane_ext
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring

private lemma strict_max_of_between_normals_bc {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {i : Fin m} {α₁ θ α₂ : ℝ} (h1 : α₁ < θ) (h2 : θ < α₂) (hspan : α₂ - α₁ < Real.pi)
    (he1 : P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
      dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec α₁)
    (he2 : P.v (cyclicNext (by have := P.hm; omega) (cyclicNext (by have := P.hm; omega) i)) -
        P.v (cyclicNext (by have := P.hm; omega) i) =
      dist (P.v (cyclicNext (by have := P.hm; omega) i))
           (P.v (cyclicNext (by have := P.hm; omega) (cyclicNext (by have := P.hm; omega) i))) •
        tVec α₂)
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
      det2_tVec_eq_neg_inner_uVec_bc] at h
    nlinarith only [h, hL1_pos]
  have hsup2 : inner ℝ (z - v₁) (uVec α₂) ≤ 0 := by
    have h := P.support_nonneg (cyclicNext hm0 i) z (subset_convexHull ℝ _ hzE)
    rw [he2, det2_smul_left, det2_tVec_eq_neg_inner_uVec_bc] at h
    nlinarith only [h, hL2_pos]
  have hs0 : 0 < Real.sin (α₂ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan
  have hs1 : 0 < Real.sin (α₂ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlin : Real.sin (α₂ - α₁) * inner ℝ (z - v₁) (uVec θ) =
      Real.sin (α₂ - θ) * inner ℝ (z - v₁) (uVec α₁) +
      Real.sin (θ - α₁) * inner ℝ (z - v₁) (uVec α₂) := by
    have := congrArg (fun w => inner ℝ (z - v₁) w)
      (uVec_between_combo_bc (α₁ := α₁) (θ := θ) (α₂ := α₂))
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

/-- **Zero-Collar Open Thickening Measure Upper Bound (`Q_{1/√3}`):**
Covers `Q_{1/√3} = {x | ∃ y ∈ convexHull ℝ E, dist x y < 1 / √3}` by `K`, `m` closed one-sided
edge rectangles of width `1 / √3`, and `m` open vertex balls of radius `1 / √3`. -/
private lemma volume_open_thickening_inv_sqrt3_le {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    volume ({x : Plane | ∃ y ∈ convexHull ℝ (E : Set Plane), dist x y < 1 / Real.sqrt 3}) ≤
      ENNReal.ofReal (polyArea P + polyPerim P / Real.sqrt 3 + (m : ℝ) * (Real.pi / 3)) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set R : ℝ := 1 / Real.sqrt 3
  have hR_pos : 0 < R := div_pos one_pos hrt3_pos
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
  set K : Set Plane := convexHull ℝ (E : Set Plane)
  set Q : Set Plane := {x : Plane | ∃ y ∈ K, dist x y < R}
  let L : Fin m → ℝ := fun i => dist (P.v i) (P.v (cyclicNext hm0 i))
  let rect : Fin m → Set Plane := fun i =>
    {x : Plane | inner ℝ (x - P.v i) (uVec (α i.castSucc)) ∈ Set.Icc 0 R ∧
                 inner ℝ (x - P.v i) (tVec (α i.castSucc)) ∈ Set.Icc 0 (L i)}
  let vball : Fin m → Set Plane := fun i => Metric.ball (P.v (cyclicNext hm0 i)) R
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
  have hcover : Q ⊆ K ∪ (⋃ i : Fin m, rect i) ∪ (⋃ i : Fin m, vball i) := by
    intro x ⟨y₀, hy₀K, hxy₀⟩
    by_cases hxK : x ∈ K
    · exact Or.inl (Or.inl hxK)
    · obtain ⟨y, hyK, hy_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x
      have hxy_lt : ‖x - y‖ < R := by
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
        have h := uVec_add_int_two_pi_bc φ₀ (-k_sh)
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
      rcases eq_or_lt_of_le hi_lo with hθ_eq | hθ_gt
      · -- Case A: `θ = α i.castSucc` ⇒ `x ∈ rect i`.
        left; right; refine Set.mem_iUnion.2 ⟨i, ?_⟩
        rw [← hθ_eq] at hxy_eq hvar_u
        have hLi_pos : 0 < L i := dist_pos.2 fun h =>
          cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
        have hsup_K : ∀ z ∈ K, inner ℝ (z - P.v i) (uVec (α i.castSucc)) ≤ 0 := fun z hz => by
          have h := P.support_nonneg i z hz
          rw [ht_edge i, det2_smul_left, det2_tVec_eq_neg_inner_uVec_bc] at h
          nlinarith only [h, hLi_pos]
        have hy_on_line : inner ℝ (y - P.v i) (uVec (α i.castSucc)) = 0 := by
          have hle1 : inner ℝ (y - P.v i) (uVec (α i.castSucc)) ≤ 0 := hsup_K y hyK
          have hle2 : inner ℝ (P.v i - y) (uVec (α i.castSucc)) ≤ 0 :=
            hvar_u (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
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
            mul_nonneg (hw0 z' hz') (neg_nonneg.2 (hsup_K z' (subset_convexHull ℝ _ hz')))).1
            hsum0 z hzE
          obtain ⟨j, rfl⟩ := P.v_surj z hzE
          have hpos_det := Eleven.cyclicPoly_support_pos P i j
            (fun h => hzi (by rw [h])) (fun h => hzn (by rw [h]))
          rw [ht_edge i, det2_smul_left, det2_tVec_eq_neg_inner_uVec_bc] at hpos_det
          have hneg_pos : 0 < -inner ℝ (P.v j - P.v i) (uVec (α i.castSucc)) := by
            nlinarith only [hpos_det, hLi_pos]
          exact (mul_eq_zero.1 hall).resolve_right hneg_pos.ne'
        have hvi_ne : P.v i ≠ P.v (cyclicNext hm0 i) := fun h =>
          cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
        have hsub_pair : ({P.v i, P.v (cyclicNext hm0 i)} : Finset Plane) ⊆ E := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact P.v_mem _
        have hwy_pair : y = w (P.v i) • P.v i +
            w (P.v (cyclicNext hm0 i)) • P.v (cyclicNext hm0 i) := by
          rw [← hwy]
          rw [← Finset.sum_subset hsub_pair (fun z hzE hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hw_zero z hzE hnot.1 hnot.2, zero_smul]), Finset.sum_pair hvi_ne]
        have hw1_pair : w (P.v i) + w (P.v (cyclicNext hm0 i)) = 1 := by
          rw [← hw1]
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
        · rw [hcu]; exact ⟨hw_pos.le, hxy_lt.le⟩
        · rw [hct]; exact ⟨mul_nonneg hw_n_nn hLi_pos.le, by nlinarith only [hw_n_le1, hLi_pos]⟩
      · -- Case B: `α i.castSucc < θ < α i.succ` ⇒ `y = P.v (cyclicNext hm0 i)` and `x ∈ vball i`!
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
              (strict_max_of_between_normals_bc P hθ_gt hi_hi (hα_step i)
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
                (strict_max_of_between_normals_bc P hθ_gt hi_hi (hα_step i)
                  (ht_edge i) (ht_next i) hz' h').le)).1 hsum0 z hzE
          have hpos := neg_pos.2 (strict_max_of_between_normals_bc P hθ_gt hi_hi (hα_step i)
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
        rw [hy_eq_v1] at hxy_lt
        rw [Metric.mem_ball, dist_eq_norm]
        exact hxy_lt
  have hrect_vol : volume (⋃ i : Fin m, rect i) ≤ ENNReal.ofReal (polyPerim P / Real.sqrt 3) := by
    calc volume (⋃ i : Fin m, rect i)
        ≤ ∑ i : Fin m, volume (rect i) := measure_iUnion_fintype_le _ _
      _ = ∑ i : Fin m, ENNReal.ofReal (L i / Real.sqrt 3) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have horth : inner ℝ (uVec (α i.castSucc)) (tVec (α i.castSucc)) = 0 := by
            rw [inner_plane_eq]; simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          rw [volume_oriented_rect_Icc_bc (P.v i) (uVec (α i.castSucc)) (tVec (α i.castSucc))
            (norm_uVec _) (norm_tVec _) horth hR_pos.le]
          congr 1; dsimp [R]; ring
      _ = ENNReal.ofReal (polyPerim P / Real.sqrt 3) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg dist_nonneg hrt3_pos.le)]
          congr 1; simp only [polyPerim, Finset.sum_div]
  have hvball_vol : volume (⋃ i : Fin m, vball i) ≤ ENNReal.ofReal ((m : ℝ) * (Real.pi / 3)) := by
    calc volume (⋃ i : Fin m, vball i)
        ≤ ∑ i : Fin m, volume (vball i) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin m, ENNReal.ofReal (Real.pi / 3) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [vball]
          rw [volume_ball_plane_bc _ hR_pos.le]
          congr 1; dsimp [R]; rw [div_pow, one_pow, hrt3_sq]; ring
      _ = ENNReal.ofReal ((m : ℝ) * (Real.pi / 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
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
  have hperim_nn : 0 ≤ polyPerim P / Real.sqrt 3 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hrt3_pos.le
  calc volume Q
      ≤ volume (K ∪ (⋃ i : Fin m, rect i) ∪ (⋃ i : Fin m, vball i)) := measure_mono hcover
    _ ≤ volume (K ∪ (⋃ i : Fin m, rect i)) + volume (⋃ i : Fin m, vball i) := measure_union_le _ _
    _ ≤ (volume K + volume (⋃ i : Fin m, rect i)) + volume (⋃ i : Fin m, vball i) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal (polyArea P) + ENNReal.ofReal (polyPerim P / Real.sqrt 3)) +
          ENNReal.ofReal ((m : ℝ) * (Real.pi / 3)) :=
        add_le_add (add_le_add (volume_convexHull_le_polyArea_bc P) hrect_vol) hvball_vol
    _ = ENNReal.ofReal (polyArea P + polyPerim P / Real.sqrt 3 + (m : ℝ) * (Real.pi / 3)) := by
        rw [← ENNReal.ofReal_add harea_nn hperim_nn,
          ← ENNReal.ofReal_add (add_nonneg harea_nn hperim_nn) (by positivity)]

private lemma nat_eq_thue_expand_bc (n : ℕ) :
    (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (minDiam n + secondOrderDefect n) ^ 2 := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum : minDiam n + secondOrderDefect n = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    unfold secondOrderDefect; ring
  rw [hsum, Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne', hrt3.ne']

/-- Generic Voronoi summation cancellation for any defect subset `S ⊆ A` carrying excess `ε > 0`. -/
private lemma card_sdiff_nearDegSix_mul_excess_le {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η ε : ℝ} (hε : 0 < ε)
    (hexcess : ∀ p ∈ A \ nearDegSix A η,
      ENNReal.ofReal (Real.sqrt 3 / 2 + ε) ≤ volume (truncatedVoronoiCell A p)) :
    ((A \ nearDegSix A η).card : ℝ) * ε ≤
      (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) * minDiam n := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  have hD_nn : 0 ≤ D := by dsimp [D]; rw [← hA.diam_eq]; exact Metric.diam_nonneg
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  set Q : Set Plane :=
    {x : Plane | ∃ y ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      dist x y < 1 / Real.sqrt 3}
  have hmeas_cell : ∀ p ∈ A, MeasurableSet (truncatedVoronoiCell A p) := fun p _ => by
    have hopen : IsOpen (truncatedVoronoiCell A p) := by
      have heq : truncatedVoronoiCell A p =
          {x : Plane | dist x p < 1 / Real.sqrt 3} ∩
          ⋂ q ∈ A.erase p, {x : Plane | dist x p < dist x q} := by
        ext x; simp [truncatedVoronoiCell]
      rw [heq]
      refine (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter ?_
      exact isOpen_biInter_finset fun q _ =>
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    exact hopen.measurableSet
  have hdisj_cells : Set.PairwiseDisjoint (A : Set Plane) (fun p => truncatedVoronoiCell A p) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 fun x hxp hxq => ?_
    have h1 : dist x p < dist x q := hxp.2 q (Finset.mem_erase.2 ⟨hpq.symm, hq⟩)
    have h2 : dist x q < dist x p := hxq.2 p (Finset.mem_erase.2 ⟨hpq, hp⟩)
    linarith
  have hcells_sub_Q : (⋃ p ∈ A, truncatedVoronoiCell A p) ⊆ Q := by
    intro x hx
    rcases Set.mem_iUnion₂.1 hx with ⟨p, hpA, hxp⟩
    have hpK : p ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane) := by
      rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ hpA
    exact ⟨p, hpK, hxp.1⟩
  have hdiamE : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D := fun x hx y hy => by
    dsimp [D]; rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim_le : polyPerim P ≤ Real.pi * D := polyPerim_le_pi_mul_diam P hD_nn hdiamE
  have harea_le : polyArea P ≤ (Real.pi / 4) * D ^ 2 := by
    have h4 := four_mul_polyArea_le_diam_mul_polyPerim P hD_nn hdiamE
    nlinarith only [h4, hperim_le, hD_nn]
  have hm_le : ((extremePts A).card : ℝ) ≤ Real.pi * D :=
    card_extremePts_le_pi_mul_minDiam hn hA
  have hQ_bound : polyArea P + polyPerim P / Real.sqrt 3 +
      ((extremePts A).card : ℝ) * (Real.pi / 3) ≤
      (Real.pi / 4) * D ^ 2 + (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3) * D := by
    have h1 : polyPerim P / Real.sqrt 3 ≤ (Real.pi / Real.sqrt 3) * D := by
      rw [show (Real.pi / Real.sqrt 3) * D = (Real.pi * D) / Real.sqrt 3 by ring]
      exact div_le_div_of_nonneg_right hperim_le hrt3_pos.le
    have h2 : ((extremePts A).card : ℝ) * (Real.pi / 3) ≤ (Real.pi ^ 2 / 3) * D := by
      have hmul := mul_le_mul_of_nonneg_right hm_le (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      linarith
    linarith
  -- Sum lower bounds over `A = (A \ A6) ⊔ A6`.
  set A6 : Finset Plane := nearDegSix A η
  have hA6_sub : A6 ⊆ A := Finset.filter_subset _ _
  have hcard_part : (A \ A6).card + A6.card = n := by
    rw [Finset.card_sdiff_add_card_eq_card hA6_sub, hA.1.1]
  have hsum_lb : ENNReal.ofReal ((n : ℝ) * (Real.sqrt 3 / 2) + ((A \ A6).card : ℝ) * ε) ≤
      ∑ p ∈ A, volume (truncatedVoronoiCell A p) := by
    have hsplit : A = (A \ A6) ∪ A6 := (Finset.sdiff_union_of_subset hA6_sub).symm
    have hdisj : Disjoint (A \ A6) A6 := Finset.sdiff_disjoint
    calc ENNReal.ofReal ((n : ℝ) * (Real.sqrt 3 / 2) + ((A \ A6).card : ℝ) * ε)
        = ENNReal.ofReal (((A \ A6).card : ℝ) * (Real.sqrt 3 / 2 + ε)) +
            ENNReal.ofReal ((A6.card : ℝ) * (Real.sqrt 3 / 2)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
          congr 1
          have hcast : ((A \ A6).card : ℝ) + (A6.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_part
          linear_combination -(Real.sqrt 3 / 2) * hcast
      _ = (∑ _p ∈ A \ A6, ENNReal.ofReal (Real.sqrt 3 / 2 + ε)) +
            (∑ _p ∈ A6, ENNReal.ofReal (Real.sqrt 3 / 2)) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ (∑ p ∈ A \ A6, volume (truncatedVoronoiCell A p)) +
            (∑ p ∈ A6, volume (truncatedVoronoiCell A p)) :=
          add_le_add
            (Finset.sum_le_sum fun p hp => hexcess p hp)
            (Finset.sum_le_sum fun p hp =>
              sqrt_three_div_two_le_volume_truncatedVoronoiCell hA.1.2 (hA6_sub hp))
      _ = ∑ p ∈ A, volume (truncatedVoronoiCell A p) := by
          rw [← Finset.sum_union hdisj, ← hsplit]
  have hreal_le : (n : ℝ) * (Real.sqrt 3 / 2) + ((A \ A6).card : ℝ) * ε ≤
      (Real.pi / 4) * D ^ 2 + (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3) * D := by
    have henn : ENNReal.ofReal ((n : ℝ) * (Real.sqrt 3 / 2) + ((A \ A6).card : ℝ) * ε) ≤
        ENNReal.ofReal ((Real.pi / 4) * D ^ 2 + (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3) * D) :=
      calc ENNReal.ofReal ((n : ℝ) * (Real.sqrt 3 / 2) + ((A \ A6).card : ℝ) * ε)
          ≤ ∑ p ∈ A, volume (truncatedVoronoiCell A p) := hsum_lb
        _ = volume (⋃ p ∈ A, truncatedVoronoiCell A p) :=
            (measure_biUnion_finset hdisj_cells hmeas_cell).symm
        _ ≤ volume Q := measure_mono hcells_sub_Q
        _ ≤ ENNReal.ofReal (polyArea P + polyPerim P / Real.sqrt 3 +
              ((extremePts A).card : ℝ) * (Real.pi / 3)) :=
            volume_open_thickening_inv_sqrt3_le P
        _ ≤ ENNReal.ofReal ((Real.pi / 4) * D ^ 2 +
              (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3) * D) :=
            ENNReal.ofReal_le_ofReal hQ_bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 henn
  have hn_area : (n : ℝ) * (Real.sqrt 3 / 2) = (Real.pi / 4) * (D + c) ^ 2 := by
    rw [nat_eq_thue_expand_bc n]
    field_simp [hrt3_pos.ne']
    ring
  have hc2_nn : 0 ≤ (Real.pi / 4) * c ^ 2 := by positivity
  nlinarith only [hreal_le, hn_area, hc2_nn]

/-- **Unconditional `O(√n)` Upper Bound on Non-Hexagonal Defect Sites (`η = 1 / 10`, `∀ n ≥ 3`, Zero Additive Constant):** -/
theorem card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤
      92 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n ∧
    ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n := by
  have h1 := card_sdiff_nearDegSix_mul_excess_le hn hA (by norm_num : (0 : ℝ) < 1 / 92)
    (fun p hp => volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth hA.1.2 hp)
  have hsharp : ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤
      92 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n := by
    linarith
  refine ⟨hsharp, ?_⟩
  have hD_nn : 0 ≤ minDiam n := by rw [← hA.diam_eq]; exact Metric.diam_nonneg
  have hc_nn : 0 ≤ secondOrderDefect n := zero_le_secondOrderDefect n
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hdiv_hi : Real.pi / Real.sqrt 3 < (31416 / 10000) / (1732 / 1000) := by
    rw [div_lt_div_iff₀ hrt3_pos (by norm_num)]; nlinarith only [hpi_hi, hrt3_lo, Real.pi_pos]
  have hcoef_lt : 92 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3) < 475 := by
    nlinarith only [hdiv_hi, hpi_hi, Real.pi_pos]
  have hdrop : 92 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 -
        (Real.pi / 2) * secondOrderDefect n) ≤ 475 := by
    nlinarith only [hcoef_lt, hc_nn, Real.pi_pos]
  nlinarith only [hsharp, hdrop, hD_nn]

/-- **Unconditional `O(√n)` Upper Bound on Non-Hexagonal Defect Sites (`η = 1 / 7`, `∀ n ≥ 3`, Zero Additive Constant):** -/
theorem card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤
      36 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n ∧
    ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n := by
  have h1 := card_sdiff_nearDegSix_mul_excess_le hn hA (by norm_num : (0 : ℝ) < 1 / 36)
    (fun p hp => volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh hA.1.2 hp)
  have hsharp : ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤
      36 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n := by
    linarith
  refine ⟨hsharp, ?_⟩
  have hD_nn : 0 ≤ minDiam n := by rw [← hA.diam_eq]; exact Metric.diam_nonneg
  have hc_nn : 0 ≤ secondOrderDefect n := zero_le_secondOrderDefect n
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hdiv_hi : Real.pi / Real.sqrt 3 < (31416 / 10000) / (1732 / 1000) := by
    rw [div_lt_div_iff₀ hrt3_pos (by norm_num)]; nlinarith only [hpi_hi, hrt3_lo, Real.pi_pos]
  have hcoef_lt : 36 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3) < 190 := by
    nlinarith only [hdiv_hi, hpi_hi, Real.pi_pos]
  have hdrop : 36 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 -
        (Real.pi / 2) * secondOrderDefect n) ≤ 190 := by
    nlinarith only [hcoef_lt, hc_nn, Real.pi_pos]
  nlinarith only [hsharp, hdrop, hD_nn]

/-- **Unconditional `1 - O(n^{-1/2})` Bulk Hexagonal Crystallinity (`∀ n ≥ 3`):** -/
theorem card_nearDegSix_ge_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) - 475 * minDiam n ≤ ((nearDegSix A (1 / 10)).card : ℝ) ∧
    (n : ℝ) - 190 * minDiam n ≤ ((nearDegSix A (1 / 7)).card : ℝ) := by
  have h10 : ((A \ nearDegSix A (1 / 10)).card : ℝ) + ((nearDegSix A (1 / 10)).card : ℝ) = (n : ℝ) := by
    have hsub : nearDegSix A (1 / 10) ⊆ A := Finset.filter_subset _ _
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [hA.1.1] at h
    exact_mod_cast h
  have h7 : ((A \ nearDegSix A (1 / 7)).card : ℝ) + ((nearDegSix A (1 / 7)).card : ℝ) = (n : ℝ) := by
    have hsub : nearDegSix A (1 / 7) ⊆ A := Finset.filter_subset _ _
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [hA.1.1] at h
    exact_mod_cast h
  exact ⟨by linarith [(card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser hn hA).2],
         by linarith [(card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser hn hA).2]⟩

/-! ### 5. Chebyshev `(1 - 3η)` Diameter Shrinking & Unconditional Two-Sided `Θ(√n)` Sandwiches -/

private lemma dist_sq_polar_bc {p₀ u v : Plane} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hu : u - p₀ = r₁ • uVec θ₁) (hv : v - p₀ = r₂ • uVec θ₂) :
    dist u v ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
  have hsub : u - v = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by
    calc u - v = (u - p₀) - (v - p₀) := by abel
      _ = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by rw [hu, hv]
  rw [dist_eq_norm, hsub, norm_sq_plane]
  simp only [uVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  have hcos := Real.cos_sub θ₂ θ₁
  linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2 + 2 * r₁ * r₂ * hcos

private lemma exists_radialOrder_bc {E : Finset Plane} {m : ℕ} (hm : 2 ≤ m) (hcard : E.card = m)
    {p₀ : Plane} (hsep : IsSeparated' 1 (E : Set Plane))
    (hr_ge : ∀ v ∈ E, 1 ≤ dist p₀ v) (hr_lt : ∀ v ∈ E, dist p₀ v < 2) :
    ∃ (v : Fin m → Plane) (φ : Fin (m + 1) → ℝ),
      (∀ i, v i ∈ E) ∧ Function.Injective v ∧ (∀ x ∈ E, ∃ i, v i = x) ∧
      StrictMono φ ∧ φ (Fin.last m) = φ 0 + 2 * Real.pi ∧
      ∀ i : Fin m, v i - p₀ = dist p₀ (v i) • uVec (φ i.castSucc) := by
  have hm0 : 0 < m := by omega
  let eE : Fin m ≃ E := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let w0 : Fin m → Plane := fun i => (eE i).1
  let ang0 : Fin m → ℝ := fun i => angle2 (w0 i - p₀)
  have hang_inj : Function.Injective ang0 := by
    intro i j hij
    by_contra hne
    have hwne : w0 i ≠ w0 j := fun h => hne (eE.injective (Subtype.ext h))
    have hd1 : 1 ≤ dist (w0 i) (w0 j) := one_le_dist_of_isSeparated'_bc hsep (eE i).2 (eE j).2 hwne
    have hri : 1 ≤ dist p₀ (w0 i) ∧ dist p₀ (w0 i) < 2 := ⟨hr_ge _ (eE i).2, hr_lt _ (eE i).2⟩
    have hrj : 1 ≤ dist p₀ (w0 j) ∧ dist p₀ (w0 j) < 2 := ⟨hr_ge _ (eE j).2, hr_lt _ (eE j).2⟩
    have hwi : w0 i - p₀ = dist p₀ (w0 i) • uVec (ang0 i) := by
      have h := eq_norm_smul_uVec_angle2 (w0 i - p₀)
      rwa [← dist_eq_norm, dist_comm] at h
    have hwj : w0 j - p₀ = dist p₀ (w0 j) • uVec (ang0 j) := by
      have h := eq_norm_smul_uVec_angle2 (w0 j - p₀)
      rwa [← dist_eq_norm, dist_comm] at h
    have hdsq := dist_sq_polar_bc hwi hwj
    rw [hij, sub_self, Real.cos_zero] at hdsq
    nlinarith only [hd1, hri.1, hri.2, hrj.1, hrj.2, hdsq]
  let σ : Equiv.Perm (Fin m) := Tuple.sort ang0
  let v : Fin m → Plane := fun i => w0 (σ i)
  have hv_mem : ∀ i, v i ∈ E := fun i => (eE (σ i)).2
  have hv_inj : Function.Injective v := fun i j hij =>
    σ.injective (eE.injective (Subtype.ext hij))
  have hv_surj : ∀ x ∈ E, ∃ i, v i = x := fun x hx =>
    ⟨σ.symm (eE.symm ⟨x, hx⟩), by simp [v, w0]⟩
  have hstrict_ang : StrictMono (ang0 ∘ σ) :=
    (Tuple.monotone_sort ang0).strictMono_of_injective (hang_inj.comp σ.injective)
  let φ : Fin (m + 1) → ℝ := fun k =>
    if hk : k.1 < m then ang0 (σ ⟨k.1, hk⟩) else ang0 (σ ⟨0, hm0⟩) + 2 * Real.pi
  have hφ_cast : ∀ i : Fin m, φ i.castSucc = ang0 (σ i) := fun i => by
    simp only [φ, Fin.val_castSucc, i.2, ↓reduceDIte]
  have hφ_last : φ (Fin.last m) = φ 0 + 2 * Real.pi := by
    have h0 : φ 0 = ang0 (σ ⟨0, hm0⟩) := by simpa using hφ_cast ⟨0, hm0⟩
    simp only [φ, Fin.val_last, lt_irrefl, ↓reduceDIte, h0]
  have hφ_strict : StrictMono φ := by
    intro a b hab
    by_cases hb : b.1 < m
    · have ha : a.1 < m := lt_trans hab hb
      simp only [φ, ha, hb, ↓reduceDIte]
      exact hstrict_ang (Fin.mk_lt_mk.2 hab)
    · have ha : a.1 < m := by omega
      simp only [φ, ha, hb, ↓reduceDIte]
      have h1 := angle2_mem_Ioc (w0 (σ ⟨a.1, ha⟩) - p₀)
      have h2 := angle2_mem_Ioc (w0 (σ ⟨0, hm0⟩) - p₀)
      dsimp [ang0]; linarith
  refine ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_last, fun i => ?_⟩
  rw [hφ_cast i]
  have h := eq_norm_smul_uVec_angle2 (v i - p₀)
  rwa [← dist_eq_norm, dist_comm] at h

/-- Exact Chebyshev identity `cos (π - 5β) = cos β * (12 sin²β - 16 sin⁴β - 1)`. -/
private lemma cos_pi_sub_five_mul (β : ℝ) :
    Real.cos (Real.pi - 5 * β) = Real.cos β * (12 * Real.sin β ^ 2 - 16 * Real.sin β ^ 4 - 1) := by
  have hsc := Real.sin_sq_add_cos_sq β
  have hc2 : Real.cos (2 * β) = 1 - 2 * Real.sin β ^ 2 := by
    have h := Real.cos_two_mul β
    linarith
  have h4 : Real.cos (4 * β) = 1 - 8 * Real.sin β ^ 2 * Real.cos β ^ 2 := by
    have h := Real.cos_two_mul (2 * β)
    have hsc2 := Real.sin_sq_add_cos_sq (2 * β)
    have hs2 := Real.sin_two_mul β
    have h2sq : Real.cos (2 * β) ^ 2 = 1 - (2 * Real.sin β * Real.cos β) ^ 2 := by
      rw [← hs2]; linarith
    rw [show 4 * β = 2 * (2 * β) by ring, h, h2sq]; ring
  have hs4 : Real.sin (4 * β) = 4 * Real.sin β * Real.cos β * (1 - 2 * Real.sin β ^ 2) := by
    rw [show 4 * β = 2 * (2 * β) by ring, Real.sin_two_mul, Real.sin_two_mul, hc2]; ring
  rw [Real.cos_pi_sub, show 5 * β = 4 * β + β by ring, Real.cos_add, h4, hs4]
  linear_combination 8 * Real.cos β * Real.sin β ^ 2 * hsc

/-- For every `p ∈ nearDegSix A η` (`0 ≤ η ≤ 1 / 7`) and every unit vector `u` (`‖u‖ = 1`),
some `(1 + η)`-near neighbor `q ∈ A` projects at least `(√3 / 2) * (1 - 3η)` along `u`. -/
private lemma exists_nearNeighbor_inner_ge_chebyshev {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p : Plane} (hp : p ∈ nearDegSix A η) {u : Plane} (hu : ‖u‖ = 1) :
    ∃ q ∈ A, (Real.sqrt 3 / 2) * (1 - 3 * η) ≤ inner ℝ (q - p) u := by
  rcases Finset.mem_filter.1 hp with ⟨hpA, hdeg6⟩
  set E : Finset Plane := nearNeighbors A η p
  have hE_sub : E ⊆ A := Finset.filter_subset _ _
  have hsepE : IsSeparated' 1 (E : Set Plane) := hsep.mono (Finset.coe_subset.2 hE_sub)
  have hr_ge : ∀ v ∈ E, 1 ≤ dist p v := fun v hv => by
    rcases Finset.mem_filter.1 hv with ⟨hvA, hvp, _⟩
    exact one_le_dist_of_isSeparated'_bc hsep hpA hvA hvp.symm
  have hr_le : ∀ v ∈ E, dist p v ≤ 1 + η := fun v hv => (Finset.mem_filter.1 hv).2.2
  have hr_lt2 : ∀ v ∈ E, dist p v < 2 := fun v hv => by linarith [hr_le v hv]
  obtain ⟨v, φ, hv_mem, hv_inj, _, hφ_strict, hφ_last, hpolar⟩ :=
    exists_radialOrder_bc (by omega : 2 ≤ 6) hdeg6 hsepE hr_ge hr_lt2
  set s : ℝ := 1 / (2 * (1 + η))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le_half : s ≤ 1 / 2 := by
    dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set β : ℝ := Real.arcsin s
  have hsin_β : Real.sin β = s := Real.sin_arcsin (by linarith) (by linarith)
  have hβ_pos : 0 < β := Real.arcsin_pos.2 hs_pos
  have hβ_le6 : β ≤ Real.pi / 6 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
      (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2), Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin hs_le_half
  have hcos_β_ge : Real.sqrt 3 / 2 ≤ Real.cos β := by
    have hcos_nn : 0 ≤ Real.cos β :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ Real.cos β ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq β
      rw [hsin_β] at hsc
      rw [div_pow, hrt3_sq]
      nlinarith only [hsc, hs_pos, hs_le_half]
    nlinarith only [hsq, hcos_nn, hrt3_pos]
  have hcos_2β : Real.cos (2 * β) = 1 - 1 / (2 * (1 + η) ^ 2) := by
    have hc2 : Real.cos (2 * β) = 1 - 2 * Real.sin β ^ 2 := by
      have h := Real.cos_two_mul β
      have hsc := Real.sin_sq_add_cos_sq β
      linarith
    rw [hc2, hsin_β]
    dsimp [s]; field_simp [(show 0 < 1 + η by linarith).ne']
  -- Every adjacent gap satisfies `2 β ≤ φ i.succ - φ i.castSucc`.
  have hgap_ge : ∀ i : Fin 6, 2 * β ≤ φ i.succ - φ i.castSucc := by
    intro i
    let j : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    have hij : i ≠ j := by intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega
    have hv_ne : v i ≠ v j := fun heq => hij (hv_inj heq)
    have hd1 : 1 ≤ dist (v i) (v j) := one_le_dist_of_isSeparated'_bc hsepE (hv_mem i) (hv_mem j) hv_ne
    have hpol_j : v j - p = dist p (v j) • uVec (φ i.succ) := by
      by_cases hlast : i.1 + 1 < 6
      · have hj_eq : j.castSucc = i.succ := Fin.ext (by dsimp [j]; simp [Nat.mod_eq_of_lt hlast])
        rw [← hj_eq]; exact hpolar j
      · have hi5 : i.1 + 1 = 6 := by omega
        have hj0 : j.castSucc = 0 := Fin.ext (by dsimp [j]; simp [hi5])
        have hsucc : i.succ = Fin.last 6 := Fin.ext (by simpa [Fin.val_succ, Fin.val_last] using hi5)
        rw [hsucc, hφ_last]
        have hu2 : uVec (φ 0 + 2 * Real.pi) = uVec (φ 0) := by
          have := uVec_add_int_two_pi_bc (φ 0) 1; simpa using this
        rw [hu2, ← hj0]; exact hpolar j
    have hdsq := dist_sq_polar_bc (hpolar i) hpol_j
    have hcos_le : Real.cos (φ i.succ - φ i.castSucc) ≤ Real.cos (2 * β) := by
      rw [hcos_2β]
      exact cos_le_one_sub_inv_two_sq_bc (hr_ge _ (hv_mem i)) (hr_le _ (hv_mem i))
        (hr_ge _ (hv_mem j)) (hr_le _ (hv_mem j)) (by linarith) (by nlinarith only [hd1, hdsq])
    by_contra hlt
    push Not at hlt
    have hpos_d : 0 < φ i.succ - φ i.castSucc := sub_pos.2 (hφ_strict (Fin.castSucc_lt_succ (i := i)))
    have hcos_gt : Real.cos (2 * β) < Real.cos (φ i.succ - φ i.castSucc) :=
      Real.strictAntiOn_cos ⟨hpos_d.le, by linarith [hβ_le6, Real.pi_pos]⟩
        ⟨by linarith, by linarith [hβ_le6, Real.pi_pos]⟩ hlt
    linarith
  -- Upper bound on every gap: `φ i.succ - φ i.castSucc ≤ 2 * (π - 5 β)`.
  have hsum_gaps : ∑ i : Fin 6, (φ i.succ - φ i.castSucc) = 2 * Real.pi := by
    have h : ∑ i : Fin 6, (φ i.succ - φ i.castSucc) = φ 6 - φ 0 := by
      simp [Fin.sum_univ_six]; ring
    rw [h, show (6 : Fin 7) = Fin.last 6 by rfl, hφ_last]; ring
  have hgap_le : ∀ i : Fin 6, φ i.succ - φ i.castSucc ≤ 2 * (Real.pi - 5 * β) := by
    intro i
    have hrest : ∑ j ∈ Finset.univ.erase i, (2 * β) ≤
        ∑ j ∈ Finset.univ.erase i, (φ j.succ - φ j.castSucc) :=
      Finset.sum_le_sum fun j _ => hgap_ge j
    have hcard_er : (Finset.univ.erase i : Finset (Fin 6)).card = 5 := by simp
    rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hrest
    push_cast at hrest
    have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin 6 => φ j.succ - φ j.castSucc)
      (Finset.mem_univ i)
    rw [hsum_gaps] at hadd
    linarith
  -- Chebyshev polynomial lower bound: `Real.cos (π - 5 β) ≥ (√3 / 2) * (1 - 3 η)`.
  have hcheb : (Real.sqrt 3 / 2) * (1 - 3 * η) ≤ Real.cos (Real.pi - 5 * β) := by
    rw [cos_pi_sub_five_mul, hsin_β]
    have hpoly : 1 - 3 * η ≤ 12 * s ^ 2 - 16 * s ^ 4 - 1 := by
      have h1η : 0 < 1 + η := by linarith
      have h1η4 : 0 < (1 + η) ^ 4 := by positivity
      have hid : (1 + η) ^ 4 * ((12 * s ^ 2 - 16 * s ^ 4 - 1) - (1 - 3 * η)) =
          η + 3 * η ^ 2 + 10 * η ^ 3 + 10 * η ^ 4 + 3 * η ^ 5 := by
        dsimp [s]; field_simp [h1η.ne']; ring
      have hnn : 0 ≤ η + 3 * η ^ 2 + 10 * η ^ 3 + 10 * η ^ 4 + 3 * η ^ 5 := by positivity
      nlinarith only [hid, hnn, h1η4]
    have h13_pos : 0 < 1 - 3 * η := by linarith
    have hrt3_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
    nlinarith only [hcos_β_ge, hpoly, h13_pos, hrt3_nn]
  have hlb_nn : 0 ≤ (Real.sqrt 3 / 2) * (1 - 3 * η) := by
    have : 0 ≤ 1 - 3 * η := by linarith
    positivity
  -- Express `u = uVec θ` with `θ ∈ [φ 0, φ (Fin.last 6)]` and pick the closer endpoint.
  set θ₀ : ℝ := angle2 u
  have hu_eq : u = uVec θ₀ := by
    have h := eq_norm_smul_uVec_angle2 u
    rwa [hu, one_smul] at h
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := Int.floor ((θ₀ - φ 0) / (2 * Real.pi))
  set θ : ℝ := θ₀ + (-k : ℤ) * (2 * Real.pi)
  have hu_θ : u = uVec θ := by
    rw [hu_eq]
    exact (uVec_add_int_two_pi_bc θ₀ (-k)).symm
  have hθ_lo : φ 0 ≤ θ := by
    have hfl : (k : ℝ) ≤ (θ₀ - φ 0) / (2 * Real.pi) := Int.floor_le _
    rw [le_div_iff₀ h2pi] at hfl
    dsimp only [θ]; push_cast; linarith
  have hθ_hi : θ ≤ φ (Fin.last 6) := by
    have hfl : (θ₀ - φ 0) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2pi] at hfl
    rw [hφ_last]
    dsimp only [θ]; push_cast; linarith
  have hex_i : ∃ i : Fin 6, φ i.castSucc ≤ θ ∧ θ ≤ φ i.succ := by
    by_cases h1 : θ ≤ φ 1
    · exact ⟨0, hθ_lo, h1⟩
    · by_cases h2 : θ ≤ φ 2
      · exact ⟨1, le_of_not_ge h1, h2⟩
      · by_cases h3 : θ ≤ φ 3
        · exact ⟨2, le_of_not_ge h2, h3⟩
        · by_cases h4 : θ ≤ φ 4
          · exact ⟨3, le_of_not_ge h3, h4⟩
          · by_cases h5 : θ ≤ φ 5
            · exact ⟨4, le_of_not_ge h4, h5⟩
            · exact ⟨5, le_of_not_ge h5, hθ_hi⟩
  rcases hex_i with ⟨i, hlo, hhi⟩
  have hcos_of_close : ∀ {j : Fin 6} {ψ : ℝ}, uVec ψ = u →
      |ψ - φ j.castSucc| ≤ Real.pi - 5 * β →
      (Real.sqrt 3 / 2) * (1 - 3 * η) ≤ inner ℝ (v j - p) u := by
    intro j ψ hψ hclose
    rw [hpolar j, ← hψ, real_inner_smul_left, inner_uVec_uVec_bc]
    have hcos_ge : Real.cos (Real.pi - 5 * β) ≤ Real.cos (φ j.castSucc - ψ) := by
      rw [show φ j.castSucc - ψ = -(ψ - φ j.castSucc) by ring, Real.cos_neg,
        ← Real.cos_abs (ψ - φ j.castSucc)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith [hclose, hβ_pos]⟩
        ⟨by linarith [hβ_le6, Real.pi_pos], by linarith [hβ_pos]⟩ hclose
    have hcos_ge' : (Real.sqrt 3 / 2) * (1 - 3 * η) ≤ Real.cos (φ j.castSucc - ψ) :=
      hcheb.trans hcos_ge
    nlinarith only [hr_ge _ (hv_mem j), hcos_ge', hlb_nn]
  by_cases hleft : θ - φ i.castSucc ≤ φ i.succ - θ
  · refine ⟨v i, hE_sub (hv_mem i), hcos_of_close hu_θ.symm ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith [hgap_le i]
  · push Not at hleft
    have hclose_r : φ i.succ - θ ≤ Real.pi - 5 * β := by linarith [hgap_le i]
    let j : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    refine ⟨v j, hE_sub (hv_mem j), ?_⟩
    by_cases hlast : i.1 + 1 < 6
    · have hj_eq : j.castSucc = i.succ := Fin.ext (by dsimp [j]; simp [Nat.mod_eq_of_lt hlast])
      refine hcos_of_close hu_θ.symm ?_
      rw [hj_eq, abs_le]; constructor <;> linarith
    · have hi5 : i.1 + 1 = 6 := by omega
      have hsucc : i.succ = Fin.last 6 := Fin.ext (by simpa [Fin.val_succ, Fin.val_last] using hi5)
      have hj0 : j.castSucc = 0 := Fin.ext (by dsimp [j]; simp [hi5])
      have hψ : uVec (θ + (-1 : ℤ) * (2 * Real.pi)) = u := by
        rw [uVec_add_int_two_pi_bc, ← hu_θ]
      refine hcos_of_close hψ ?_
      rw [hj0, abs_le]
      rw [hsucc, hφ_last] at hhi hclose_r
      push_cast; constructor <;> linarith

/-- **Sharpened Chebyshev `(1 - 3η)` Diameter Shrinking (`0 ≤ η ≤ 1 / 7`):** -/
theorem dist_nearDegSix_le_sub_sqrt_three_mul_one_sub_three_mul {A : Finset Plane} {D η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p₁ p₂ : Plane} (hp₁ : p₁ ∈ nearDegSix A η) (hp₂ : p₂ ∈ nearDegSix A η) :
    dist p₁ p₂ ≤ D - Real.sqrt 3 * (1 - 3 * η) := by
  by_cases heq : p₁ = p₂
  · subst heq
    rw [dist_self]
    let u : Plane := !₂[(1 : ℝ), 0]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [u]
      nlinarith only [hsq, norm_nonneg u]
    have hneg_u : ‖-u‖ = 1 := by rw [norm_neg, hu]
    obtain ⟨q₁, hq₁A, hproj₁⟩ := exists_nearNeighbor_inner_ge_chebyshev hsep hη0 hη hp₁ hu
    obtain ⟨q₂, hq₂A, hproj₂⟩ := exists_nearNeighbor_inner_ge_chebyshev hsep hη0 hη hp₁ hneg_u
    have hproj_diff : Real.sqrt 3 * (1 - 3 * η) ≤ inner ℝ (q₁ - q₂) u := by
      have hsub : q₁ - q₂ = (q₁ - p₁) - (q₂ - p₁) := by abel
      rw [hsub, inner_sub_left]
      rw [inner_neg_right] at hproj₂
      linarith
    have hcs : inner ℝ (q₁ - q₂) u ≤ dist q₁ q₂ := by
      have h := real_inner_le_norm (q₁ - q₂) u
      rwa [hu, mul_one, ← dist_eq_norm] at h
    have hd := hdiam q₁ hq₁A q₂ hq₂A
    linarith
  · have hpos : 0 < dist p₁ p₂ := dist_pos.2 heq
    set u : Plane := (dist p₁ p₂)⁻¹ • (p₁ - p₂)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← dist_eq_norm,
        inv_mul_cancel₀ hpos.ne']
    have hneg_u : ‖-u‖ = 1 := by rw [norm_neg, hu]
    obtain ⟨q₁, hq₁A, hproj₁⟩ := exists_nearNeighbor_inner_ge_chebyshev hsep hη0 hη hp₁ hu
    obtain ⟨q₂, hq₂A, hproj₂⟩ := exists_nearNeighbor_inner_ge_chebyshev hsep hη0 hη hp₂ hneg_u
    have hmid : inner ℝ (p₁ - p₂) u = dist p₁ p₂ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      field_simp [hpos.ne']
    have hproj_diff : dist p₁ p₂ + Real.sqrt 3 * (1 - 3 * η) ≤ inner ℝ (q₁ - q₂) u := by
      have hsub : q₁ - q₂ = (q₁ - p₁) + (p₁ - p₂) - (q₂ - p₂) := by abel
      rw [hsub, inner_sub_left, inner_add_left, hmid]
      rw [inner_neg_right] at hproj₂
      linarith
    have hcs : inner ℝ (q₁ - q₂) u ≤ dist q₁ q₂ := by
      have h := real_inner_le_norm (q₁ - q₂) u
      rwa [hu, mul_one, ← dist_eq_norm] at h
    have hd := hdiam q₁ hq₁A q₂ hq₂A
    linarith

/-- **Sharpened Unconditional Lower Bound on Non-Hexagonal Defect Sites (`0 ≤ η ≤ 1 / 7`, `∀ n ≥ 3`):** -/
theorem card_sdiff_nearDegSix_ge_sharp_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    (Real.pi / 2 - 3 * Real.pi * η + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A η).card : ℝ) := by
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  set s : ℝ := Real.sqrt 3 * (1 - 3 * η)
  set A6 : Finset Plane := nearDegSix A η
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD_nn : 0 ≤ D := by dsimp [D]; rw [← hA.diam_eq]; exact Metric.diam_nonneg
  have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := nat_eq_thue_expand_bc n
  have hdiamA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy => by
    dsimp [D]; rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hdiam6 : ∀ x ∈ A6, ∀ y ∈ A6, dist x y ≤ D - s := fun x hx y hy =>
    dist_nearDegSix_le_sub_sqrt_three_mul_one_sub_three_mul hA.1.2 hdiamA hη0 hη hx hy
  have hA6_le : (A6.card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 - 3 * Real.pi * η + (Real.pi / Real.sqrt 3) * c) * D + 1 := by
    by_cases hD : s ≤ D
    · have hsep6 : IsSeparated' 1 (A6 : Set Plane) :=
        hA.1.2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
      have holer := card_le_sharp_oler_of_diam_le (sub_nonneg.2 hD) hsep6 hdiam6
      have hres : ((n : ℝ) - (Real.pi / 2 - 3 * Real.pi * η + (Real.pi / Real.sqrt 3) * c) * D + 1) -
          ((Real.pi / (2 * Real.sqrt 3)) * (D - s) ^ 2 + (Real.pi / 2) * (D - s) + 1) =
          (Real.pi / (2 * Real.sqrt 3)) * (c ^ 2 + s * (Real.sqrt 3 - s)) := by
        rw [hn_eq]; dsimp only [s]; field_simp [hrt3.ne']; nlinarith only [hrt3_sq]
      have hs_pos : 0 < s := by
        dsimp [s]; exact mul_pos hrt3 (by linarith)
      have hs_le : s ≤ Real.sqrt 3 := by dsimp [s]; nlinarith only [hrt3, hη0]
      have hnonneg : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * (c ^ 2 + s * (Real.sqrt 3 - s)) := by
        have h1 : 0 ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
        have h2 : 0 ≤ c ^ 2 + s * (Real.sqrt 3 - s) := by
          have := mul_nonneg hs_pos.le (sub_nonneg.2 hs_le)
          linarith [sq_nonneg c]
        exact mul_nonneg h1 h2
      linarith
    · push Not at hD
      have hA6_empty : A6 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hle := hdiam6 x hx x hx
        rw [dist_self] at hle
        linarith
      rw [hA6_empty, Finset.card_empty, Nat.cast_zero]
      have hsq_id : (n : ℝ) - (Real.pi / 2 - 3 * Real.pi * η + (Real.pi / Real.sqrt 3) * c) * D + 1 =
          (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3 / 2) ^ 2 +
          (1 - Real.pi * Real.sqrt 3 / 8) +
          (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 +
          3 * Real.pi * η * D := by
        rw [hn_eq]; field_simp [hrt3.ne']; nlinarith only [hrt3_sq]
      have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
      have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith only [hrt3_sq, hrt3]
      have hconst : 0 < 1 - Real.pi * Real.sqrt 3 / 8 := by
        nlinarith only [hpi_lt, hrt3_lt, hpi, hrt3]
      have ht1 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3 / 2) ^ 2 := by positivity
      have ht2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
      have ht3 : 0 ≤ 3 * Real.pi * η * D := by positivity
      linarith
  have hcast : ((A \ A6).card : ℝ) + (A6.card : ℝ) = (n : ℝ) := by
    have hsub : A6 ⊆ A := Finset.filter_subset _ _
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [hA.1.1] at h
    exact_mod_cast h
  linarith

/-- **Unconditional Two-Sided `Θ(√n)` Non-Hexagonal Defect Sandwiches (`∀ n ≥ 3`):** -/
theorem card_sdiff_nearDegSix_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ∧
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n) ∧
    ((Real.pi / 14 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ∧
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n) := by
  have hlb10 := card_sdiff_nearDegSix_ge_sharp_of_isMinimiser hn hA
    (η := 1 / 10) (by norm_num) (by norm_num)
  have hlb7 := card_sdiff_nearDegSix_ge_sharp_of_isMinimiser hn hA
    (η := 1 / 7) (by norm_num) (by norm_num)
  have hub10 := (card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser hn hA).2
  have hub7 := (card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser hn hA).2
  refine ⟨⟨?_, hub10⟩, ⟨?_, hub7⟩⟩
  · have hsimp : Real.pi / 2 - 3 * Real.pi * (1 / 10 : ℝ) = Real.pi / 5 := by ring
    rwa [hsimp] at hlb10
  · have hsimp : Real.pi / 2 - 3 * Real.pi * (1 / 7 : ℝ) = Real.pi / 14 := by ring
    rwa [hsimp] at hlb7

private lemma mem_nearUnitEdges_iff_bc {A : Finset Plane} {η : ℝ} {p q : Plane} :
    s(p, q) ∈ nearUnitEdges A η ↔ p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q ≤ 1 + η := by
  unfold nearUnitEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hd⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hab, hd⟩
    · exact ⟨hb, ha, hab.symm, by rwa [dist_comm]⟩
  · rintro ⟨hp, hq, hpq, hd⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq, hd⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma two_mul_card_nearUnitEdges_eq_sum_deg_bc (A : Finset Plane) (η : ℝ) :
    2 * (nearUnitEdges A η).card = ∑ p ∈ A, (nearNeighbors A η p).card := by
  set D_in : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ≤ 1 + η)
  have hD_card : D_in.card = ∑ p ∈ A, (nearNeighbors A η p).card := by
    have hbij : D_in.card = ∑ p ∈ A, (D_in.filter (fun e => e.1 = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [D_in, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro h; exact ⟨a, h.1.1, h, rfl⟩
        · rintro ⟨p, _, h, _⟩; exact h
      · intro p _ q _ hpq
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e hep heq
        exact hpq ((Finset.mem_filter.1 hep).2.symm.trans (Finset.mem_filter.1 heq).2)
    rw [hbij]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ he
      rcases Finset.mem_filter.1 he with ⟨heD, rfl⟩
      rcases Finset.mem_filter.1 heD with ⟨hab, hne, hd⟩
      exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 hab).2, hne.symm, hd⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hbe
      have ha₁ := (Finset.mem_filter.1 h₁).2
      have ha₂ := (Finset.mem_filter.1 h₂).2
      exact Prod.ext (ha₁.trans ha₂.symm) hbe
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hqA, hqp, hd⟩
      refine ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp, hqA⟩, hqp.symm, hd⟩, rfl⟩, rfl⟩
  have hfiber : D_in.card = 2 * (nearUnitEdges A η).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := D_in) (t := nearUnitEdges A η)
      (f := fun e : Plane × Plane => s(e.1, e.2)) (fun e he => Finset.mem_image_of_mem _ he)
    rw [hmap]
    have hconst : ∀ e ∈ nearUnitEdges A η,
        ({x ∈ D_in | s(x.1, x.2) = e} : Finset (Plane × Plane)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        rcases mem_nearUnitEdges_iff_bc.1 he with ⟨hpA, hqA, hpq, hd⟩
        have heq_set : ({x ∈ D_in | s(x.1, x.2) = s(p, q)} : Finset (Plane × Plane)) =
            {(p, q), (q, p)} := by
          ext ⟨a, b⟩
          simp only [D_in, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hpA, hqA⟩, hpq, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hqA, hpA⟩, hpq.symm, by rwa [dist_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq_set, Finset.card_pair]
        intro hswap
        exact hpq (Prod.mk.inj hswap).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Unconditional Two-Sided `3 n - Θ(√n)` Micro-Gap-Immune Harborth Edge Sandwich (`∀ n ≥ 3`):** -/
theorem card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * (n : ℝ) - 1425 * minDiam n ≤ ((nearUnitEdges A (1 / 10)).card : ℝ) ∧
    ((nearUnitEdges A (1 / 10)).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
        (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := by
  have hhand := two_mul_card_nearUnitEdges_eq_sum_deg_bc A (1 / 10)
  constructor
  · -- Lower bound: `2 |E| = ∑ deg ≥ 6 |A_{6,1/10}|` ⇒ `|E| ≥ 3 |A_{6,1/10}| ≥ 3n - 1425 D`.
    have hge : 6 * (nearDegSix A (1 / 10)).card ≤ ∑ p ∈ A, (nearNeighbors A (1 / 10) p).card := by
      have hsub : nearDegSix A (1 / 10) ⊆ A := Finset.filter_subset _ _
      calc 6 * (nearDegSix A (1 / 10)).card
          = ∑ _p ∈ nearDegSix A (1 / 10), 6 := by simp [mul_comm]
        _ = ∑ p ∈ nearDegSix A (1 / 10), (nearNeighbors A (1 / 10) p).card :=
            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2.symm
        _ ≤ ∑ p ∈ A, (nearNeighbors A (1 / 10) p).card :=
            Finset.sum_le_sum_of_subset hsub
    have h3 : 3 * (nearDegSix A (1 / 10)).card ≤ (nearUnitEdges A (1 / 10)).card := by omega
    have h3R : 3 * ((nearDegSix A (1 / 10)).card : ℝ) ≤ ((nearUnitEdges A (1 / 10)).card : ℝ) := by
      exact_mod_cast h3
    have hbulk := (card_nearDegSix_ge_sub_diam_of_isMinimiser hn hA).1
    linarith
  · -- Upper bound: `2 |E| + |A \ A_{6,1/10}| + |A_{≤4,1/10}| ≤ 6 n`.
    have hdeg_le : ∀ p ∈ A, (nearNeighbors A (1 / 10) p).card ≤ 6 := fun p hp =>
      card_nearNeighbors_le_six hA.1.2 (by norm_num) (by norm_num) hp
    have hsum_le : ∑ p ∈ A, (nearNeighbors A (1 / 10) p).card +
        (A \ nearDegSix A (1 / 10)).card + (nearDegLeFour A (1 / 10)).card ≤ 6 * n := by
      have h1 : (A \ nearDegSix A (1 / 10)).card =
          ∑ p ∈ A, if (nearNeighbors A (1 / 10) p).card ≠ 6 then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext p
        simp only [nearDegSix, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      have h2 : (nearDegLeFour A (1 / 10)).card =
          ∑ p ∈ A, if (nearNeighbors A (1 / 10) p).card ≤ 4 then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]; rfl
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ p ∈ A, ((nearNeighbors A (1 / 10) p).card +
              (if (nearNeighbors A (1 / 10) p).card ≠ 6 then 1 else 0) +
              (if (nearNeighbors A (1 / 10) p).card ≤ 4 then 1 else 0))
          ≤ ∑ _p ∈ A, 6 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hd := hdeg_le p hp
            split_ifs <;> omega
        _ = 6 * n := by simp [hA.1.1, mul_comm]
    have hnat : 2 * (nearUnitEdges A (1 / 10)).card +
        (A \ nearDegSix A (1 / 10)).card + (nearDegLeFour A (1 / 10)).card ≤ 6 * n := by
      omega
    have hR : 2 * ((nearUnitEdges A (1 / 10)).card : ℝ) +
        ((A \ nearDegSix A (1 / 10)).card : ℝ) + ((nearDegLeFour A (1 / 10)).card : ℝ) ≤
        6 * (n : ℝ) := by
      exact_mod_cast hnat
    have hlb6 := (card_sdiff_nearDegSix_sandwich_of_isMinimiser hn hA).1.1
    have hlb4 := card_nearDegLeFour_ge_of_isMinimiser hn hA (η := 1 / 10) (by norm_num) (by norm_num)
    have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcoef_eq :
        (Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) +
        Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
          (4 / Real.sqrt 3) * (1 / 10 : ℝ)) =
        2 * ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
          (Real.pi / Real.sqrt 3) * secondOrderDefect n) := by
      field_simp [hrt3.ne']
      nlinarith only [hrt3_sq]
    have hsum_gt :
        2 * ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
          (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 2 <
        ((A \ nearDegSix A (1 / 10)).card : ℝ) + ((nearDegLeFour A (1 / 10)).card : ℝ) := by
      have hcomb : ((Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) +
          Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
            (4 / Real.sqrt 3) * (1 / 10 : ℝ))) * minDiam n - 2 <
          ((A \ nearDegSix A (1 / 10)).card : ℝ) + ((nearDegLeFour A (1 / 10)).card : ℝ) := by
        linarith
      rwa [hcoef_eq] at hcomb
    linarith

end Erdos103
