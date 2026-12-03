module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.Bridge
public import Erdos103.Lattice
public import Erdos103.DefectBridge
public import Erdos103.UnifiedCaging
public import Erdos103.VoronoiPacking
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Erdős Problem 103 — Sharp Convex-Hull, Diameter-Cable, and `n^{1/5}` Lattice-Defect Scaling

Self-contained `sorry`-free formalization (zero `BoxBM`, zero 2D `volume` bridge) establishing:

1. **Unconditional Nonnegative Second-Order Defect (`zero_le_secondOrderDefect`):**
   Direct corollary of `Bridge.pi_div_four_mul_minDiam_sq_le` (classical lattice averaging,
   Thue 1892, 1910):
   `minDiam n ≤ √((2√3 / π) * n)` for every `n : ℕ`.
2. **Exact 1D Support-Function & Width Decomposition (`WidthPartition` / `exists_widthPartition`):**
   Using the classical support-function / Wirtinger method (Hurwitz 1902; Bonnesen–Fenchel 1934;
   Schneider 2014) on the folded `π`-periodic edge-angle partition of any `P : CyclicPoly E m`
   (`m ≥ 3`, diameter `≤ D`), we prove:
   - `polyPerim_le_pi_mul_diam`: `polyPerim P ≤ π * D` (Barbier 1860; 5-line corollary of `CyclicPoly.perim_le`).
   - `polyArea_le_reinhardt_even`: `polyArea P ≤ (m / 4) * sin (π / m) * D^2` — holds unconditionally
     for **all** `m ≥ 3` (odd and even alike). The inequality itself is classical via central
     symmetrization `(P - P) / 2` (at most `2m` vertices inscribed in a disk of radius `D / 2`;
     cf. Reinhardt 1922, Bonnesen–Fenchel 1934, Sas 1939, Dowker 1944, Schneider 2014); here it is
     proved via a folded 1D width-partition Sturm/Wirtinger argument avoiding 2D volume,
     implying `polyArea P ≤ (π / 4 - π^3 / (32 * m^2)) * D^2`.
   - Exported `WidthPartition` infrastructure reused directly by `Erdos103/LatticeSecondOrder.lean`.
3. **Unconditional Hull-Vertex & Conditional Cable Scaling:**
   - `diam_le_three_mul_card_extremePts_sq`: for every `n ≥ 3` and every `n`-minimiser `A`,
     `Metric.diam A ≤ 3 * (extremePts A).card ^ 2`, and `card_extremePts_fourth_power_ge`:
     `(n : ℝ) ≤ 36 * (extremePts A).card ^ 4` (optimal `Ω(n^{1/4})` scaling).
   - `card_diamEdges_ge_half_extremePts`: for every `n ≥ 4`, if `h n < ⊤`, every `n`-minimiser `A`
     satisfies `(extremePts A).card ≤ 2 * (diamEdges A).card` (`Ω(n^{1/4})` active diameter cables).
4. **Sharp `DefectBridge` Upgrade (`∀ m ≥ 5`):**
   - `eventually_a2_defect_gt_pow_five` and `eventually_lattice_defect_gt_pow_five`:
     upgrades `DefectBridge.lean` from `m ≥ 9` (`s > n^{1/9}`) to the sharp integer threshold
     `m ≥ 5` (`s > n^{1/5}`) for every unit-separated planar lattice `Λ`.
-/

open scoped BigOperators Real ENNReal Classical
open MeasureTheory Set Filter
open Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

@[expose] public section

namespace Erdos103

/-- Elementary finite telescoping sum on `Fin (n + 1)`. -/
private lemma fin_sum_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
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

/-- Splitting a sum over `Fin (2 * r)` into its first `r` and last `r` terms. -/
private lemma fin_sum_two_mul {r : ℕ} (f : Fin (2 * r) → ℝ) :
    ∑ k : Fin (2 * r), f k =
      (∑ k : Fin r, f ⟨k.1, by omega⟩) + (∑ k : Fin r, f ⟨r + k.1, by omega⟩) := by
  have h2r : 2 * r = r + r := two_mul r
  have h1 : ∑ k : Fin (2 * r), f k = ∑ k : Fin (r + r), f ⟨k.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr h2r) _ _ fun k => by rfl
  rw [h1, Fin.sum_univ_add]
  rfl

/-- Concavity of `Real.sin` on `[0, π]`, proved in 5 lines from `concaveOn_of_deriv2_nonpos`. -/
private lemma concaveOn_sin_Icc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn ?_ ?_
  · have hd : deriv Real.sin = Real.cos := by ext x; exact (Real.hasDerivAt_sin x).deriv
    rw [hd]; exact Real.differentiable_cos.differentiableOn
  · intro x hx
    have h1 : deriv Real.sin = Real.cos := by ext y; exact (Real.hasDerivAt_sin y).deriv
    have h2 : deriv Real.cos = fun y => -Real.sin y := by ext y; exact (Real.hasDerivAt_cos y).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1, h2]
    have hmem : x ∈ Set.Icc 0 Real.pi := interior_subset hx
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2]

/-! ### 0. Second-Order Defect, Perimeter Bound, Non-Collinearity, & Extreme-Point Bridge -/

/-- The second-order diameter defect `c_n := √((2√3 / π) * n) - minDiam n`. -/
noncomputable def secondOrderDefect (n : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n

/-- Classical Thue / `A₂`-averaging upper bound `minDiam n ≤ √((2√3 / π) * n)` for all `n`. -/
theorem minDiam_le_thue (n : ℕ) :
    minDiam n ≤ Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
  have hbm := pi_div_four_mul_minDiam_sq_le n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : minDiam n ^ 2 ≤ (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by
    have hmul : Real.pi * minDiam n ^ 2 ≤ 2 * Real.sqrt 3 * (n : ℝ) := by linarith
    calc minDiam n ^ 2
        = (Real.pi * minDiam n ^ 2) / Real.pi := by field_simp [hpi.ne']
      _ ≤ (2 * Real.sqrt 3 * (n : ℝ)) / Real.pi := div_le_div_of_nonneg_right hmul hpi.le
      _ = (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by ring
  calc minDiam n
      ≤ Real.sqrt (minDiam n ^ 2) := Real.le_sqrt_of_sq_le (le_refl _)
    _ ≤ Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := Real.sqrt_le_sqrt hsq

/-- Unconditional nonnegativity `0 ≤ c_n` for every `n : ℕ`. -/
theorem zero_le_secondOrderDefect (n : ℕ) : 0 ≤ secondOrderDefect n :=
  sub_nonneg.2 (minDiam_le_thue n)

/-- Classical Barbier/Cauchy perimeter bound `polyPerim P ≤ π * D`, proved in 5 lines from
`BezdekFodor8.CyclicPoly.perim_le` and `Real.sin_le`. -/
theorem polyPerim_le_pi_mul_diam {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    polyPerim P ≤ Real.pi * D := by
  have hm : 3 ≤ m := P.hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 := P.perim_le D hD hdiam
  have hsin : Real.sin (Real.pi / (2 * (m : ℝ))) ≤ Real.pi / (2 * (m : ℝ)) :=
    Real.sin_le (by positivity)
  have h2 : 2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ))) ≤
      2 * (m : ℝ) * D * (Real.pi / (2 * (m : ℝ))) :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  have h3 : 2 * (m : ℝ) * D * (Real.pi / (2 * (m : ℝ))) = Real.pi * D := by
    field_simp [hm_pos.ne']
  exact h1.trans (h2.trans_eq h3)

/-- Every `n`-point diameter minimiser for `n ≥ 3` is non-collinear (extends `Release.not_collinear_of_isMinimiser`
from `n ≥ 4` to the sharp `n ≥ 3`). -/
theorem not_collinear_of_isMinimiser_three {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ Collinear ℝ (A : Set Plane) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · intro hcol
    have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
    have hge := diam_ge_sub_one_of_collinear hA.1.2 hcol hAne
    rw [hA.1.1, hA.diam_eq, minDiam_three] at hge
    norm_num at hge
  · exact not_collinear_of_isMinimiser (by omega) hA

/-- Any non-collinear finite planar set has at least 3 extreme points. -/
theorem three_le_card_extremePts_of_not_collinear {A : Finset Plane}
    (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    3 ≤ (extremePts A).card := by
  by_contra hlt
  push Not at hlt
  have hcolE : Collinear ℝ ((extremePts A : Finset Plane) : Set Plane) := by
    by_cases h0 : (extremePts A).card ≤ 1
    · rcases (extremePts A).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
      · rw [hemp, Finset.coe_empty]; exact collinear_empty ℝ Plane
      · rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨p₀, 0, fun q hq => ⟨0, ?_⟩⟩
        have hqp : q = p₀ := Finset.card_le_one.1 h0 q hq p₀ hp₀
        simp [hqp]
    · have h2 : (extremePts A).card = 2 := by omega
      obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.1 h2
      rw [hxy, Finset.coe_insert, Finset.coe_singleton]
      exact collinear_pair ℝ x y
  obtain ⟨p₀, v, hsubE⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcolE
  set L : Set Plane := {q : Plane | ∃ r : ℝ, q = r • v +ᵥ p₀}
  have hL_conv : Convex ℝ L := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ a b ha hb hab
    refine ⟨a * r₁ + b * r₂, ?_⟩
    simp only [vadd_eq_add]
    calc a • (r₁ • v + p₀) + b • (r₂ • v + p₀)
        = (a * r₁ + b * r₂) • v + (a + b) • p₀ := by module
      _ = (a * r₁ + b * r₂) • v + p₀ := by rw [hab, one_smul]
  have hconv_sub : convexHull ℝ (A : Set Plane) ⊆ L := by
    rw [convexHull_extremePts A]
    exact convexHull_min (fun q hq => hsubE q hq) hL_conv
  apply hncol
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  exact ⟨p₀, v, fun q hq => hconv_sub (subset_convexHull ℝ (A : Set Plane) hq)⟩

/-- Exact set equality between the computable Finset `BezdekFodor8.extremePts A` and Mathlib's
`(convexHull ℝ (A : Set Plane)).extremePoints ℝ`. -/
theorem extremePts_coe_eq_extremePoints (A : Finset Plane) :
    ((extremePts A : Finset Plane) : Set Plane) =
      (convexHull ℝ (A : Set Plane)).extremePoints ℝ := by
  classical
  ext v
  simp only [Finset.mem_coe, extremePts, Finset.mem_filter]
  constructor
  · rintro ⟨hvA, hvNot⟩
    refine ⟨subset_convexHull ℝ (A : Set Plane) hvA, ?_⟩
    intro x hx y hy hv_seg
    rw [openSegment_eq_image] at hv_seg
    rcases hv_seg with ⟨t, ⟨ht0, ht1⟩, htxy⟩
    obtain ⟨a, ha0, ha1, hax⟩ := mem_convexHull_finset_iff.1 hx
    obtain ⟨b, hb0, hb1, hby⟩ := mem_convexHull_finset_iff.1 hy
    let c : Plane → ℝ := fun p => (1 - t) * a p + t * b p
    have hc0 : ∀ p ∈ A, 0 ≤ c p := fun p hp =>
      add_nonneg (mul_nonneg (by linarith) (ha0 p hp)) (mul_nonneg ht0.le (hb0 p hp))
    have hc1 : ∑ p ∈ A, c p = 1 := by
      simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hb1]; ring
    have hcsum : ∑ p ∈ A, c p • p = v := by
      simp only [c, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hax, hby]
      simpa [AffineMap.lineMap_apply_module] using htxy
    have hcv_eq1 : c v = 1 := by
      have hcv_le : c v ≤ 1 := by
        have := Finset.single_le_sum hc0 hvA; linarith
      refine le_antisymm hcv_le ?_
      by_contra hlt
      push Not at hlt
      have hden : 0 < 1 - c v := by linarith
      apply hvNot
      rw [mem_convexHull_finset_iff]
      refine ⟨fun p => c p / (1 - c v), fun p hp => div_nonneg (hc0 p (Finset.mem_of_mem_erase hp)) hden.le, ?_, ?_⟩
      · rw [← Finset.sum_div]
        have hsplit := Finset.add_sum_erase A c hvA
        rw [hc1] at hsplit
        have : ∑ p ∈ A.erase v, c p = 1 - c v := by linarith
        rw [this, div_self hden.ne']
      · have hsplit := Finset.add_sum_erase A (fun p => c p • p) hvA
        rw [hcsum] at hsplit
        have hrest : ∑ p ∈ A.erase v, c p • p = (1 - c v) • v := by
          rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' hsplit
        calc ∑ p ∈ A.erase v, (c p / (1 - c v)) • p
            = (1 - c v)⁻¹ • ∑ p ∈ A.erase v, c p • p := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [div_eq_inv_mul, mul_smul]
          _ = (1 - c v)⁻¹ • ((1 - c v) • v) := by rw [hrest]
          _ = v := inv_smul_smul₀ hden.ne' v
    have hav_le : a v ≤ 1 := by have := Finset.single_le_sum ha0 hvA; linarith
    have hbv_le : b v ≤ 1 := by have := Finset.single_le_sum hb0 hvA; linarith
    have hav_eq : a v = 1 := by nlinarith only [hcv_eq1, hav_le, hbv_le, ht0, ht1]
    have hbv_eq : b v = 1 := by nlinarith only [hcv_eq1, hav_le, hbv_le, ht0, ht1]
    have ha_zero : ∀ p ∈ A.erase v, a p = 0 := by
      have hsplit := Finset.add_sum_erase A a hvA
      rw [ha1, hav_eq] at hsplit
      have hsum0 : ∑ p ∈ A.erase v, a p = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun p hp => ha0 p (Finset.mem_of_mem_erase hp)).1 hsum0
    have hxv : x = v := by
      rw [← hax, ← Finset.add_sum_erase A (fun p => a p • p) hvA, hav_eq, one_smul]
      have : ∑ p ∈ A.erase v, a p • p = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [ha_zero p hp, zero_smul]
      rw [this, add_zero]
    have hb_zero : ∀ p ∈ A.erase v, b p = 0 := by
      have hsplit := Finset.add_sum_erase A b hvA
      rw [hb1, hbv_eq] at hsplit
      have hsum0 : ∑ p ∈ A.erase v, b p = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun p hp => hb0 p (Finset.mem_of_mem_erase hp)).1 hsum0
    have hyv : y = v := by
      rw [← hby, ← Finset.add_sum_erase A (fun p => b p • p) hvA, hbv_eq, one_smul]
      have : ∑ p ∈ A.erase v, b p • p = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [hb_zero p hp, zero_smul]
      rw [this, add_zero]
    exact hxv
  · intro hvExt
    have hvA : v ∈ A := extremePoints_convexHull_subset hvExt
    refine ⟨hvA, fun hmem => ?_⟩
    obtain ⟨w, hw0, hw1, hwsum⟩ := mem_convexHull_finset_iff.1 hmem
    have hpos_ex : ∃ x₀ ∈ A.erase v, 0 < w x₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ p ∈ A.erase v, w p = 0 :=
        Finset.sum_eq_zero fun p hp => le_antisymm (hall p hp) (hw0 p hp)
      linarith
    obtain ⟨x₀, hx₀, hwx₀_pos⟩ := hpos_ex
    have hwx₀_le : w x₀ ≤ 1 := by
      have := Finset.single_le_sum hw0 hx₀; linarith
    by_cases hwx₀_eq1 : w x₀ = 1
    · have hzero : ∀ p ∈ (A.erase v).erase x₀, w p = 0 := by
        have hsplit := Finset.add_sum_erase (A.erase v) w hx₀
        rw [hw1, hwx₀_eq1] at hsplit
        have hsum0 : ∑ p ∈ (A.erase v).erase x₀, w p = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun p hp =>
          hw0 p (Finset.mem_of_mem_erase hp)).1 hsum0
      have hvx₀ : v = x₀ := by
        rw [← hwsum, ← Finset.add_sum_erase (A.erase v) (fun p => w p • p) hx₀, hwx₀_eq1, one_smul]
        have : ∑ p ∈ (A.erase v).erase x₀, w p • p = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hzero p hp, zero_smul]
        rw [this, add_zero]
      exact Finset.ne_of_mem_erase hx₀ hvx₀.symm
    · have hwx₀_lt1 : w x₀ < 1 := lt_of_le_of_ne hwx₀_le hwx₀_eq1
      have hden : 0 < 1 - w x₀ := by linarith
      set y : Plane := (1 - w x₀)⁻¹ • ∑ p ∈ (A.erase v).erase x₀, w p • p
      have hy_mem : y ∈ convexHull ℝ (A : Set Plane) := by
        have hy_er : y ∈ convexHull ℝ (((A.erase v).erase x₀ : Finset Plane) : Set Plane) := by
          rw [mem_convexHull_finset_iff]
          refine ⟨fun p => w p / (1 - w x₀),
            fun p hp => div_nonneg (hw0 p (Finset.mem_of_mem_erase hp)) hden.le, ?_, ?_⟩
          · rw [← Finset.sum_div]
            have hsplit := Finset.add_sum_erase (A.erase v) w hx₀
            rw [hw1] at hsplit
            have : ∑ p ∈ (A.erase v).erase x₀, w p = 1 - w x₀ := by linarith
            rw [this, div_self hden.ne']
          · dsimp only [y]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [div_eq_inv_mul, mul_smul]
        exact convexHull_mono (Finset.coe_subset.2
          ((Finset.erase_subset x₀ _).trans (Finset.erase_subset v A))) hy_er
      have hx₀_mem : x₀ ∈ convexHull ℝ (A : Set Plane) :=
        subset_convexHull ℝ (A : Set Plane) (Finset.mem_of_mem_erase hx₀)
      have hv_seg : v ∈ openSegment ℝ x₀ y := by
        rw [openSegment_eq_image]
        refine ⟨1 - w x₀, ⟨hden, by linarith⟩, ?_⟩
        dsimp only [y]
        rw [smul_inv_smul₀ hden.ne', show 1 - (1 - w x₀) = w x₀ by ring,
          Finset.add_sum_erase (A.erase v) (fun p => w p • p) hx₀]
        exact hwsum
      have hEq := hvExt.2 hx₀_mem hy_mem hv_seg
      exact Finset.ne_of_mem_erase hx₀ hEq

/-! ### 1. Edge Angles, Support Function `h_P`, Folded Width Partition, & Shoelace Identity -/

private lemma det2_tVec_eq_neg_inner_uVec (θ : ℝ) (w : Plane) :
    det2 (tVec θ) w = -inner ℝ w (uVec θ) := by
  rw [inner_plane_eq]
  simp only [det2, uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma uVec_between_combo {α₁ θ α₂ : ℝ} :
    Real.sin (α₂ - α₁) • uVec θ =
      Real.sin (α₂ - θ) • uVec α₁ + Real.sin (θ - α₁) • uVec α₂ := by
  apply plane_ext
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  · simp only [uVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring

private lemma cyclicPoly_support_pos_local {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (i j : Fin m) (hji : j ≠ i) (hjn : j ≠ cyclicNext (by have := P.hm; omega) i) :
    0 < det2 (P.v (cyclicNext (by have := P.hm; omega) i) - P.v i) (P.v j - P.v i) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hge := P.support_nonneg i (P.v j) (subset_convexHull ℝ (E : Set Plane) (P.v_mem j))
  refine lt_of_le_of_ne hge fun heq => ?_
  set v₀ := P.v i
  set v₁ := P.v (cyclicNext hm0 i)
  set w := P.v j
  have h01 : v₁ - v₀ ≠ 0 := sub_ne_zero.2 fun h => cyclicNext_ne_self (by omega) i (P.v_inj h)
  have hcol : ∃ t : ℝ, w - v₀ = t • (v₁ - v₀) := by
    by_cases hx : (v₁ - v₀) 0 ≠ 0
    · refine ⟨(w - v₀) 0 / (v₁ - v₀) 0, plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hx]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have hdet : (v₁ - v₀) 0 * (w - v₀) 1 = (v₁ - v₀) 1 * (w - v₀) 0 := by
          have : det2 (v₁ - v₀) (w - v₀) = 0 := heq.symm
          unfold det2 at this; linarith
        field_simp [hx]; linarith
    · push Not at hx
      have hy : (v₁ - v₀) 1 ≠ 0 := by
        intro hy; apply h01; exact plane_ext hx hy
      refine ⟨(w - v₀) 1 / (v₁ - v₀) 1, plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have hdet : (v₁ - v₀) 0 * (w - v₀) 1 = (v₁ - v₀) 1 * (w - v₀) 0 := by
          have : det2 (v₁ - v₀) (w - v₀) = 0 := heq.symm
          unfold det2 at this; linarith
        rw [hx] at hdet; simp only [zero_mul] at hdet
        have hw0 : (w - v₀) 0 = 0 := by
          rcases mul_eq_zero.1 hdet.symm with h | h
          · exact (hy h).elim
          · exact h
        rw [hx, mul_zero, hw0]
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hy]
  obtain ⟨t, ht⟩ := hcol
  have hE_not_er : ∀ k : Fin m, P.v k ∉ convexHull ℝ ((E.erase (P.v k) : Finset Plane) : Set Plane) := by
    intro k hmem
    -- Every `v k` has a strict supporting edge or lies outside `conv(E.erase (v k))` via `det_edge_pos`.
    -- Actually `det_edge_pos` at `cyclicPrev k` and `k` gives a strict supporting line at `v k`!
    set kp := cyclicPrev hm0 k
    have hkn : cyclicNext hm0 kp = k := cyclicNext_cyclicPrev hm0 k
    have hdet_pos := P.det_edge_pos kp
    rw [hkn] at hdet_pos
    set e₁ := P.v k - P.v kp
    set e₂ := P.v (cyclicNext hm0 k) - P.v k
    -- Normal `n := perp2(e₁) + perp2(e₂)`? Even simpler: `f(z) = det2 e₁ (z - v k) + det2 e₂ (z - v k)`!
    -- On all `z ∈ E`, `det2 e₁ (z - v k) = det2 e₁ (z - v kp) ≥ 0` and `det2 e₂ (z - v k) ≥ 0`!
    -- Wait: at `z = v k` it's `0`, and on `E.erase (v k)`? On `v (next k)` `det2 e₁ e₂ > 0`; on `v kp`, `det2 e₂ (v kp - v k) = det2 e₂ (-e₁) = det2 e₁ e₂ > 0`!
    have hpos_all : ∀ z ∈ E.erase (P.v k),
        0 < det2 e₁ (z - P.v k) + det2 e₂ (z - P.v k) := by
      intro z hz
      have hzE : z ∈ E := Finset.mem_of_mem_erase hz
      have hzne : z ≠ P.v k := Finset.ne_of_mem_erase hz
      have h1 : 0 ≤ det2 e₁ (z - P.v k) := by
        have hsub : z - P.v k = (z - P.v kp) - e₁ := by dsimp [e₁]; abel
        rw [hsub, det2_sub_right, det2_self, sub_zero]
        have := P.support_nonneg kp z (subset_convexHull ℝ (E : Set Plane) hzE)
        rwa [hkn] at this
      have h2 : 0 ≤ det2 e₂ (z - P.v k) :=
        P.support_nonneg k z (subset_convexHull ℝ (E : Set Plane) hzE)
      refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 => ?_
      have hd1 : det2 e₁ (z - P.v k) = 0 := by linarith
      have hd2 : det2 e₂ (z - P.v k) = 0 := by linarith
      -- If `det2 e₁ u = 0` and `det2 e₂ u = 0` with `det2 e₁ e₂ > 0`, then `u = 0`!
      have hpl : det2 e₁ e₂ * (z - P.v k) 0 =
          e₁ 0 * det2 (z - P.v k) e₂ - e₂ 0 * det2 (z - P.v k) e₁ := by
        dsimp [det2]; ring
      have hpl1 : det2 e₁ e₂ * (z - P.v k) 1 =
          e₁ 1 * det2 (z - P.v k) e₂ - e₂ 1 * det2 (z - P.v k) e₁ := by
        dsimp [det2]; ring
      have hd1' : det2 (z - P.v k) e₁ = 0 := by rw [det2_anticomm]; linarith
      have hd2' : det2 (z - P.v k) e₂ = 0 := by rw [det2_anticomm]; linarith
      rw [hd1', hd2'] at hpl hpl1
      have hz0 : (z - P.v k) 0 = 0 := by nlinarith only [hpl, hdet_pos]
      have hz1 : (z - P.v k) 1 = 0 := by nlinarith only [hpl1, hdet_pos]
      exact hzne (sub_eq_zero.1 (plane_ext hz0 hz1))
    obtain ⟨cw, hcw0, hcw1, hcwsum⟩ := mem_convexHull_finset_iff.1 hmem
    have hlin : ∑ z ∈ E.erase (P.v k), cw z * (det2 e₁ (z - P.v k) + det2 e₂ (z - P.v k)) = 0 := by
      have hsub_sum : ∑ z ∈ E.erase (P.v k), cw z • (z - P.v k) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcwsum, hcw1, one_smul, sub_self]
      have h1 : ∑ z ∈ E.erase (P.v k), cw z * det2 e₁ (z - P.v k) = 0 := by
        have := det2_sum_right (E.erase (P.v k)) e₁ (fun z => cw z • (z - P.v k))
        rw [hsub_sum, det2_zero_right] at this
        simpa [det2_smul_right] using this.symm
      have h2 : ∑ z ∈ E.erase (P.v k), cw z * det2 e₂ (z - P.v k) = 0 := by
        have := det2_sum_right (E.erase (P.v k)) e₂ (fun z => cw z • (z - P.v k))
        rw [hsub_sum, det2_zero_right] at this
        simpa [det2_smul_right] using this.symm
      calc ∑ z ∈ E.erase (P.v k), cw z * (det2 e₁ (z - P.v k) + det2 e₂ (z - P.v k))
          = (∑ z ∈ E.erase (P.v k), cw z * det2 e₁ (z - P.v k)) +
              ∑ z ∈ E.erase (P.v k), cw z * det2 e₂ (z - P.v k) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ => by ring
        _ = 0 := by rw [h1, h2, add_zero]
    have hpos_z : ∃ z₀ ∈ E.erase (P.v k), 0 < cw z₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ z ∈ E.erase (P.v k), cw z = 0 :=
        Finset.sum_eq_zero fun z hz => le_antisymm (hall z hz) (hcw0 z hz)
      linarith
    obtain ⟨z₀, hz₀, hcwz₀⟩ := hpos_z
    have hgt : 0 < ∑ z ∈ E.erase (P.v k), cw z * (det2 e₁ (z - P.v k) + det2 e₂ (z - P.v k)) :=
      Finset.sum_pos' (fun z hz => mul_nonneg (hcw0 z hz) (hpos_all z hz).le)
        ⟨z₀, hz₀, mul_pos hcwz₀ (hpos_all z₀ hz₀)⟩
    linarith
  have hne0 : t ≠ 0 := fun h => by
    rw [h, zero_smul] at ht; exact hji (P.v_inj (sub_eq_zero.1 ht))
  have hne1 : t ≠ 1 := fun h => by
    rw [h, one_smul] at ht; exact hjn (P.v_inj (sub_left_inj.1 ht))
  rcases lt_or_gt_of_ne hne0 with ht_neg | ht_pos
  · -- `t < 0`: `v₀` lies in `conv {w, v₁}`
    apply hE_not_er i
    have hmem2 : v₀ ∈ convexHull ℝ ({w, v₁} : Set Plane) := by
      rw [← Finset.coe_pair, mem_convexHull_finset_iff]
      have hwv1 : w ≠ v₁ := fun h => hjn (P.v_inj h)
      refine ⟨fun q => if q = w then 1 / (1 - t) else (-t) / (1 - t), ?_, ?_, ?_⟩
      · intro q _; dsimp only; split_ifs <;> exact div_nonneg (by linarith) (by linarith)
      · rw [Finset.sum_pair hwv1]; simp only [↓reduceIte, hwv1.symm]; field_simp [show 1 - t ≠ 0 by linarith]; ring
      · rw [Finset.sum_pair hwv1]; simp only [↓reduceIte, hwv1.symm]
        have hw_eq : w = v₀ + t • (v₁ - v₀) := eq_add_of_sub_eq' ht
        rw [hw_eq]
        have h1t : (1 : ℝ) - t ≠ 0 := by linarith
        apply plane_ext <;>
          · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [h1t]; ring
    exact convexHull_mono (by
      intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hji (P.v_inj h), P.v_mem j⟩)
      · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => cyclicNext_ne_self (by omega) i (P.v_inj h), P.v_mem _⟩)) hmem2
  · rcases lt_or_gt_of_ne hne1 with ht_lt1 | ht_gt1
    · -- `0 < t < 1`: `w` lies in `conv {v₀, v₁}`
      apply hE_not_er j
      have hmem2 : w ∈ convexHull ℝ ({v₀, v₁} : Set Plane) := by
        rw [← Finset.coe_pair, mem_convexHull_finset_iff]
        have hv01 : v₀ ≠ v₁ := fun h => cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
        refine ⟨fun q => if q = v₀ then 1 - t else t, ?_, ?_, ?_⟩
        · intro q _; dsimp only; split_ifs <;> linarith
        · rw [Finset.sum_pair hv01]; simp only [↓reduceIte, hv01.symm]; ring
        · rw [Finset.sum_pair hv01]; simp only [↓reduceIte, hv01.symm]
          have hw_eq : w = v₀ + t • (v₁ - v₀) := eq_add_of_sub_eq' ht
          rw [hw_eq]; module
      exact convexHull_mono (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hji (P.v_inj h.symm), P.v_mem i⟩)
        · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hjn (P.v_inj h.symm), P.v_mem _⟩)) hmem2
    · -- `t > 1`: `v₁` lies in `conv {v₀, w}`
      apply hE_not_er (cyclicNext hm0 i)
      have hmem2 : v₁ ∈ convexHull ℝ ({v₀, w} : Set Plane) := by
        rw [← Finset.coe_pair, mem_convexHull_finset_iff]
        have hv0w : v₀ ≠ w := fun h => hji (P.v_inj h.symm)
        refine ⟨fun q => if q = v₀ then (t - 1) / t else 1 / t, ?_, ?_, ?_⟩
        · intro q _; dsimp only; split_ifs <;> exact div_nonneg (by linarith) (by linarith)
        · rw [Finset.sum_pair hv0w]; simp only [↓reduceIte, hv0w.symm]; field_simp [ht_pos.ne']; ring
        · rw [Finset.sum_pair hv0w]; simp only [↓reduceIte, hv0w.symm]
          have hw_eq : w = v₀ + t • (v₁ - v₀) := eq_add_of_sub_eq' ht
          rw [hw_eq]
          apply plane_ext <;>
            · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [ht_pos.ne']; ring
      exact convexHull_mono (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => cyclicNext_ne_self (by omega) i (P.v_inj h.symm), P.v_mem i⟩)
        · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hjn (P.v_inj h), P.v_mem j⟩)) hmem2

private lemma strict_max_of_between_normals_local {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {i : Fin m} {α₁ θ α₂ : ℝ} (h1 : α₁ < θ) (h2 : θ < α₂) (hπ : α₂ - α₁ < Real.pi)
    (he₁ : P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
      dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec α₁)
    (he₂ : P.v (cyclicNext (by have := P.hm; omega) (cyclicNext (by have := P.hm; omega) i)) -
        P.v (cyclicNext (by have := P.hm; omega) i) =
      dist (P.v (cyclicNext (by have := P.hm; omega) i))
        (P.v (cyclicNext (by have := P.hm; omega) (cyclicNext (by have := P.hm; omega) i))) • tVec α₂)
    {z : Plane} (hz : z ∈ E) (hne : z ≠ P.v (cyclicNext (by have := P.hm; omega) i)) :
    inner ℝ (z - P.v (cyclicNext (by have := P.hm; omega) i)) (uVec θ) < 0 := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set v₁ := P.v (cyclicNext hm0 i)
  have hL₁ : 0 < dist (P.v i) v₁ := dist_pos.2 fun h => cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
  have hL₂ : 0 < dist v₁ (P.v (cyclicNext hm0 (cyclicNext hm0 i))) :=
    dist_pos.2 fun h => cyclicNext_ne_self (by omega) (cyclicNext hm0 i) (P.v_inj h.symm)
  obtain ⟨j, hj⟩ := P.v_surj z hz
  have hle1 : inner ℝ (z - v₁) (uVec α₁) ≤ 0 := by
    have hsup := P.support_nonneg i z (subset_convexHull ℝ (E : Set Plane) hz)
    have hsub : z - P.v i = (z - v₁) + (v₁ - P.v i) := by abel
    rw [hsub, det2_add_right, det2_self, add_zero, he₁, det2_smul_left,
      det2_tVec_eq_neg_inner_uVec] at hsup
    nlinarith only [hsup, hL₁]
  have hle2 : inner ℝ (z - v₁) (uVec α₂) ≤ 0 := by
    have hsup := P.support_nonneg (cyclicNext hm0 i) z (subset_convexHull ℝ (E : Set Plane) hz)
    rw [he₂, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hsup
    nlinarith only [hsup, hL₂]
  have hstrict : inner ℝ (z - v₁) (uVec α₁) < 0 ∨ inner ℝ (z - v₁) (uVec α₂) < 0 := by
    by_cases hji : j = i
    · right
      have hpos := cyclicPoly_support_pos_local P (cyclicNext hm0 i) j
        (by intro heq; exact cyclicNext_ne_self (by omega) i (hji.symm.trans heq).symm)
        (by
          intro heq
          have hdet := P.det_edge_pos i
          have hsub : P.v (cyclicNext hm0 (cyclicNext hm0 i)) = P.v i := by rw [← heq, hji]
          have : P.v (cyclicNext hm0 (cyclicNext hm0 i)) - v₁ = -(v₁ - P.v i) := by rw [hsub]; abel
          rw [this, det2_neg_right, det2_self, neg_zero] at hdet; linarith)
      rw [hj, he₂, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hpos
      nlinarith only [hpos, hL₂]
    · left
      have hpos := cyclicPoly_support_pos_local P i j hji (fun h => hne (hj ▸ congrArg P.v h))
      have hsub : P.v j - P.v i = (z - v₁) + (v₁ - P.v i) := by rw [hj]; abel
      rw [hsub, det2_add_right, det2_self, add_zero, he₁, det2_smul_left,
        det2_tVec_eq_neg_inner_uVec] at hpos
      nlinarith only [hpos, hL₁]
  have hs0 : 0 < Real.sin (α₂ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have hs1 : 0 < Real.sin (α₂ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcomb : Real.sin (α₂ - α₁) * inner ℝ (z - v₁) (uVec θ) =
      Real.sin (α₂ - θ) * inner ℝ (z - v₁) (uVec α₁) +
      Real.sin (θ - α₁) * inner ℝ (z - v₁) (uVec α₂) := by
    have := congrArg (inner ℝ (z - v₁)) (uVec_between_combo (α₁ := α₁) (θ := θ) (α₂ := α₂))
    simpa [inner_add_right, real_inner_smul_right] using this
  rcases hstrict with hlt1 | hlt2
  · nlinarith only [hcomb, hs0, hs1, hs2, hle1, hle2, hlt1]
  · nlinarith only [hcomb, hs0, hs1, hs2, hle1, hle2, hlt2]

/-- Public edge-angle parameterization for any `P : CyclicPoly E m` (`α₀ < α₁ < ... < α_m = α₀ + 2π`,
each exterior turn `< π`, edge `i` equals `dist(v_i, v_{i+1}) • tVec (α_i)`). -/
lemma cyclicPoly_edge_angles_public {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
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
      have hi_eq : i₀ = i₂ := (cyclicNext_bijective hm0).1 (P.v_inj heq)
      have hstep0 := hα_step i₀
      rw [hi₀_cast, hi_eq, hi₂_succ] at hstep0
      linarith [Real.pi_pos]
    have hmax1 : inner ℝ (P.v (cyclicNext hm0 i₂) - P.v (cyclicNext hm0 i₀)) (uVec θ) < 0 :=
      strict_max_of_between_normals_local P (i := i₀) (α₁ := α i₀.castSucc) (θ := θ) (α₂ := α i₀.succ)
        (by rw [hi₀_cast]; exact hθ_gt) hθ_lt1 (hα_step i₀)
        (ht_edge i₀) (ht_next i₀) (P.v_mem _) hne.symm
    have hmax2 : inner ℝ (P.v (cyclicNext hm0 i₀) - P.v (cyclicNext hm0 i₂)) (uVec (θ + 2 * Real.pi)) < 0 :=
      strict_max_of_between_normals_local P (i := i₂) (α₁ := α i₂.castSucc) (θ := θ + 2 * Real.pi) (α₂ := α i₂.succ)
        hθ_gt2 hθ_lt2 (hα_step i₂)
        (ht_edge i₂) (ht_next i₂) (P.v_mem _) hne
    rw [uVec_add_two_pi] at hmax2
    have hneg : inner ℝ (P.v (cyclicNext hm0 i₀) - P.v (cyclicNext hm0 i₂)) (uVec θ) =
        -inner ℝ (P.v (cyclicNext hm0 i₂) - P.v (cyclicNext hm0 i₀)) (uVec θ) := by
      rw [← inner_neg_left]; congr 1; abel
    linarith
  have hN1 : N = 1 := by omega
  have hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi := by
    rw [hN1] at hwrapN; push_cast at hwrapN; linarith
  exact ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩

/-- Support function `h_P(θ) = max_i ⟨v_i, uVec θ⟩` of a convex `m`-gon `P : CyclicPoly E m`. -/
noncomputable def supportFun {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := P.hm; omega⟩, Finset.mem_univ _⟩
    (fun i : Fin m => inner ℝ (P.v i) (uVec θ))

/-- Width function `w_P(θ) = h_P(θ) + h_P(θ + π)` of a convex `m`-gon `P`. -/
noncomputable def widthFun {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) : ℝ :=
  supportFun P θ + supportFun P (θ + Real.pi)

/-- Odd part `g_P(θ) = (h_P(θ) - h_P(θ + π)) / 2` of the support function. -/
noncomputable def oddSupportFun {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) : ℝ :=
  (supportFun P θ - supportFun P (θ + Real.pi)) / 2

lemma uVec_add_pi (θ : ℝ) : uVec (θ + Real.pi) = -uVec θ := by
  apply plane_ext <;> simp [uVec, Real.cos_add_pi, Real.sin_add_pi]

lemma supportFun_add_two_pi {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    supportFun P (θ + 2 * Real.pi) = supportFun P θ := by
  simp only [supportFun, uVec_add_two_pi]

lemma widthFun_add_pi {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    widthFun P (θ + Real.pi) = widthFun P θ := by
  dsimp only [widthFun]
  rw [add_assoc, show Real.pi + Real.pi = 2 * Real.pi by ring, supportFun_add_two_pi]; ring

lemma oddSupportFun_add_pi {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (θ : ℝ) :
    oddSupportFun P (θ + Real.pi) = -oddSupportFun P θ := by
  dsimp only [oddSupportFun]
  rw [add_assoc, show Real.pi + Real.pi = 2 * Real.pi by ring, supportFun_add_two_pi]; ring

lemma continuous_supportFun {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    Continuous (supportFun P) := by
  unfold supportFun
  refine Continuous.finset_sup'_apply _ fun i _ => ?_
  have h1 : (fun θ : ℝ => inner ℝ (P.v i) (uVec θ)) =
      fun θ => P.v i 0 * Real.cos θ + P.v i 1 * Real.sin θ := by
    ext θ; rw [inner_plane_eq]; simp [uVec]
  rw [h1]
  exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

lemma continuous_oddSupportFun {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    Continuous (oddSupportFun P) := by
  unfold oddSupportFun
  exact ((continuous_supportFun P).sub
    ((continuous_supportFun P).comp (continuous_id.add continuous_const))).div_const 2

lemma norm_uVec_sub_le (θ₁ θ₂ : ℝ) : ‖uVec θ₁ - uVec θ₂‖ ≤ |θ₁ - θ₂| := by
  have hsq : ‖uVec θ₁ - uVec θ₂‖ ^ 2 = (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    rw [norm_sq_plane]
    simp only [uVec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcos : Real.cos (θ₁ - θ₂) = Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ :=
      Real.cos_sub θ₁ θ₂
    have hhalf : 1 - Real.cos (θ₁ - θ₂) = 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
      linarith
    have hsc1 := Real.sin_sq_add_cos_sq θ₁
    have hsc2 := Real.sin_sq_add_cos_sq θ₂
    nlinarith only [hcos, hhalf, hsc1, hsc2]
  have hsin : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
  have h2 : |2 * Real.sin ((θ₁ - θ₂) / 2)| ≤ |θ₁ - θ₂| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    linarith
  have hle_sq : ‖uVec θ₁ - uVec θ₂‖ ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
    rw [hsq, ← sq_abs (2 * Real.sin ((θ₁ - θ₂) / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith only [hle_sq, norm_nonneg (uVec θ₁ - uVec θ₂), abs_nonneg (θ₁ - θ₂)]

lemma supportFun_lipschitz {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ₁ θ₂ : ℝ, |supportFun P θ₁ - supportFun P θ₂| ≤ M * |θ₁ - θ₂| := by
  refine ⟨∑ i : Fin m, ‖P.v i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun θ₁ θ₂ => ?_⟩
  have hbound : ∀ i : Fin m, ‖P.v i‖ ≤ ∑ j : Fin m, ‖P.v j‖ := fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hone : ∀ a b : ℝ, supportFun P a - supportFun P b ≤ (∑ j : Fin m, ‖P.v j‖) * |a - b| := by
    intro a b
    rw [sub_le_iff_le_add]
    unfold supportFun
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hle_b : inner ℝ (P.v i) (uVec b) ≤
        Finset.univ.sup' ⟨⟨0, by have := P.hm; omega⟩, Finset.mem_univ _⟩
          (fun j : Fin m => inner ℝ (P.v j) (uVec b)) :=
      Finset.le_sup' (fun j : Fin m => inner ℝ (P.v j) (uVec b)) (Finset.mem_univ i)
    have hdiff : inner ℝ (P.v i) (uVec a) - inner ℝ (P.v i) (uVec b) ≤
        ‖P.v i‖ * |a - b| := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_uVec_sub_le a b) (norm_nonneg _))
    have hM := mul_le_mul_of_nonneg_right (hbound i) (abs_nonneg (a - b))
    linarith
  exact abs_le.2 ⟨by have := hone θ₂ θ₁; rw [abs_sub_comm] at this; linarith, hone θ₁ θ₂⟩

lemma oddSupportFun_lipschitz {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ₁ θ₂ : ℝ, |oddSupportFun P θ₁ - oddSupportFun P θ₂| ≤ M * |θ₁ - θ₂| := by
  obtain ⟨M, hM0, hLip⟩ := supportFun_lipschitz P
  refine ⟨M, hM0, fun θ₁ θ₂ => ?_⟩
  have h1 := hLip θ₁ θ₂
  have h2 := hLip (θ₁ + Real.pi) (θ₂ + Real.pi)
  rw [show (θ₁ + Real.pi) - (θ₂ + Real.pi) = θ₁ - θ₂ by ring] at h2
  dsimp only [oddSupportFun]
  rw [show (supportFun P θ₁ - supportFun P (θ₁ + Real.pi)) / 2 -
      (supportFun P θ₂ - supportFun P (θ₂ + Real.pi)) / 2 =
      ((supportFun P θ₁ - supportFun P θ₂) -
        (supportFun P (θ₁ + Real.pi) - supportFun P (θ₂ + Real.pi))) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (supportFun P θ₁ - supportFun P θ₂)
    (supportFun P (θ₁ + Real.pi) - supportFun P (θ₂ + Real.pi))
  linarith

lemma supportFun_eq_on_arc {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {α : Fin (m + 1) → ℝ} (hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi)
    (hα_strict : StrictMono α)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
        dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc))
    (i : Fin m) {θ : ℝ} (hθ1 : α i.castSucc ≤ θ) (hθ2 : θ ≤ α i.succ) :
    supportFun P θ = inner ℝ (P.v (cyclicNext (by have := P.hm; omega) i)) (uVec θ) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  set v₁ := P.v (cyclicNext hm0 i)
  have ht_next : P.v (cyclicNext hm0 (cyclicNext hm0 i)) - v₁ =
      dist v₁ (P.v (cyclicNext hm0 (cyclicNext hm0 i))) • tVec (α i.succ) := by
    by_cases hi : i.1 + 1 < m
    · have hidx : (cyclicNext hm0 i).castSucc = i.succ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [← hidx]; exact ht_edge (cyclicNext hm0 i)
    · have him : i.1 + 1 = m := by omega
      have hidx1 : cyclicNext hm0 i = ⟨0, hm0⟩ := Fin.ext (by simp [cyclicNext, him])
      have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
      have htw : tVec (α (Fin.last m)) = tVec (α 0) := by rw [hα_wrap, tVec_add_two_pi]
      rw [hidx2, htw]
      simpa [v₁, hidx1] using ht_edge ⟨0, hm0⟩
  have hL₁ : 0 < dist (P.v i) v₁ := dist_pos.2 fun h => cyclicNext_ne_self (by omega) i (P.v_inj h.symm)
  have hL₂ : 0 < dist v₁ (P.v (cyclicNext hm0 (cyclicNext hm0 i))) :=
    dist_pos.2 fun h => cyclicNext_ne_self (by omega) (cyclicNext hm0 i) (P.v_inj h.symm)
  unfold supportFun
  refine le_antisymm ?_ (Finset.le_sup' (fun j : Fin m => inner ℝ (P.v j) (uVec θ)) (Finset.mem_univ _))
  refine Finset.sup'_le _ _ fun j _ => ?_
  have hle1 : inner ℝ (P.v j - v₁) (uVec (α i.castSucc)) ≤ 0 := by
    have hsup := P.support_nonneg i (P.v j) (subset_convexHull ℝ (E : Set Plane) (P.v_mem j))
    have hsub : P.v j - P.v i = (P.v j - v₁) + (v₁ - P.v i) := by abel
    rw [hsub, det2_add_right, det2_self, add_zero, ht_edge i, det2_smul_left,
      det2_tVec_eq_neg_inner_uVec] at hsup
    nlinarith only [hsup, hL₁]
  have hle2 : inner ℝ (P.v j - v₁) (uVec (α i.succ)) ≤ 0 := by
    have hsup := P.support_nonneg (cyclicNext hm0 i) (P.v j) (subset_convexHull ℝ (E : Set Plane) (P.v_mem j))
    rw [ht_next, det2_smul_left, det2_tVec_eq_neg_inner_uVec] at hsup
    nlinarith only [hsup, hL₂]
  have hα_lt : α i.castSucc < α i.succ := hα_strict (Fin.castSucc_lt_succ (i := i))
  have hs0 : 0 < Real.sin (α i.succ - α i.castSucc) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (hα_step i)
  have hs1 : 0 ≤ Real.sin (α i.succ - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα_step i])
  have hs2 : 0 ≤ Real.sin (θ - α i.castSucc) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα_step i])
  have hcomb : Real.sin (α i.succ - α i.castSucc) * inner ℝ (P.v j - v₁) (uVec θ) =
      Real.sin (α i.succ - θ) * inner ℝ (P.v j - v₁) (uVec (α i.castSucc)) +
      Real.sin (θ - α i.castSucc) * inner ℝ (P.v j - v₁) (uVec (α i.succ)) := by
    have := congrArg (inner ℝ (P.v j - v₁))
      (uVec_between_combo (α₁ := α i.castSucc) (θ := θ) (α₂ := α i.succ))
    simpa [inner_add_right, real_inner_smul_right] using this
  have hsub_le : inner ℝ (P.v j - v₁) (uVec θ) ≤ 0 := by
    nlinarith only [hcomb, hs0, hs1, hs2, hle1, hle2]
  rw [inner_sub_left] at hsub_le
  linarith

/-- Fan-triangulation `polyArea P` equals the shoelace sum `(1/2) ∑ det2 (v_i) (v_{i+1})`. -/
lemma two_mul_polyArea_eq_shoelace {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    2 * polyArea P =
      ∑ i : Fin m, det2 (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hfan : 2 * polyArea P =
      ∑ k : Fin (m - 2),
        det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
             (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) := by
    unfold polyArea
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfan]
  -- Expand each fan determinant as `det2 v_{k+1} v_{k+2} - det2 v_0 v_{k+2} + det2 v_0 v_{k+1}`
  -- and telescope the `det2 v_0 v_j` terms!
  have hexp : ∀ k : Fin (m - 2),
      det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
           (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) =
        det2 (P.v ⟨k.1 + 1, by omega⟩) (P.v ⟨k.1 + 2, by omega⟩) +
        (det2 (P.v ⟨0, hm0⟩) (P.v ⟨k.1 + 1, by omega⟩) -
         det2 (P.v ⟨0, hm0⟩) (P.v ⟨k.1 + 2, by omega⟩)) := fun k => by
    dsimp [det2]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  -- Telescope the `det2 v_0 v_j` terms cleanly via `Finset.range (m - 2)`!
  have htel_fin :
      ∑ k : Fin (m - 2),
        (det2 (P.v ⟨0, hm0⟩) (P.v ⟨k.1 + 1, by omega⟩) -
         det2 (P.v ⟨0, hm0⟩) (P.v ⟨k.1 + 2, by omega⟩)) =
      det2 (P.v ⟨0, hm0⟩) (P.v ⟨1, by omega⟩) -
      det2 (P.v ⟨0, hm0⟩) (P.v ⟨m - 1, by omega⟩) := by
    let g : ℕ → ℝ := fun j => if hj : j < m then det2 (P.v ⟨0, hm0⟩) (P.v ⟨j, hj⟩) else 0
    have hEq : ∑ k : Fin (m - 2),
        (det2 (P.v ⟨0, hm0⟩) (P.v ⟨k.1 + 1, by omega⟩) -
         det2 (P.v ⟨0, hm0⟩) (P.v ⟨k.1 + 2, by omega⟩)) =
        ∑ k ∈ Finset.range (m - 2), (g (k + 1) - g (k + 2)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g (k + 2))]
      refine Finset.sum_congr rfl fun k _ => by
        simp [g, show k.1 + 1 < m by omega, show k.1 + 2 < m by omega]
    rw [hEq]
    have hsum_tel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (g (k + 1) - g (k + 2)) = g 1 - g (N + 1) := by
      intro N; induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum_tel (m - 2)]
    simp [g, show 1 < m by omega, show m - 2 + 1 = m - 1 by omega, show m - 1 < m by omega]
  rw [htel_fin]
  -- Now split `∑ i : Fin m, det2 (P.v i) (P.v (cyclicNext hm0 i))` into `i = 0`, `1 ≤ i ≤ m - 2`, `i = m - 1`
  have hsplit_rhs :
      ∑ i : Fin m, det2 (P.v i) (P.v (cyclicNext hm0 i)) =
      det2 (P.v ⟨0, hm0⟩) (P.v ⟨1, by omega⟩) +
      (∑ k : Fin (m - 2), det2 (P.v ⟨k.1 + 1, by omega⟩) (P.v ⟨k.1 + 2, by omega⟩)) +
      det2 (P.v ⟨m - 1, by omega⟩) (P.v ⟨0, hm0⟩) := by
    let f : ℕ → ℝ := fun j =>
      if hj : j < m then det2 (P.v ⟨j, hj⟩) (P.v (cyclicNext hm0 ⟨j, hj⟩)) else 0
    have hL : ∑ i : Fin m, det2 (P.v i) (P.v (cyclicNext hm0 i)) = ∑ j ∈ Finset.range m, f j := by
      rw [← Fin.sum_univ_eq_sum_range f]
      refine Finset.sum_congr rfl fun i _ => by simp [f, i.2]
    have hsplit_r : ∑ j ∈ Finset.range m, f j =
        f 0 + (∑ k ∈ Finset.range (m - 2), f (k + 1)) + f (m - 2 + 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [hm1, Finset.sum_range_succ, hm2, Finset.sum_range_succ']
      ring
    rw [hL, hsplit_r]
    have hf0 : f 0 = det2 (P.v ⟨0, hm0⟩) (P.v ⟨1, by omega⟩) := by
      simp only [f, hm0, ↓reduceDIte]
      congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt (show 1 < m by omega)]
    have hflast : f (m - 2 + 1) = det2 (P.v ⟨m - 1, by omega⟩) (P.v ⟨0, hm0⟩) := by
      have hlt : m - 2 + 1 < m := by omega
      simp only [f, hlt, ↓reduceDIte]
      have h1 : (⟨m - 2 + 1, hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (show m - 2 + 1 = m - 1 by omega)
      rw [h1]
      congr 2; apply Fin.ext; simp [cyclicNext, show m - 1 + 1 = m by omega]
    have hfmid : ∑ k ∈ Finset.range (m - 2), f (k + 1) =
        ∑ k : Fin (m - 2), det2 (P.v ⟨k.1 + 1, by omega⟩) (P.v ⟨k.1 + 2, by omega⟩) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (k + 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : k.1 + 1 < m := by omega
      have hk2 : k.1 + 2 < m := by omega
      simp only [f, hk1, ↓reduceDIte]
      congr 2; apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hk2]
    rw [hf0, hflast, hfmid]
  rw [hsplit_rhs, det2_anticomm (P.v ⟨m - 1, by omega⟩) (P.v ⟨0, hm0⟩)]; ring

/-- Exact trigonometric `HasDerivAt` for `θ ↦ inner ℝ v (uVec θ)` and `θ ↦ inner ℝ v (tVec θ)`. -/
lemma hasDerivAt_inner_uVec (v : Plane) (θ : ℝ) :
    HasDerivAt (fun t => inner ℝ v (uVec t)) (inner ℝ v (tVec θ)) θ := by
  have hEq : (fun t => inner ℝ v (uVec t)) = fun t => v 0 * Real.cos t + v 1 * Real.sin t := by
    ext t; rw [inner_plane_eq]; simp [uVec]
  rw [hEq, inner_plane_eq]; simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  convert ((Real.hasDerivAt_cos θ).const_mul (v 0)).add ((Real.hasDerivAt_sin θ).const_mul (v 1)) using 1

lemma hasDerivAt_inner_tVec (v : Plane) (θ : ℝ) :
    HasDerivAt (fun t => inner ℝ v (tVec t)) (-inner ℝ v (uVec θ)) θ := by
  have hEq : (fun t => inner ℝ v (tVec t)) = fun t => v 0 * (-Real.sin t) + v 1 * Real.cos t := by
    ext t; rw [inner_plane_eq]; simp [tVec]
  rw [hEq, inner_plane_eq]; simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  convert (((Real.hasDerivAt_sin θ).neg).const_mul (v 0)).add ((Real.hasDerivAt_cos θ).const_mul (v 1)) using 1
  ring

/-- Fundamental integral identity on any smooth arc `[a, b]` for `f(θ) = ⟨v, uVec θ⟩`. -/
lemma integral_inner_uVec_sq_sub_tVec_sq (v : Plane) (a b : ℝ) :
    ∫ θ in a..b, (inner ℝ v (uVec θ) ^ 2 - inner ℝ v (tVec θ) ^ 2) =
      inner ℝ v (uVec a) * inner ℝ v (tVec a) - inner ℝ v (uVec b) * inner ℝ v (tVec b) := by
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun t => -(inner ℝ v (uVec t) * inner ℝ v (tVec t)))
        (inner ℝ v (uVec θ) ^ 2 - inner ℝ v (tVec θ) ^ 2) θ := by
    intro θ _
    have h1 := (hasDerivAt_inner_uVec v θ).mul (hasDerivAt_inner_tVec v θ)
    convert h1.neg using 1; ring
  have hcont : Continuous (fun θ => inner ℝ v (uVec θ) ^ 2 - inner ℝ v (tVec θ) ^ 2) := by
    have h1 : Continuous (fun θ => inner ℝ v (uVec θ)) := by
      have : (fun θ => inner ℝ v (uVec θ)) = fun θ => v 0 * Real.cos θ + v 1 * Real.sin θ := by
        ext θ; rw [inner_plane_eq]; simp [uVec]
      rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
    have h2 : Continuous (fun θ => inner ℝ v (tVec θ)) := by
      have : (fun θ => inner ℝ v (tVec θ)) = fun θ => v 0 * (-Real.sin θ) + v 1 * Real.cos θ := by
        ext θ; rw [inner_plane_eq]; simp [tVec]
      rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
    exact (h1.pow 2).sub (h2.pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

/-- Closed-form arc upper bound: on `[a, b]` with `0 ≤ b - a ≤ π`,
`∫_a^b (⟨d, uVec θ⟩² - ⟨d, tVec θ⟩²) ≤ ‖d‖² sin(b - a)`. -/
lemma integral_inner_uVec_sq_sub_tVec_sq_le (d : Plane) {a b : ℝ}
    (hab : a ≤ b) (hπ : b - a ≤ Real.pi) :
    ∫ θ in a..b, (inner ℝ d (uVec θ) ^ 2 - inner ℝ d (tVec θ) ^ 2) ≤
      ‖d‖ ^ 2 * Real.sin (b - a) := by
  rw [integral_inner_uVec_sq_sub_tVec_sq]
  set γ := angle2 d
  have hd := eq_norm_smul_uVec_angle2 d
  have hu : ∀ θ, inner ℝ d (uVec θ) = ‖d‖ * Real.cos (θ - γ) := fun θ => by
    conv_lhs => rw [hd]
    rw [real_inner_smul_left, inner_plane_eq]
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sub]; ring
  have ht : ∀ θ, inner ℝ d (tVec θ) = -‖d‖ * Real.sin (θ - γ) := fun θ => by
    conv_lhs => rw [hd]
    rw [real_inner_smul_left, inner_plane_eq]
    simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sin_sub]; ring
  rw [hu a, ht a, hu b, ht b]
  have htrig :
      ‖d‖ * Real.cos (a - γ) * (-‖d‖ * Real.sin (a - γ)) -
      ‖d‖ * Real.cos (b - γ) * (-‖d‖ * Real.sin (b - γ)) =
      ‖d‖ ^ 2 * (Real.sin (b - a) * Real.cos (b + a - 2 * γ)) := by
    have h1 := Real.sin_two_mul (a - γ)
    have h2 := Real.sin_two_mul (b - γ)
    have h3 : Real.sin (2 * (b - γ)) - Real.sin (2 * (a - γ)) =
        2 * Real.sin (b - a) * Real.cos (b + a - 2 * γ) := by
      rw [Real.sin_sub_sin]
      have harg1 : (2 * (b - γ) - 2 * (a - γ)) / 2 = b - a := by ring
      have harg2 : (2 * (b - γ) + 2 * (a - γ)) / 2 = b + a - 2 * γ := by ring
      rw [harg1, harg2]
    nlinarith only [h1, h2, h3]
  rw [htrig]
  have hsin_nn : 0 ≤ Real.sin (b - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hπ
  have hcos_le : Real.cos (b + a - 2 * γ) ≤ 1 := Real.cos_le_one _
  have hprod : Real.sin (b - a) * Real.cos (b + a - 2 * γ) ≤ Real.sin (b - a) := by
    nlinarith only [hsin_nn, hcos_le]
  exact mul_le_mul_of_nonneg_left hprod (sq_nonneg ‖d‖)

/-- Folded `π`-periodic edge-angle partition of `[α₀, α₀ + π]` for `P : CyclicPoly E m`.
Reusable by both `HullDefectScaling.lean` (Track 1) and `LatticeSecondOrder.lean` (Track 2). -/
structure WidthPartition {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) where
  α : Fin (m + 1) → ℝ
  hα_strict : StrictMono α
  hα_step : ∀ i : Fin m, α i.succ - α i.castSucc < Real.pi
  hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi
  ht_edge : ∀ i : Fin m,
    P.v (cyclicNext (by have := P.hm; omega) i) - P.v i =
      dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) • tVec (α i.castSucc)
  r : ℕ
  hr_ge2 : 2 ≤ r
  hr_le : r ≤ m
  β : Fin (r + 1) → ℝ
  hβ_strict : StrictMono β
  hβ0 : β 0 = α 0
  hβlast : β (Fin.last r) = α 0 + Real.pi
  iPos : Fin r → Fin m
  iNeg : Fin r → Fin m
  hiPos_sub : ∀ k : Fin r, α (iPos k).castSucc ≤ β k.castSucc ∧ β k.succ ≤ α (iPos k).succ
  hiNeg_sub : ∀ k : Fin r, α (iNeg k).castSucc ≤ β k.castSucc + Real.pi ∧
      β k.succ + Real.pi ≤ α (iNeg k).succ
  hfold_mem : ∀ i : Fin m, ∃ k : Fin r,
    β k.castSucc = (if α i.castSucc < α 0 + Real.pi then α i.castSucc else α i.castSucc - Real.pi)

/-- Construct a `WidthPartition P` for every `P : CyclicPoly E m`. -/
lemma exists_widthPartition {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    Nonempty (WidthPartition P) := by
  classical
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨α, hα_strict, hα_step, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
  let fold : Fin m → ℝ := fun i =>
    if α i.castSucc < α 0 + Real.pi then α i.castSucc else α i.castSucc - Real.pi
  have hfold_ge : ∀ i : Fin m, α 0 ≤ fold i := fun i => by
    dsimp only [fold]; split_ifs with h
    · exact hα_strict.monotone (Fin.zero_le _)
    · push Not at h; linarith
  have hfold_lt : ∀ i : Fin m, fold i < α 0 + Real.pi := fun i => by
    dsimp only [fold]; split_ifs with h
    · exact h
    · have hlt : α i.castSucc < α (Fin.last m) := hα_strict (Fin.castSucc_lt_last i)
      linarith [hα_wrap]
  set S : Finset ℝ := Finset.univ.image fold
  set r : ℕ := S.card
  have hr_le : r ≤ m := (Finset.card_image_le).trans (by simp)
  -- At most 2 elements of `Fin m` share any folded value (one in `[α0, α0+π)`, one in `[α0+π, α0+2π)`),
  -- so `m ≤ 2 * r`, hence `2 ≤ r` since `3 ≤ m`!
  have hr_ge2 : 2 ≤ r := by
    have hfib_le : ∀ x ∈ S, (Finset.univ.filter (fun i : Fin m => fold i = x)).card ≤ 2 := by
      intro x _
      set F := Finset.univ.filter (fun i : Fin m => fold i = x)
      set F1 := F.filter (fun i : Fin m => α i.castSucc < α 0 + Real.pi)
      set F2 := F.filter (fun i : Fin m => ¬ (α i.castSucc < α 0 + Real.pi))
      have hF1 : F1.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        have ha' := Finset.mem_filter.1 ha; have hb' := Finset.mem_filter.1 hb
        have hfa := (Finset.mem_filter.1 ha'.1).2; have hfb := (Finset.mem_filter.1 hb'.1).2
        simp only [fold, ha'.2, hb'.2, ↓reduceIte] at hfa hfb
        exact Fin.castSucc_injective m (hα_strict.injective (hfa.trans hfb.symm))
      have hF2 : F2.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        have ha' := Finset.mem_filter.1 ha; have hb' := Finset.mem_filter.1 hb
        have hfa := (Finset.mem_filter.1 ha'.1).2; have hfb := (Finset.mem_filter.1 hb'.1).2
        simp only [fold, ha'.2, hb'.2, ↓reduceIte] at hfa hfb
        exact Fin.castSucc_injective m (hα_strict.injective (by linarith))
      have hcov : F ⊆ F1 ∪ F2 := fun i hi => by
        by_cases h : α i.castSucc < α 0 + Real.pi
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)
      exact (Finset.card_le_card hcov).trans ((Finset.card_union_le F1 F2).trans (by omega))
    have hm_le : m ≤ 2 * r := by
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ = ∑ x ∈ S, (Finset.univ.filter (fun i : Fin m => fold i = x)).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := fold) (fun i _ => Finset.mem_image_of_mem fold (Finset.mem_univ i))]
        _ ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum hfib_le
        _ = 2 * r := by rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  let γ : Fin r ↪o ℝ := S.orderEmbOfFin rfl
  let β : Fin (r + 1) → ℝ := fun k =>
    if hk : k.1 < r then γ ⟨k.1, hk⟩ else α 0 + Real.pi
  have hγ_mem : ∀ k : Fin r, γ k ∈ S := fun k => Finset.orderEmbOfFin_mem S rfl k
  have hβ_lt_pi : ∀ k : Fin r, β k.castSucc < α 0 + Real.pi := fun k => by
    simp only [β, Fin.val_castSucc, k.2, ↓reduceDIte]
    rcases Finset.mem_image.1 (hγ_mem k) with ⟨i, _, hi⟩
    rw [← hi]; exact hfold_lt i
  have hβ_strict : StrictMono β := by
    intro a b hab
    by_cases hb : b.1 < r
    · have ha : a.1 < r := by omega
      simp only [β, ha, hb, ↓reduceDIte]
      exact γ.strictMono (show (⟨a.1, ha⟩ : Fin r) < ⟨b.1, hb⟩ from hab)
    · have ha : a.1 < r := by omega
      simp only [β, hb, ↓reduceDIte]
      exact hβ_lt_pi ⟨a.1, ha⟩
  have hβ0 : β 0 = α 0 := by
    have h0r : 0 < r := by omega
    have hα0_S : α 0 ∈ S := by
      refine Finset.mem_image.2 ⟨⟨0, hm0⟩, Finset.mem_univ _, ?_⟩
      have hlt : α (⟨0, hm0⟩ : Fin m).castSucc < α 0 + Real.pi := by
        change α 0 < α 0 + Real.pi; linarith [Real.pi_pos]
      simp only [fold, hlt, ↓reduceIte]; rfl
    have hle1 : β 0 ≤ α 0 := by
      have hmem_rng : α 0 ∈ Set.range γ := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact Finset.mem_coe.2 hα0_S
      obtain ⟨k, hk⟩ := hmem_rng
      have hmin : γ ⟨0, h0r⟩ ≤ α 0 := by rw [← hk]; exact γ.monotone (Fin.mk_le_mk.2 (Nat.zero_le k.1))
      simpa [β, h0r] using hmin
    have hle2 : α 0 ≤ β 0 := by
      simp only [β, Fin.val_zero, h0r, ↓reduceDIte]
      rcases Finset.mem_image.1 (hγ_mem ⟨0, h0r⟩) with ⟨i, _, hi⟩
      rw [← hi]; exact hfold_ge i
    linarith
  have hβlast : β (Fin.last r) = α 0 + Real.pi := by simp [β]
  have hfold_mem : ∀ i : Fin m, ∃ k : Fin r, β k.castSucc = fold i := by
    intro i
    have hmem : fold i ∈ Set.range γ := by
      rw [Finset.range_orderEmbOfFin S rfl]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem fold (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, by simp [β, k.2, hk]⟩
  -- Helper: any interval `[u, v] ⊆ [α 0, α (Fin.last m)]` with `u < v` containing no `α j` in `(u, v)`
  -- lies inside `[α i, α (i+1)]` for a unique `i : Fin m`.
  have hfind_arc : ∀ {u v : ℝ}, α 0 ≤ u → u < v → v ≤ α (Fin.last m) →
      (∀ j : Fin m, ¬ (u < α j.castSucc ∧ α j.castSucc < v)) →
      ∃ i : Fin m, α i.castSucc ≤ u ∧ v ≤ α i.succ := by
    intro u v hu0 huv hvlast hno
    set T : Finset (Fin m) := Finset.univ.filter fun j => α j.castSucc ≤ u
    have h0T : ⟨0, hm0⟩ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hu0⟩
    set i : Fin m := T.max' ⟨⟨0, hm0⟩, h0T⟩
    have hi_le : α i.castSucc ≤ u := (Finset.mem_filter.1 (Finset.max'_mem T _)).2
    refine ⟨i, hi_le, ?_⟩
    by_contra hgt; push Not at hgt
    by_cases hi_last : i.1 + 1 < m
    · let j : Fin m := ⟨i.1 + 1, hi_last⟩
      have hj_eq : j.castSucc = i.succ := Fin.ext rfl
      have hju : u < α j.castSucc := by
        by_contra hle; push Not at hle
        have hjT : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
        have := Finset.le_max' T j hjT
        have : j.1 ≤ i.1 := this
        dsimp [j] at this; omega
      exact hno j ⟨hju, by rwa [hj_eq]⟩
    · have him : i.1 + 1 = m := by omega
      have hlast : i.succ = Fin.last m := Fin.ext (by simp [him])
      rw [hlast] at hgt; linarith
  have hpos_ex : ∀ k : Fin r, ∃ i : Fin m, α i.castSucc ≤ β k.castSucc ∧ β k.succ ≤ α i.succ := by
    intro k
    refine hfind_arc (by rw [← hβ0]; exact hβ_strict.monotone (Fin.zero_le _))
      (hβ_strict (Fin.castSucc_lt_succ (i := k)))
      (by have := hβ_strict.monotone (Fin.le_last k.succ); linarith [hβlast, hα_wrap, Real.pi_pos]) ?_
    intro j ⟨h1, h2⟩
    have hj_lt : α j.castSucc < α 0 + Real.pi := by
      have := hβ_strict.monotone (Fin.le_last k.succ); linarith [hβlast]
    obtain ⟨l, hl⟩ := hfold_mem j
    have hlj : β l.castSucc = α j.castSucc := by simp only [fold, hj_lt, ↓reduceIte] at hl; exact hl
    have hlt1 : k.castSucc < l.castSucc := hβ_strict.lt_iff_lt.1 (hlj.symm ▸ h1)
    have hlt2 : l.castSucc < k.succ := hβ_strict.lt_iff_lt.1 (hlj.symm ▸ h2)
    have : k.1 < l.1 ∧ l.1 < k.1 + 1 := ⟨hlt1, hlt2⟩
    omega
  have hneg_ex : ∀ k : Fin r, ∃ i : Fin m,
      α i.castSucc ≤ β k.castSucc + Real.pi ∧ β k.succ + Real.pi ≤ α i.succ := by
    intro k
    refine hfind_arc
      (by have := hβ_strict.monotone (Fin.zero_le k.castSucc); linarith [hβ0, Real.pi_pos])
      (by linarith [hβ_strict (Fin.castSucc_lt_succ (i := k))])
      (by have := hβ_strict.monotone (Fin.le_last k.succ); linarith [hβlast, hα_wrap]) ?_
    intro j ⟨h1, h2⟩
    have hj_ge : ¬ (α j.castSucc < α 0 + Real.pi) := by
      have := hβ_strict.monotone (Fin.zero_le k.castSucc); linarith [hβ0]
    obtain ⟨l, hl⟩ := hfold_mem j
    have hlj : β l.castSucc = α j.castSucc - Real.pi := by simp only [fold, hj_ge, ↓reduceIte] at hl; exact hl
    have hlt1 : k.castSucc < l.castSucc := hβ_strict.lt_iff_lt.1 (by linarith)
    have hlt2 : l.castSucc < k.succ := hβ_strict.lt_iff_lt.1 (by linarith)
    have : k.1 < l.1 ∧ l.1 < k.1 + 1 := ⟨hlt1, hlt2⟩
    omega
  choose iPos hiPos_sub using hpos_ex
  choose iNeg hiNeg_sub using hneg_ex
  exact ⟨⟨α, hα_strict, hα_step, hα_wrap, ht_edge, r, hr_ge2, hr_le, β, hβ_strict,
    hβ0, hβlast, iPos, iNeg, hiPos_sub, hiNeg_sub, hfold_mem⟩⟩

/-- Exact area identity on the `m` edge-angle arcs:
`∑ i : Fin m, ∫ θ in α_i..α_{i+1}, (⟨v_{i+1}, uVec θ⟩² - ⟨v_{i+1}, tVec θ⟩²) = 2 * polyArea P`. -/
lemma sum_edgeArc_support_eq_two_mul_polyArea {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    ∑ i : Fin m,
      ∫ θ in W.α i.castSucc..W.α i.succ,
        (inner ℝ (P.v (cyclicNext (by have := P.hm; omega) i)) (uVec θ) ^ 2 -
         inner ℝ (P.v (cyclicNext (by have := P.hm; omega) i)) (tVec θ) ^ 2) =
      2 * polyArea P := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  simp_rw [integral_inner_uVec_sq_sub_tVec_sq]
  -- Telescope: `∑_i (f(v_{i+1}, α_i) - f(v_{i+1}, α_{i+1})) = ∑_i (f(v_{i+1}, α_i) - f(v_i, α_i))`!
  have hshift :
      ∑ i : Fin m,
        inner ℝ (P.v (cyclicNext hm0 i)) (uVec (W.α i.succ)) *
        inner ℝ (P.v (cyclicNext hm0 i)) (tVec (W.α i.succ)) =
      ∑ i : Fin m,
        inner ℝ (P.v i) (uVec (W.α i.castSucc)) *
        inner ℝ (P.v i) (tVec (W.α i.castSucc)) := by
    refine Fintype.sum_equiv (Equiv.ofBijective (cyclicNext hm0) (cyclicNext_bijective hm0)) _ _ fun i => ?_
    dsimp only [Equiv.ofBijective_apply]
    by_cases hi : i.1 + 1 < m
    · have hidx : (cyclicNext hm0 i).castSucc = i.succ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [hidx]
    · have him : i.1 + 1 = m := by omega
      have hidx1 : (cyclicNext hm0 i).castSucc = 0 := Fin.ext (by simp [cyclicNext, him])
      have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [him])
      rw [hidx1, hidx2, W.hα_wrap, uVec_add_two_pi, tVec_add_two_pi]
  rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib, two_mul_polyArea_eq_shoelace P]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `⟨v_{i+1}, u_i⟩ = ⟨v_i, u_i⟩` since `v_{i+1} - v_i = L_i • tVec α_i ⊥ uVec α_i`
  have hu_eq : inner ℝ (P.v (cyclicNext hm0 i)) (uVec (W.α i.castSucc)) =
      inner ℝ (P.v i) (uVec (W.α i.castSucc)) := by
    have hsub : inner ℝ (P.v (cyclicNext hm0 i) - P.v i) (uVec (W.α i.castSucc)) = 0 := by
      rw [W.ht_edge i, real_inner_smul_left, inner_plane_eq]
      simp only [tVec, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [inner_sub_left] at hsub; linarith
  have ht_diff : inner ℝ (P.v (cyclicNext hm0 i)) (tVec (W.α i.castSucc)) -
      inner ℝ (P.v i) (tVec (W.α i.castSucc)) = dist (P.v i) (P.v (cyclicNext hm0 i)) := by
    rw [← inner_sub_left, W.ht_edge i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_tVec, one_pow, mul_one]
  have hdet_eq : det2 (P.v i) (P.v (cyclicNext hm0 i)) =
      inner ℝ (P.v i) (uVec (W.α i.castSucc)) * dist (P.v i) (P.v (cyclicNext hm0 i)) := by
    have hsub : P.v (cyclicNext hm0 i) = P.v i + (P.v (cyclicNext hm0 i) - P.v i) := by abel
    conv_lhs => rw [hsub, det2_add_right, det2_self, zero_add, W.ht_edge i, det2_smul_right,
      det2_anticomm, det2_tVec_eq_neg_inner_uVec]
    ring
  rw [hu_eq, ← mul_sub, ht_diff, hdet_eq]

/-- Refines `sum_edgeArc_support_eq_two_mul_polyArea` onto the folded `r`-arc partition `W.β` of
`[α₀, α₀ + π]`: the sum of `(h₁² - d₁²) + (h₂² - d₂²)` over the `r` arcs equals `2 * polyArea P`. -/
lemma sum_widthPartition_support_eq_two_mul_polyArea {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        ((inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k))) (uVec θ) ^ 2 -
          inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k))) (tVec θ) ^ 2) +
         (inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) (uVec (θ + Real.pi)) ^ 2 -
          inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) (tVec (θ + Real.pi)) ^ 2)) =
      2 * polyArea P := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  -- Helper: on any partition refining `W.α`, piecewise integrals of `f_i = h_i² - h_i'²` sum to `2 * polyArea P`.
  -- Build the `2 * W.r` partition of `[α₀, α₀ + 2π]` directly!
  let γ : Fin (2 * W.r + 1) → ℝ := fun k =>
    if hk : k.1 < W.r then W.β ⟨k.1, by omega⟩
    else W.β ⟨k.1 - W.r, by omega⟩ + Real.pi
  let idx : Fin (2 * W.r) → Fin m := fun k =>
    if hk : k.1 < W.r then W.iPos ⟨k.1, hk⟩ else W.iNeg ⟨k.1 - W.r, by omega⟩
  have hγ_mono : StrictMono γ := by
    intro a b hab
    by_cases ha : a.1 < W.r <;> by_cases hb : b.1 < W.r
    · simp only [γ, ha, hb, ↓reduceDIte]
      exact W.hβ_strict (show (⟨a.1, by omega⟩ : Fin (W.r + 1)) < ⟨b.1, by omega⟩ from hab)
    · simp only [γ, ha, hb, ↓reduceDIte]
      have h1 : W.β ⟨a.1, by omega⟩ < W.β (Fin.last W.r) := W.hβ_strict (by change a.1 < W.r; exact ha)
      have h2 : W.β 0 ≤ W.β ⟨b.1 - W.r, by omega⟩ := W.hβ_strict.monotone (Fin.zero_le _)
      linarith [W.hβ0, W.hβlast]
    · omega
    · simp only [γ, ha, hb, ↓reduceDIte]
      have hlt : W.β ⟨a.1 - W.r, by omega⟩ < W.β ⟨b.1 - W.r, by omega⟩ :=
        W.hβ_strict (show (⟨a.1 - W.r, by omega⟩ : Fin (W.r + 1)) < ⟨b.1 - W.r, by omega⟩ by
          change a.1 - W.r < b.1 - W.r; omega)
      linarith
  have hγ_sub : ∀ k : Fin (2 * W.r),
      W.α (idx k).castSucc ≤ γ k.castSucc ∧ γ k.succ ≤ W.α (idx k).succ := by
    intro k
    by_cases hk : k.1 < W.r
    · have hk1 : k.1 + 1 ≤ W.r := by omega
      simp only [idx, hk, ↓reduceDIte]
      have hcast : γ k.castSucc = W.β (⟨k.1, hk⟩ : Fin W.r).castSucc := by simp [γ, hk]
      have hsucc : γ k.succ = W.β (⟨k.1, hk⟩ : Fin W.r).succ := by
        by_cases hk' : k.1 + 1 < W.r
        · simp [γ, hk']
        · have heq : k.1 + 1 = W.r := by omega
          simp only [γ, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
          have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
          have hlast : (⟨k.1, hk⟩ : Fin W.r).succ = Fin.last W.r := Fin.ext (by simp [heq])
          rw [h0, hlast, W.hβ0, W.hβlast]
      rw [hcast, hsucc]; exact W.hiPos_sub ⟨k.1, hk⟩
    · simp only [idx, hk, ↓reduceDIte]
      have hcast : γ k.castSucc = W.β (⟨k.1 - W.r, by omega⟩ : Fin W.r).castSucc + Real.pi := by
        simp [γ, hk]
      have hsucc : γ k.succ = W.β (⟨k.1 - W.r, by omega⟩ : Fin W.r).succ + Real.pi := by
        have hk2 : ¬ (k.1 + 1 < W.r) := by omega
        simp only [γ, Fin.val_succ, hk2, ↓reduceDIte]
        congr 2; apply Fin.ext; simp; omega
      rw [hcast, hsucc]; exact W.hiNeg_sub ⟨k.1 - W.r, by omega⟩
  -- Every `W.α j` (`j : Fin (m + 1)`) equals `γ c` for some `c : Fin (2 * W.r + 1)`!
  have hγ_hits : ∀ j : Fin (m + 1), ∃ c : Fin (2 * W.r + 1), γ c = W.α j := by
    intro j
    by_cases hj : j.1 < m
    · set jm : Fin m := ⟨j.1, hj⟩
      have hjm : jm.castSucc = j := Fin.ext rfl
      obtain ⟨k, hk⟩ := W.hfold_mem jm
      by_cases hlt : W.α jm.castSucc < W.α 0 + Real.pi
      · simp only [hlt, ↓reduceIte] at hk
        refine ⟨⟨k.1, by omega⟩, ?_⟩
        simp only [γ, k.2, ↓reduceDIte]
        exact (show W.β ⟨k.1, by omega⟩ = W.β k.castSucc from rfl).trans (hk.trans (congrArg W.α hjm))
      · simp only [hlt, ↓reduceIte] at hk
        refine ⟨⟨k.1 + W.r, by omega⟩, ?_⟩
        have hnot : ¬ (k.1 + W.r < W.r) := by omega
        simp only [γ, hnot, ↓reduceDIte, Nat.add_sub_cancel]
        have : W.β ⟨k.1, by omega⟩ = W.β k.castSucc := rfl
        rw [this, hk, hjm]; ring
    · have hlast : j = Fin.last m := Fin.ext (by simp; omega)
      refine ⟨Fin.last (2 * W.r), ?_⟩
      have hnot : ¬ (2 * W.r < W.r) := by have := W.hr_ge2; omega
      simp only [γ, Fin.val_last, hnot, ↓reduceDIte, show 2 * W.r - W.r = W.r by omega]
      have h1 : (⟨W.r, by omega⟩ : Fin (W.r + 1)) = Fin.last W.r := rfl
      rw [h1, hlast, W.hβlast, W.hα_wrap]; ring
  -- Rewrite the LHS as the sum over `Fin (2 * W.r)`!
  have hlhs_eq :
      (∑ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ,
          ((inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ) ^ 2 -
            inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ) ^ 2) +
           (inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec (θ + Real.pi)) ^ 2 -
            inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec (θ + Real.pi)) ^ 2))) =
      ∑ k : Fin (2 * W.r),
        ∫ θ in γ k.castSucc..γ k.succ,
          (inner ℝ (P.v (cyclicNext hm0 (idx k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext hm0 (idx k))) (tVec θ) ^ 2) := by
    have hadd : ∀ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ,
          ((inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ) ^ 2 -
            inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ) ^ 2) +
           (inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec (θ + Real.pi)) ^ 2 -
            inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec (θ + Real.pi)) ^ 2)) =
        (∫ θ in W.β k.castSucc..W.β k.succ,
          (inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ) ^ 2)) +
        (∫ θ in (W.β k.castSucc + Real.pi)..(W.β k.succ + Real.pi),
          (inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2)) := by
      intro k
      have hc1 : Continuous (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ) ^ 2 -
          inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ) ^ 2) := by
        have h1 : Continuous (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ)) := by
          have : (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (uVec θ)) =
              fun θ => P.v (cyclicNext hm0 (W.iPos k)) 0 * Real.cos θ +
                P.v (cyclicNext hm0 (W.iPos k)) 1 * Real.sin θ := by
            ext θ; rw [inner_plane_eq]; simp [uVec]
          rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
        have h2 : Continuous (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ)) := by
          have : (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iPos k))) (tVec θ)) =
              fun θ => P.v (cyclicNext hm0 (W.iPos k)) 0 * (-Real.sin θ) +
                P.v (cyclicNext hm0 (W.iPos k)) 1 * Real.cos θ := by
            ext θ; rw [inner_plane_eq]; simp [tVec]
          rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
        exact (h1.pow 2).sub (h2.pow 2)
      have hc2 : Continuous (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) := by
        have h1 : Continuous (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ)) := by
          have : (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ)) =
              fun θ => P.v (cyclicNext hm0 (W.iNeg k)) 0 * Real.cos θ +
                P.v (cyclicNext hm0 (W.iNeg k)) 1 * Real.sin θ := by
            ext θ; rw [inner_plane_eq]; simp [uVec]
          rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
        have h2 : Continuous (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ)) := by
          have : (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ)) =
              fun θ => P.v (cyclicNext hm0 (W.iNeg k)) 0 * (-Real.sin θ) +
                P.v (cyclicNext hm0 (W.iNeg k)) 1 * Real.cos θ := by
            ext θ; rw [inner_plane_eq]; simp [tVec]
          rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
        exact (h1.pow 2).sub (h2.pow 2)
      have hc2_shift : Continuous (fun θ =>
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec (θ + Real.pi)) ^ 2 -
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec (θ + Real.pi)) ^ 2) :=
        hc2.comp (continuous_id.add continuous_const)
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2_shift.intervalIntegrable _ _)]
      congr 1
      exact intervalIntegral.integral_comp_add_right
        (fun θ => inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) Real.pi
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [fin_sum_two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hi : idx ⟨k.1, by omega⟩ = W.iPos k := by simp [idx, k.2]
      have hc : γ (⟨k.1, by omega⟩ : Fin (2 * W.r)).castSucc = W.β k.castSucc := by
        simp only [γ, Fin.val_castSucc, k.2, ↓reduceDIte]; rfl
      have hs : γ (⟨k.1, by omega⟩ : Fin (2 * W.r)).succ = W.β k.succ := by
        by_cases hk' : k.1 + 1 < W.r
        · simp only [γ, Fin.val_succ, hk', ↓reduceDIte]; rfl
        · have heq : k.1 + 1 = W.r := by omega
          simp only [γ, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
          have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
          have hlast : k.succ = Fin.last W.r := Fin.ext (by simp [heq])
          rw [h0, hlast, W.hβ0, W.hβlast]
      rw [hi, hc, hs]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hnot : ¬ (W.r + k.1 < W.r) := by omega
      have hnot2 : ¬ (W.r + k.1 + 1 < W.r) := by omega
      have hi : idx ⟨W.r + k.1, by omega⟩ = W.iNeg k := by
        simp only [idx, hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
      have hc : γ (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).castSucc = W.β k.castSucc + Real.pi := by
        simp only [γ, Fin.val_castSucc, hnot, ↓reduceDIte]; congr 2; apply Fin.ext; simp
      have hs : γ (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).succ = W.β k.succ + Real.pi := by
        simp only [γ, Fin.val_succ, hnot2, ↓reduceDIte]; congr 2; apply Fin.ext; simp; omega
      rw [hi, hc, hs]
  rw [hlhs_eq, ← sum_edgeArc_support_eq_two_mul_polyArea P W]
  -- Group `Fin (2 * W.r)` by fiber `idx k = i` and telescope exact antiderivatives on each fiber!
  simp_rw [integral_inner_uVec_sq_sub_tVec_sq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c₁, hc₁⟩ := hγ_hits i.castSucc
  obtain ⟨c₂, hc₂⟩ := hγ_hits i.succ
  have hc12 : c₁ < c₂ := hγ_mono.lt_iff_lt.1 (by rw [hc₁, hc₂]; exact W.hα_strict (Fin.castSucc_lt_succ (i := i)))
  have hfib_eq : Finset.univ.filter (fun k : Fin (2 * W.r) => idx k = i) =
      Finset.univ.filter (fun k : Fin (2 * W.r) => c₁.1 ≤ k.1 ∧ k.1 < c₂.1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hki
      have hsub := hγ_sub k; rw [hki, ← hc₁, ← hc₂] at hsub
      have h1 : c₁ ≤ k.castSucc := hγ_mono.le_iff_le.1 hsub.1
      have h2 : k.succ ≤ c₂ := hγ_mono.le_iff_le.1 hsub.2
      exact ⟨h1, by change k.1 + 1 ≤ c₂.1 at h2; omega⟩
    · rintro ⟨h1, h2⟩
      have hsub := hγ_sub k
      have hlt : γ k.castSucc < γ k.succ := hγ_mono (Fin.castSucc_lt_succ (i := k))
      have ha1 : W.α i.castSucc ≤ γ k.castSucc := by rw [← hc₁]; exact hγ_mono.monotone h1
      have ha2 : γ k.succ ≤ W.α i.succ := by
        rw [← hc₂]; exact hγ_mono.monotone (show k.succ ≤ c₂ by change k.1 + 1 ≤ c₂.1; omega)
      -- Intervals `(W.α i, W.α (i+1))` and `(W.α (idx k), W.α (idx k + 1))` overlap on `(γ k, γ (k+1))`
      have hnot_lt : ¬ (idx k < i) := fun hlt' => by
        have : (idx k).succ ≤ i.castSucc := by change (idx k).1 + 1 ≤ i.1; exact hlt'
        linarith [W.hα_strict.monotone this, hsub.2, ha1, hlt]
      have hnot_gt : ¬ (i < idx k) := fun hlt' => by
        have : i.succ ≤ (idx k).castSucc := by change i.1 + 1 ≤ (idx k).1; exact hlt'
        linarith [W.hα_strict.monotone this, hsub.1, ha2, hlt]
      exact le_antisymm (not_lt.1 hnot_gt) (not_lt.1 hnot_lt)
  rw [hfib_eq]
  set v := P.v (cyclicNext hm0 i)
  let F : ℕ → ℝ := fun j =>
    if hj : j ≤ 2 * W.r then inner ℝ v (uVec (γ ⟨j, by omega⟩)) * inner ℝ v (tVec (γ ⟨j, by omega⟩)) else 0
  have hsum_congr :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * W.r) => c₁.1 ≤ k.1 ∧ k.1 < c₂.1),
        (inner ℝ (P.v (cyclicNext hm0 (idx k))) (uVec (γ k.castSucc)) *
           inner ℝ (P.v (cyclicNext hm0 (idx k))) (tVec (γ k.castSucc)) -
         inner ℝ (P.v (cyclicNext hm0 (idx k))) (uVec (γ k.succ)) *
           inner ℝ (P.v (cyclicNext hm0 (idx k))) (tVec (γ k.succ))) =
      ∑ j ∈ Finset.Ico c₁.1 c₂.1, (F j - F (j + 1)) := by
    refine Finset.sum_nbij (fun k => k.1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.2 hk
    · intro a _ b _ hab; exact Fin.ext hab
    · intro j hj; rw [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · intro k hk
      have hki : idx k = i := by
        have : k ∈ Finset.univ.filter (fun k : Fin (2 * W.r) => idx k = i) := hfib_eq.symm ▸ hk
        exact (Finset.mem_filter.1 this).2
      rw [hki]
      simp only [F, show k.1 ≤ 2 * W.r by omega, show k.1 + 1 ≤ 2 * W.r by omega, ↓reduceDIte]
      rfl
  rw [hsum_congr]
  have htel : ∀ a b : ℕ, a ≤ b → ∑ j ∈ Finset.Ico a b, (F j - F (j + 1)) = F a - F b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]; ring
  rw [htel c₁.1 c₂.1 (le_of_lt hc12)]
  simp only [F, show c₁.1 ≤ 2 * W.r by omega, show c₂.1 ≤ 2 * W.r by omega, ↓reduceDIte]
  change inner ℝ v (uVec (γ c₁)) * inner ℝ v (tVec (γ c₁)) -
      inner ℝ v (uVec (γ c₂)) * inner ℝ v (tVec (γ c₂)) = _
  rw [hc₁, hc₂]

/-! ### 2. Zero-Fourier Sturm/Wirtinger Inequality & Width Decomposition -/

/-- Elementary Sturm/Wirtinger inequality on a single smooth cosine piece `[a, b] ⊆ (θ₀, θ₀ + π)`:
for `c : Plane`, `∫_a^b (⟨c, tVec θ⟩² - ⟨c, uVec θ⟩²) ≥ cot(b - θ₀) ⟨c, uVec b⟩² - cot(a - θ₀) ⟨c, uVec a⟩²`. -/
private lemma integral_odd_piece_ge_cot_sub (c : Plane) {θ₀ a b : ℝ}
    (hab : a ≤ b) (ha : θ₀ < a) (hb : b < θ₀ + Real.pi) :
    (Real.cos (b - θ₀) / Real.sin (b - θ₀)) * inner ℝ c (uVec b) ^ 2 -
      (Real.cos (a - θ₀) / Real.sin (a - θ₀)) * inner ℝ c (uVec a) ^ 2 ≤
      ∫ θ in a..b, (inner ℝ c (tVec θ) ^ 2 - inner ℝ c (uVec θ) ^ 2) := by
  let F : ℝ → ℝ := fun θ => (Real.cos (θ - θ₀) / Real.sin (θ - θ₀)) * inner ℝ c (uVec θ) ^ 2
  let F' : ℝ → ℝ := fun θ =>
    -(1 / Real.sin (θ - θ₀) ^ 2) * inner ℝ c (uVec θ) ^ 2 +
      (Real.cos (θ - θ₀) / Real.sin (θ - θ₀)) * (2 * inner ℝ c (uVec θ) * inner ℝ c (tVec θ))
  have hsin_pos : ∀ θ ∈ Set.uIcc a b, 0 < Real.sin (θ - θ₀) := by
    intro θ hθ
    rw [Set.uIcc_of_le hab] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have hsn : Real.sin (θ - θ₀) ≠ 0 := (hsin_pos θ hθ).ne'
    have hsub : HasDerivAt (fun t => t - θ₀) 1 θ := (hasDerivAt_id θ).sub_const θ₀
    have hcos : HasDerivAt (fun t => Real.cos (t - θ₀)) (-Real.sin (θ - θ₀)) θ := by
      have h := (Real.hasDerivAt_cos (θ - θ₀)).comp θ hsub
      simpa only [Function.comp_def, mul_one] using h
    have hsin : HasDerivAt (fun t => Real.sin (t - θ₀)) (Real.cos (θ - θ₀)) θ := by
      have h := (Real.hasDerivAt_sin (θ - θ₀)).comp θ hsub
      simpa only [Function.comp_def, mul_one] using h
    have hcot : HasDerivAt (fun t => Real.cos (t - θ₀) / Real.sin (t - θ₀))
        (-(1 / Real.sin (θ - θ₀) ^ 2)) θ := by
      convert hcos.div hsin hsn using 1
      have hsc := Real.sin_sq_add_cos_sq (θ - θ₀)
      field_simp [hsn]; linarith
    have hgsq : HasDerivAt (fun t => inner ℝ c (uVec t) ^ 2)
        (2 * inner ℝ c (uVec θ) * inner ℝ c (tVec θ)) θ := by
      convert (hasDerivAt_inner_uVec c θ).pow 2 using 1; ring
    exact hcot.mul hgsq
  have hF'_cont : ContinuousOn F' (Set.uIcc a b) := by
    have hcu : Continuous (fun θ => inner ℝ c (uVec θ)) := by
      have : (fun θ => inner ℝ c (uVec θ)) = fun θ => c 0 * Real.cos θ + c 1 * Real.sin θ := by
        ext θ; rw [inner_plane_eq]; simp [uVec]
      rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
    have hct : Continuous (fun θ => inner ℝ c (tVec θ)) := by
      have : (fun θ => inner ℝ c (tVec θ)) = fun θ => c 0 * (-Real.sin θ) + c 1 * Real.cos θ := by
        ext θ; rw [inner_plane_eq]; simp [tVec]
      rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
    have hsin_c : Continuous (fun θ => Real.sin (θ - θ₀)) := Real.continuous_sin.comp (continuous_id.sub continuous_const)
    have hcos_c : Continuous (fun θ => Real.cos (θ - θ₀)) := Real.continuous_cos.comp (continuous_id.sub continuous_const)
    refine ContinuousOn.add ?_ ?_
    · exact ((continuousOn_const.div (hsin_c.continuousOn.pow 2)
        fun θ hθ => pow_ne_zero 2 (hsin_pos θ hθ).ne').neg).mul (hcu.continuousOn.pow 2)
    · exact (hcos_c.continuousOn.div hsin_c.continuousOn fun θ hθ => (hsin_pos θ hθ).ne').mul
        ((continuousOn_const.mul hcu.continuousOn).mul hct.continuousOn)
  have hRHS_cont : Continuous (fun θ => inner ℝ c (tVec θ) ^ 2 - inner ℝ c (uVec θ) ^ 2) := by
    have hcu : Continuous (fun θ => inner ℝ c (uVec θ)) := by
      have : (fun θ => inner ℝ c (uVec θ)) = fun θ => c 0 * Real.cos θ + c 1 * Real.sin θ := by
        ext θ; rw [inner_plane_eq]; simp [uVec]
      rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
    have hct : Continuous (fun θ => inner ℝ c (tVec θ)) := by
      have : (fun θ => inner ℝ c (tVec θ)) = fun θ => c 0 * (-Real.sin θ) + c 1 * Real.cos θ := by
        ext θ; rw [inner_plane_eq]; simp [tVec]
      rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
    exact (hct.pow 2).sub (hcu.pow 2)
  have hle_pt : ∀ θ ∈ Set.Icc a b, F' θ ≤ inner ℝ c (tVec θ) ^ 2 - inner ℝ c (uVec θ) ^ 2 := by
    intro θ hθ
    have hsn : Real.sin (θ - θ₀) ≠ 0 := (hsin_pos θ (Set.uIcc_of_le hab ▸ hθ)).ne'
    have hsq := sq_nonneg (inner ℝ c (tVec θ) -
      (Real.cos (θ - θ₀) / Real.sin (θ - θ₀)) * inner ℝ c (uVec θ))
    have hsc := Real.sin_sq_add_cos_sq (θ - θ₀)
    have hid : inner ℝ c (tVec θ) ^ 2 - inner ℝ c (uVec θ) ^ 2 - F' θ =
        (inner ℝ c (tVec θ) - (Real.cos (θ - θ₀) / Real.sin (θ - θ₀)) * inner ℝ c (uVec θ)) ^ 2 := by
      dsimp only [F']; field_simp [hsn]; nlinarith only [hsc]
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF'_cont.intervalIntegrable (μ := volume))
  have hmono := intervalIntegral.integral_mono_on hab (hF'_cont.intervalIntegrable (μ := volume))
    (hRHS_cont.intervalIntegrable a b) hle_pt
  linarith

/-- **Zero-Fourier Sturm/Wirtinger Inequality for the Odd Support Part:**
`0 ≤ ∑ k : Fin W.r, ∫ θ in W.β k..W.β (k+1), (g_k'(θ)² - g_k(θ)²)`. -/
lemma sum_widthPartition_odd_wirtinger {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (W : WidthPartition P) :
    0 ≤ ∑ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k)))) (tVec θ) ^ 2 -
         inner ℝ ((1 / 2 : ℝ) • (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) +
            P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k)))) (uVec θ) ^ 2) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let c : Fin W.r → Plane := fun k =>
    (1 / 2 : ℝ) • (P.v (cyclicNext hm0 (W.iPos k)) + P.v (cyclicNext hm0 (W.iNeg k)))
  -- On `[W.β k, W.β (k+1)]`, `oddSupportFun P θ = inner ℝ (c k) (uVec θ)`!
  have hodd_eq : ∀ (k : Fin W.r) {θ : ℝ}, W.β k.castSucc ≤ θ → θ ≤ W.β k.succ →
      oddSupportFun P θ = inner ℝ (c k) (uVec θ) := by
    intro k θ h1 h2
    have hp := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iPos k)
      ((W.hiPos_sub k).1.trans h1) (h2.trans (W.hiPos_sub k).2)
    have hn := supportFun_eq_on_arc P W.hα_step W.hα_strict W.hα_wrap W.ht_edge (W.iNeg k)
      ((W.hiNeg_sub k).1.trans (by linarith)) ((by linarith : θ + Real.pi ≤ W.β k.succ + Real.pi).trans (W.hiNeg_sub k).2)
    dsimp only [oddSupportFun, c]
    rw [hp, hn, uVec_add_pi, inner_neg_right, real_inner_smul_left, inner_add_left]
    ring
  -- Pick `θ₀ ∈ [W.β 0, W.β (Fin.last W.r)]` with `oddSupportFun P θ₀ = 0` via IVT.
  have hzero : ∃ θ₀ ∈ Set.Icc (W.β 0) (W.β (Fin.last W.r)), oddSupportFun P θ₀ = 0 := by
    have hle : W.β 0 ≤ W.β (Fin.last W.r) := by rw [W.hβ0, W.hβlast]; linarith [Real.pi_pos]
    have hflip : oddSupportFun P (W.β (Fin.last W.r)) = -oddSupportFun P (W.β 0) := by
      rw [W.hβlast, ← W.hβ0, oddSupportFun_add_pi]
    by_cases h0 : oddSupportFun P (W.β 0) ≤ 0
    · exact intermediate_value_Icc hle (continuous_oddSupportFun P).continuousOn ⟨h0, by linarith⟩
    · push Not at h0
      exact intermediate_value_Icc' hle (continuous_oddSupportFun P).continuousOn ⟨by linarith, h0.le⟩
  obtain ⟨θ₀, ⟨hθ₀_lo, hθ₀_hi⟩, hθ₀_zero⟩ := hzero
  have hθ₀_pi_zero : oddSupportFun P (θ₀ + Real.pi) = 0 := by
    rw [oddSupportFun_add_pi, hθ₀_zero, neg_zero]
  obtain ⟨M, hM0, hLip⟩ := oddSupportFun_lipschitz P
  set M_c : ℝ := ∑ k : Fin W.r, ‖c k‖ ^ 2
  have hMc0 : 0 ≤ M_c := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hbound_c : ∀ (k : Fin W.r) (θ : ℝ),
      |inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2| ≤ M_c := by
    intro k θ
    have hcs1 : inner ℝ (c k) (tVec θ) ^ 2 ≤ ‖c k‖ ^ 2 := by
      have h := abs_real_inner_le_norm (c k) (tVec θ)
      rw [norm_tVec, mul_one] at h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at this
    have hcs2 : inner ℝ (c k) (uVec θ) ^ 2 ≤ ‖c k‖ ^ 2 := by
      have h := abs_real_inner_le_norm (c k) (uVec θ)
      rw [norm_uVec, mul_one] at h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at this
    have hle_k : ‖c k‖ ^ 2 ≤ M_c :=
      Finset.single_le_sum (f := fun j : Fin W.r => ‖c j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (inner ℝ (c k) (tVec θ)), hcs2, hle_k],
      by nlinarith [sq_nonneg (inner ℝ (c k) (uVec θ)), hcs1, hle_k]⟩
  -- Define `I := LHS`. We show `-(2 * M_c + π * M^2) * ε ≤ I` for every `ε ∈ (0, π / 4)`.
  set I : ℝ := ∑ k : Fin W.r,
    ∫ θ in W.β k.castSucc..W.β k.succ, (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2)
  -- Express `I` over the shifted `2 * W.r` grid covering `[W.β 0, W.β 0 + 2π]` so `[θ₀ + ε, θ₀ + π - ε]`
  -- sits cleanly inside `[W.β 0, W.β 0 + 2π]`!
  let γ : Fin (2 * W.r + 1) → ℝ := fun k =>
    if hk : k.1 < W.r then W.β ⟨k.1, by omega⟩
    else W.β ⟨k.1 - W.r, by omega⟩ + Real.pi
  let c2 : Fin (2 * W.r) → Plane := fun k =>
    if hk : k.1 < W.r then c ⟨k.1, hk⟩ else c ⟨k.1 - W.r, by omega⟩
  have hodd2 : ∀ (k : Fin (2 * W.r)) {θ : ℝ}, γ k.castSucc ≤ θ → θ ≤ γ k.succ →
      oddSupportFun P θ = inner ℝ (c2 k) (uVec θ) := by
    intro k θ h1 h2
    by_cases hk : k.1 < W.r
    · simp only [c2, hk, ↓reduceDIte]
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
      exact hodd_eq ⟨k.1, hk⟩ h1 h2
    · simp only [c2, hk, ↓reduceDIte]
      have hc : γ k.castSucc = W.β (⟨k.1 - W.r, by omega⟩ : Fin W.r).castSucc + Real.pi := by simp [γ, hk]
      have hs : γ k.succ = W.β (⟨k.1 - W.r, by omega⟩ : Fin W.r).succ + Real.pi := by
        have hk2 : ¬ (k.1 + 1 < W.r) := by omega
        simp only [γ, Fin.val_succ, hk2, ↓reduceDIte]; congr 2; apply Fin.ext; simp; omega
      rw [hc] at h1; rw [hs] at h2
      have hsh := hodd_eq ⟨k.1 - W.r, by omega⟩ (θ := θ - Real.pi) (by linarith) (by linarith)
      have hper : oddSupportFun P θ = -oddSupportFun P (θ - Real.pi) := by
        have := oddSupportFun_add_pi P (θ - Real.pi); rwa [sub_add_cancel] at this
      have hu : uVec (θ - Real.pi) = -uVec θ := by
        have := uVec_add_pi (θ - Real.pi); rw [sub_add_cancel] at this
        exact neg_eq_iff_eq_neg.1 this.symm
      rw [hper, hsh, hu, inner_neg_right, neg_neg]
  have hγ_le : ∀ k : Fin (2 * W.r), γ k.castSucc ≤ γ k.succ := by
    intro k
    by_cases hk : k.1 < W.r
    · by_cases hk' : k.1 + 1 < W.r
      · simp only [γ, Fin.val_castSucc, Fin.val_succ, hk, hk', ↓reduceDIte]
        exact W.hβ_strict.monotone (show (⟨k.1, by omega⟩ : Fin (W.r + 1)) ≤ ⟨k.1 + 1, by omega⟩ by
          change k.1 ≤ k.1 + 1; omega)
      · have heq : k.1 + 1 = W.r := by omega
        simp only [γ, Fin.val_castSucc, Fin.val_succ, hk, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        have h1 : W.β ⟨k.1, by omega⟩ ≤ W.β (Fin.last W.r) := W.hβ_strict.monotone (Fin.le_last _)
        have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
        rw [h0, W.hβ0]; linarith [W.hβlast]
    · have hk2 : ¬ (k.1 + 1 < W.r) := by omega
      simp only [γ, Fin.val_castSucc, Fin.val_succ, hk, hk2, ↓reduceDIte]
      have hle : W.β ⟨k.1 - W.r, by omega⟩ ≤ W.β ⟨k.1 + 1 - W.r, by omega⟩ :=
        W.hβ_strict.monotone (show (⟨k.1 - W.r, by omega⟩ : Fin (W.r + 1)) ≤ ⟨k.1 + 1 - W.r, by omega⟩ by
          change k.1 - W.r ≤ k.1 + 1 - W.r; omega)
      linarith
  have hγ_mono : Monotone γ := by
    intro a b hab
    have : ∀ n : ℕ, ∀ m₁ : ℕ, (h : m₁ + n ≤ 2 * W.r) →
        γ ⟨m₁, by omega⟩ ≤ γ ⟨m₁ + n, by omega⟩ := by
      intro n; induction n with
      | zero => intro _ _; exact le_refl _
      | succ n ih =>
        intro m₁ h
        exact (ih m₁ (by omega)).trans (hγ_le ⟨m₁ + n, by omega⟩)
    simpa [Nat.add_sub_of_le (show a.1 ≤ b.1 from hab)] using this (b.1 - a.1) a.1 (by omega)
  have hγ0 : γ 0 = W.β 0 := by have := W.hr_ge2; simp [γ, show 0 < W.r by omega]
  have hγlast : γ (Fin.last (2 * W.r)) = W.β 0 + 2 * Real.pi := by
    have hnot : ¬ (2 * W.r < W.r) := by have := W.hr_ge2; omega
    simp only [γ, Fin.val_last, hnot, ↓reduceDIte, show 2 * W.r - W.r = W.r by omega]
    have h1 : (⟨W.r, by omega⟩ : Fin (W.r + 1)) = Fin.last W.r := rfl
    rw [h1, W.hβlast, W.hβ0]; ring
  -- Main claim: for any `ε ∈ (0, π / 4)`, `-((2 * M_c) + Real.pi * M ^ 2) * ε ≤ I`.
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 4 →
      -(2 * M_c + Real.pi * M ^ 2) * ε ≤ I := by
    intro ε hε0 hε4
    set A := θ₀ + ε
    set B := θ₀ + Real.pi - ε
    have hAB : A < B := by linarith
    have hA_ge : γ 0 ≤ A := by rw [hγ0]; linarith
    have hB_le : B ≤ γ (Fin.last (2 * W.r)) := by rw [hγlast]; linarith [W.hβ0, W.hβlast]
    -- Clipped endpoints `p k = max A (min B (γ k))`
    let p : Fin (2 * W.r + 1) → ℝ := fun k => max A (min B (γ k))
    have hp0 : p 0 = A := by
      dsimp only [p]; rw [min_eq_right (hA_ge.trans hAB.le), max_eq_left hA_ge]
    have hplast : p (Fin.last (2 * W.r)) = B := by
      dsimp only [p]; rw [min_eq_left hB_le, max_eq_right hAB.le]
    have hp_le : ∀ k : Fin (2 * W.r), p k.castSucc ≤ p k.succ := fun k =>
      max_le_max_left A (min_le_min_left B (hγ_le k))
    have hp_in_AB : ∀ k : Fin (2 * W.r + 1), A ≤ p k ∧ p k ≤ B := fun k =>
      ⟨le_max_left _ _, max_le hAB.le (min_le_left _ _)⟩
    -- Telescoping sum of Sturm/Wirtinger on `[p k, p (k+1)]`!
    let Φ : ℝ → ℝ := fun θ => (Real.cos (θ - θ₀) / Real.sin (θ - θ₀)) * oddSupportFun P θ ^ 2
    have hpiece : ∀ k : Fin (2 * W.r),
        Φ (p k.succ) - Φ (p k.castSucc) ≤
        ∫ θ in p k.castSucc..p k.succ,
          (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2) := by
      intro k
      by_cases hlt : p k.castSucc < p k.succ
      · -- Then `p k.castSucc ≥ γ k.castSucc` and `p k.succ ≤ γ k.succ`!
        have hsub1 : γ k.castSucc ≤ p k.castSucc := by
          dsimp only [p]
          by_cases h1 : γ k.castSucc ≤ B
          · rw [min_eq_right h1]; exact le_max_right _ _
          · push Not at h1
            have h2 : B ≤ γ k.succ := h1.le.trans (hγ_le k)
            have : p k.castSucc = B := by dsimp [p]; rw [min_eq_left h1.le, max_eq_right hAB.le]
            have : p k.succ = B := by dsimp [p]; rw [min_eq_left h2, max_eq_right hAB.le]
            linarith
        have hsub2 : p k.succ ≤ γ k.succ := by
          dsimp only [p]
          by_cases h1 : A ≤ γ k.succ
          · exact max_le h1 (min_le_right _ _)
          · push Not at h1
            have h2 : γ k.castSucc ≤ A := (hγ_le k).trans h1.le
            have : p k.castSucc = A := by dsimp [p]; rw [min_eq_right (h2.trans hAB.le), max_eq_left h2]
            have : p k.succ = A := by dsimp [p]; rw [min_eq_right (h1.le.trans hAB.le), max_eq_left h1.le]
            linarith
        have h1 := hodd2 k hsub1 (hlt.le.trans hsub2)
        have h2 := hodd2 k (hsub1.trans hlt.le) hsub2
        have hsw := integral_odd_piece_ge_cot_sub (c2 k) (θ₀ := θ₀) hlt.le
          (by have h1 := (hp_in_AB k.castSucc).1; dsimp only [A] at h1; linarith)
          (by have h2 := (hp_in_AB k.succ).2; dsimp only [B] at h2; linarith)
        dsimp only [Φ]; rw [h1, h2]; exact hsw
      · have heq : p k.castSucc = p k.succ := le_antisymm (hp_le k) (not_lt.1 hlt)
        rw [heq, sub_self, intervalIntegral.integral_same]
    have htel_Φ : ∑ k : Fin (2 * W.r), (Φ (p k.succ) - Φ (p k.castSucc)) = Φ B - Φ A := by
      have h := fin_sum_sub (fun k : Fin (2 * W.r + 1) => Φ (p k))
      rw [hp0, hplast] at h
      simpa using h
    have hsum_ge : Φ B - Φ A ≤ ∑ k : Fin (2 * W.r),
        ∫ θ in p k.castSucc..p k.succ,
          (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2) := by
      rw [← htel_Φ]; exact Finset.sum_le_sum fun k _ => hpiece k
    -- Bound `Φ B - Φ A ≥ -π * M² * ε`
    have hΦ_ge : -Real.pi * M ^ 2 * ε ≤ Φ B - Φ A := by
      have hsin_ge : (2 / Real.pi) * ε ≤ Real.sin ε :=
        Real.mul_le_sin hε0.le (by linarith)
      have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      have hcos_le : Real.cos ε ≤ 1 := Real.cos_le_one ε
      have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hga : |oddSupportFun P A| ≤ M * ε := by
        have := hLip A θ₀
        rw [hθ₀_zero, sub_zero, show A - θ₀ = ε by ring, abs_of_pos hε0] at this; exact this
      have hgb : |oddSupportFun P B| ≤ M * ε := by
        have := hLip B (θ₀ + Real.pi)
        rw [hθ₀_pi_zero, sub_zero, show B - (θ₀ + Real.pi) = -ε by ring, abs_neg, abs_of_pos hε0] at this
        exact this
      have hga2 : oddSupportFun P A ^ 2 ≤ M ^ 2 * ε ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hga 2; rw [sq_abs, mul_pow] at this; exact this
      have hgb2 : oddSupportFun P B ^ 2 ≤ M ^ 2 * ε ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hgb 2; rw [sq_abs, mul_pow] at this; exact this
      have hΦ_eq : Φ B - Φ A =
          -(Real.cos ε / Real.sin ε) * (oddSupportFun P B ^ 2 + oddSupportFun P A ^ 2) := by
        dsimp only [Φ]
        rw [show B - θ₀ = Real.pi - ε by ring, show A - θ₀ = ε by ring,
          Real.cos_pi_sub, Real.sin_pi_sub]; ring
      rw [hΦ_eq]
      have hratio : Real.cos ε / Real.sin ε ≤ Real.pi / (2 * ε) := by
        rw [div_le_div_iff₀ hsin_pos (by positivity)]
        have h1 : 2 * ε ≤ Real.pi * Real.sin ε := by
          have := mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le
          rwa [show Real.pi * ((2 / Real.pi) * ε) = 2 * ε by field_simp [Real.pi_ne_zero]] at this
        nlinarith only [h1, hcos_le, hε0]
      have hsum2 : oddSupportFun P B ^ 2 + oddSupportFun P A ^ 2 ≤ 2 * M ^ 2 * ε ^ 2 := by linarith
      have hprod : (Real.cos ε / Real.sin ε) * (oddSupportFun P B ^ 2 + oddSupportFun P A ^ 2) ≤
          (Real.pi / (2 * ε)) * (2 * M ^ 2 * ε ^ 2) :=
        mul_le_mul hratio hsum2 (by positivity) (by positivity)
      have hsimp : (Real.pi / (2 * ε)) * (2 * M ^ 2 * ε ^ 2) = Real.pi * M ^ 2 * ε := by
        field_simp [hε0.ne']
      linarith
    -- Now compare the clipped sum on `[A, B]` to the full sum `I` on `[θ₀, θ₀ + π]`!
    -- First, the full sum on `[θ₀, θ₀ + π]` (clipped with `q k = max θ₀ (min (θ₀ + π) (γ k))`) equals `I`!
    let q : Fin (2 * W.r + 1) → ℝ := fun k => max θ₀ (min (θ₀ + Real.pi) (γ k))
    have hq_le : ∀ k : Fin (2 * W.r), q k.castSucc ≤ q k.succ := fun k =>
      max_le_max_left θ₀ (min_le_min_left (θ₀ + Real.pi) (hγ_le k))
    have hclip_diff :
        (∑ k : Fin (2 * W.r),
          ∫ θ in q k.castSucc..q k.succ,
            (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2)) -
        (∑ k : Fin (2 * W.r),
          ∫ θ in p k.castSucc..p k.succ,
            (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2)) ≥ -2 * M_c * ε := by
      -- For each `k`, `q k ≤ p k ≤ p (k+1) ≤ q (k+1)` when `[p k, p (k+1)]` is nonempty,
      -- and generally `|∫_{q_k}^{q_{k+1}} f_k - ∫_{p_k}^{p_{k+1}} f_k| ≤ M_c * ((q_{k+1} - q_k) - (p_{k+1} - p_k))`!
      have hstep_diff : ∀ k : Fin (2 * W.r),
          -(M_c * ((q k.succ - q k.castSucc) - (p k.succ - p k.castSucc))) ≤
          (∫ θ in q k.castSucc..q k.succ,
            (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2)) -
          (∫ θ in p k.castSucc..p k.succ,
            (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2)) := by
        intro k
        let fk : ℝ → ℝ := fun θ => inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2
        have hfk_bnd : ∀ θ : ℝ, |fk θ| ≤ M_c := fun θ => by
          by_cases hk : k.1 < W.r
          · simpa [fk, c2, hk] using hbound_c ⟨k.1, hk⟩ θ
          · simpa [fk, c2, hk] using hbound_c ⟨k.1 - W.r, by omega⟩ θ
        have hfk_cont : Continuous fk := by
          have hcu : Continuous (fun θ => inner ℝ (c2 k) (uVec θ)) := by
            have : (fun θ => inner ℝ (c2 k) (uVec θ)) = fun θ => c2 k 0 * Real.cos θ + c2 k 1 * Real.sin θ := by
              ext θ; rw [inner_plane_eq]; simp [uVec]
            rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
          have hct : Continuous (fun θ => inner ℝ (c2 k) (tVec θ)) := by
            have : (fun θ => inner ℝ (c2 k) (tVec θ)) = fun θ => c2 k 0 * (-Real.sin θ) + c2 k 1 * Real.cos θ := by
              ext θ; rw [inner_plane_eq]; simp [tVec]
            rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
          exact (hct.pow 2).sub (hcu.pow 2)
        have hpiece_bnd : ∀ u v : ℝ, u ≤ v → -(M_c * (v - u)) ≤ ∫ θ in u..v, fk θ := fun u v huv => by
          have h := intervalIntegral.integral_mono_on huv
            (intervalIntegrable_const (a := u) (b := v) (c := -M_c) (μ := volume))
            (hfk_cont.intervalIntegrable u v) (fun θ _ => (abs_le.1 (hfk_bnd θ)).1)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
        by_cases hlt : p k.castSucc < p k.succ
        · have hqp1 : q k.castSucc ≤ p k.castSucc := by
            dsimp only [q, p]
            have h1 : γ k.castSucc ≤ B := by
              by_contra hgt; push Not at hgt
              have : p k.castSucc = B := by dsimp [p]; rw [min_eq_left hgt.le, max_eq_right hAB.le]
              have : p k.succ = B := by dsimp [p]; rw [min_eq_left (hgt.le.trans (hγ_le k)), max_eq_right hAB.le]
              linarith
            rw [min_eq_right h1, min_eq_right (h1.trans (by linarith))]
            exact max_le_max_right _ (by linarith)
          have hqp2 : p k.succ ≤ q k.succ := by
            dsimp only [q, p]
            have h1 : A ≤ γ k.succ := by
              by_contra hgt; push Not at hgt
              have : p k.castSucc = A := by
                dsimp [p]; rw [min_eq_right ((hγ_le k).trans (hgt.le.trans hAB.le)), max_eq_left ((hγ_le k).trans hgt.le)]
              have : p k.succ = A := by
                dsimp [p]; rw [min_eq_right (hgt.le.trans hAB.le), max_eq_left hgt.le]
              linarith
            rw [max_eq_right (le_min hAB.le h1)]
            exact (min_le_min_right _ (by linarith : B ≤ θ₀ + Real.pi)).trans (le_max_right _ _)
          have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
            (hfk_cont.intervalIntegrable (μ := volume) (q k.castSucc) (p k.castSucc))
            (hfk_cont.intervalIntegrable (μ := volume) (p k.castSucc) (p k.succ))
          have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
            (hfk_cont.intervalIntegrable (μ := volume) (q k.castSucc) (p k.succ))
            (hfk_cont.intervalIntegrable (μ := volume) (p k.succ) (q k.succ))
          have hb1 := hpiece_bnd (q k.castSucc) (p k.castSucc) hqp1
          have hb2 := hpiece_bnd (p k.succ) (q k.succ) hqp2
          linarith
        · have heq : p k.castSucc = p k.succ := le_antisymm (hp_le k) (not_lt.1 hlt)
          rw [heq, sub_self, sub_zero, intervalIntegral.integral_same, sub_zero]
          exact hpiece_bnd (q k.castSucc) (q k.succ) (hq_le k)
      have hsum_d := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hstep_diff k
      rw [Finset.sum_sub_distrib] at hsum_d
      have htel_q : ∑ k : Fin (2 * W.r), (q k.succ - q k.castSucc) = Real.pi := by
        have h := fin_sum_sub q
        have hq0 : q 0 = θ₀ := by
          dsimp only [q]; rw [hγ0, min_eq_right (by linarith [Real.pi_pos]), max_eq_left hθ₀_lo]
        have hqlast : q (Fin.last (2 * W.r)) = θ₀ + Real.pi := by
          dsimp only [q]; rw [hγlast, min_eq_left (by linarith [W.hβ0, W.hβlast]),
            max_eq_right (by linarith [Real.pi_pos])]
        rw [hq0, hqlast] at h; linarith
      have htel_p : ∑ k : Fin (2 * W.r), (p k.succ - p k.castSucc) = Real.pi - 2 * ε := by
        have h := fin_sum_sub p
        rw [hp0, hplast] at h; dsimp only [A, B] at h; linarith
      have hsum_lhs : ∑ k : Fin (2 * W.r),
          -(M_c * ((q k.succ - q k.castSucc) - (p k.succ - p k.castSucc))) = -2 * M_c * ε := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, htel_q, htel_p]; ring
      rw [hsum_lhs] at hsum_d; linarith
    -- Finally, show the `q`-clipped sum on `[θ₀, θ₀ + π]` equals `I` (by `π`-periodicity of `fk`)!
    have hq_eq_I :
        (∑ k : Fin (2 * W.r),
          ∫ θ in q k.castSucc..q k.succ,
            (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2)) = I := by
      have hsplit2 :
          (∑ k : Fin (2 * W.r),
            ∫ θ in q k.castSucc..q k.succ,
              (inner ℝ (c2 k) (tVec θ) ^ 2 - inner ℝ (c2 k) (uVec θ) ^ 2)) =
          (∑ k : Fin W.r,
            ∫ θ in q (⟨k.1, by omega⟩ : Fin (2 * W.r)).castSucc..q (⟨k.1, by omega⟩ : Fin (2 * W.r)).succ,
              (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2)) +
          (∑ k : Fin W.r,
            ∫ θ in q (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).castSucc..q (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).succ,
              (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2)) := by
        rw [fin_sum_two_mul]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by simp [c2, k.2]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hnot : ¬ (W.r + k.1 < W.r) := by omega
          simp only [c2, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [hsplit2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      -- Shift the second term back by `-π` onto `[W.β k, min θ₀ (W.β (k+1))]`, complementing `[max θ₀ (W.β k), W.β (k+1)]`!
      have h1a : q (⟨k.1, by omega⟩ : Fin (2 * W.r)).castSucc = max θ₀ (W.β k.castSucc) := by
        dsimp only [q]
        have hc : γ (⟨k.1, by omega⟩ : Fin (2 * W.r)).castSucc = W.β k.castSucc := by
          simp only [γ, Fin.val_castSucc, k.2, ↓reduceDIte]; rfl
        rw [hc, min_eq_right]
        exact (W.hβ_strict.monotone (Fin.le_last k.castSucc)).trans (by rw [W.hβlast, ← W.hβ0]; linarith)
      have h1b : q (⟨k.1, by omega⟩ : Fin (2 * W.r)).succ = max θ₀ (W.β k.succ) := by
        dsimp only [q]
        have hs : γ (⟨k.1, by omega⟩ : Fin (2 * W.r)).succ = W.β k.succ := by
          by_cases hk' : k.1 + 1 < W.r
          · simp only [γ, Fin.val_succ, hk', ↓reduceDIte]; rfl
          · have heq : k.1 + 1 = W.r := by omega
            simp only [γ, Fin.val_succ, heq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
            have h0 : (⟨0, by omega⟩ : Fin (W.r + 1)) = 0 := rfl
            have hlast : k.succ = Fin.last W.r := Fin.ext (by simp [heq])
            rw [h0, hlast, W.hβ0, W.hβlast]
        rw [hs, min_eq_right]
        exact (W.hβ_strict.monotone (Fin.le_last k.succ)).trans (by rw [W.hβlast, ← W.hβ0]; linarith)
      have h2a : q (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).castSucc =
          min θ₀ (W.β k.castSucc) + Real.pi := by
        dsimp only [q]
        have hnot : ¬ (W.r + k.1 < W.r) := by omega
        have hc : γ (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).castSucc = W.β k.castSucc + Real.pi := by
          simp only [γ, Fin.val_castSucc, hnot, ↓reduceDIte]; congr 2; apply Fin.ext; simp
        rw [hc, ← min_add_add_right, max_eq_right]
        exact le_min (by linarith [Real.pi_pos]) (by
          have := W.hβ_strict.monotone (Fin.zero_le k.castSucc); linarith [W.hβ0, W.hβlast])
      have h2b : q (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).succ =
          min θ₀ (W.β k.succ) + Real.pi := by
        dsimp only [q]
        have hnot : ¬ (W.r + k.1 + 1 < W.r) := by omega
        have hs : γ (⟨W.r + k.1, by omega⟩ : Fin (2 * W.r)).succ = W.β k.succ + Real.pi := by
          simp only [γ, Fin.val_succ, hnot, ↓reduceDIte]; congr 2; apply Fin.ext; simp; omega
        rw [hs, ← min_add_add_right, max_eq_right]
        exact le_min (by linarith [Real.pi_pos]) (by
          have := W.hβ_strict.monotone (Fin.zero_le k.succ); linarith [W.hβ0, W.hβlast])
      rw [h1a, h1b, h2a, h2b]
      have hsh :
          ∫ θ in (min θ₀ (W.β k.castSucc) + Real.pi)..(min θ₀ (W.β k.succ) + Real.pi),
            (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2) =
          ∫ θ in min θ₀ (W.β k.castSucc)..min θ₀ (W.β k.succ),
            (inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2) := by
        rw [← intervalIntegral.integral_comp_add_right
          (fun θ => inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2) Real.pi]
        congr 1; ext θ; rw [tVec_add_pi, uVec_add_pi, inner_neg_right, inner_neg_right, neg_sq, neg_sq]
      rw [hsh, add_comm]
      have hcont_k : Continuous (fun θ => inner ℝ (c k) (tVec θ) ^ 2 - inner ℝ (c k) (uVec θ) ^ 2) := by
        have hcu : Continuous (fun θ => inner ℝ (c k) (uVec θ)) := by
          have : (fun θ => inner ℝ (c k) (uVec θ)) = fun θ => c k 0 * Real.cos θ + c k 1 * Real.sin θ := by
            ext θ; rw [inner_plane_eq]; simp [uVec]
          rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
        have hct : Continuous (fun θ => inner ℝ (c k) (tVec θ)) := by
          have : (fun θ => inner ℝ (c k) (tVec θ)) = fun θ => c k 0 * (-Real.sin θ) + c k 1 * Real.cos θ := by
            ext θ; rw [inner_plane_eq]; simp [tVec]
          rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
        exact (hct.pow 2).sub (hcu.pow 2)
      have hle_k : W.β k.castSucc ≤ W.β k.succ := (W.hβ_strict (Fin.castSucc_lt_succ (i := k))).le
      by_cases hle1 : θ₀ ≤ W.β k.castSucc
      · rw [min_eq_left hle1, min_eq_left (hle1.trans hle_k), max_eq_right hle1,
          max_eq_right (hle1.trans hle_k), intervalIntegral.integral_same, zero_add]
      · push Not at hle1
        by_cases hle2 : θ₀ ≤ W.β k.succ
        · rw [min_eq_right hle1.le, min_eq_left hle2, max_eq_left hle1.le, max_eq_right hle2]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hcont_k.intervalIntegrable _ _) (hcont_k.intervalIntegrable _ _)
        · push Not at hle2
          rw [min_eq_right hle1.le, min_eq_right hle2.le, max_eq_left hle1.le, max_eq_left hle2.le,
            intervalIntegral.integral_same, add_zero]
    rw [hq_eq_I] at hclip_diff
    linarith
  -- Deduce `0 ≤ I` by picking `ε` small enough if `I < 0`!
  by_contra hlt; push Not at hlt
  set K : ℝ := 2 * M_c + Real.pi * M ^ 2 + 1
  have hK : 0 < K := by positivity
  set ε : ℝ := min (Real.pi / 8) ((-I) / (2 * K))
  have hε0 : 0 < ε := lt_min (by linarith [Real.pi_pos]) (div_pos (by linarith) (by positivity))
  have hε4 : ε < Real.pi / 4 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hεK : ε ≤ (-I) / (2 * K) := min_le_right _ _
  have h1 := hε_bound ε hε0 hε4
  have h2 : (2 * M_c + Real.pi * M ^ 2) * ε ≤ K * ε := by
    have : 2 * M_c + Real.pi * M ^ 2 ≤ K := by dsimp [K]; linarith
    exact mul_le_mul_of_nonneg_right this hε0.le
  have h3 : K * ε ≤ (-I) / 2 := by
    have := mul_le_mul_of_nonneg_left hεK hK.le
    rwa [show K * ((-I) / (2 * K)) = (-I) / 2 by field_simp [hK.ne']] at this
  linarith

/-- **Key Public Width-Integral Area Inequality (Shared by Track 1 and Track 2):**
For every convex `m`-gon `P : CyclicPoly E m` and width partition `W : WidthPartition P`,
`2 * polyArea P ≤ (1 / 2) * ∑ k : Fin W.r, ∫ θ in W.β k..W.β (k+1), (w_k(θ)² - w_k'(θ)²)`,
where `w_k(θ) = inner ℝ (v (nxt (iPos k)) - v (nxt (iNeg k))) (uVec θ)`. -/
theorem two_mul_polyArea_le_half_sum_width_integral {E : Finset Plane} {m : ℕ}
    (P : CyclicPoly E m) (W : WidthPartition P) :
    2 * polyArea P ≤
      (1 / 2 : ℝ) * ∑ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ,
          (inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) -
              P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext (by have := P.hm; omega) (W.iPos k)) -
              P.v (cyclicNext (by have := P.hm; omega) (W.iNeg k))) (tVec θ) ^ 2) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have harea := sum_widthPartition_support_eq_two_mul_polyArea P W
  have hwirt := sum_widthPartition_odd_wirtinger P W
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
    have hcont_d : Continuous (fun θ => inner ℝ d (uVec θ) ^ 2 - inner ℝ d (tVec θ) ^ 2) := by
      have h1 : Continuous (fun θ => inner ℝ d (uVec θ)) := by
        have : (fun θ => inner ℝ d (uVec θ)) = fun θ => d 0 * Real.cos θ + d 1 * Real.sin θ := by
          ext θ; rw [inner_plane_eq]; simp [uVec]
        rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
      have h2 : Continuous (fun θ => inner ℝ d (tVec θ)) := by
        have : (fun θ => inner ℝ d (tVec θ)) = fun θ => d 0 * (-Real.sin θ) + d 1 * Real.cos θ := by
          ext θ; rw [inner_plane_eq]; simp [tVec]
        rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
      exact (h1.pow 2).sub (h2.pow 2)
    have hcont_c : Continuous (fun θ => inner ℝ c (tVec θ) ^ 2 - inner ℝ c (uVec θ) ^ 2) := by
      have h1 : Continuous (fun θ => inner ℝ c (uVec θ)) := by
        have : (fun θ => inner ℝ c (uVec θ)) = fun θ => c 0 * Real.cos θ + c 1 * Real.sin θ := by
          ext θ; rw [inner_plane_eq]; simp [uVec]
        rw [this]; exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
      have h2 : Continuous (fun θ => inner ℝ c (tVec θ)) := by
        have : (fun θ => inner ℝ c (tVec θ)) = fun θ => c 0 * (-Real.sin θ) + c 1 * Real.cos θ := by
          ext θ; rw [inner_plane_eq]; simp [tVec]
        rw [this]; exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
      exact (h2.pow 2).sub (h1.pow 2)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((hcont_d.const_mul (1 / 2 : ℝ)).intervalIntegrable _ _)
        ((hcont_c.const_mul (2 : ℝ)).intervalIntegrable _ _)]
    congr 1; ext θ
    rw [uVec_add_pi, tVec_add_pi, inner_neg_right, inner_neg_right, neg_sq, neg_sq]
    dsimp only [d, c]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, inner_add_left]
    ring
  rw [← harea]
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-! ### 3. Sharp Polygon Isodiametric Deficit & Unconditional `Ω(n^{1/4})` Hull/Cable Scaling -/

/-- Monotonicity of `k ↦ k * sin (π / k)` for `1 ≤ r ≤ m` via concavity of `sin` on `[0, π]`. -/
private lemma mul_sin_pi_div_mono {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (r : ℝ) * Real.sin (Real.pi / (r : ℝ)) ≤ (m : ℝ) * Real.sin (Real.pi / (m : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrmR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  set x₁ : ℝ := Real.pi / (m : ℝ)
  set x₂ : ℝ := Real.pi / (r : ℝ)
  have hx1_pos : 0 < x₁ := by positivity
  have hx2_le : x₂ ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hr)
  have h12 : x₁ ≤ x₂ := div_le_div_of_nonneg_left Real.pi_pos.le hr_pos hrmR
  set t : ℝ := (r : ℝ) / (m : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hm_pos).2 hrmR
    linarith
  have hcombo : (1 - t) • (0 : ℝ) + t • x₂ = x₁ := by
    dsimp only [t, x₁, x₂, smul_eq_mul]; field_simp [hr_pos.ne', hm_pos.ne']; ring
  have hconc := concaveOn_sin_Icc.2
    (Set.left_mem_Icc.2 Real.pi_pos.le) ⟨by positivity, hx2_le⟩ ht1 ht0 (by ring)
  rw [hcombo, Real.sin_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconc
  have hmul : (m : ℝ) * (t * Real.sin x₂) ≤ (m : ℝ) * Real.sin x₁ :=
    mul_le_mul_of_nonneg_left hconc hm_pos.le
  have hEq : (m : ℝ) * (t * Real.sin x₂) = (r : ℝ) * Real.sin x₂ := by
    dsimp only [t]; field_simp [hm_pos.ne']
  linarith

/-- Elementary bound `sin x ≤ x - x³ / 8` for all `x ∈ [0, π / 3]` (proved via concavity of `sin`
on `[0, π / 3]` and two `monotoneOn_of_deriv_nonneg` steps; zero Taylor API needed). -/
private lemma sin_le_sub_cube_div_eight {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ Real.pi / 3) :
    Real.sin x ≤ x - x ^ 3 / 8 := by
  have hsin_ge_34 : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 3), (3 / 4 : ℝ) * t ≤ Real.sin t := by
    intro t ⟨ht0, ht3⟩
    set s : ℝ := t / (Real.pi / 3)
    have hs0 : 0 ≤ s := div_nonneg ht0 (by positivity)
    have hs1 : 0 ≤ 1 - s := by
      have : s ≤ 1 := (div_le_one (by positivity)).2 ht3
      linarith
    have hcombo : (1 - s) • (0 : ℝ) + s • (Real.pi / 3) = t := by
      dsimp only [s, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring
    have hconc := concaveOn_sin_Icc.2
      (Set.left_mem_Icc.2 Real.pi_pos.le)
      (show Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
      hs1 hs0 (by ring)
    rw [hcombo, Real.sin_zero, Real.sin_pi_div_three, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconc
    -- Need `(3 / 4) * t ≤ (t / (π / 3)) * (√3 / 2)`, i.e. `π ≤ 2 √3` (since `π < 3.15` and `3.15² < 12`).
    have hpi_lt : Real.pi < 2 * Real.sqrt 3 := by
      have h1 := Real.pi_lt_d2
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2 : (3.15 : ℝ) < 2 * Real.sqrt 3 := by nlinarith only [hsq, Real.sqrt_nonneg 3]
      linarith
    have hcoeff : (3 / 4 : ℝ) * t ≤ s * (Real.sqrt 3 / 2) := by
      dsimp only [s]
      rw [show t / (Real.pi / 3) * (Real.sqrt 3 / 2) = t * (3 * Real.sqrt 3 / (2 * Real.pi)) by ring]
      have hfrac : (3 / 4 : ℝ) ≤ 3 * Real.sqrt 3 / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith only [hfrac, ht0]
    exact hcoeff.trans hconc
  let h' : ℝ → ℝ := fun t => 1 - 3 * t ^ 2 / 8 - Real.cos t
  have hh'_mono : MonotoneOn h' (Set.Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact ((continuous_const.sub ((continuous_const.mul (continuous_pow 2)).div_const 8)).sub
        Real.continuous_cos).continuousOn
    · intro t _
      have hd : HasDerivAt h' (Real.sin t - (3 / 4 : ℝ) * t) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - 3 * u ^ 2 / 8) (-(3 / 4 : ℝ) * t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub ((((hasDerivAt_pow 2 t).const_mul 3).div_const 8)) using 1
          ring
        convert h1.sub (Real.hasDerivAt_cos t) using 1; ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := interior_subset ht
      have hd : HasDerivAt h' (Real.sin t - (3 / 4 : ℝ) * t) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - 3 * u ^ 2 / 8) (-(3 / 4 : ℝ) * t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub ((((hasDerivAt_pow 2 t).const_mul 3).div_const 8)) using 1
          ring
        convert h1.sub (Real.hasDerivAt_cos t) using 1; ring
      rw [hd.deriv]; linarith [hsin_ge_34 t hmem]
  have hh'_nn : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 3), 0 ≤ h' t := fun t ht => by
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]; exact hh'_mono ⟨le_refl _, by positivity⟩ ht ht.1
  let h : ℝ → ℝ := fun t => t - t ^ 3 / 8 - Real.sin t
  have hh_mono : MonotoneOn h (Set.Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact ((continuous_id.sub ((continuous_pow 3).div_const 8)).sub Real.continuous_sin).continuousOn
    · intro t _
      have hd : HasDerivAt h (h' t) t := by
        have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 8) (1 - 3 * t ^ 2 / 8) t := by
          have ha : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
          have hb : HasDerivAt (fun u : ℝ => u ^ 3 / 8) (3 * t ^ 2 / 8) t := by
            convert (hasDerivAt_pow 3 t).div_const 8 using 1
          exact ha.sub hb
        exact h1.sub (Real.hasDerivAt_sin t)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt h (h' t) t := by
        have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 8) (1 - 3 * t ^ 2 / 8) t := by
          have ha : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
          have hb : HasDerivAt (fun u : ℝ => u ^ 3 / 8) (3 * t ^ 2 / 8) t := by
            convert (hasDerivAt_pow 3 t).div_const 8 using 1
          exact ha.sub hb
        exact h1.sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]; exact hh'_nn t (interior_subset ht)
  have h0 : h 0 = 0 := by simp [h]
  have hx_ge : 0 ≤ h x := by rw [← h0]; exact hh_mono ⟨le_refl _, by positivity⟩ ⟨hx0, hx3⟩ hx0
  dsimp only [h] at hx_ge; linarith

/-- **All-`m` Polygonal Isodiametric Area Bound** *(classical via central symmetrization
`(P - P) / 2` — cf. Reinhardt 1922, Bonnesen–Fenchel 1934, Sas 1939, Dowker 1944, Schneider 2014 —
proved here via a folded 1D width-partition Sturm/Wirtinger argument without `BoxBM` or 2D `volume`):*
For every convex `m`-gon `P : CyclicPoly E m` (**all** `m ≥ 3`, odd and even alike; the name
`reinhardt_even` reflects only the `(m / 4) * sin (π / m) * D^2` constant shared with a regular
`2m`-gon) of diameter `≤ D`, `polyArea P ≤ (m / 4) * sin (π / m) * D^2`. -/
theorem polyArea_le_reinhardt_even {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (_hD : 0 ≤ D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    polyArea P ≤ ((m : ℝ) / 4) * Real.sin (Real.pi / (m : ℝ)) * D ^ 2 := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨W⟩ := exists_widthPartition P
  have hmain := two_mul_polyArea_le_half_sum_width_integral P W
  have hr_pos : (0 : ℝ) < (W.r : ℝ) := by exact_mod_cast (show 0 < W.r by have := W.hr_ge2; omega)
  have harc : ∀ k : Fin W.r,
      ∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
         inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2) ≤
      D ^ 2 * Real.sin (W.β k.succ - W.β k.castSucc) := by
    intro k
    have hab : W.β k.castSucc ≤ W.β k.succ := (W.hβ_strict (Fin.castSucc_lt_succ (i := k))).le
    have hπ : W.β k.succ - W.β k.castSucc ≤ Real.pi := by
      have h1 : W.β 0 ≤ W.β k.castSucc := W.hβ_strict.monotone (Fin.zero_le _)
      have h2 : W.β k.succ ≤ W.β (Fin.last W.r) := W.hβ_strict.monotone (Fin.le_last _)
      linarith [W.hβ0, W.hβlast]
    have h1 := integral_inner_uVec_sq_sub_tVec_sq_le
      (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) hab hπ
    have hnorm : ‖P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))‖ ≤ D := by
      rw [← dist_eq_norm]; exact hdiam _ (P.v_mem _) _ (P.v_mem _)
    have hsq : ‖P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsin_nn : 0 ≤ Real.sin (W.β k.succ - W.β k.castSucc) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hπ
    exact h1.trans (mul_le_mul_of_nonneg_right hsq hsin_nn)
  have hsum_le :
      (∑ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ,
          (inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (uVec θ) ^ 2 -
           inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec θ) ^ 2)) ≤
      D ^ 2 * ∑ k : Fin W.r, Real.sin (W.β k.succ - W.β k.castSucc) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => harc k
  -- Jensen via `Real.strictConcaveOn_sin_Icc.concaveOn.le_map_sum`
  have hjensen :
      ∑ k : Fin W.r, Real.sin (W.β k.succ - W.β k.castSucc) ≤
      (W.r : ℝ) * Real.sin (Real.pi / (W.r : ℝ)) := by
    have hsum_Δ : ∑ k : Fin W.r, (W.β k.succ - W.β k.castSucc) = Real.pi := by
      have h := fin_sum_sub W.β; rw [W.hβ0, W.hβlast] at h; linarith
    have hconc := concaveOn_sin_Icc.le_map_sum (t := Finset.univ)
      (w := fun _ : Fin W.r => (W.r : ℝ)⁻¹)
      (p := fun k : Fin W.r => W.β k.succ - W.β k.castSucc)
      (fun _ _ => by positivity)
      (by simp [hr_pos.ne'])
      (fun k _ => ⟨by linarith [W.hβ_strict (Fin.castSucc_lt_succ (i := k))], by
        have h1 := W.hβ_strict.monotone (Fin.zero_le k.castSucc)
        have h2 := W.hβ_strict.monotone (Fin.le_last k.succ)
        linarith [W.hβ0, W.hβlast]⟩)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_Δ] at hconc
    rw [← div_eq_inv_mul] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hr_pos.le
    rw [mul_div_cancel₀ _ hr_pos.ne', inv_mul_eq_div] at hmul
    exact hmul
  have hmono : (W.r : ℝ) * Real.sin (Real.pi / (W.r : ℝ)) ≤ (m : ℝ) * Real.sin (Real.pi / (m : ℝ)) :=
    mul_sin_pi_div_mono (by have := W.hr_ge2; omega) W.hr_le
  have hcomb : ∑ k : Fin W.r, Real.sin (W.β k.succ - W.β k.castSucc) ≤
      (m : ℝ) * Real.sin (Real.pi / (m : ℝ)) := hjensen.trans hmono
  have h2 : 2 * polyArea P ≤ (1 / 2 : ℝ) * (D ^ 2 * ((m : ℝ) * Real.sin (Real.pi / (m : ℝ)))) :=
    hmain.trans (mul_le_mul_of_nonneg_left
      (hsum_le.trans (mul_le_mul_of_nonneg_left hcomb (sq_nonneg D))) (by norm_num))
  linarith

/-- Quantitative quadratic deficit form:
`polyArea P ≤ (π / 4 - π³ / (32 * m²)) * D²` for every `P : CyclicPoly E m` (`m ≥ 3`). -/
theorem polyArea_le_isodiametric_deficit {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    polyArea P ≤ (Real.pi / 4 - Real.pi ^ 3 / (32 * (m : ℝ) ^ 2)) * D ^ 2 := by
  have hm := P.hm
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1 := polyArea_le_reinhardt_even P hD hdiam
  have hsin := sin_le_sub_cube_div_eight (x := Real.pi / (m : ℝ)) (by positivity)
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm_ge3)
  have h2 : ((m : ℝ) / 4) * Real.sin (Real.pi / (m : ℝ)) ≤
      Real.pi / 4 - Real.pi ^ 3 / (32 * (m : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (m : ℝ) / 4)
    have hEq : ((m : ℝ) / 4) * (Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 8) =
        Real.pi / 4 - Real.pi ^ 3 / (32 * (m : ℝ) ^ 2) := by
      field_simp [hm_pos.ne']; ring
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg D))

/-- **Unconditional Diameter-vs-Extreme-Points Quadratic Bound (`∀ n ≥ 3`):**
For every `n ≥ 3` and every global `n`-point minimiser `A`,
`Metric.diam A ≤ 3 * (extremePts A).card ^ 2` (so `|extremePts A| ≥ √(D(n)/3)` unconditionally!). -/
theorem diam_le_three_mul_card_extremePts_sq {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    Metric.diam (A : Set Plane) ≤ 3 * ((extremePts A).card : ℝ) ^ 2 := by
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hD_ge1 : (1 : ℝ) ≤ D := by
    have h2 : 1 < A.card := by rw [hA.1.1]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
    exact ((isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2 hx hy hxy).trans
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  have hdiamE : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hx) (extremePts_subset A hy)
  have hpack := card_le_voronoi_packing hA.1.2 P
  rw [hA.1.1] at hpack
  have harea := polyArea_le_isodiametric_deficit P hD_pos.le hdiamE
  have hperim := polyPerim_le_pi_mul_diam P hD_pos.le hdiamE
  have hthue := pi_div_four_mul_minDiam_sq_le n
  rw [← hD_eq] at hthue
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set m : ℝ := ((extremePts A).card : ℝ)
  have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast (show 0 < (extremePts A).card by omega)
  -- Multiply packing bound by `√3 / 2` and combine with `(π / 4) D² ≤ (√3 / 2) n`:
  have hcomb : (Real.pi / 4) * D ^ 2 ≤
      (Real.pi / 4 - Real.pi ^ 3 / (32 * m ^ 2)) * D ^ 2 + (Real.pi / 2) * D + Real.sqrt 3 / 2 := by
    have hmul : (Real.sqrt 3 / 2) * (n : ℝ) ≤
        polyArea P + (1 / 2 : ℝ) * polyPerim P + Real.sqrt 3 / 2 := by
      have h := mul_le_mul_of_nonneg_left hpack (by positivity : 0 ≤ Real.sqrt 3 / 2)
      have hEq : (Real.sqrt 3 / 2) * ((2 / Real.sqrt 3) * polyArea P + (1 / Real.sqrt 3) * polyPerim P + 1) =
          polyArea P + (1 / 2 : ℝ) * polyPerim P + Real.sqrt 3 / 2 := by
        field_simp [hrt3_pos.ne']
      linarith
    linarith
  have hdef : (Real.pi ^ 3 / (32 * m ^ 2)) * D ^ 2 ≤ (Real.pi / 2) * D + Real.sqrt 3 / 2 := by linarith
  -- Since `D ≥ 1`, `(π / 2) D + √3 / 2 ≤ (π / 2 + √3 / 2) D`, and `32 * (π / 2 + √3 / 2) / π³ ≤ 3`!
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hrt3_lt : Real.sqrt 3 < (1.74 : ℝ) := by nlinarith only [hrt3_sq, hrt3_pos]
  have hrhs_le : (Real.pi / 2) * D + Real.sqrt 3 / 2 ≤ ((Real.pi + Real.sqrt 3) / 2) * D := by
    nlinarith only [hD_ge1, hrt3_pos]
  have hstep : Real.pi ^ 3 * D ≤ 16 * (Real.pi + Real.sqrt 3) * m ^ 2 := by
    have hmul : (Real.pi ^ 3 / (32 * m ^ 2)) * D ^ 2 ≤ ((Real.pi + Real.sqrt 3) / 2) * D :=
      hdef.trans hrhs_le
    have hdiv : (Real.pi ^ 3 / (32 * m ^ 2)) * D ≤ (Real.pi + Real.sqrt 3) / 2 := by
      nlinarith only [hmul, hD_pos]
    have hmul2 := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 32 * m ^ 2)
    have hEqL : (Real.pi ^ 3 / (32 * m ^ 2)) * D * (32 * m ^ 2) = Real.pi ^ 3 * D := by
      field_simp [hm_pos.ne']
    linarith
  -- Check `16 * (π + √3) ≤ 3 * π³`: since `π > 3.14` and `√3 < 1.74`,
  -- `16 * (π + 1.74) < 3 * π³` (as `3 π³ - 16 π = π (3 π² - 16) > 3.14 * (3 * 3.14² - 16) = 42.6 > 27.84 = 16 * 1.74`).
  have hconst : 16 * (Real.pi + Real.sqrt 3) ≤ 3 * Real.pi ^ 3 := by
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [hpi_gt]
    have hpi3 : (3.14 : ℝ) * (3 * (3.14 : ℝ) ^ 2 - 16) < Real.pi * (3 * Real.pi ^ 2 - 16) := by
      nlinarith only [hpi_gt, hpi2]
    nlinarith only [hpi3, hrt3_lt]
  have hfin : Real.pi ^ 3 * D ≤ (3 * Real.pi ^ 3) * m ^ 2 :=
    hstep.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg m))
  have hpi3_pos : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
  nlinarith only [hfin, hpi3_pos]

/-- **Unconditional `Ω(n^{1/4})` Extreme-Point Scaling (`∀ n ≥ 3`):**
For every `n ≥ 3` and every global `n`-point minimiser `A`, `(n : ℝ) ≤ 36 * (extremePts A).card ^ 4`
(equivalently `|extremePts A| ≥ (1 / √6) n^{1/4} ≈ 0.408 n^{1/4}`). -/
theorem card_extremePts_fourth_power_ge {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 36 * ((extremePts A).card : ℝ) ^ 4 := by
  set D : ℝ := Metric.diam (A : Set Plane)
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hD_ge1 : (1 : ℝ) ≤ D := by
    have h2 : 1 < A.card := by rw [hA.1.1]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
    exact ((isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2 hx hy hxy).trans
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
  have hdiamE : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hx) (extremePts_subset A hy)
  have hpack := card_le_voronoi_packing hA.1.2 P
  rw [hA.1.1] at hpack
  have harea := polyArea_le_isodiametric_deficit P (by linarith) hdiamE
  have harea_le : polyArea P ≤ (Real.pi / 4) * D ^ 2 := by
    have hnn : 0 ≤ (Real.pi ^ 3 / (32 * ((extremePts A).card : ℝ) ^ 2)) * D ^ 2 := by positivity
    nlinarith only [harea, hnn]
  have hperim := polyPerim_le_pi_mul_diam P (by linarith) hdiamE
  -- `n ≤ (2/√3)(π/4) D² + (1/√3)(π D) + 1 ≤ (π/(2√3) + π/√3 + 1) D² = (3π/(2√3) + 1) D² ≤ 4 D²`!
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (1.73 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hn_le_4D2 : (n : ℝ) ≤ 4 * D ^ 2 := by
    have h1 : (2 / Real.sqrt 3) * polyArea P ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by
      have := mul_le_mul_of_nonneg_left harea_le (by positivity : 0 ≤ 2 / Real.sqrt 3)
      have hEq : (2 / Real.sqrt 3) * ((Real.pi / 4) * D ^ 2) = (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by ring
      linarith
    have h2 : (1 / Real.sqrt 3) * polyPerim P ≤ (Real.pi / Real.sqrt 3) * D ^ 2 := by
      have hD_le_D2 : D ≤ D ^ 2 := by nlinarith only [hD_ge1]
      have := mul_le_mul_of_nonneg_left (hperim.trans (mul_le_mul_of_nonneg_left hD_le_D2 Real.pi_pos.le))
        (by positivity : 0 ≤ 1 / Real.sqrt 3)
      have hEq : (1 / Real.sqrt 3) * (Real.pi * D ^ 2) = (Real.pi / Real.sqrt 3) * D ^ 2 := by ring
      linarith
    have h3 : (1 : ℝ) ≤ D ^ 2 := by nlinarith only [hD_ge1]
    have hcoeff : Real.pi / (2 * Real.sqrt 3) + Real.pi / Real.sqrt 3 + 1 ≤ 4 := by
      have hsum : Real.pi / (2 * Real.sqrt 3) + Real.pi / Real.sqrt 3 = 3 * Real.pi / (2 * Real.sqrt 3) := by
        field_simp [hrt3_pos.ne']; ring
      rw [hsum]
      have hdiv : 3 * Real.pi / (2 * Real.sqrt 3) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi_lt, hrt3_gt]
      linarith
    have htot : (n : ℝ) ≤ (Real.pi / (2 * Real.sqrt 3) + Real.pi / Real.sqrt 3 + 1) * D ^ 2 := by
      nlinarith only [hpack, h1, h2, h3]
    exact htot.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D))
  have hD_le := diam_le_three_mul_card_extremePts_sq hn hA
  have hD2_le : D ^ 2 ≤ (3 * ((extremePts A).card : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hD_le 2
  nlinarith only [hn_le_4D2, hD2_le]

/-- Unordered active diameter cables of a finite planar point set `A`. -/
noncomputable def diamEdges (A : Finset Plane) : Finset (Sym2 Plane) := by
  classical
  exact ((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = Metric.diam (A : Set Plane))).image
    (fun e => s(e.1, e.2))

/-- **Conditional `Ω(n^{1/4})` Active Diameter-Cable Bound (`∀ n ≥ 4`):**
Whenever `Erdos103.h n < ⊤`, every extreme point of an `n`-minimiser `A` has at least one diametral
partner (`UnifiedCaging.frontier_eq_extremePts_of_h_lt_top` + `Release.exists_diam_partner_of_frontier`),
so `(extremePts A).card ≤ 2 * (diamEdges A).card` and `(n : ℝ) ≤ 576 * (diamEdges A).card ^ 4`. -/
theorem card_diamEdges_ge_half_extremePts {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (extremePts A).card ≤ 2 * (diamEdges A).card := by
  classical
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser hn hA
  have hD_pos : 0 < Metric.diam (A : Set Plane) := by
    have h2 : 1 < A.card := by rw [hA.1.1]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
    have h1 := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2 hx hy hxy
    exact lt_of_lt_of_le zero_lt_one (h1.trans (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy))
  have hpartner : ∀ p ∈ extremePts A, ∃ q ∈ A, p ≠ q ∧ dist p q = Metric.diam (A : Set Plane) := by
    intro p hpE
    have hpA : p ∈ A := extremePts_subset A hpE
    have hpfr : p ∈ frontier (convexHull ℝ (A : Set Plane)) := by
      have hEq := frontier_eq_extremePts_of_h_lt_top hn hfin hA
      rw [← hEq] at hpE
      exact (Finset.mem_filter.1 hpE).2
    obtain ⟨q, hqA, hpq⟩ := exists_diam_partner_of_frontier (by omega) hfin hA hncol hpA hpfr
    have hne : p ≠ q := fun h => by rw [h, dist_self] at hpq; linarith
    exact ⟨q, hqA, hne, hpq⟩
  choose partner hpartner_mem hpartner_ne hpartner_dist using hpartner
  let f : Plane → Sym2 Plane := fun p => if hp : p ∈ extremePts A then s(p, partner p hp) else s(p, p)
  have hf_maps : ∀ p ∈ extremePts A, f p ∈ diamEdges A := by
    intro p hp
    simp only [f, hp, ↓reduceDIte, diamEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(p, partner p hp), ⟨⟨extremePts_subset A hp, hpartner_mem p hp⟩,
      hpartner_ne p hp, hpartner_dist p hp⟩, rfl⟩
  have hfib_le : ∀ e ∈ diamEdges A, ((extremePts A).filter (fun p => f p = e)).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      refine (Finset.card_le_card (s := (extremePts A).filter (fun p => f p = s(a, b)))
        (t := {a, b}) fun p hp => ?_).trans (Finset.card_le_two)
      have hp' := Finset.mem_filter.1 hp
      have hfp : s(p, partner p hp'.1) = s(a, b) := by simpa [f, hp'.1] using hp'.2
      rcases Sym2.eq_iff.1 hfp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  calc (extremePts A).card
      = ∑ e ∈ diamEdges A, ((extremePts A).filter (fun p => f p = e)).card :=
        Finset.card_eq_sum_card_fiberwise hf_maps
    _ ≤ ∑ _e ∈ diamEdges A, 2 := Finset.sum_le_sum hfib_le
    _ = 2 * (diamEdges A).card := by rw [Finset.sum_const, smul_eq_mul]; ring

theorem card_diamEdges_fourth_power_ge {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (n : ℝ) ≤ 576 * ((diamEdges A).card : ℝ) ^ 4 := by
  have h1 := card_extremePts_fourth_power_ge (by omega) hA
  have h2 : ((extremePts A).card : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
    exact_mod_cast card_diamEdges_ge_half_extremePts hn hfin hA
  have hpow : ((extremePts A).card : ℝ) ^ 4 ≤ (2 * ((diamEdges A).card : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 4
  nlinarith only [h1, hpow]

/-! ### 4. Sharp `DefectBridge` Upgrade (`∀ m ≥ 5`, `s > n^{1/5}`) -/

/-- Local copy of the `A₂` extreme-point fiber bound (using public `DefectBridge.card_a2_on_sphere_le`,
`Bridge.card_diamPaired_le_normFinset`, and `EisensteinInt.exists_card_normFinset_pow_le`). -/
private lemma a2_defect_extreme_bound_five {n Ce C₀ : ℕ} {X : Finset Plane}
    (hXmin : IsMinimiser n X) (hn4 : 4 ≤ n) (hfin : h n < ⊤)
    (hD_ge_one : (1 : ℝ) ≤ Metric.diam (X : Set Plane))
    (hs1 : 1 ≤ (X.filter (· ∉ a2Lattice)).card)
    (hCe : ∀ M : ℕ, 0 < M → (EisensteinInt.normFinset M).card ^ 250 ≤ Ce * M)
    (hC₀_1 : 1 ≤ C₀) (hC₀_pow : 2 ^ 250 ≤ C₀) (hC₀_Ce : 12 * Ce ≤ C₀) :
    ∃ M_max : ℕ,
      ((extremePts X).card : ℝ) ≤ 3 * ((X.filter (· ∉ a2Lattice)).card : ℝ) * (M_max : ℝ) ∧
      (M_max : ℝ) ^ 250 ≤ (C₀ : ℝ) * Metric.diam (X : Set Plane) ^ 6 := by
  classical
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_pos : 0 < D := by linarith
  set Xlat : Finset Plane := X.filter (· ∈ a2Lattice)
  set Xdef : Finset Plane := X.filter (· ∉ a2Lattice)
  set s : ℕ := Xdef.card
  set Ef : Finset Plane := extremePts X
  have hEf_sub : Ef ⊆ X := extremePts_subset X
  have hXcol : ¬ Collinear ℝ (X : Set Plane) := not_collinear_of_isMinimiser hn4 hXmin
  have hEf_partner : ∀ x ∈ Ef, ∃ y ∈ X, dist x y = D := by
    intro x hxEf
    have hxfr : x ∈ frontier (convexHull ℝ (X : Set Plane)) := by
      have hEq := frontier_eq_extremePts_of_h_lt_top hn4 hfin hXmin
      dsimp only [Ef] at hxEf
      rw [← hEq] at hxEf
      exact (Finset.mem_filter.1 hxEf).2
    exact exists_diam_partner_of_frontier (by omega) hfin hXmin hXcol (hEf_sub hxEf) hxfr
  have hcoord : ∀ x : Plane, x ∈ Xlat → ∃ p : ℤ × ℤ, a2Vec p = x :=
    fun x hx => (Finset.mem_filter.1 hx).2
  choose coord hcoord_eq using hcoord
  set Ef_def : Finset Plane := Ef.filter (· ∉ a2Lattice)
  set Ef_lat_lat : Finset Plane := Ef.filter fun x => x ∈ a2Lattice ∧ ∃ y ∈ Xlat, dist x y = D
  set Ef_lat_def : Finset Plane := Ef.filter fun x => x ∈ a2Lattice ∧ ∃ y ∈ Xdef, dist x y = D
  have hEf_cover : Ef ⊆ Ef_def ∪ (Ef_lat_lat ∪ Ef_lat_def) := by
    intro x hxEf
    by_cases hxa2 : x ∈ a2Lattice
    · obtain ⟨y, hyX, hyd⟩ := hEf_partner x hxEf
      by_cases hya2 : y ∈ a2Lattice
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hxEf, hxa2, y, Finset.mem_filter.2 ⟨hyX, hya2⟩, hyd⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hxEf, hxa2, y, Finset.mem_filter.2 ⟨hyX, hya2⟩, hyd⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxEf, hxa2⟩)
  have hEf_def_le : Ef_def.card ≤ s :=
    Finset.card_le_card fun x hx =>
      Finset.mem_filter.2 ⟨hEf_sub (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have hD6 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ hD_ge_one
  have hCe_le_C₀ : (Ce : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast (by omega : Ce ≤ C₀)
  have h12Ce_le_C₀ : (12 : ℝ) * (Ce : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_Ce
  have h2pow_le_C₀ : (2 : ℝ) ^ 250 ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_pow
  have hlat_lat_pow : (Ef_lat_lat.card : ℝ) ^ 250 ≤ (C₀ : ℝ) * D ^ 6 := by
    by_cases hne : Ef_lat_lat.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀f := Finset.mem_filter.1 hx₀
      obtain ⟨y₀, hy₀, hxy₀⟩ := hx₀f.2.2
      have hx₀lat : x₀ ∈ Xlat := Finset.mem_filter.2 ⟨hEf_sub hx₀f.1, hx₀f.2.1⟩
      have hdiam_Xlat : Metric.diam (Xlat : Set Plane) = D := by
        refine le_antisymm ?_ ?_
        · exact Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
            X.finite_toSet.isBounded
        · rw [← hxy₀]; exact Metric.dist_le_diam_of_mem Xlat.finite_toSet.isBounded hx₀lat hy₀
      set p₀ := coord x₀ hx₀lat
      set q₀ := coord y₀ hy₀
      set M : ℕ := EisensteinInt.natNorm ⟨p₀.1 - q₀.1, p₀.2 - q₀.2⟩
      have hM_eq : Metric.diam (Xlat : Set Plane) ^ 2 = (M : ℝ) := by
        rw [hdiam_Xlat, ← hxy₀, ← hcoord_eq x₀ hx₀lat, ← hcoord_eq y₀ hy₀, dist_a2Vec_sq]
      have hM_pos : 0 < M := by
        have : (0 : ℝ) < (M : ℝ) := by rw [← hM_eq, hdiam_Xlat]; positivity
        exact_mod_cast this
      have hsub_dp : Ef_lat_lat ⊆ diamPaired Xlat := by
        intro x hx
        have hxf := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hEf_sub hxf.1, hxf.2.1⟩, ?_⟩
        rw [hdiam_Xlat]; exact hxf.2.2
      have hcard_le : Ef_lat_lat.card ≤ (EisensteinInt.normFinset M).card :=
        (Finset.card_le_card hsub_dp).trans
          (card_diamPaired_le_normFinset (fun x hx => (Finset.mem_filter.1 hx).2) hM_eq)
      have hpow_nat : Ef_lat_lat.card ^ 250 ≤ Ce * M :=
        (Nat.pow_le_pow_left hcard_le 250).trans (hCe M hM_pos)
      have hpow_R : (Ef_lat_lat.card : ℝ) ^ 250 ≤ (Ce : ℝ) * D ^ 2 := by
        have h1 : ((Ef_lat_lat.card ^ 250 : ℕ) : ℝ) ≤ ((Ce * M : ℕ) : ℝ) := by exact_mod_cast hpow_nat
        rw [Nat.cast_pow, Nat.cast_mul, ← hM_eq, hdiam_Xlat] at h1
        exact h1
      have hD2_le_D6 : D ^ 2 ≤ D ^ 6 := by
        have hD4 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD_ge_one
        have : D ^ 6 = D ^ 2 * D ^ 4 := by ring
        rw [this]; nlinarith only [hD4, sq_nonneg D]
      calc (Ef_lat_lat.card : ℝ) ^ 250
          ≤ (Ce : ℝ) * D ^ 2 := hpow_R
        _ ≤ (Ce : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_left hD2_le_D6 (Nat.cast_nonneg _)
        _ ≤ (C₀ : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_right hCe_le_C₀ (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp only [Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 250 ≠ 0)]
      positivity
  let fiber : Plane → Finset Plane := fun y => Xlat.filter fun u => dist u y = D
  have hfiber_pow : ∀ y ∈ Xdef, ((fiber y).card : ℝ) ^ 250 ≤ (C₀ : ℝ) * D ^ 6 := by
    intro y _
    have hXlat_pair : ∀ u ∈ Xlat, ∀ v ∈ Xlat, dist u v ≤ D := fun u hu v hv =>
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
        (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1
    rcases card_a2_on_sphere_le (fun u hu => (Finset.mem_filter.1 hu).2) hD_pos hXlat_pair
      (y := y) with hle2 | ⟨M', hM'pos, hM'le, hcle⟩
    · have h1 : ((fiber y).card : ℝ) ≤ 2 := by exact_mod_cast hle2
      have h2 : ((fiber y).card : ℝ) ^ 250 ≤ (2 : ℝ) ^ 250 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 250
      calc ((fiber y).card : ℝ) ^ 250
          ≤ (2 : ℝ) ^ 250 := h2
        _ ≤ (C₀ : ℝ) := h2pow_le_C₀
        _ ≤ (C₀ : ℝ) * D ^ 6 := le_mul_of_one_le_right (Nat.cast_nonneg _) hD6
    · have hpow_nat : (fiber y).card ^ 250 ≤ Ce * M' :=
        (Nat.pow_le_pow_left hcle 250).trans (hCe M' hM'pos)
      have hpow_R : ((fiber y).card : ℝ) ^ 250 ≤ (Ce : ℝ) * (M' : ℝ) := by
        have h1 : (((fiber y).card ^ 250 : ℕ) : ℝ) ≤ ((Ce * M' : ℕ) : ℝ) := by exact_mod_cast hpow_nat
        simpa [Nat.cast_pow, Nat.cast_mul] using h1
      calc ((fiber y).card : ℝ) ^ 250
          ≤ (Ce : ℝ) * (M' : ℝ) := hpow_R
        _ ≤ (Ce : ℝ) * (12 * D ^ 6) := mul_le_mul_of_nonneg_left hM'le (Nat.cast_nonneg _)
        _ = (12 * (Ce : ℝ)) * D ^ 6 := by ring
        _ ≤ (C₀ : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_right h12Ce_le_C₀ (by positivity)
  have hXdef_ne : Xdef.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ := Xdef.exists_max_image (fun y => (fiber y).card) hXdef_ne
  set M_max : ℕ := max 1 (max Ef_lat_lat.card (fiber y_max).card)
  have hMmax_1 : 1 ≤ M_max := le_max_left _ _
  have hMmax_ll : Ef_lat_lat.card ≤ M_max := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMmax_fib : ∀ y ∈ Xdef, (fiber y).card ≤ M_max := fun y hy =>
    (hy_max_ge y hy).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMmax_pow : (M_max : ℝ) ^ 250 ≤ (C₀ : ℝ) * D ^ 6 := by
    rcases max_choice 1 (max Ef_lat_lat.card (fiber y_max).card) with h1 | h2
    · rw [show M_max = 1 from h1]; norm_num
      exact le_trans (by exact_mod_cast hC₀_1 : (1 : ℝ) ≤ (C₀ : ℝ))
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hD6)
    · rcases max_choice Ef_lat_lat.card (fiber y_max).card with h3 | h4
      · rw [show M_max = Ef_lat_lat.card from h2.trans h3]; exact hlat_lat_pow
      · rw [show M_max = (fiber y_max).card from h2.trans h4]; exact hfiber_pow y_max hy_max_mem
  have hEf_ld_le : Ef_lat_def.card ≤ s * M_max := by
    have hsub : Ef_lat_def ⊆ Xdef.biUnion fiber := by
      intro x hx
      have hxf := Finset.mem_filter.1 hx
      obtain ⟨y, hy, hyd⟩ := hxf.2.2
      exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hEf_sub hxf.1, hxf.2.1⟩, hyd⟩⟩
    calc Ef_lat_def.card ≤ (Xdef.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Xdef, (fiber y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Xdef, M_max := Finset.sum_le_sum fun y hy => hMmax_fib y hy
      _ = s * M_max := by rw [Finset.sum_const, smul_eq_mul]
  have hk_le : (Ef.card : ℝ) ≤ 3 * (s : ℝ) * (M_max : ℝ) := by
    have hk_nat : Ef.card ≤ s + M_max + s * M_max := by
      have h0 : Ef.card ≤ Ef_def.card + (Ef_lat_lat.card + Ef_lat_def.card) :=
        (Finset.card_le_card hEf_cover).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    have h1 : s ≤ s * M_max := Nat.le_mul_of_pos_right s (by omega)
    have h2 : M_max ≤ s * M_max := Nat.le_mul_of_pos_left M_max hs1
    have h3 : Ef.card ≤ 3 * (s * M_max) := by omega
    have h3R : (Ef.card : ℝ) ≤ ((3 * (s * M_max) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h3R; linarith
  exact ⟨M_max, hk_le, hMmax_pow⟩

/-- **Upgraded Quantitative `A₂`-Defect Bridge Theorem (`∀ m ≥ 5`, Sharp Integer Exponent):**
For every integer `m ≥ 5` (upgrading `DefectBridge.eventually_a2_defect_gt_pow` from `m ≥ 9`),
for all sufficiently large `n`, if `Erdos103.h n < ⊤`, then **every** `n`-point diameter minimiser `A`
places strictly more than `n^{1/m}` points outside **every** isometric copy of `A₂`:
`n < ((A.image f).filter (· ∉ a2Lattice)).card ^ m`. -/
theorem eventually_a2_defect_gt_pow_five (m : ℕ) (hm : 5 ≤ m) :
    ∀ᶠ n in Filter.atTop,
      h n < ⊤ →
        ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
          n < ((A.image f).filter (· ∉ a2Lattice)).card ^ m := by
  obtain ⟨Ce, _, hCe⟩ := EisensteinInt.exists_card_normFinset_pow_le 250
  obtain ⟨C₀, hC₀_1, hC₀_pow, hC₀_Ce⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 ^ 250 ≤ C₀ ∧ 12 * Ce ≤ C₀ :=
    ⟨max (2 ^ 250) (12 * Ce), le_trans (by omega : 1 ≤ 12 * Ce) (le_max_right _ _),
      le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K : ℝ, 0 < K ∧
      K = (27 : ℝ) ^ 250 * (4 : ℝ) ^ 100 * (C₀ : ℝ) ^ 2 :=
    ⟨_, by positivity, rfl⟩
  set N₀ : ℕ := max 1000 (4 * (Nat.ceil K + 1) ^ 2 + 1)
  filter_upwards [eventually_h_eq_top_of_triangularLattice_minimiser,
    Filter.eventually_ge_atTop N₀] with n hbridge hn hfin A hAmin f
  by_contra hle
  push Not at hle
  set X : Finset Plane := A.image f
  have hXmin : IsMinimiser n X := isMinimiser_image_isometry hAmin f
  have hXcard : X.card = n := hXmin.1.1
  set Xdef : Finset Plane := X.filter (· ∉ a2Lattice)
  set s : ℕ := Xdef.card
  by_cases hs0 : s = 0
  · have hXsub : f '' (A : Set Plane) ⊆ a2Lattice := by
      intro y hy
      have hyX : y ∈ X := by simpa [X, Finset.coe_image] using hy
      by_contra hnot
      have : y ∈ Xdef := Finset.mem_filter.2 ⟨hyX, hnot⟩
      have hpos : 0 < s := Finset.card_pos.2 ⟨y, this⟩
      omega
    exact hfin.ne (hbridge ⟨A, hAmin, f, hXsub⟩)
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := by omega
  have hs5 : s ^ 5 ≤ n := (Nat.pow_le_pow_right hs1 hm).trans hle
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_ge_one : (1 : ℝ) ≤ D := by
    have h2 : 1 < X.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
    exact ((isSeparated'_one_iff_dist (X : Set Plane)).1 hXmin.1.2 hx hy hxy).trans
      (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  -- `n ≤ 4 D²` directly from `card_le_voronoi_packing` + `polyArea ≤ (π/4) D²` + `polyPerim ≤ π D`!
  have hn_le_4D2 : (n : ℝ) ≤ 4 * D ^ 2 := by
    have hncol := not_collinear_of_isMinimiser hn4 hXmin
    have hm3 := three_le_card_extremePts_of_not_collinear hncol
    obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hdiamE : ∀ x ∈ extremePts X, ∀ y ∈ extremePts X, dist x y ≤ D := fun x hx y hy =>
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (extremePts_subset X hx) (extremePts_subset X hy)
    have hpack := card_le_voronoi_packing hXmin.1.2 P; rw [hXcard] at hpack
    have harea := polyArea_le_isodiametric_deficit P hD_pos.le hdiamE
    have harea_le : polyArea P ≤ (Real.pi / 4) * D ^ 2 := by
      have hnn : 0 ≤ (Real.pi ^ 3 / (32 * ((extremePts X).card : ℝ) ^ 2)) * D ^ 2 := by positivity
      nlinarith only [harea, hnn]
    have hperim := polyPerim_le_pi_mul_diam P hD_pos.le hdiamE
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3_gt : (1.73 : ℝ) < Real.sqrt 3 := by nlinarith only [hrt3_sq, hrt3_pos]
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have h1 : (2 / Real.sqrt 3) * polyArea P ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by
      have := mul_le_mul_of_nonneg_left harea_le (by positivity : 0 ≤ 2 / Real.sqrt 3)
      have hEq : (2 / Real.sqrt 3) * ((Real.pi / 4) * D ^ 2) = (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by ring
      linarith
    have h2 : (1 / Real.sqrt 3) * polyPerim P ≤ (Real.pi / Real.sqrt 3) * D ^ 2 := by
      have hD_le_D2 : D ≤ D ^ 2 := by nlinarith only [hD_ge_one]
      have := mul_le_mul_of_nonneg_left (hperim.trans (mul_le_mul_of_nonneg_left hD_le_D2 Real.pi_pos.le))
        (by positivity : 0 ≤ 1 / Real.sqrt 3)
      have hEq : (1 / Real.sqrt 3) * (Real.pi * D ^ 2) = (Real.pi / Real.sqrt 3) * D ^ 2 := by ring
      linarith
    have h3 : (1 : ℝ) ≤ D ^ 2 := by nlinarith only [hD_ge_one]
    have hcoeff : Real.pi / (2 * Real.sqrt 3) + Real.pi / Real.sqrt 3 + 1 ≤ 4 := by
      have hsum : Real.pi / (2 * Real.sqrt 3) + Real.pi / Real.sqrt 3 = 3 * Real.pi / (2 * Real.sqrt 3) := by
        field_simp [hrt3_pos.ne']; ring
      rw [hsum]
      have hdiv : 3 * Real.pi / (2 * Real.sqrt 3) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi_lt, hrt3_gt]
      linarith
    exact (show (n : ℝ) ≤ (Real.pi / (2 * Real.sqrt 3) + Real.pi / Real.sqrt 3 + 1) * D ^ 2 by
      nlinarith only [hpack, h1, h2, h3]).trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D))
  have hs5_D2 : (s : ℝ) ^ 5 ≤ 4 * D ^ 2 := by
    have hs5R : (s : ℝ) ^ 5 ≤ (n : ℝ) := by exact_mod_cast hs5
    linarith
  have hD_le_3k2 : D ≤ 3 * ((extremePts X).card : ℝ) ^ 2 :=
    diam_le_three_mul_card_extremePts_sq (by omega) hXmin
  obtain ⟨M_max, hk_le, hMmax_pow⟩ :=
    a2_defect_extreme_bound_five hXmin hn4 hfin hD_ge_one hs1 hCe hC₀_1 hC₀_pow hC₀_Ce
  have hD_step : D ≤ 27 * (s : ℝ) ^ 2 * (M_max : ℝ) ^ 2 := by
    have hk2 : ((extremePts X).card : ℝ) ^ 2 ≤ (3 * (s : ℝ) * (M_max : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
    have hmul : 3 * ((extremePts X).card : ℝ) ^ 2 ≤ 3 * (3 * (s : ℝ) * (M_max : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hk2 (by norm_num)
    have hEq : 3 * (3 * (s : ℝ) * (M_max : ℝ)) ^ 2 = 27 * (s : ℝ) ^ 2 * (M_max : ℝ) ^ 2 := by ring
    linarith
  have hD250 : D ^ 250 ≤ K * D ^ 212 := by
    have h1 : D ^ 250 ≤ (27 * (s : ℝ) ^ 2 * (M_max : ℝ) ^ 2) ^ 250 :=
      pow_le_pow_left₀ hD_pos.le hD_step 250
    have h2 : (27 * (s : ℝ) ^ 2 * (M_max : ℝ) ^ 2) ^ 250 =
        (27 : ℝ) ^ 250 * ((s : ℝ) ^ 5) ^ 100 * ((M_max : ℝ) ^ 250) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have h3 : ((s : ℝ) ^ 5) ^ 100 ≤ (4 * D ^ 2) ^ 100 :=
      pow_le_pow_left₀ (by positivity) hs5_D2 100
    have h4 : ((M_max : ℝ) ^ 250) ^ 2 ≤ ((C₀ : ℝ) * D ^ 6) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMmax_pow 2
    have h5 : (27 : ℝ) ^ 250 * ((s : ℝ) ^ 5) ^ 100 * ((M_max : ℝ) ^ 250) ^ 2 ≤
        (27 : ℝ) ^ 250 * (4 * D ^ 2) ^ 100 * ((C₀ : ℝ) * D ^ 6) ^ 2 := by
      gcongr
    have h6 : (27 : ℝ) ^ 250 * (4 * D ^ 2) ^ 100 * ((C₀ : ℝ) * D ^ 6) ^ 2 = K * D ^ 212 := by
      rw [hK_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      set a1 : ℝ := (27 : ℝ) ^ 250
      set a2 : ℝ := (4 : ℝ) ^ 100
      set a3 : ℝ := (C₀ : ℝ) ^ 2
      have hDpow : D ^ 200 * D ^ 12 = D ^ 212 := by rw [← pow_add]
      calc a1 * (a2 * D ^ 200) * (a3 * D ^ 12)
          = a1 * a2 * a3 * (D ^ 200 * D ^ 12) := by
              rw [← mul_assoc a1 a2, mul_assoc (a1 * a2) (D ^ 200),
                mul_left_comm (D ^ 200) a3, ← mul_assoc (a1 * a2) a3]
        _ = a1 * a2 * a3 * D ^ 212 := by rw [hDpow]
    exact h1.trans (h2.le.trans (h5.trans h6.le))
  have hD_le_K : D ≤ K := by
    have hD212_pos : 0 < D ^ 212 := pow_pos hD_pos 212
    have hD38 : D ≤ D ^ 38 := by
      have : (1 : ℝ) ≤ D ^ 37 := one_le_pow₀ hD_ge_one
      have heq : D ^ 38 = D * D ^ 37 := by ring
      rw [heq]; nlinarith only [this, hD_pos]
    have hmul : D * D ^ 212 ≤ K * D ^ 212 := by
      calc D * D ^ 212 ≤ D ^ 38 * D ^ 212 := mul_le_mul_of_nonneg_right hD38 hD212_pos.le
        _ = D ^ 250 := by rw [← pow_add]
        _ ≤ K * D ^ 212 := hD250
    exact le_of_mul_le_mul_right hmul hD212_pos
  have hn_gt : 4 * (K + 1) ^ 2 < (n : ℝ) := by
    have h1 : 4 * (Nat.ceil K + 1) ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    have h3R : (4 : ℝ) * ((Nat.ceil K : ℝ) + 1) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    nlinarith only [h2, h3R, hK_pos]
  nlinarith only [hn_le_4D2, hD_le_K, hn_gt, hK_pos, hD_pos]

/-- **Upgraded General Unit-Separated Planar Lattice Quantitative Defect Theorem (`∀ m ≥ 5`):**
For EVERY unit-separated planar lattice `Λ(v₁, v₂)` and EVERY integer `m ≥ 5`, for all sufficiently
large `n`, if `Erdos103.h n < ⊤`, then every `n`-point diameter minimiser `A` places strictly more
than `n^{1/m}` points outside every isometric copy of `Λ(v₁, v₂)`. -/
theorem eventually_lattice_defect_gt_pow_five (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    (m : ℕ) (hm : 5 ≤ m) :
    ∀ᶠ n in Filter.atTop,
      h n < ⊤ →
        ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
          n < ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card ^ m := by
  have hcov_ge := sqrt_three_div_two_le_covolume v₁ v₂ hsep
  rcases eq_or_lt_of_le hcov_ge with heq | hgt
  · have hcov_eq : covolume v₁ v₂ = Real.sqrt 3 / 2 := heq.symm
    obtain ⟨φ, hφ⟩ := exists_isometry_planarLattice_eq_a2 v₁ v₂ hsep hcov_eq
    filter_upwards [eventually_a2_defect_gt_pow_five m hm] with n hn hfin A hAmin f
    have h1 := hn hfin A hAmin (f.trans φ)
    have hcard_eq :
        ((A.image (f.trans φ)).filter (· ∉ a2Lattice)).card =
          ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card := by
      have himg : (A.image (f.trans φ)).filter (· ∉ a2Lattice) =
          ((A.image f).filter (· ∉ planarLattice v₁ v₂)).image φ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hz⟩
          refine ⟨f a, ⟨⟨a, ha, rfl⟩, ?_⟩, rfl⟩
          intro hmem
          exact hz (hφ ▸ Set.mem_image_of_mem φ hmem)
        · rintro ⟨w, ⟨⟨a, ha, rfl⟩, hw⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          intro hmem
          rw [← hφ] at hmem
          rcases hmem with ⟨u, hu, huf⟩
          exact hw (φ.injective huf ▸ hu)
      rw [himg, Finset.card_image_of_injective _ φ.injective]
    rwa [hcard_eq] at h1
  · have hcov_pos : 0 < covolume v₁ v₂ := lt_trans (by positivity) hgt
    set c : ℝ := (1 - Real.sqrt 3 / (2 * covolume v₁ v₂)) / 2
    have hc_pos : 0 < c := by
      dsimp only [c]
      have hlt1 : Real.sqrt 3 / (2 * covolume v₁ v₂) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    have hlin0 := eventually_lattice_defect_linear_of_covolume_gt v₁ v₂ hgt (ε := c) hc_pos
    have hlin : ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
        c * (n : ℝ) ≤ ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card := by
      filter_upwards [hlin0] with n hn A hA f
      have h1 := hn A hA f
      have hEq : 1 - Real.sqrt 3 / (2 * covolume v₁ v₂) - c = c := by dsimp [c]; ring
      rwa [hEq] at h1
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, (1 : ℝ) < c ^ 5 * (N₁ : ℝ) ^ 4 := by
      refine ⟨Nat.ceil (1 / c ^ 5) + 2, ?_⟩
      have hc5 : 0 < c ^ 5 := pow_pos hc_pos 5
      have hN_ge : 1 / c ^ 5 + 1 < ((Nat.ceil (1 / c ^ 5) + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (1 / c ^ 5)]
      have hN_ge1 : (1 : ℝ) ≤ ((Nat.ceil (1 / c ^ 5) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ Nat.ceil (1 / c ^ 5) + 2 by omega)
      have hpow : ((Nat.ceil (1 / c ^ 5) + 2 : ℕ) : ℝ) ≤ ((Nat.ceil (1 / c ^ 5) + 2 : ℕ) : ℝ) ^ 4 := by
        have h3 : (1 : ℝ) ≤ ((Nat.ceil (1 / c ^ 5) + 2 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hN_ge1
        nlinarith only [h3, hN_ge1]
      have hmul : 1 + c ^ 5 < c ^ 5 * ((Nat.ceil (1 / c ^ 5) + 2 : ℕ) : ℝ) := by
        have := mul_lt_mul_of_pos_left hN_ge hc5
        rwa [mul_add, mul_one, mul_one_div_cancel hc5.ne'] at this
      nlinarith only [hmul, hpow, hc5]
    filter_upwards [hlin, Filter.eventually_ge_atTop (max 1 N₁)] with n hdef hn _ A hAmin f
    have hcn := hdef A hAmin f
    set s : ℕ := ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs_pos : 1 ≤ s := by
      have : (0 : ℝ) < (s : ℝ) := by nlinarith only [hcn, hc_pos, hn_pos]
      exact_mod_cast this
    have hn5 : (n : ℝ) < (s : ℝ) ^ 5 := by
      have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
      have hN1_pow : (N₁ : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN1_le 4
      have h1 : (1 : ℝ) < c ^ 5 * (n : ℝ) ^ 4 := hN₁.trans_le (mul_le_mul_of_nonneg_left hN1_pow (by positivity))
      have h2 : (c * (n : ℝ)) ^ 5 ≤ (s : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hcn 5
      have h3 : (n : ℝ) < (c * (n : ℝ)) ^ 5 := by
        have : (c * (n : ℝ)) ^ 5 = (c ^ 5 * (n : ℝ) ^ 4) * (n : ℝ) := by ring
        rw [this]; nlinarith only [h1, hn_pos]
      linarith
    have hnat5 : n < s ^ 5 := by exact_mod_cast hn5
    exact lt_of_lt_of_le hnat5 (Nat.pow_le_pow_right hs_pos hm)

end Erdos103
