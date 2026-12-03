module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.Bridge
public import Erdos103.HullDefectScaling
public import Erdos103.CircularityAndWidthStability
public import Erdos103.UnitContactAndDegreeBounds
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Macroscopic Local Ball-Counting Equidistribution, Exact Interior Cavity Bound, and Boundary-Inclusive `8 √D + 1` Global Covering Radius (`WeylEquidistributionAndCavities`)

Self-contained `sorry`-free formalization building strictly on already-compiled public modules
(zero edits to any frozen module):

1. **Convex-Hull Containment (`convexHull_subset_diamHull`):**
   For every finite `A : Finset Plane`, `convexHull ℝ (A : Set Plane) ⊆ diamHull A`.
2. **Disk `A₂`-Lattice Packing Lower Bound (`exists_a2_subset_closedBall_card_ge`; classical
   lattice translation averaging, cf. Thue 1892/1910, Fejes Tóth 1953):**
   For every center `z : Plane` and radius `R ≥ 0`, there exists a unit-separated `A₂`-congruent
   finite set `S ⊆ Metric.closedBall z R` with `(2 * π / √3) * R² ≤ S.card` (translation averaging
   via `Bridge.volume_disk_eq`, `Bridge.a2Map`, `Bridge.det_a2Map`).
3. **Two-Sided Macroscopic Local Ball-Counting (`∀ n ≥ 3`, ZERO `h n < ⊤`; non-trivial at scales `r ≫ D^{1/2}`):**
   - Upper bound (`card_inter_closedBall_le_of_isSeparated`, direct corollary of Oler 1961 / Böröczky Jr. 2004):
     `|(A ∩ closedBall z r)| ≤ (2π / √3) r² + π r + 1`.
   - Strict lower bound (`card_inter_ball_gt_of_isMinimiser`): whenever `1 ≤ r` and
     `closedBall z (r - 1) ⊆ diamHull A`,
     `(2π / √3) (r - 1)² - (π / √3) (√3 / 2 - c_n) D - 1 < |(A ∩ ball z r)|`.
4. **Explicit Interior Cavity Upper Bound (`exists_mem_dist_lt_of_closedBall_subset_diamHull`):**
   Every `z` with `closedBall z ρ ⊆ diamHull A` satisfies `∃ x ∈ A, dist z x < 1 + ρ` at the
   explicit `SharpOler`-derived radius `ρ = √((1/2)(√3/2 - c_n) D + √3 / (2π))`.
5. **Unconditional Boundary-Inclusive Global Covering Radius (`∀ n ≥ 3`, ZERO `h n < ⊤`, ZERO `D > D₀`;
   note that under `h n < ⊤` unit-saturation already gives covering radius `1`, so the novelty here
   is purely unconditional):**
   - `exists_mem_dist_lt_of_mem_diamHull_of_isMinimiser`:
     `∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 8 * √(minDiam n) + 1` (chaining onto Cycle 20's
     public `steiner_annular_circularity_of_isMinimiser`).
   - `exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser`: explicit defect-sensitive upper bound
     `1 + 2 * (E_w + E_out + ρ)` whenever `E_w + E_out + ρ ≤ D / 2` (tighter than `< 8√D + 1`).
-/

open scoped BigOperators Real ENNReal Classical
open MeasureTheory Set

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8

/-! ### 1. Convex Hull Lies Inside the Diametral Hull -/

/-- Every finite planar set's convex hull is contained in its diametral hull `diamHull A`. -/
theorem convexHull_subset_diamHull (A : Finset Plane) :
    convexHull ℝ (A : Set Plane) ⊆ diamHull A := by
  refine convexHull_min (fun x hx y hy => ?_) ?_
  · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab x hx
    have h1 : z₁ ∈ Metric.closedBall x (Metric.diam (A : Set Plane)) := by
      rw [Metric.mem_closedBall]; exact hz₁ x hx
    have h2 : z₂ ∈ Metric.closedBall x (Metric.diam (A : Set Plane)) := by
      rw [Metric.mem_closedBall]; exact hz₂ x hx
    exact Metric.mem_closedBall.1
      (convex_closedBall x (Metric.diam (A : Set Plane)) h1 h2 ha hb hab)

/-! ### 2. `A₂`-Lattice Packing Lower Bound in Any Disk `closedBall z R` -/

/-- **Disk `A₂`-Lattice Packing Lower Bound (`∀ z : Plane, ∀ R ≥ 0`):**
There exists a finite unit-separated `A₂`-congruent set `S ⊆ Metric.closedBall z R` with
`(2 * π / √3) * R² ≤ (S.card : ℝ)`. -/
theorem exists_a2_subset_closedBall_card_ge (z : Plane) {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset Plane,
      IsSeparated' 1 (S : Set Plane) ∧
      IsTriangularLatticeSubset S ∧
      (S : Set Plane) ⊆ Metric.closedBall z R ∧
      (2 * Real.pi / Real.sqrt 3) * R ^ 2 ≤ (S.card : ℝ) := by
  classical
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  by_cases hR0 : R = 0
  · subst hR0
    refine ⟨∅, ?_, ?_, by simp, by simp⟩
    · rw [isSeparated'_one_iff_dist]; simp
    · exact ⟨IsometryEquiv.refl Plane, by simp⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  set Dset : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2}
  set E : Set (ℝ × ℝ) := a2Map ⁻¹' Dset
  have hDmeas : MeasurableSet Dset :=
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hEmeas : MeasurableSet E := hDmeas.preimage a2Map.continuous_of_finiteDimensional.measurable
  have hE_vol : volume E = ENNReal.ofReal ((2 * Real.pi / Real.sqrt 3) * R ^ 2) := by
    have hpre := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (ℝ × ℝ)))
      (f := a2Map) (by rw [det_a2Map]; positivity) Dset
    rw [det_a2Map, abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt 3 / 2)⁻¹), volume_disk_eq hR] at hpre
    rw [hpre, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Real.sqrt 3 / 2)⁻¹)]
    congr 1; field_simp [hrt3.ne']
  set K : ℤ := ⌈2 * R⌉ + 2
  set idx : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  set Q0 : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hQ0_meas : MeasurableSet Q0 := measurableSet_Ico.prod measurableSet_Ico
  have hQ0_vol : volume Q0 = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  have hE_cover : E ⊆ ⋃ p ∈ idx, (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0 := by
    intro ⟨s, t⟩ hst
    have hnorm : s ^ 2 + s * t + t ^ 2 ≤ R ^ 2 := by
      rw [← a2Map_norm_sq (s, t)]; exact hst
    have h4 : (2 * s + t) ^ 2 + 3 * t ^ 2 ≤ 4 * R ^ 2 := by linarith
    have ht_sq : t ^ 2 ≤ 4 * R ^ 2 := by nlinarith only [h4, sq_nonneg (2 * s + t)]
    have hs_sq : s ^ 2 ≤ 4 * R ^ 2 := by
      have : 3 * s ^ 2 + (s + 2 * t) ^ 2 ≤ 4 * R ^ 2 := by linarith
      nlinarith only [this, sq_nonneg (s + 2 * t)]
    have habs_s : |s| ≤ 2 * R := by rw [abs_le]; constructor <;> nlinarith only [hs_sq, hR]
    have habs_t : |t| ≤ 2 * R := by rw [abs_le]; constructor <;> nlinarith only [ht_sq, hR]
    set a : ℤ := ⌊s⌋
    set b : ℤ := ⌊t⌋
    have ha_lo : -K ≤ a := by
      have h4' : ((-K : ℤ) : ℝ) ≤ (a : ℝ) := by
        simp only [K, Int.cast_neg, Int.cast_add, Int.cast_ofNat]
        linarith [(abs_le.1 habs_s).1, Int.sub_one_lt_floor s, Int.le_ceil (2 * R)]
      exact_mod_cast h4'
    have ha_hi : a ≤ K := by
      have h4' : (a : ℝ) ≤ (K : ℝ) := by
        simp only [K, Int.cast_add, Int.cast_ofNat]
        linarith [(abs_le.1 habs_s).2, Int.floor_le s, Int.le_ceil (2 * R)]
      exact_mod_cast h4'
    have hb_lo : -K ≤ b := by
      have h4' : ((-K : ℤ) : ℝ) ≤ (b : ℝ) := by
        simp only [K, Int.cast_neg, Int.cast_add, Int.cast_ofNat]
        linarith [(abs_le.1 habs_t).1, Int.sub_one_lt_floor t, Int.le_ceil (2 * R)]
      exact_mod_cast h4'
    have hb_hi : b ≤ K := by
      have h4' : (b : ℝ) ≤ (K : ℝ) := by
        simp only [K, Int.cast_add, Int.cast_ofNat]
        linarith [(abs_le.1 habs_t).2, Int.floor_le t, Int.le_ceil (2 * R)]
      exact_mod_cast h4'
    refine mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨ha_lo, ha_hi⟩, Finset.mem_Icc.2 ⟨hb_lo, hb_hi⟩⟩, ?_⟩
    refine ⟨(s - a, t - b), ⟨⟨sub_nonneg.2 (Int.floor_le s),
      sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one s)⟩,
      ⟨sub_nonneg.2 (Int.floor_le t), sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one t)⟩⟩, ?_⟩
    ext <;> dsimp <;> ring
  have hsum_le : volume E ≤
      ∫⁻ x in Q0, ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) := by
    have h1 : volume E ≤ ∑ p ∈ idx,
        volume (E ∩ ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0)) := by
      calc volume E
          = volume (E ∩ ⋃ p ∈ idx, (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) := by
            rw [Set.inter_eq_left.2 hE_cover]
        _ = volume (⋃ p ∈ idx, (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0)) := by
            rw [Set.inter_iUnion₂]
        _ ≤ ∑ p ∈ idx, volume (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) :=
            measure_biUnion_finset_le _ _
    have h2 : ∀ p : ℤ × ℤ,
        volume (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) =
        ∫⁻ x in Q0, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := by
      intro p
      set sh : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
      have himg : E ∩ (fun x : ℝ × ℝ => x + sh) '' Q0 =
          (fun x : ℝ × ℝ => x + (-sh)) ⁻¹' (((fun x : ℝ × ℝ => x + sh) ⁻¹' E) ∩ Q0) := by
        ext w
        simp only [mem_inter_iff, mem_image, mem_preimage]
        constructor
        · rintro ⟨hwE, ⟨x, hxQ, rfl⟩⟩
          have : x + sh + -sh = x := by abel
          rw [this]; exact ⟨hwE, hxQ⟩
        · rintro ⟨hwE, hwQ⟩
          refine ⟨by simpa using hwE, ⟨w + -sh, hwQ, by abel⟩⟩
      rw [himg]
      have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
        Measure.prod.instIsAddHaarMeasure _ _
      rw [measure_preimage_add_right volume (-sh)]
      have hm : MeasurableSet ((fun x : ℝ × ℝ => x + sh) ⁻¹' E) :=
        hEmeas.preimage (measurable_id.add_const sh)
      rw [← lintegral_indicator_one (hm.inter hQ0_meas), ← lintegral_indicator hQ0_meas]
      congr 1; ext x
      by_cases h1' : x ∈ Q0 <;> by_cases h2' : x + sh ∈ E <;> simp [h1', h2']
    have h3 : ∑ p ∈ idx,
        ∫⁻ x in Q0, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x =
        ∫⁻ x in Q0, ∑ p ∈ idx,
          ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := by
      rw [lintegral_finsetSum]
      intro p _
      exact measurable_const.indicator (hEmeas.preimage (measurable_id.add_const _))
    have h4 : ∀ x : ℝ × ℝ,
        ∑ p ∈ idx, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) x =
        ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) := by
      intro x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E <;> simp [hp]
    calc volume E
        ≤ ∑ p ∈ idx, volume (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) := h1
      _ = ∑ p ∈ idx, ∫⁻ x in Q0, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x :=
          Finset.sum_congr rfl fun p _ => h2 p
      _ = ∫⁻ x in Q0, ∑ p ∈ idx, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := h3
      _ = ∫⁻ x in Q0, ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) := by simp_rw [h4]
  -- Pigeonhole: there exists `x₀ ∈ Q0` with `count(x₀) ≥ (2π / √3) R²`.
  set target : ℝ := (2 * Real.pi / Real.sqrt 3) * R ^ 2
  have htarget_pos : 0 < target := by positivity
  set kmin : ℕ := ⌈target⌉₊
  have hkmin_pos : 1 ≤ kmin := Nat.one_le_iff_ne_zero.2 (by
    intro h0; have : target ≤ 0 := Nat.ceil_eq_zero.1 h0; linarith)
  have hex : ∃ x₀ ∈ Q0, kmin ≤ (idx.filter fun p => x₀ + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card := by
    by_contra hall
    push Not at hall
    have hle : ∫⁻ x in Q0, ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) ≤
        ∫⁻ _x in Q0, ((kmin - 1 : ℕ) : ℝ≥0∞) := by
      refine setLIntegral_mono_ae' hQ0_meas (Filter.Eventually.of_forall fun x hx => ?_)
      have hlt := hall x hx
      exact_mod_cast (by omega : (idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card ≤ kmin - 1)
    rw [setLIntegral_const, hQ0_vol, mul_one] at hle
    have hvol_le : ENNReal.ofReal target ≤ ENNReal.ofReal ((kmin - 1 : ℕ) : ℝ) := by
      rw [← hE_vol, ENNReal.ofReal_natCast]; exact hsum_le.trans hle
    have hreal_le : target ≤ ((kmin - 1 : ℕ) : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 hvol_le
    have hlt_ceil : ((kmin - 1 : ℕ) : ℝ) < target := by
      have h1 : (kmin : ℝ) < target + 1 := Nat.ceil_lt_add_one htarget_pos.le
      rw [Nat.cast_sub hkmin_pos, Nat.cast_one]; linarith
    linarith
  obtain ⟨x₀, _, hx₀_card⟩ := hex
  set shift : Plane := z + ofPair (a2Map x₀)
  let g : ℤ × ℤ → Plane := fun p => a2Vec p + shift
  have hg_inj : Function.Injective g := fun p q h =>
    a2Vec_injective (add_right_cancel h)
  set S_idx : Finset (ℤ × ℤ) := idx.filter fun p => x₀ + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E
  set S : Finset Plane := S_idx.image g
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [isSeparated'_one_iff_dist]
    intro u hu v hv huv
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨p, _, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨q, _, rfl⟩
    have hpq : p ≠ q := fun h => huv (congrArg g h)
    dsimp only [g]
    rw [dist_add_right]
    exact one_le_dist_a2Vec hpq
  · refine ⟨IsometryEquiv.vaddConst (-shift), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨p, _, rfl⟩
    refine ⟨p, ?_⟩
    simp only [IsometryEquiv.vaddConst_apply, vadd_eq_add, g]
    abel
  · intro u hu
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨p, hpS, rfl⟩
    have hpE : x₀ + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E := (Finset.mem_filter.1 hpS).2
    rw [Metric.mem_closedBall]
    have hsq : dist (g p) z ^ 2 ≤ R ^ 2 := by
      have hsub : g p - z = ofPair (a2Map (x₀ + ((p.1 : ℝ), (p.2 : ℝ)))) := by
        dsimp only [g, shift]
        rw [a2Vec_eq_ofPair_a2Map]
        have : ofPair (a2Map ((p.1 : ℝ), (p.2 : ℝ))) + (z + ofPair (a2Map x₀)) - z =
            ofPair (a2Map x₀) + ofPair (a2Map ((p.1 : ℝ), (p.2 : ℝ))) := by abel
        rw [this, ← ofPair_add, ← map_add]
      rw [dist_eq_norm, hsub, norm_sq_ofPair]
      exact hpE
    nlinarith only [hsq, hR, dist_nonneg (x := g p) (y := z)]
  · rw [Finset.card_image_of_injective S_idx hg_inj]
    have h1 : target ≤ (kmin : ℝ) := Nat.le_ceil target
    have h2 : (kmin : ℝ) ≤ (S_idx.card : ℝ) := by exact_mod_cast hx₀_card
    linarith

/-! ### 3. Two-Sided Local Weyl Ball-Counting (`∀ n ≥ 3`, Zero `h n < ⊤`) -/

/-- **Local Weyl Upper Bound (Universal for Any Unit-Separated Set):**
Any unit-separated planar set `A` has at most `(2π / √3) r² + π r + 1` points in `closedBall z r`. -/
theorem card_inter_closedBall_le_of_isSeparated {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (z : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ((A.filter (· ∈ Metric.closedBall z r)).card : ℝ) ≤
      (2 * Real.pi / Real.sqrt 3) * r ^ 2 + Real.pi * r + 1 := by
  classical
  set S : Finset Plane := A.filter (· ∈ Metric.closedBall z r)
  have hsepS : IsSeparated' 1 (S : Set Plane) :=
    hsep.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hdiamS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * r := by
    intro x hx y hy
    have hxz : dist x z ≤ r := Metric.mem_closedBall.1 (Finset.mem_filter.1 hx).2
    have hyz : dist y z ≤ r := Metric.mem_closedBall.1 (Finset.mem_filter.1 hy).2
    calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ = dist x z + dist y z := by rw [dist_comm z y]
      _ ≤ r + r := add_le_add hxz hyz
      _ = 2 * r := by ring
  have holer := card_le_sharp_oler_of_diam_le (D := 2 * r) (by linarith) hsepS hdiamS
  have heq : (Real.pi / (2 * Real.sqrt 3)) * (2 * r) ^ 2 + (Real.pi / 2) * (2 * r) + 1 =
      (2 * Real.pi / Real.sqrt 3) * r ^ 2 + Real.pi * r + 1 := by ring
  linarith

/-- **Strict Local Weyl Lower Bound (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
Whenever `1 ≤ r` and `closedBall z (r - 1) ⊆ diamHull A` for an `n`-minimiser `A`,
`(2π / √3) (r - 1)² - (π / √3) (√3 / 2 - c_n) D - 1 < |(A ∩ ball z r)|`. -/
theorem card_inter_ball_gt_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (z : Plane) {r : ℝ} (hr : 1 ≤ r)
    (hsub : Metric.closedBall z (r - 1) ⊆ diamHull A) :
    (2 * Real.pi / Real.sqrt 3) * (r - 1) ^ 2 -
        (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n - 1 <
      ((A.filter (· ∈ Metric.ball z r)).card : ℝ) := by
  classical
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  have hD_eq : Metric.diam (A : Set Plane) = D := hA.diam_eq
  have hD_ge1 : 1 ≤ D := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < D := by linarith
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Step 1: `closedBall z (r - 1) ⊆ diamHull A` forces `2 * (r - 1) ≤ D`.
  have h2r_le_D : 2 * (r - 1) ≤ D := by
    have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
    have hPne : (A ×ˢ A).Nonempty := hAne.product hAne
    obtain ⟨pq, hpq_mem, hpq_max⟩ :=
      Finset.exists_max_image (A ×ˢ A) (fun xy => dist xy.1 xy.2) hPne
    rcases Finset.mem_product.1 hpq_mem with ⟨hpA, hqA⟩
    have hdpq : dist pq.1 pq.2 = D := by
      rw [← hD_eq]
      refine le_antisymm (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA) ?_
      exact Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
        hpq_max (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
    have hex_far : ∃ p ∈ A, D / 2 ≤ dist z p := by
      have htri : D ≤ dist z pq.1 + dist z pq.2 := by
        rw [← hdpq, dist_comm z pq.1]; exact dist_triangle pq.1 z pq.2
      by_cases h1 : D / 2 ≤ dist z pq.1
      · exact ⟨pq.1, hpA, h1⟩
      · exact ⟨pq.2, hqA, by linarith⟩
    obtain ⟨p, hp, hzp⟩ := hex_far
    have hzp_pos : 0 < dist z p := by linarith
    set w : Plane := z + ((r - 1) / dist z p) • (z - p)
    have hw_ball : w ∈ Metric.closedBall z (r - 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [w]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        exact div_nonneg (sub_nonneg.2 hr) hzp_pos.le), ← dist_eq_norm,
        div_mul_cancel₀ _ hzp_pos.ne']
    have hw_le_D : dist w p ≤ D := by
      have := hsub hw_ball p hp; rwa [hD_eq] at this
    have hw_eq : dist w p = dist z p + (r - 1) := by
      rw [dist_eq_norm]
      have hdiff : w - p = (1 + (r - 1) / dist z p) • (z - p) := by
        dsimp only [w]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by
        have : 0 ≤ (r - 1) / dist z p := div_nonneg (sub_nonneg.2 hr) hzp_pos.le; linarith),
        ← dist_eq_norm, add_mul, one_mul, div_mul_cancel₀ _ hzp_pos.ne']
    linarith
  -- Step 2: Patch-replace `A ∩ ball z r` with an `A₂`-pack `S ⊆ closedBall z (r - 1)`.
  obtain ⟨S, hS_sep, _, hS_ball, hS_card⟩ := exists_a2_subset_closedBall_card_ge z (sub_nonneg.2 hr)
  set A_in : Finset Plane := A.filter (· ∈ Metric.ball z r)
  set A_out : Finset Plane := A.filter (· ∉ Metric.ball z r)
  set A' : Finset Plane := A_out ∪ S
  have hdisj : Disjoint A_out S := by
    rw [Finset.disjoint_left]
    intro x hxout hxS
    have hnot : x ∉ Metric.ball z r := (Finset.mem_filter.1 hxout).2
    have hdist : dist x z ≤ r - 1 := Metric.mem_closedBall.1 (hS_ball hxS)
    have hball : x ∈ Metric.ball z r := by rw [Metric.mem_ball]; linarith
    exact hnot hball
  have hA'_sep : IsSeparated' 1 (A' : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hxO | hxS <;>
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hyO | hyS
    · exact (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
        (Finset.mem_filter.1 hxO).1 (Finset.mem_filter.1 hyO).1 hxy
    · have hxz : r ≤ dist x z := by
        have hnot := (Finset.mem_filter.1 hxO).2
        rw [Metric.mem_ball, not_lt] at hnot; exact hnot
      have hyz : dist y z ≤ r - 1 := Metric.mem_closedBall.1 (hS_ball hyS)
      have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
      linarith
    · have hyz : r ≤ dist y z := by
        have hnot := (Finset.mem_filter.1 hyO).2
        rw [Metric.mem_ball, not_lt] at hnot; exact hnot
      have hxz : dist x z ≤ r - 1 := Metric.mem_closedBall.1 (hS_ball hxS)
      have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
      rw [dist_comm y x] at htri; linarith
    · exact (isSeparated'_one_iff_dist (S : Set Plane)).1 hS_sep hxS hyS hxy
  have hA'_diam : ∀ x ∈ A', ∀ y ∈ A', dist x y ≤ D := by
    intro x hx y hy
    rcases Finset.mem_union.1 hx with hxO | hxS <;>
    rcases Finset.mem_union.1 hy with hyO | hyS
    · rw [← hD_eq]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (Finset.mem_filter.1 hxO).1 (Finset.mem_filter.1 hyO).1
    · rw [dist_comm, ← hD_eq]
      exact hsub (hS_ball hyS) x (Finset.mem_filter.1 hxO).1
    · rw [← hD_eq]
      exact hsub (hS_ball hxS) y (Finset.mem_filter.1 hyO).1
    · have hxz : dist x z ≤ r - 1 := Metric.mem_closedBall.1 (hS_ball hxS)
      have hyz : dist y z ≤ r - 1 := Metric.mem_closedBall.1 (hS_ball hyS)
      calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
        _ = dist x z + dist y z := by rw [dist_comm z y]
        _ ≤ (r - 1) + (r - 1) := add_le_add hxz hyz
        _ ≤ D := by linarith
  -- Step 3: Strict `SharpOler` upper bound on `A'` + Thue expansion of `n`.
  have hstrict := card_lt_sharp_oler_of_diam_le hD_ge1 hA'_sep hA'_diam
  have hcardA' : (A'.card : ℝ) = (A_out.card : ℝ) + (S.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  have hcardA : (A_in.card : ℝ) + (A_out.card : ℝ) = (n : ℝ) := by
    have hdisj_io : Disjoint A_in A_out := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hunion_io : A_in ∪ A_out = A := by
      ext x; simp only [A_in, A_out, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hb : x ∈ Metric.ball z r
        · exact Or.inl ⟨h, hb⟩
        · exact Or.inr ⟨h, hb⟩
    have : A_in.card + A_out.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj_io, hunion_io, hA.1.1]
    exact_mod_cast this
  have hn_ge : (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + (Real.pi / Real.sqrt 3) * c * D ≤ (n : ℝ) := by
    have hsum : D + c = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
      dsimp only [D, c]; unfold secondOrderDefect; ring
    have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := by
      rw [hsum, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne', hrt3.ne']
    have hdiff : (n : ℝ) - ((Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + (Real.pi / Real.sqrt 3) * c * D) =
        (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by
      rw [hn_eq]; field_simp [hrt3.ne']; ring
    have hc2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
    linarith
  have halg : (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - c) * D =
      (Real.pi / 2) * D - (Real.pi / Real.sqrt 3) * c * D := by
    field_simp [hrt3.ne']
  linarith

/-! ### 4. Exact Interior Cavity Bound & Boundary-Inclusive `8 √D + 1` Covering Radius -/

/-- **Exact Interior Cavity Bound (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
For every `z : Plane` such that `closedBall z ρ ⊆ diamHull A` at the explicit `SharpOler`-derived cavity
radius `ρ := √((1/2)(√3/2 - c_n) D + √3 / (2π))`, there exists `x ∈ A` with `dist z x < 1 + ρ`. -/
theorem exists_mem_dist_lt_of_closedBall_subset_diamHull {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (z : Plane)
    (hsub : Metric.closedBall z
      (Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (2 * Real.pi))) ⊆ diamHull A) :
    ∃ x ∈ A, dist z x < 1 +
      Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (2 * Real.pi)) := by
  classical
  set X : ℝ := (1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
    Real.sqrt 3 / (2 * Real.pi)
  set ρ : ℝ := Real.sqrt X
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg X
  have hX_le_sq : X ≤ ρ ^ 2 := by
    by_cases hX : 0 ≤ X
    · rw [Real.sq_sqrt hX]
    · push Not at hX; linarith [sq_nonneg ρ]
  have hr : 1 ≤ 1 + ρ := by linarith
  have hsub' : Metric.closedBall z ((1 + ρ) - 1) ⊆ diamHull A := by
    simpa [add_sub_cancel_left] using hsub
  have hgt := card_inter_ball_gt_of_isMinimiser hn hA z hr hsub'
  rw [add_sub_cancel_left] at hgt
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hlhs_nn : 0 ≤ (2 * Real.pi / Real.sqrt 3) * ρ ^ 2 -
      (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n - 1 := by
    have hmul : (2 * Real.pi / Real.sqrt 3) * X ≤ (2 * Real.pi / Real.sqrt 3) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left hX_le_sq (by positivity)
    have hval : (2 * Real.pi / Real.sqrt 3) * X =
        (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + 1 := by
      dsimp only [X]; field_simp [Real.pi_pos.ne', hrt3.ne']
    linarith
  have hcard_pos : 0 < (A.filter (· ∈ Metric.ball z (1 + ρ))).card := by
    have : (0 : ℝ) < ((A.filter (· ∈ Metric.ball z (1 + ρ))).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hcard_pos
  rcases Finset.mem_filter.1 hx with ⟨hxA, hxb⟩
  rw [Metric.mem_ball, dist_comm] at hxb
  exact ⟨x, hxA, hxb⟩

/-- Helper: if `closedBall z₀ R_in ⊆ convexHull ℝ A` (`0 ≤ R_in`), then every `z ∈ diamHull A`
satisfies `dist z z₀ ≤ minDiam n - R_in`. -/
private lemma dist_le_diam_sub_inradius_of_mem_diamHull {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A) {z₀ z : Plane} {R_in : ℝ}
    (hR_nn : 0 ≤ R_in) (hin : Metric.closedBall z₀ R_in ⊆ convexHull ℝ (A : Set Plane))
    (hz : z ∈ diamHull A) :
    dist z z₀ ≤ minDiam n - R_in := by
  set D : ℝ := minDiam n
  have hD_eq : Metric.diam (A : Set Plane) = D := hA.diam_eq
  have hconv_sub : convexHull ℝ (A : Set Plane) ⊆ Metric.closedBall z D := by
    refine convexHull_min (fun x hx => ?_) (convex_closedBall z D)
    rw [Metric.mem_closedBall, dist_comm, ← hD_eq]
    exact hz x hx
  by_cases hzz : z = z₀
  · subst hzz
    rw [dist_self]
    have hw : z + !₂[R_in, 0] ∈ Metric.closedBall z R_in := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖(!₂[R_in, 0] : Plane)‖ ^ 2 = R_in ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, hR_nn, norm_nonneg (!₂[R_in, 0] : Plane)]
    have hle : dist (z + !₂[R_in, 0]) z ≤ D := Metric.mem_closedBall.1 (hconv_sub (hin hw))
    have heq : dist (z + !₂[R_in, 0]) z = R_in := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖(!₂[R_in, 0] : Plane)‖ ^ 2 = R_in ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, hR_nn, norm_nonneg (!₂[R_in, 0] : Plane)]
    linarith
  · have hd_pos : 0 < dist z z₀ := dist_pos.2 hzz
    set w : Plane := z₀ + (R_in / dist z z₀) • (z₀ - z)
    have hw_in : w ∈ Metric.closedBall z₀ R_in := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [w]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hR_nn hd_pos.le), ← dist_eq_norm, dist_comm z₀ z,
        div_mul_cancel₀ _ hd_pos.ne']
    have hw_le : dist w z ≤ D := Metric.mem_closedBall.1 (hconv_sub (hin hw_in))
    have hw_eq : dist w z = dist z z₀ + R_in := by
      rw [dist_eq_norm]
      have hdiff : w - z = (1 + R_in / dist z z₀) • (z₀ - z) := by
        dsimp only [w]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by have : 0 ≤ R_in / dist z z₀ := div_nonneg hR_nn hd_pos.le; linarith),
        ← dist_eq_norm, dist_comm z₀ z, add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
    linarith

/-- **Unconditional Boundary-Inclusive Global Covering Radius (`∀ n ≥ 3`, ZERO `h n < ⊤`, ZERO `D > D₀`):**
Every point `z ∈ diamHull A` of an `n`-minimiser `A` (`n ≥ 3`) — including boundary points of
`diamHull A` — lies within distance `< 8 * √(minDiam n) + 1` of some point of `A`. -/
theorem exists_mem_dist_lt_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 8 * Real.sqrt (minDiam n) + 1 := by
  classical
  intro z hz
  set D : ℝ := minDiam n
  have hD_ge1 : 1 ≤ D := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < D := by linarith
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.2 hD_pos
  have hsqrtD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  -- Branch 1: `D ≤ 64` (`√D ≤ 8`), pick any `x ∈ A`.
  by_cases hD64 : D ≤ 64
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hA.1.1]; omega : 0 < A.card)
    have hdx : dist z x ≤ D := by dsimp only [D]; rw [← hA.diam_eq]; exact hz x hx
    have hrt8 : Real.sqrt D ≤ 8 := by nlinarith only [hD64, hsqrtD_sq, hsqrtD_pos]
    have hD_le_8rt : D ≤ 8 * Real.sqrt D := by nlinarith only [hrt8, hsqrtD_sq, hsqrtD_pos]
    exact ⟨x, hx, by linarith⟩
  -- Branch 2: `64 < D` (`8 < √D`), radial pullback onto Cycle 20's inscribed disk `D/2 - 3√D`.
  · push Not at hD64
    have hrt_gt8 : 8 < Real.sqrt D := by nlinarith only [hD64, hsqrtD_sq, hsqrtD_pos]
    have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
    have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
    obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    set z₀ : Plane := steinerCentroid P
    have hin_abs : Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane) :=
      (steiner_annular_circularity_of_isMinimiser hn hA P).2.2
    set R_in : ℝ := D / 2 - 3 * Real.sqrt D
    set R_pull : ℝ := D / 2 - 4 * Real.sqrt D
    have hRpull_pos : 0 < R_pull := by dsimp only [R_pull]; nlinarith only [hrt_gt8, hsqrtD_sq]
    have hRin_pos : 0 < R_in := by dsimp only [R_in, R_pull] at *; linarith
    have hz_dist_le : dist z z₀ ≤ D / 2 + 3 * Real.sqrt D := by
      have := dist_le_diam_sub_inradius_of_mem_diamHull hA hRin_pos.le hin_abs hz
      dsimp only [R_in, D] at *; linarith
    -- Show exact interior cavity radius `ρ < √D`.
    set ρ : ℝ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * D +
      Real.sqrt 3 / (2 * Real.pi))
    have hρ_lt_sqrtD : ρ < Real.sqrt D := by
      have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith only [hrt3_sq, hrt3]
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hc_nn : 0 ≤ secondOrderDefect n := zero_le_secondOrderDefect n
      have hrad_lt : (1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * D +
          Real.sqrt 3 / (2 * Real.pi) < D := by
        have h1 : (1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * D ≤ (Real.sqrt 3 / 4) * D := by
          have : 0 ≤ (1 / 2 : ℝ) * secondOrderDefect n * D := by positivity
          linarith
        have h2 : Real.sqrt 3 / (2 * Real.pi) < (3 / 10 : ℝ) := by
          rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; nlinarith only [hrt3_lt, hpi_gt]
        have h3 : (Real.sqrt 3 / 4) * D + (3 / 10 : ℝ) * D < D := by nlinarith only [hrt3_lt, hD_pos]
        nlinarith only [h1, h2, h3, hD_ge1]
      exact Real.lt_sqrt_of_sq_lt (by
        dsimp only [ρ]
        by_cases hX : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * D +
          Real.sqrt 3 / (2 * Real.pi)
        · rwa [Real.sq_sqrt hX]
        · push Not at hX
          rw [Real.sqrt_eq_zero_of_nonpos hX.le]
          nlinarith only [hD_pos])
    -- Radially pull `z` onto `closedBall z₀ R_pull`.
    set z' : Plane := if dist z z₀ ≤ R_pull then z else z₀ + (R_pull / dist z z₀) • (z - z₀)
    have hz'_ball : dist z' z₀ ≤ R_pull := by
      dsimp only [z']
      split_ifs with hle
      · exact hle
      · push Not at hle
        have hd_pos : 0 < dist z z₀ := by linarith
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hRpull_pos hd_pos), ← dist_eq_norm, div_mul_cancel₀ _ hd_pos.ne']
    have hzz'_le : dist z z' ≤ 7 * Real.sqrt D := by
      dsimp only [z']
      split_ifs with hle
      · rw [dist_self]; positivity
      · push Not at hle
        have hd_pos : 0 < dist z z₀ := by linarith
        have hdiff : z - (z₀ + (R_pull / dist z z₀) • (z - z₀)) =
            (1 - R_pull / dist z z₀) • (z - z₀) := by module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
        have h1pos : 0 ≤ 1 - R_pull / dist z z₀ := by
          have : R_pull / dist z z₀ ≤ 1 := (div_le_one hd_pos).2 hle.le
          linarith
        rw [abs_of_nonneg h1pos, ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
        dsimp only [R_pull]; linarith
    have hsub_z' : Metric.closedBall z' ρ ⊆ diamHull A := by
      intro w hw
      have h1 : dist w z' ≤ ρ := Metric.mem_closedBall.1 hw
      have h2 : dist w z₀ ≤ R_in := by
        have htri := dist_triangle w z' z₀
        dsimp only [R_in, R_pull] at *; linarith
      exact convexHull_subset_diamHull A (hin_abs (Metric.mem_closedBall.2 h2))
    obtain ⟨x, hxA, hdist_z'x⟩ := exists_mem_dist_lt_of_closedBall_subset_diamHull hn hA z' hsub_z'
    refine ⟨x, hxA, ?_⟩
    have htri := dist_triangle z z' x
    linarith

/-- **Explicit Defect-Sensitive Boundary-Inclusive Global Covering Upper Bound (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
Whenever `E_w + E_out + ρ ≤ minDiam n / 2`, every `z ∈ diamHull A` lies within distance
`< 1 + 2 * (E_w + E_out + ρ)` of some point of `A`. -/
theorem exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (hfit :
      let D := minDiam n
      let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
      E_w + E_out + ρ ≤ D / 2) :
    let D := minDiam n
    let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1 + 2 * (E_w + E_out + ρ) := by
  classical
  intro D c E_out E_w ρ z hz
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  set z₀ : Plane := steinerCentroid P
  have hin_sharp : Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane) :=
    (steiner_annular_circularity_of_isMinimiser hn hA P).2.1
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hEout_nn : 0 ≤ E_out := by dsimp only [E_out]; positivity
  have hEw_nn : 0 ≤ E_w := by dsimp only [E_w]; positivity
  set R_in : ℝ := D / 2 - E_w - E_out
  set R_pull : ℝ := D / 2 - E_w - E_out - ρ
  have hfit' : E_w + E_out + ρ ≤ D / 2 := hfit
  have hRpull_nn : 0 ≤ R_pull := by dsimp only [R_pull]; linarith
  have hRin_nn : 0 ≤ R_in := by dsimp only [R_in]; linarith
  have hz_dist_le : dist z z₀ ≤ D / 2 + E_w + E_out := by
    have := dist_le_diam_sub_inradius_of_mem_diamHull hA hRin_nn hin_sharp hz
    dsimp only [R_in, D] at *; linarith
  set z' : Plane := if dist z z₀ ≤ R_pull then z else z₀ + (R_pull / dist z z₀) • (z - z₀)
  have hz'_ball : dist z' z₀ ≤ R_pull := by
    dsimp only [z']
    split_ifs with hle
    · exact hle
    · push Not at hle
      have hd_pos : 0 < dist z z₀ := by linarith
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hRpull_nn hd_pos.le), ← dist_eq_norm, div_mul_cancel₀ _ hd_pos.ne']
  have hzz'_le : dist z z' ≤ 2 * (E_w + E_out) + ρ := by
    dsimp only [z']
    split_ifs with hle
    · rw [dist_self]; linarith
    · push Not at hle
      have hd_pos : 0 < dist z z₀ := by linarith
      have hdiff : z - (z₀ + (R_pull / dist z z₀) • (z - z₀)) =
          (1 - R_pull / dist z z₀) • (z - z₀) := by module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
      have h1pos : 0 ≤ 1 - R_pull / dist z z₀ := by
        have : R_pull / dist z z₀ ≤ 1 := (div_le_one hd_pos).2 hle.le
        linarith
      rw [abs_of_nonneg h1pos, ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
      dsimp only [R_pull]; linarith
  have hsub_z' : Metric.closedBall z' ρ ⊆ diamHull A := by
    intro w hw
    have h1 : dist w z' ≤ ρ := Metric.mem_closedBall.1 hw
    have h2 : dist w z₀ ≤ R_in := by
      have htri := dist_triangle w z' z₀
      dsimp only [R_in, R_pull] at *; linarith
    exact convexHull_subset_diamHull A (hin_sharp (Metric.mem_closedBall.2 h2))
  obtain ⟨x, hxA, hdist_z'x⟩ := exists_mem_dist_lt_of_closedBall_subset_diamHull hn hA z' hsub_z'
  refine ⟨x, hxA, ?_⟩
  have htri := dist_triangle z z' x
  linarith

end Erdos103
