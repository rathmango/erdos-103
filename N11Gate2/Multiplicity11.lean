module

public import Erdos103.Defs
public import N11Gate2.GlobalBridge

/-!
# Gate 2B: Uncountable Continuum of Extremal 11-Point Configurations (`Erdos103.h 11 = ⊤`)

Proves `sorry`-free over `ℝ` with standard axioms `{propext, Quot.sound, Classical.choice}` only:
- `rattlerSeg_bounds`: along the vertical rattler segment `x = 451103 / 10^6`,
  `y ∈ [950717 / 10^6, 995717 / 10^6]`, every point `p(y)` together with the algebraic
  10-point core `B₁₀*` forms a unit-separated 11-point set of diameter `≤ D11`.
- `sqSum_eq_of_congruent`: `∑ p ∈ A, ∑ q ∈ A, dist p q ^ 2` is a planar isometry invariant.
- `sqSum_rattlerSet_strictMono`: `sqSum (rattlerSet y)` is strictly increasing on the segment.
- `h_11_eq_top_of_minDiam_eq`: `Erdos103.minDiam 11 = D11 → Erdos103.h 11 = ⊤`.
- `erdos103_n11_of_prefixCovered`: combined conditional bridge for both
  `Erdos103.minDiam 11 = √z` and `Erdos103.h 11 = ⊤`.
-/

open scoped BigOperators ENNReal

namespace N11Gate2

public section

@[expose] public def RATTLER_Y_HI : Int := 995717

@[expose] public def rattlerSegBox : CoreBox :=
  ⟨RATTLER_X, RATTLER_X, RATTLER_Y, RATTLER_Y_HI⟩

@[expose] public def checkRattlerSegBox (j : Nat) : Bool :=
  let a := coreBoxAt j
  let b := rattlerSegBox
  let gx := intMax 0 (intMax (a.xLo - b.xHi) (b.xLo - a.xHi))
  let gy := intMax 0 (intMax (a.yLo - b.yHi) (b.yLo - a.yHi))
  let rx := intMax (Int.natAbs (a.xHi - b.xLo) : Int) (Int.natAbs (b.xHi - a.xLo) : Int)
  let ry := intMax (Int.natAbs (a.yHi - b.yLo) : Int) (Int.natAbs (b.yHi - a.yLo) : Int)
  decide ((CORE_BOX_SCALE : Int) * CORE_BOX_SCALE ≤ gx * gx + gy * gy) &&
  decide ((rx * rx + ry * ry) * (Z_DEN : Int) ≤ (Z_LO_N : Int) * ((CORE_BOX_SCALE : Int) * CORE_BOX_SCALE))

private theorem all_rattlerSeg_boxes_ok :
    (List.range 10).all checkRattlerSegBox = true := by decide

private theorem m11_intMax_cast (a b : Int) : ((intMax a b : Int) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold intMax
  split_ifs with h
  · have hR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [max_eq_right hR]
  · have hR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_not_ge h)
    rw [max_eq_left hR]

private theorem m11_natAbs_cast (a : Int) : ((Int.natAbs a : Nat) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem m11_gap_sq_le {x y a0 a1 b0 b1 : ℝ}
    (hx : a0 ≤ x ∧ x ≤ a1) (hy : b0 ≤ y ∧ y ≤ b1) :
    (max 0 (max (a0 - b1) (b0 - a1))) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases h1 : 0 ≤ a0 - b1
  · have h2 : b0 - a1 ≤ a0 - b1 := by linarith
    have hm : max 0 (max (a0 - b1) (b0 - a1)) = a0 - b1 := by
      rw [max_eq_left h2, max_eq_right h1]
    rw [hm]; nlinarith
  · by_cases h2 : 0 ≤ b0 - a1
    · have hm : max 0 (max (a0 - b1) (b0 - a1)) = b0 - a1 := by
        rw [max_eq_right (by linarith : a0 - b1 ≤ b0 - a1), max_eq_right h2]
      rw [hm]; nlinarith
    · have hm : max 0 (max (a0 - b1) (b0 - a1)) = 0 :=
        max_eq_left (max_le (le_of_not_ge h1) (le_of_not_ge h2))
      rw [hm]; simpa using sq_nonneg (x - y)

private theorem m11_sq_le_reach_sq {x y a0 a1 b0 b1 : ℝ}
    (hx : a0 ≤ x ∧ x ≤ a1) (hy : b0 ≤ y ∧ y ≤ b1) :
    (x - y) ^ 2 ≤ (max |a1 - b0| |b1 - a0|) ^ 2 := by
  have h1 : x - y ≤ a1 - b0 := by linarith
  have h2 : y - x ≤ b1 - a0 := by linarith
  have h3 : |x - y| ≤ max |a1 - b0| |b1 - a0| := by
    rw [abs_le]
    have ha : a1 - b0 ≤ max |a1 - b0| |b1 - a0| := le_trans (le_abs_self _) (le_max_left _ _)
    have hb : b1 - a0 ≤ max |a1 - b0| |b1 - a0| := le_trans (le_abs_self _) (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩
  nlinarith [sq_abs (x - y), abs_nonneg (x - y)]

/-- 11-point configuration `B₁₀* ∪ {p(y)}` along the vertical rattler segment. -/
@[expose] public noncomputable def rattlerPt (y : ℝ) (i : Fin 11) : ℝ × ℝ :=
  if i.1 < 10 then corePtR i.1
  else ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y)

/-- Valid vertical rattler parameter interval `[950717 / 10^6, 995717 / 10^6]`. -/
@[expose] public def InRattlerSeg (y : ℝ) : Prop :=
  (RATTLER_Y : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ y ∧ y ≤ (RATTLER_Y_HI : ℝ) / (CORE_BOX_SCALE : ℝ)

private theorem rattlerSeg_core_bounds {y : ℝ} (hy : InRattlerSeg y) {j : Nat} (hj : j < 10) :
    1 ≤ distSq (corePtR j) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) ∧
    distSq (corePtR j) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) ≤ z11 := by
  have hchk : checkRattlerSegBox j = true :=
    List.all_eq_true.mp all_rattlerSeg_boxes_ok j (List.mem_range.mpr hj)
  unfold checkRattlerSegBox at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hsep, hdiam⟩
  have haB := corePtR_in_coreBox hj
  have hsc : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) := by unfold CORE_BOX_SCALE; norm_num
  have hsc2 : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) ^ 2 := pow_pos hsc 2
  have hxa : ((coreBoxAt j).xLo : ℝ) ≤ (corePtR j).1 * (CORE_BOX_SCALE : ℝ) ∧
      (corePtR j).1 * (CORE_BOX_SCALE : ℝ) ≤ ((coreBoxAt j).xHi : ℝ) :=
    ⟨(div_le_iff₀ hsc).mp haB.1, (le_div_iff₀ hsc).mp haB.2.1⟩
  have hya : ((coreBoxAt j).yLo : ℝ) ≤ (corePtR j).2 * (CORE_BOX_SCALE : ℝ) ∧
      (corePtR j).2 * (CORE_BOX_SCALE : ℝ) ≤ ((coreBoxAt j).yHi : ℝ) :=
    ⟨(div_le_iff₀ hsc).mp haB.2.2.1, (le_div_iff₀ hsc).mp haB.2.2.2⟩
  have hxb : (rattlerSegBox.xLo : ℝ) ≤
        ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ)) * (CORE_BOX_SCALE : ℝ) ∧
      ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ)) * (CORE_BOX_SCALE : ℝ) ≤ (rattlerSegBox.xHi : ℝ) := by
    rw [div_mul_cancel₀ _ (ne_of_gt hsc)]
    exact ⟨le_rfl, le_rfl⟩
  have hyb : (rattlerSegBox.yLo : ℝ) ≤ y * (CORE_BOX_SCALE : ℝ) ∧
      y * (CORE_BOX_SCALE : ℝ) ≤ (rattlerSegBox.yHi : ℝ) :=
    ⟨(div_le_iff₀ hsc).mp hy.1, (le_div_iff₀ hsc).mp hy.2⟩
  have hgx := m11_gap_sq_le hxa hxb
  have hgy := m11_gap_sq_le hya hyb
  have hrx := m11_sq_le_reach_sq hxa hxb
  have hry := m11_sq_le_reach_sq hya hyb
  have hsepR : (CORE_BOX_SCALE : ℝ) ^ 2 ≤
      (max 0 (max (((coreBoxAt j).xLo : ℝ) - (rattlerSegBox.xHi : ℝ))
                  ((rattlerSegBox.xLo : ℝ) - ((coreBoxAt j).xHi : ℝ)))) ^ 2 +
      (max 0 (max (((coreBoxAt j).yLo : ℝ) - (rattlerSegBox.yHi : ℝ))
                  ((rattlerSegBox.yLo : ℝ) - ((coreBoxAt j).yHi : ℝ)))) ^ 2 := by
    have h' : (((CORE_BOX_SCALE : Int) * CORE_BOX_SCALE : Int) : ℝ) ≤
        (((intMax 0 (intMax ((coreBoxAt j).xLo - rattlerSegBox.xHi)
            (rattlerSegBox.xLo - (coreBoxAt j).xHi))) *
          (intMax 0 (intMax ((coreBoxAt j).xLo - rattlerSegBox.xHi)
            (rattlerSegBox.xLo - (coreBoxAt j).xHi))) +
          (intMax 0 (intMax ((coreBoxAt j).yLo - rattlerSegBox.yHi)
            (rattlerSegBox.yLo - (coreBoxAt j).yHi))) *
          (intMax 0 (intMax ((coreBoxAt j).yLo - rattlerSegBox.yHi)
            (rattlerSegBox.yLo - (coreBoxAt j).yHi))) : Int) : ℝ) := by
      exact_mod_cast hsep
    simp only [Int.cast_add, Int.cast_mul, m11_intMax_cast, Int.cast_sub, Int.cast_zero,
      Int.cast_natCast] at h'
    nlinarith
  have hdiamR : ((max |((coreBoxAt j).xHi : ℝ) - (rattlerSegBox.xLo : ℝ)|
                      |(rattlerSegBox.xHi : ℝ) - ((coreBoxAt j).xLo : ℝ)|) ^ 2 +
                 (max |((coreBoxAt j).yHi : ℝ) - (rattlerSegBox.yLo : ℝ)|
                      |(rattlerSegBox.yHi : ℝ) - ((coreBoxAt j).yLo : ℝ)|) ^ 2) *
                (Z_DEN : ℝ) ≤ (Z_LO_N : ℝ) * (CORE_BOX_SCALE : ℝ) ^ 2 := by
    have h' : (((((intMax (Int.natAbs ((coreBoxAt j).xHi - rattlerSegBox.xLo) : Int)
          (Int.natAbs (rattlerSegBox.xHi - (coreBoxAt j).xLo) : Int)) *
        (intMax (Int.natAbs ((coreBoxAt j).xHi - rattlerSegBox.xLo) : Int)
          (Int.natAbs (rattlerSegBox.xHi - (coreBoxAt j).xLo) : Int)) +
        (intMax (Int.natAbs ((coreBoxAt j).yHi - rattlerSegBox.yLo) : Int)
          (Int.natAbs (rattlerSegBox.yHi - (coreBoxAt j).yLo) : Int)) *
        (intMax (Int.natAbs ((coreBoxAt j).yHi - rattlerSegBox.yLo) : Int)
          (Int.natAbs (rattlerSegBox.yHi - (coreBoxAt j).yLo) : Int))) *
        (Z_DEN : Int)) : Int) : ℝ) ≤
        ((((Z_LO_N : Int) * ((CORE_BOX_SCALE : Int) * CORE_BOX_SCALE)) : Int) : ℝ) := by
      exact_mod_cast hdiam
    simp only [Int.cast_add, Int.cast_mul, m11_intMax_cast, Int.cast_natCast,
      m11_natAbs_cast, Int.cast_sub] at h'
    nlinarith
  have hdsEq : distSq (corePtR j) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) *
        (CORE_BOX_SCALE : ℝ) ^ 2 =
      ((corePtR j).1 * (CORE_BOX_SCALE : ℝ) -
        ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ)) * (CORE_BOX_SCALE : ℝ)) ^ 2 +
      ((corePtR j).2 * (CORE_BOX_SCALE : ℝ) - y * (CORE_BOX_SCALE : ℝ)) ^ 2 := by
    unfold distSq; ring
  constructor
  · nlinarith
  · have hzd : (0 : ℝ) < (Z_DEN : ℝ) := by unfold Z_DEN; norm_num
    have hzLo : (Z_LO_N : ℝ) ≤ z11 * (Z_DEN : ℝ) := by
      have := mul_le_mul_of_nonneg_right z11_mem.1 (le_of_lt hzd)
      unfold zLoR at this
      rwa [div_mul_cancel₀ _ (ne_of_gt hzd)] at this
    have hprod : distSq (corePtR j) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) *
        (CORE_BOX_SCALE : ℝ) ^ 2 * (Z_DEN : ℝ) ≤
        z11 * (CORE_BOX_SCALE : ℝ) ^ 2 * (Z_DEN : ℝ) := by nlinarith
    have hpos : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) ^ 2 * (Z_DEN : ℝ) := mul_pos hsc2 hzd
    nlinarith

public theorem rattlerPt_bounds {y : ℝ} (hy : InRattlerSeg y) (a b : Fin 11) (hab : a ≠ b) :
    1 ≤ distSq (rattlerPt y a) (rattlerPt y b) ∧
    distSq (rattlerPt y a) (rattlerPt y b) ≤ z11 := by
  by_cases ha : a.1 < 10
  · by_cases hb : b.1 < 10
    · simp only [rattlerPt, ha, hb, ↓reduceIte]
      have hw := witnessPtR_bounds a b hab
      simpa only [witnessPtR, ha, hb, ↓reduceIte] using hw
    · simp only [rattlerPt, ha, hb, ↓reduceIte]
      exact rattlerSeg_core_bounds hy ha
  · by_cases hb : b.1 < 10
    · simp only [rattlerPt, ha, hb, ↓reduceIte]
      rw [distSq_comm]
      exact rattlerSeg_core_bounds hy hb
    · exfalso; apply hab; apply Fin.ext; omega

/-- The 11-point finite planar configuration `B₁₀* ∪ {p(y)}` in `Erdos103.Plane`. -/
private noncomputable def rattlerSet (y : ℝ) : Finset Erdos103.Plane :=
  Finset.univ.image (fun i : Fin 11 => toPlane (rattlerPt y i))

private theorem rattlerPt_toPlane_inj {y : ℝ} (hy : InRattlerSeg y) :
    Function.Injective (fun i : Fin 11 => toPlane (rattlerPt y i)) := by
  intro i j hij
  by_contra hne
  have h1 := (rattlerPt_bounds hy i j hne).1
  have hd : dist (toPlane (rattlerPt y i)) (toPlane (rattlerPt y j)) = 0 := by
    dsimp only at hij; rw [hij, dist_self]
  rw [dist_toPlane] at hd
  have hsq : Real.sqrt (distSq (rattlerPt y i) (rattlerPt y j)) ≥ 1 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  linarith

private theorem rattlerSet_isMinimiser {y : ℝ} (hy : InRattlerSeg y)
    (hmin : Erdos103.minDiam 11 = D11) :
    Erdos103.IsMinimiser 11 (rattlerSet y) := by
  let f : Fin 11 → Erdos103.Plane := fun i => toPlane (rattlerPt y i)
  have hinj : Function.Injective f := rattlerPt_toPlane_inj hy
  have hdist_ge : ∀ i j : Fin 11, i ≠ j → 1 ≤ dist (f i) (f j) := by
    intro i j hij
    dsimp only [f]; rw [dist_toPlane]
    have h1 := (rattlerPt_bounds hy i j hij).1
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hdist_le : ∀ i j : Fin 11, dist (f i) (f j) ≤ D11 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [le_of_lt D11_pos]
    · dsimp only [f]; rw [dist_toPlane]
      have hsq : Real.sqrt z11 = D11 := by rw [← D11_sq, Real.sqrt_sq (le_of_lt D11_pos)]
      rw [← hsq]
      exact Real.sqrt_le_sqrt (rattlerPt_bounds hy i j hij).2
  have hcard : (rattlerSet y).card = 11 := by
    unfold rattlerSet
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsep : Erdos103.IsSeparated' 1 (rattlerSet y : Set Erdos103.Plane) := by
    intro x hx y' hy' hxy
    simp only [rattlerSet, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy'
    rcases hx with ⟨i, rfl⟩; rcases hy' with ⟨j, rfl⟩
    rw [edist_dist]
    calc (1 : ENNReal) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (dist (f i) (f j)) :=
        ENNReal.ofReal_le_ofReal (hdist_ge i j fun h => hxy (congrArg f h))
  have hdiam : Metric.diam (rattlerSet y : Set Erdos103.Plane) ≤ D11 := by
    apply Metric.diam_le_of_forall_dist_le (le_of_lt D11_pos)
    intro x hx y' hy'
    simp only [rattlerSet, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy'
    rcases hx with ⟨i, rfl⟩; rcases hy' with ⟨j, rfl⟩
    exact hdist_le i j
  refine ⟨⟨hcard, hsep⟩, ?_⟩
  intro B hB
  have hbdd : BddBelow (Erdos103.diamImage 11) := ⟨0, by rintro _ ⟨S, _, rfl⟩; exact Metric.diam_nonneg⟩
  have hle : Erdos103.minDiam 11 ≤ Metric.diam (B : Set Erdos103.Plane) :=
    csInf_le hbdd ⟨B, hB, rfl⟩
  rw [hmin] at hle
  exact le_trans hdiam hle

/-- Sum of squared pairwise distances: a planar congruence invariant. -/
@[expose] public noncomputable def sqSum (A : Finset Erdos103.Plane) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, dist p q ^ 2

public theorem sqSum_eq_of_congruent {A B : Finset Erdos103.Plane} (h : Erdos103.Congruent A B) :
    sqSum A = sqSum B := by
  rcases h with ⟨f, hf⟩
  have hB : B = A.image f := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ (B : Set Erdos103.Plane) := hx
      rw [← hf] at hx'
      rcases hx' with ⟨a, ha, rfl⟩
      exact Finset.mem_image_of_mem f ha
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have ha' : f a ∈ f '' (A : Set Erdos103.Plane) := ⟨a, ha, rfl⟩
      rwa [hf] at ha'
  rw [hB]
  unfold sqSum
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [f.dist_eq]

private theorem sqSum_rattlerSet_eq {y : ℝ} (hy : InRattlerSeg y) :
    sqSum (rattlerSet y) =
      (∑ i : Fin 10, ∑ j : Fin 10, distSq (corePtR i.1) (corePtR j.1)) +
      2 * ∑ i : Fin 10, distSq (corePtR i.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) := by
  let f : Fin 11 → Erdos103.Plane := fun i => toPlane (rattlerPt y i)
  have hinj : Function.Injective f := rattlerPt_toPlane_inj hy
  unfold sqSum rattlerSet
  change (∑ p ∈ Finset.univ.image f, ∑ q ∈ Finset.univ.image f, dist p q ^ 2) = _
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have hinner : ∀ i : Fin 11,
      (∑ q ∈ Finset.univ.image f, dist (f i) q ^ 2) =
        ∑ j : Fin 11, distSq (rattlerPt y i) (rattlerPt y j) := by
    intro i
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]; rw [dist_toPlane, Real.sq_sqrt]
    unfold distSq; positivity
  simp_rw [hinner]
  rw [Fin.sum_univ_castSucc]
  have h10 : ∀ i : Fin 10,
      (∑ j : Fin 11, distSq (rattlerPt y i.castSucc) (rattlerPt y j)) =
        (∑ j : Fin 10, distSq (corePtR i.1) (corePtR j.1)) +
        distSq (corePtR i.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) := by
    intro i
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [rattlerPt, Fin.val_castSucc, i.2, j.2, ↓reduceIte]
    · have h1 : rattlerPt y i.castSucc = corePtR i.1 := by
        unfold rattlerPt; simp [i.2]
      have h2 : rattlerPt y (Fin.last 10) = ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) := by
        unfold rattlerPt; simp
      rw [h1, h2]
  simp_rw [h10, Finset.sum_add_distrib]
  have hlast11 : (∑ j : Fin 11, distSq (rattlerPt y (Fin.last 10)) (rattlerPt y j)) =
      ∑ j : Fin 10, distSq (corePtR j.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) := by
    rw [Fin.sum_univ_castSucc]
    have hzero : distSq (rattlerPt y (Fin.last 10)) (rattlerPt y (Fin.last 10)) = 0 := by
      unfold distSq; ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : rattlerPt y (Fin.last 10) = ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y) := by
      unfold rattlerPt; simp
    have h2 : rattlerPt y j.castSucc = corePtR j.1 := by
      unfold rattlerPt; simp [j.2]
    rw [h1, h2, distSq_comm]
  rw [hlast11]; ring

private theorem corePtR_y_sum_le :
    (∑ i : Fin 10, (corePtR i.1).2) ≤ (2211826 : ℝ) / 1000000 := by
  have hle : ∀ i : Fin 10, (corePtR i.1).2 ≤ ((coreBoxAt i.1).yHi : ℝ) / (CORE_BOX_SCALE : ℝ) :=
    fun i => (corePtR_in_coreBox i.2).2.2.2
  calc (∑ i : Fin 10, (corePtR i.1).2)
      ≤ ∑ i : Fin 10, ((coreBoxAt i.1).yHi : ℝ) / (CORE_BOX_SCALE : ℝ) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (2211826 : ℝ) / 1000000 := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
          coreBoxAt, CORE_BOX_SCALE]
        norm_num

private theorem sqSum_rattlerSet_strictMono {y1 y2 : ℝ}
    (hy1 : InRattlerSeg y1) (hy2 : InRattlerSeg y2) (hlt : y1 < y2) :
    sqSum (rattlerSet y1) < sqSum (rattlerSet y2) := by
  rw [sqSum_rattlerSet_eq hy1, sqSum_rattlerSet_eq hy2]
  have hdiff : (∑ i : Fin 10, distSq (corePtR i.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y2)) -
      (∑ i : Fin 10, distSq (corePtR i.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y1)) =
      (y2 - y1) * (10 * (y2 + y1) - 2 * ∑ i : Fin 10, (corePtR i.1).2) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin 10,
        distSq (corePtR i.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y2) -
        distSq (corePtR i.1) ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), y1) =
        (y2 - y1) * ((y2 + y1) - 2 * (corePtR i.1).2) := by
      intro i; unfold distSq; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    norm_num
  have hpos1 : 0 < y2 - y1 := by linarith
  have hlo1 : (950717 : ℝ) / 1000000 ≤ y1 := by
    simpa [InRattlerSeg, RATTLER_Y, CORE_BOX_SCALE] using hy1.1
  have hlo2 : (950717 : ℝ) / 1000000 ≤ y2 := by
    simpa [InRattlerSeg, RATTLER_Y, CORE_BOX_SCALE] using hy2.1
  have hsum := corePtR_y_sum_le
  have hpos2 : 0 < 10 * (y2 + y1) - 2 * ∑ i : Fin 10, (corePtR i.1).2 := by linarith
  have hmul : 0 < (y2 - y1) * (10 * (y2 + y1) - 2 * ∑ i : Fin 10, (corePtR i.1).2) :=
    mul_pos hpos1 hpos2
  linarith

/-- Conditional multiplicity theorem: `Erdos103.minDiam 11 = D11 → Erdos103.h 11 = ⊤`. -/
public theorem h_11_eq_top_of_minDiam_eq (hmin : Erdos103.minDiam 11 = D11) :
    Erdos103.h 11 = ⊤ := by
  classical
  have hge : ∀ m : ℕ, ((m + 1 : ℕ) : ℕ∞) ≤ Erdos103.h 11 := by
    intro m
    let yOf : Fin (m + 1) → ℝ := fun k =>
      ((RATTLER_Y : ℝ) + (45000 : ℝ) * (k.1 : ℝ) / ((m + 1 : ℕ) : ℝ)) / (CORE_BOX_SCALE : ℝ)
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hyIn : ∀ k : Fin (m + 1), InRattlerSeg (yOf k) := by
      intro k
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
      have hkm : (k.1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt k.2
      have hsc : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) := by unfold CORE_BOX_SCALE; norm_num
      constructor
      · unfold yOf
        have hnn : 0 ≤ (45000 : ℝ) * (k.1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
          div_nonneg (mul_nonneg (by norm_num) hk0) (le_of_lt hmpos)
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hsc)
      · unfold yOf RATTLER_Y RATTLER_Y_HI
        have hdiv : (45000 : ℝ) * (k.1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 45000 := by
          rw [div_le_iff₀ hmpos]; nlinarith
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hsc)
    have hyMono : ∀ a b : Fin (m + 1), a.1 < b.1 → yOf a < yOf b := by
      intro a b hab
      have habR : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
      have hsc : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) := by unfold CORE_BOX_SCALE; norm_num
      unfold yOf
      apply div_lt_div_of_pos_right _ hsc
      have hlt : (45000 : ℝ) * (a.1 : ℝ) / ((m + 1 : ℕ) : ℝ) <
          (45000 : ℝ) * (b.1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hmpos
      linarith
    have hnoncong : ∀ a b : Fin (m + 1), a ≠ b →
        ¬ Erdos103.Congruent (rattlerSet (yOf a)) (rattlerSet (yOf b)) := by
      intro a b hab hc
      have heq := sqSum_eq_of_congruent hc
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ne_of_lt (sqSum_rattlerSet_strictMono (hyIn a) (hyIn b) (hyMono a b hlt)) heq
      · exact ne_of_gt (sqSum_rattlerSet_strictMono (hyIn b) (hyIn a) (hyMono b a hgt)) heq
    have hinj : Function.Injective (fun k : Fin (m + 1) => rattlerSet (yOf k)) := by
      intro a b hab
      by_contra hne
      dsimp only at hab
      have hc : Erdos103.Congruent (rattlerSet (yOf a)) (rattlerSet (yOf b)) := by
        rw [hab]; exact Erdos103.congruent_refl _
      exact hnoncong a b hne hc
    let emb : Fin (m + 1) ↪ Finset Erdos103.Plane :=
      ⟨fun k : Fin (m + 1) => rattlerSet (yOf k), hinj⟩
    let S : Finset (Finset Erdos103.Plane) := Finset.univ.map emb
    have hScard : S.card = m + 1 := by
      simp only [S, Finset.card_map, Finset.card_fin]
    have hSmin : ∀ A ∈ S, Erdos103.IsMinimiser 11 A := by
      intro A hA
      rcases Finset.mem_map.mp hA with ⟨k, _, rfl⟩
      exact rattlerSet_isMinimiser (hyIn k) hmin
    have hSnc : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Erdos103.Congruent A B := by
      intro A hA B hB hAB
      rcases Finset.mem_map.mp hA with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hB with ⟨b, _, rfl⟩
      exact hnoncong a b fun h => hAB (congrArg emb h)
    calc ((m + 1 : ℕ) : ℕ∞) = (S.card : ℕ∞) := by rw [hScard]
      _ ≤ Erdos103.h 11 := by
        unfold Erdos103.h
        exact le_iSup₂_of_le S ⟨hSmin, hSnc⟩ le_rfl
  cases hh : Erdos103.h 11 with
  | top => rfl
  | coe m =>
    have hle := hge m
    rw [hh] at hle
    exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self m)

/-- Combined conditional master bridge for both DCG Theorem 1 parts:
`Erdos103.minDiam 11 = √z` AND `Erdos103.h 11 = ⊤`. -/
public theorem erdos103_n11_of_prefixCovered
    (hpref : PrefixCovered 0 (List.range 28) 0 [] initPrefixState) :
    (∃ z : ℝ,
      9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
      8 ≤ z ∧
      (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
      (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
      z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
      Erdos103.minDiam 11 = Real.sqrt z) ∧
    Erdos103.h 11 = ⊤ :=
  ⟨minDiam_11_closed_form_of_prefixCovered hpref,
   h_11_eq_top_of_minDiam_eq (minDiam_11_eq_D11_of_prefixCovered hpref)⟩

end

end N11Gate2
