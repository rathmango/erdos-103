/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Plateau
public import Erdos103.HullDefectScaling
public import Erdos103.InfinitesimalRigidityAndSharpMaxwell
import Mathlib.Tactic

/-!
# Fixed-Hull Interior Pocket-Switching Multiplicity Theorem

This module formalizes an abstract fixed-hull interior pocket-switching multiplicity bound
quantifying over an arbitrary unknown global minimiser `hA : IsMinimiser n A`, bypassing the
unknown-`D(n)` constructive barrier:

1. `image_extremePts_of_isometry_image_eq`: planar isometries preserve `BezdekFodor8.extremePts`.
2. `isMinimiser_and_extremePts_pocketConfig`: every valid choice tuple `c` in a fixed-hull
   `IsPocketSwitchFamily` yields a genuine global `n`-minimiser sharing identical `extremePts`.
3. `pocketConfig_injective`: cross-pocket `1`-separation forces injectivity of `pocketConfig B`
   with zero auxiliary local invariants.
4. `prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` and
   `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily`: dihedral-order stabilizer counting
   via `Plateau.card_isometries_preserving_le` yields
   `∏ i, (F i).card ≤ 2 * (extremePts A).card * h n`.
5. `two_pow_le_two_pi_minDiam_mul_h_of_pocketSwitchFamily`: combining with Cycle 22's
   `card_extremePts_le_pi_mul_minDiam` yields `2^k ≤ 2 * π * minDiam n * (h n).toNat`.
6. `h_eq_top_of_infinite_interior_pocket`: even a single interior pocket admitting infinitely
   many distinct valid placements inside `convexHull ℝ (extremePts A)` forces `h n = ⊤`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Public Definitions -/

/-- Assembled configuration `B ∪ ⋃ i, (c i).1` for a pocket-choice tuple `c`. -/
noncomputable def pocketConfig (B : Finset Plane) {k : ℕ} {F : Fin k → Finset (Finset Plane)}
    (c : ∀ i : Fin k, F i) : Finset Plane :=
  B ∪ Finset.univ.biUnion (fun i => (c i).1)

/-- Valid decoupled interior pocket-switching family around fixed shell
`extremePts A ⊆ B ⊆ convexHull ℝ (extremePts A)`. -/
def IsPocketSwitchFamily (A B : Finset Plane) {k : ℕ}
    (sz : Fin k → ℕ) (F : Fin k → Finset (Finset Plane)) : Prop :=
  BezdekFodor8.extremePts A ⊆ B ∧
  (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
  IsSeparated' 1 (B : Set Plane) ∧
  B.card + ∑ i : Fin k, sz i = A.card ∧
  (∀ i : Fin k, ∀ P ∈ F i,
    P.card = sz i ∧
    IsSeparated' 1 (P : Set Plane) ∧
    (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
    ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) ∧
  (∀ i j : Fin k, i ≠ j → ∀ P ∈ F i, ∀ Q ∈ F j, ∀ x ∈ P, ∀ y ∈ Q, 1 ≤ dist x y)

/-! ### 1. Isometry Equivariance of `extremePts` -/

/-- **Isometry Equivariance of `extremePts`:**
Any planar isometry mapping `A₁` onto `A₂` maps `extremePts A₁` onto `extremePts A₂`. -/
theorem image_extremePts_of_isometry_image_eq {A₁ A₂ : Finset Plane} {f : Plane ≃ᵢ Plane}
    (hf : f '' (A₁ : Set Plane) = (A₂ : Set Plane)) :
    f '' ((BezdekFodor8.extremePts A₁ : Finset Plane) : Set Plane) =
      ((BezdekFodor8.extremePts A₂ : Finset Plane) : Set Plane) := by
  classical
  have hmem_iff : ∀ x : Plane, x ∈ A₁ ↔ f x ∈ A₂ := fun x => by
    constructor
    · intro hx
      have hfx : f x ∈ f '' (A₁ : Set Plane) := ⟨x, hx, rfl⟩
      rw [hf] at hfx
      exact hfx
    · intro hfx
      have hfx' : f x ∈ (A₂ : Set Plane) := hfx
      rw [← hf] at hfx'
      rcases hfx' with ⟨y, hy, hyx⟩
      have heq : y = x := f.injective hyx
      exact heq ▸ hy
  have herase_img : ∀ v : Plane,
      f '' ((A₁.erase v : Finset Plane) : Set Plane) =
        ((A₂.erase (f v) : Finset Plane) : Set Plane) := by
    intro v
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_erase.1 hx with ⟨hxv, hxA⟩
      exact Finset.mem_erase.2 ⟨fun h => hxv (f.injective h), (hmem_iff x).1 hxA⟩
    · intro hy
      rcases Finset.mem_erase.1 hy with ⟨hyfv, hyA₂⟩
      refine ⟨f.symm y, Finset.mem_erase.2 ⟨?_, ?_⟩, f.apply_symm_apply y⟩
      · intro h
        apply hyfv
        have h' := congrArg f h
        simpa using h'
      · exact (hmem_iff (f.symm y)).2 (by simpa using hyA₂)
  have hhull_iff : ∀ v : Plane,
      v ∈ convexHull ℝ ((A₁.erase v : Finset Plane) : Set Plane) ↔
        f v ∈ convexHull ℝ ((A₂.erase (f v) : Finset Plane) : Set Plane) := by
    intro v
    have haff : f '' convexHull ℝ ((A₁.erase v : Finset Plane) : Set Plane) =
        convexHull ℝ (f '' ((A₁.erase v : Finset Plane) : Set Plane)) :=
      f.toRealAffineIsometryEquiv.toAffineMap.image_convexHull _
    rw [herase_img v] at haff
    rw [← haff]
    exact f.injective.mem_set_image.symm
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [Finset.mem_coe, BezdekFodor8.extremePts, Finset.mem_filter] at hv ⊢
    exact ⟨(hmem_iff v).1 hv.1, fun h => hv.2 ((hhull_iff v).2 h)⟩
  · intro hy
    simp only [Finset.mem_coe, BezdekFodor8.extremePts, Finset.mem_filter] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    simp only [Finset.mem_coe, BezdekFodor8.extremePts, Finset.mem_filter]
    have hy1 : f.symm y ∈ A₁ := (hmem_iff (f.symm y)).2 (by simpa using hy.1)
    refine ⟨hy1, fun h => hy.2 ?_⟩
    have h' := (hhull_iff (f.symm y)).1 h
    simpa using h'

/-! ### 2. Minimality, Fixed Hull & Injectivity of `pocketConfig` -/

private lemma convexHull_eq_of_extremePts_subset_and_subset_hull {A C : Finset Plane}
    (hEC : BezdekFodor8.extremePts A ⊆ C)
    (hChull : (C : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane)) :
    convexHull ℝ (C : Set Plane) = convexHull ℝ (A : Set Plane) := by
  have h1 : convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ⊆
      convexHull ℝ (C : Set Plane) :=
    convexHull_mono (Finset.coe_subset.2 hEC)
  have h2 : convexHull ℝ (C : Set Plane) ⊆
      convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) :=
    convexHull_min hChull (convex_convexHull ℝ _)
  rw [BezdekFodor8.convexHull_extremePts A]
  exact Set.Subset.antisymm h2 h1

private lemma extremePts_eq_of_extremePts_subset_and_subset_hull {A C : Finset Plane}
    (hEC : BezdekFodor8.extremePts A ⊆ C)
    (hChull : (C : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane)) :
    BezdekFodor8.extremePts C = BezdekFodor8.extremePts A := by
  classical
  ext v
  simp only [BezdekFodor8.extremePts, Finset.mem_filter]
  constructor
  · rintro ⟨hvC, hv_not⟩
    by_contra hv_notE
    have hE_sub : (BezdekFodor8.extremePts A : Set Plane) ⊆ ((C.erase v : Finset Plane) : Set Plane) := by
      intro x hxE
      have hxv : x ≠ v := by
        intro h
        subst h
        exact hv_notE (Finset.mem_filter.1 hxE)
      exact Finset.mem_erase.2 ⟨hxv, hEC hxE⟩
    have hv_in : v ∈ convexHull ℝ ((C.erase v : Finset Plane) : Set Plane) :=
      convexHull_mono hE_sub (hChull hvC)
    exact hv_not hv_in
  · rintro ⟨hvA, hv_notA⟩
    have hvE : v ∈ BezdekFodor8.extremePts A := Finset.mem_filter.2 ⟨hvA, hv_notA⟩
    refine ⟨hEC hvE, ?_⟩
    intro hv_inC
    have hK_closed : IsClosed (convexHull ℝ ((A.erase v : Finset Plane) : Set Plane)) :=
      ((A.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hLv, hLu⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hK_closed hv_notA
    have hL_ge_E : ∀ x ∈ BezdekFodor8.extremePts A, L v ≤ L x := by
      intro x hx
      by_cases hxv : x = v
      · subst hxv; exact le_rfl
      · have hx_er : x ∈ (A.erase v : Finset Plane) :=
          Finset.mem_erase.2 ⟨hxv, BezdekFodor8.extremePts_subset A hx⟩
        exact le_of_lt (lt_trans hLv (hLu x (subset_convexHull ℝ _ hx_er)))
    have hL_strict_C : ∀ w ∈ C.erase v, L v < L w := by
      intro w hw
      rcases Finset.mem_erase.1 hw with ⟨hwv, hwC⟩
      rcases BezdekFodor8.mem_convexHull_finset_iff.1 (hChull hwC) with ⟨wt, hwt0, hwt1, hwt_eq⟩
      have hLw : L w = ∑ x ∈ BezdekFodor8.extremePts A, wt x * L x := by
        rw [← hwt_eq, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul]
      have hex_ne : ∃ x ∈ BezdekFodor8.extremePts A, x ≠ v ∧ 0 < wt x := by
        by_contra hno
        push Not at hno
        have hwt_zero : ∀ x ∈ BezdekFodor8.extremePts A, x ≠ v → wt x = 0 := fun x hx hne =>
          le_antisymm (hno x hx hne) (hwt0 x hx)
        have hterm : ∀ x ∈ BezdekFodor8.extremePts A, wt x • x = wt x • v := by
          intro x hx
          by_cases hxv : x = v
          · rw [hxv]
          · rw [hwt_zero x hx hxv, zero_smul, zero_smul]
        have hw_eq_v : w = v := by
          calc w = ∑ x ∈ BezdekFodor8.extremePts A, wt x • x := hwt_eq.symm
            _ = ∑ x ∈ BezdekFodor8.extremePts A, wt x • v := Finset.sum_congr rfl hterm
            _ = (∑ x ∈ BezdekFodor8.extremePts A, wt x) • v := Finset.sum_smul.symm
            _ = v := by rw [hwt1, one_smul]
        exact hwv hw_eq_v
      rcases hex_ne with ⟨x₀, hx₀E, hx₀v, hwt_pos⟩
      have hstrict_x₀ : L v < L x₀ := by
        have hx₀_er : x₀ ∈ (A.erase v : Finset Plane) :=
          Finset.mem_erase.2 ⟨hx₀v, BezdekFodor8.extremePts_subset A hx₀E⟩
        exact lt_trans hLv (hLu x₀ (subset_convexHull ℝ _ hx₀_er))
      have hle_all : ∀ x ∈ BezdekFodor8.extremePts A, wt x * L v ≤ wt x * L x := fun x hx =>
        mul_le_mul_of_nonneg_left (hL_ge_E x hx) (hwt0 x hx)
      have hlt_x₀ : wt x₀ * L v < wt x₀ * L x₀ := mul_lt_mul_of_pos_left hstrict_x₀ hwt_pos
      have hsum_lt := Finset.sum_lt_sum hle_all ⟨x₀, hx₀E, hlt_x₀⟩
      rw [← Finset.sum_mul, hwt1, one_mul, ← hLw] at hsum_lt
      exact hsum_lt
    -- Express `v ∈ convexHull ℝ (C.erase v)` as a convex combination to contradict `L v < L v`.
    rcases BezdekFodor8.mem_convexHull_finset_iff.1 hv_inC with ⟨wt, hwt0, hwt1, hwt_eq⟩
    have hex_pos : ∃ w ∈ C.erase v, 0 < wt w := by
      by_contra hno
      push Not at hno
      have hzero : ∑ w ∈ C.erase v, wt w = 0 :=
        Finset.sum_eq_zero fun w hw => le_antisymm (hno w hw) (hwt0 w hw)
      linarith
    rcases hex_pos with ⟨w₀, hw₀, hw₀_pos⟩
    have hle_all : ∀ w ∈ C.erase v, wt w * L v ≤ wt w * L w := fun w hw =>
      mul_le_mul_of_nonneg_left (le_of_lt (hL_strict_C w hw)) (hwt0 w hw)
    have hlt_w₀ : wt w₀ * L v < wt w₀ * L w₀ := mul_lt_mul_of_pos_left (hL_strict_C w₀ hw₀) hw₀_pos
    have hsum_lt := Finset.sum_lt_sum hle_all ⟨w₀, hw₀, hlt_w₀⟩
    have hLv_eq : L v = ∑ w ∈ C.erase v, wt w * L w := by
      calc L v = L (∑ w ∈ C.erase v, wt w • w) := congrArg L hwt_eq.symm
        _ = ∑ w ∈ C.erase v, L (wt w • w) := map_sum L _ _
        _ = ∑ w ∈ C.erase v, wt w * L w := Finset.sum_congr rfl fun w _ => by
              rw [map_smul, smul_eq_mul]
    rw [← Finset.sum_mul, hwt1, one_mul, ← hLv_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt

private lemma one_le_edist_of_one_le_dist {x y : Plane} (h : 1 ≤ dist x y) :
    (1 : ℝ≥0∞) ≤ edist x y := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

/-- **Minimality & Fixed-Hull Preservation for `pocketConfig`:**
Every pocket-choice tuple `c` in a valid `IsPocketSwitchFamily` produces a genuine global
`n`-minimiser with identical `extremePts`. -/
theorem isMinimiser_and_extremePts_pocketConfig {n k : ℕ} {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (c : ∀ i : Fin k, F i) :
    IsMinimiser n (pocketConfig B c) ∧
      BezdekFodor8.extremePts (pocketConfig B c) = BezdekFodor8.extremePts A := by
  classical
  rcases hFam with ⟨hEB, hBhull, hsepB, hcard_sum, hP_prop, hcross⟩
  set C : Finset Plane := pocketConfig B c
  have hdisj_B : Disjoint B (Finset.univ.biUnion (fun i : Fin k => (c i).1)) := by
    rw [Finset.disjoint_left]
    intro y hyB hyU
    rcases Finset.mem_biUnion.1 hyU with ⟨i, _, hyi⟩
    have h1 := (hP_prop i (c i).1 (c i).2).2.2.2 y hyi y hyB
    rw [dist_self] at h1
    linarith
  have hdisj_pair : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (fun i => (c i).1) := by
    intro i _ j _ hij
    change Disjoint (c i).1 (c j).1
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 := hcross i j hij (c i).1 (c i).2 (c j).1 (c j).2 x hxi x hxj
    rw [dist_self] at h1
    linarith
  have hcardC : C.card = n := by
    dsimp only [C, pocketConfig]
    rw [Finset.card_union_of_disjoint hdisj_B, Finset.card_biUnion hdisj_pair]
    have hsum_eq : ∑ i : Fin k, (c i).1.card = ∑ i : Fin k, sz i :=
      Finset.sum_congr rfl fun i _ => (hP_prop i (c i).1 (c i).2).1
    rw [hsum_eq, hcard_sum, hA.1.1]
  have hsepC : IsSeparated' 1 (C : Set Plane) := by
    intro x hx y hy hxy
    simp only [C, pocketConfig, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hx hy
    rcases hx with hxB | ⟨i, hxi⟩ <;> rcases hy with hyB | ⟨j, hyj⟩
    · exact hsepB hxB hyB hxy
    · exact one_le_edist_of_one_le_dist
        (by rw [dist_comm]; exact (hP_prop j (c j).1 (c j).2).2.2.2 y hyj x hxB)
    · exact one_le_edist_of_one_le_dist
        ((hP_prop i (c i).1 (c i).2).2.2.2 x hxi y hyB)
    · by_cases hij : i = j
      · subst hij
        exact (hP_prop i (c i).1 (c i).2).2.1 hxi hyj hxy
      · exact one_le_edist_of_one_le_dist
          (hcross i j hij (c i).1 (c i).2 (c j).1 (c j).2 x hxi y hyj)
  have hEC : BezdekFodor8.extremePts A ⊆ C :=
    Finset.Subset.trans hEB Finset.subset_union_left
  have hChull : (C : Set Plane) ⊆
      convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
    intro x hx
    simp only [C, pocketConfig, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hx
    rcases hx with hxB | ⟨i, hxi⟩
    · exact hBhull hxB
    · exact (hP_prop i (c i).1 (c i).2).2.2.1 hxi
  have hconv_eq : convexHull ℝ (C : Set Plane) = convexHull ℝ (A : Set Plane) :=
    convexHull_eq_of_extremePts_subset_and_subset_hull hEC hChull
  have hdiam_eq : Metric.diam (C : Set Plane) = minDiam n := by
    calc Metric.diam (C : Set Plane)
        = Metric.diam (convexHull ℝ (C : Set Plane)) := (convexHull_diam (C : Set Plane)).symm
      _ = Metric.diam (convexHull ℝ (A : Set Plane)) := congrArg Metric.diam hconv_eq
      _ = Metric.diam (A : Set Plane) := convexHull_diam (A : Set Plane)
      _ = minDiam n := hA.diam_eq
  exact ⟨isMinimiser_iff_diam_eq.2 ⟨⟨hcardC, hsepC⟩, hdiam_eq⟩,
    extremePts_eq_of_extremePts_subset_and_subset_hull hEC hChull⟩

/-- **Injectivity of `pocketConfig B`:**
Cross-pocket `1`-separation forces distinct pocket-choice tuples to yield distinct point sets,
with zero auxiliary local invariants required. -/
theorem pocketConfig_injective {k : ℕ} {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hFam : IsPocketSwitchFamily A B sz F) :
    Function.Injective (pocketConfig B : (∀ i : Fin k, F i) → Finset Plane) := by
  rcases hFam with ⟨_, _, _, _, hP_prop, hcross⟩
  intro c₁ c₂ heq
  funext i
  apply Subtype.ext
  ext x
  constructor
  · intro hx1
    have hxC1 : x ∈ pocketConfig B c₁ :=
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx1⟩)
    rw [heq] at hxC1
    rcases Finset.mem_union.1 hxC1 with hxB | hxU
    · have h1 := (hP_prop i (c₁ i).1 (c₁ i).2).2.2.2 x hx1 x hxB
      rw [dist_self] at h1
      linarith
    · rcases Finset.mem_biUnion.1 hxU with ⟨j, _, hxj⟩
      by_cases hij : i = j
      · subst hij; exact hxj
      · have h1 := hcross i j hij (c₁ i).1 (c₁ i).2 (c₂ j).1 (c₂ j).2 x hx1 x hxj
        rw [dist_self] at h1
        linarith
  · intro hx2
    have hxC2 : x ∈ pocketConfig B c₂ :=
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx2⟩)
    rw [← heq] at hxC2
    rcases Finset.mem_union.1 hxC2 with hxB | hxU
    · have h1 := (hP_prop i (c₂ i).1 (c₂ i).2).2.2.2 x hx2 x hxB
      rw [dist_self] at h1
      linarith
    · rcases Finset.mem_biUnion.1 hxU with ⟨j, _, hxj⟩
      by_cases hij : i = j
      · subst hij; exact hxj
      · have h1 := hcross i j hij (c₂ i).1 (c₂ i).2 (c₁ j).1 (c₁ j).2 x hx2 x hxj
        rw [dist_self] at h1
        linarith

/-! ### 3. Fixed-Hull Multiplicity Lower Bounds (`∏ |Fᵢ| ≤ 2 |ext(A)| · h(n)`) -/

private lemma not_collinear_extremePts_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ Collinear ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
  intro hcol
  apply not_collinear_of_isMinimiser_three hn hA
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  rcases hcol with ⟨p₀, v, hp₀⟩
  refine ⟨p₀, v, fun x hxA => ?_⟩
  have hx_hull : x ∈ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
    rw [← BezdekFodor8.convexHull_extremePts A]
    exact subset_convexHull ℝ _ hxA
  have hline_conv : Convex ℝ {y : Plane | ∃ r : ℝ, y = r • v +ᵥ p₀} := by
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    rcases hy₁ with ⟨r₁, rfl⟩
    rcases hy₂ with ⟨r₂, rfl⟩
    refine ⟨a * r₁ + b * r₂, ?_⟩
    simp only [vadd_eq_add]
    calc a • (r₁ • v + p₀) + b • (r₂ • v + p₀)
        = (a * r₁ + b * r₂) • v + (a + b) • p₀ := by
            rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
      _ = (a * r₁ + b * r₂) • v + p₀ := by rw [hab, one_smul]
  exact convexHull_min (fun y hy => hp₀ y hy) hline_conv hx_hull

/-- **General Multi-Pocket Fixed-Hull Multiplicity Bound (`∀ n ≥ 3`):**
For any unknown `n`-minimiser `A` (`n ≥ 3`) admitting a decoupled fixed-hull pocket-switching
family `(B, sz, F)`, `∏ i, (F i).card ≤ 2 * (extremePts A).card * h n`. -/
theorem prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n := by
  classical
  have hcolE : ¬ Collinear ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) :=
    not_collinear_extremePts_of_isMinimiser hn hA
  set T : Finset (Finset Plane) :=
    (Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B)
  have hT_card : T.card = ∏ i : Fin k, (F i).card := by
    rw [Finset.card_image_of_injective _ (pocketConfig_injective hFam), Finset.card_univ,
      Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => Fintype.card_coe (F i)
  have hT_prop : ∀ C ∈ T,
      IsMinimiser n C ∧ BezdekFodor8.extremePts C = BezdekFodor8.extremePts A := by
    intro C hC
    rcases Finset.mem_image.1 hC with ⟨c, _, rfl⟩
    exact isMinimiser_and_extremePts_pocketConfig hA hFam c
  -- Partition `T` into congruence classes.
  let cls : Finset Plane → Finset (Finset Plane) := fun C => T.filter (fun D => Congruent C D)
  let Classes : Finset (Finset (Finset Plane)) := T.image cls
  have hcls_ne : ∀ K ∈ Classes, K.Nonempty := by
    intro K hK
    rcases Finset.mem_image.1 hK with ⟨C, hCT, rfl⟩
    exact ⟨C, Finset.mem_filter.2 ⟨hCT, congruent_refl C⟩⟩
  let rep : Finset (Finset Plane) → Finset Plane := fun K =>
    if hK : K.Nonempty then hK.choose else ∅
  have hrep_mem : ∀ K ∈ Classes, rep K ∈ K := by
    intro K hK
    have hne := hcls_ne K hK
    dsimp only [rep]
    rw [dite_eq_left hne]
    exact hne.choose_spec
  let R : Finset (Finset Plane) := Classes.image rep
  have hR_sub : R ⊆ T := by
    intro C hCR
    rcases Finset.mem_image.1 hCR with ⟨K, hK, rfl⟩
    have hmemK := hrep_mem K hK
    rcases Finset.mem_image.1 hK with ⟨C₀, _, rfl⟩
    exact (Finset.mem_filter.1 hmemK).1
  have hcls_eq_of_cong : ∀ {C₁ C₂ : Finset Plane}, Congruent C₁ C₂ → cls C₁ = cls C₂ := by
    intro C₁ C₂ h12
    ext D
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hDT, h1D⟩ => ⟨hDT, congruent_trans (congruent_symm h12) h1D⟩,
      fun ⟨hDT, h2D⟩ => ⟨hDT, congruent_trans h12 h2D⟩⟩
  have hR_noncong : ∀ C₁ ∈ R, ∀ C₂ ∈ R, C₁ ≠ C₂ → ¬ Congruent C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne hcong
    rcases Finset.mem_image.1 h1 with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨K₂, hK₂, rfl⟩
    have hm₁ := hrep_mem K₁ hK₁
    have hm₂ := hrep_mem K₂ hK₂
    rcases Finset.mem_image.1 hK₁ with ⟨D₁, _, rfl⟩
    rcases Finset.mem_image.1 hK₂ with ⟨D₂, _, rfl⟩
    have hc₁ : Congruent D₁ (rep (cls D₁)) := (Finset.mem_filter.1 hm₁).2
    have hc₂ : Congruent D₂ (rep (cls D₂)) := (Finset.mem_filter.1 hm₂).2
    have hD12 : Congruent D₁ D₂ :=
      congruent_trans (congruent_trans hc₁ hcong) (congruent_symm hc₂)
    have hKeq : cls D₁ = cls D₂ := hcls_eq_of_cong hD12
    exact hne (congrArg rep hKeq)
  have hR_le_h : (R.card : ℕ∞) ≤ h n := by
    unfold h
    exact le_iSup₂_of_le R ⟨fun C hCR => (hT_prop C (hR_sub hCR)).1, hR_noncong⟩ le_rfl
  -- Each congruence class `cls C` (`C ∈ R`) has size `≤ 2 * (extremePts A).card`.
  have hcls_le : ∀ C ∈ R, (cls C).card ≤ 2 * (BezdekFodor8.extremePts A).card := by
    intro C hCR
    have hCT : C ∈ T := hR_sub hCR
    have hEC : BezdekFodor8.extremePts C = BezdekFodor8.extremePts A := (hT_prop C hCT).2
    let iso : Finset Plane → Plane ≃ᵢ Plane := fun D =>
      if hCD : Congruent C D then hCD.choose else IsometryEquiv.refl Plane
    have hiso_spec : ∀ D ∈ cls C, (iso D) '' (C : Set Plane) = (D : Set Plane) := by
      intro D hD
      have hCD : Congruent C D := (Finset.mem_filter.1 hD).2
      dsimp only [iso]
      rw [dite_eq_left hCD]
      exact hCD.choose_spec
    have hinj : Set.InjOn iso (cls C : Set (Finset Plane)) := by
      intro D₁ hD₁ D₂ hD₂ heq
      have h1 := hiso_spec D₁ hD₁
      have h2 := hiso_spec D₂ hD₂
      rw [heq] at h1
      have hset : (D₁ : Set Plane) = (D₂ : Set Plane) := h1.symm.trans h2
      exact Finset.coe_injective hset
    set G : Finset (Plane ≃ᵢ Plane) := (cls C).image iso
    have hG_pres : ∀ f ∈ G,
        f '' ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) =
          ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
      intro f hf
      rcases Finset.mem_image.1 hf with ⟨D, hD, rfl⟩
      have hDT : D ∈ T := (Finset.mem_filter.1 hD).1
      have hED : BezdekFodor8.extremePts D = BezdekFodor8.extremePts A := (hT_prop D hDT).2
      have himg := image_extremePts_of_isometry_image_eq (hiso_spec D hD)
      rwa [hEC, hED] at himg
    calc (cls C).card
        = G.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ 2 * (BezdekFodor8.extremePts A).card := card_isometries_preserving_le hcolE hG_pres
  -- Cover `T` by `R.biUnion cls`.
  have hT_sub_biUnion : T ⊆ R.biUnion cls := by
    intro D hDT
    have hKmem : cls D ∈ Classes := Finset.mem_image_of_mem cls hDT
    have hrR : rep (cls D) ∈ R := Finset.mem_image_of_mem rep hKmem
    have hr_in : rep (cls D) ∈ cls D := hrep_mem (cls D) hKmem
    have hcong : Congruent D (rep (cls D)) := (Finset.mem_filter.1 hr_in).2
    exact Finset.mem_biUnion.2 ⟨rep (cls D), hrR,
      Finset.mem_filter.2 ⟨hDT, congruent_symm hcong⟩⟩
  have hT_le_nat : T.card ≤ 2 * (BezdekFodor8.extremePts A).card * R.card := by
    calc T.card
        ≤ (R.biUnion cls).card := Finset.card_le_card hT_sub_biUnion
      _ ≤ ∑ C ∈ R, (cls C).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ R, (2 * (BezdekFodor8.extremePts A).card) :=
            Finset.sum_le_sum fun C hCR => hcls_le C hCR
      _ = R.card * (2 * (BezdekFodor8.extremePts A).card) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (BezdekFodor8.extremePts A).card * R.card := mul_comm _ _
  have hprod_cast : (∏ i : Fin k, ((F i).card : ℕ∞)) = (T.card : ℕ∞) := by
    rw [hT_card, Nat.cast_prod]
  rw [hprod_cast]
  calc (T.card : ℕ∞)
      ≤ ((2 * (BezdekFodor8.extremePts A).card * R.card : ℕ) : ℕ∞) := Nat.cast_le.2 hT_le_nat
    _ = (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * (R.card : ℕ∞) := by push_cast; rfl
    _ ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n := by gcongr

/-- **Conditional Binary Pocket-Switch Exponential Lower Bound (`2^k ≤ 2 |ext(A)| · h(n)`):**
Conditional on the existence of an `IsPocketSwitchFamily` on an `n`-minimiser `A` (standard
orbit-stabilizer counting over the hull dihedral stabilizer). -/
theorem two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbin : ∀ i : Fin k, 2 ≤ (F i).card) :
    (2 ^ k : ℕ∞) ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n := by
  have hpow_le : (2 ^ k : ℕ∞) ≤ ∏ i : Fin k, ((F i).card : ℕ∞) := by
    have hconst : (2 ^ k : ℕ∞) = ∏ _i : Fin k, (2 : ℕ∞) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    exact Finset.prod_le_prod fun i _ => by exact_mod_cast hbin i
  exact le_trans hpow_le (prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily hn hA hFam)

/-- **Diameter-Coupled Binary Pocket-Switch Bound (`2^k ≤ 2 π D(n) · h(n)`):**
Combines `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` with Cycle 22's
`card_extremePts_le_pi_mul_minDiam` (`|ext(A)| ≤ π minDiam n`). -/
theorem two_pow_le_two_pi_minDiam_mul_h_of_pocketSwitchFamily {n k : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbin : ∀ i : Fin k, 2 ≤ (F i).card) :
    (2 ^ k : ℝ) ≤ 2 * Real.pi * minDiam n * ((h n).toNat : ℝ) := by
  have hENat := two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily hn hA hFam hbin
  have hh_eq : h n = ((h n).toNat : ℕ∞) := (ENat.natCast_toNat hh.ne).symm
  rw [hh_eq] at hENat
  have hNat : 2 ^ k ≤ 2 * (BezdekFodor8.extremePts A).card * (h n).toNat := by
    have h' : ((2 ^ k : ℕ) : ℕ∞) ≤ ((2 * (BezdekFodor8.extremePts A).card * (h n).toNat : ℕ) : ℕ∞) := by
      simpa [Nat.cast_pow, Nat.cast_mul] using hENat
    exact Nat.cast_le.1 h'
  have hReal : (2 ^ k : ℝ) ≤ 2 * ((BezdekFodor8.extremePts A).card : ℝ) * ((h n).toNat : ℝ) := by
    exact_mod_cast hNat
  have hpi := card_extremePts_le_pi_mul_minDiam hn hA
  have hhn_nn : (0 : ℝ) ≤ ((h n).toNat : ℝ) := Nat.cast_nonneg _
  nlinarith only [hReal, hpi, hhn_nn]

/-- **Infinite Single-Pocket Multiplicity (`h(n) = ⊤`):**
If an arbitrary `n`-minimiser `A` (`n ≥ 3`) admits a fixed shell
`extremePts A ⊆ B ⊆ convexHull ℝ (extremePts A)` whose complement admits infinitely many
distinct valid `1`-separated placements inside `convexHull ℝ (extremePts A)`, then `h n = ⊤`. -/
theorem h_eq_top_of_infinite_interior_pocket {n sz : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {𝒞 : Set (Finset Plane)}
    (hA : IsMinimiser n A) (hEB : BezdekFodor8.extremePts A ⊆ B)
    (hB_hull : (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane))
    (hsepB : IsSeparated' 1 (B : Set Plane)) (hcard : B.card + sz = n)
    (h𝒞_inf : 𝒞.Infinite)
    (h𝒞_valid : ∀ P ∈ 𝒞,
      P.card = sz ∧
      IsSeparated' 1 (P : Set Plane) ∧
      (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
      ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) :
    h n = ⊤ := by
  classical
  by_contra hne_top
  set M : ℕ := 2 * (BezdekFodor8.extremePts A).card * (h n).toNat + 1
  obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := h𝒞_inf.exists_subset_card_eq M
  have hFam : IsPocketSwitchFamily A B (fun _ : Fin 1 => sz) (fun _ : Fin 1 => F₀) := by
    refine ⟨hEB, hB_hull, hsepB, ?_, ?_, ?_⟩
    · simp [hcard, hA.1.1]
    · intro _ P hP
      exact h𝒞_valid P (hF₀_sub hP)
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  have hbound := prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily hn hA hFam
  rw [Fin.prod_univ_one, hF₀_card, ← ENat.natCast_toNat hne_top] at hbound
  have hM_le : M ≤ 2 * (BezdekFodor8.extremePts A).card * (h n).toNat := by
    have h' : (M : ℕ∞) ≤ ((2 * (BezdekFodor8.extremePts A).card * (h n).toNat : ℕ) : ℕ∞) := by
      simpa [Nat.cast_mul] using hbound
    exact Nat.cast_le.1 h'
  omega

end Erdos103
