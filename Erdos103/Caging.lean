module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Strict Omni-Directional Interior Caging & Minimum Degree `≥ 3`

Self-contained `sorry`-free formalization of a structural obstruction valid for every `n ≥ 2`,
conditional on `Erdos103.h n < ⊤` (equivalently, an unconditional release criterion forcing
`Erdos103.h n = ⊤` whenever an interior vertex fails strict caging or has unit degree `≤ 2`).

Main results:
1. `dist_lt_diam_of_mem_interior`: Every point `p ∈ interior (convexHull ℝ A)` of a finite
   planar set `A` has strictly sub-diametral distance to every `q ∈ A` (zero diametral cables).
2. `h_eq_top_of_closed_halfplane_escape`: If a point `p ∈ A` in an `n`-minimiser (`n ≥ 2`)
   has no diametral partner in `A` and admits a nonzero vector `w : Plane` with
   `0 ≤ inner ℝ (p - q) w` for every unit neighbor `q ∈ unitNeighbors A p` (a *closed*
   half-plane escape — including collinear degree-2 bridges via second-order circle curvature
   `‖(p + t • u) - q‖² ≥ 1 + t² > 1`), then `Erdos103.h n = ⊤`.
3. `no_closed_halfplane_escape_of_interior`: Whenever `h n < ⊤` (`n ≥ 2`), every interior
   vertex `p ∈ A ∩ interior (convexHull ℝ A)` of every `n`-minimiser `A` is strictly caged in
   all directions: for every `w ≠ 0`, there exists `q ∈ unitNeighbors A p` with
   `inner ℝ (p - q) w < 0`.
4. `three_le_unitNeighbor_card_of_interior` & `h_eq_top_of_interior_deg_le_two`:
   Consequently, whenever `h n < ⊤` (`n ≥ 2`), every interior vertex of every `n`-minimiser
   has unit-strut degree at least `3` (`3 ≤ (unitNeighbors A p).card`), and equivalently any
   interior vertex with `≤ 2` unit neighbors forces `Erdos103.h n = ⊤`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-- The finite set of unit-distance neighbors of `p` in `A`. -/
noncomputable def unitNeighbors (A : Finset Plane) (p : Plane) : Finset Plane := by
  classical
  exact A.filter (fun q => q ≠ p ∧ dist p q = 1)

lemma mem_unitNeighbors {A : Finset Plane} {p q : Plane} :
    q ∈ unitNeighbors A p ↔ q ∈ A ∧ q ≠ p ∧ dist p q = 1 := by
  classical
  simp [unitNeighbors]

/-- For a point `p ∈ A`, lying in `interior (convexHull ℝ A)` is equivalent to not lying on
`frontier (convexHull ℝ A)`. -/
lemma mem_interior_convexHull_iff_not_mem_frontier {A : Finset Plane} {p : Plane} (hpA : p ∈ A) :
    p ∈ interior (convexHull ℝ (A : Set Plane)) ↔
      p ∉ frontier (convexHull ℝ (A : Set Plane)) := by
  have hcl : closure (convexHull ℝ (A : Set Plane)) = convexHull ℝ (A : Set Plane) :=
    (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq
  have hp_conv : p ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ (A : Set Plane) hpA
  rw [frontier, hcl, Set.mem_sdiff]
  exact ⟨fun hi h => h.2 hi, fun hnf => by_contra fun hni => hnf ⟨hp_conv, hni⟩⟩

/-- Every point in `interior (convexHull ℝ A)` has distance strictly less than `diam A` from
every point of `A` (zero diametral cables). -/
theorem dist_lt_diam_of_mem_interior {A : Finset Plane} {p : Plane}
    (hp : p ∈ interior (convexHull ℝ (A : Set Plane))) :
    ∀ q ∈ A, dist p q < Metric.diam (A : Set Plane) := by
  intro q hqA
  set D : ℝ := Metric.diam (A : Set Plane)
  have hconv_ball : convexHull ℝ (A : Set Plane) ⊆ Metric.closedBall q D := by
    refine convexHull_min (fun x hx => ?_) (convex_closedBall q D)
    rw [Metric.mem_closedBall]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hqA
  obtain ⟨r, hr_pos, hr_sub0⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hr_sub : Metric.ball p r ⊆ convexHull ℝ (A : Set Plane) := hr_sub0.trans interior_subset
  by_cases hpq : p = q
  · subst hpq
    set e : Plane := !₂[r / 2, 0]
    have he_norm : ‖e‖ = r / 2 := by
      have hsq : ‖e‖ ^ 2 = (r / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e, abs_of_pos hr_pos]
      nlinarith only [hsq, norm_nonneg e, hr_pos]
    have hz_ball : p + e ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]
      linarith
    have hz_le : dist (p + e) p ≤ D := Metric.mem_closedBall.1 (hconv_ball (hr_sub hz_ball))
    have hz_eq : dist (p + e) p = r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, he_norm]
    rw [dist_self]
    linarith
  · have hd_pos : 0 < dist p q := dist_pos.2 hpq
    set t : ℝ := r / (2 * dist p q)
    have ht_pos : 0 < t := by positivity
    set z : Plane := p + t • (p - q)
    have hz_ball : z ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - p = t • (p - q) := by dsimp [z]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
      have hmul : t * dist p q = r / 2 := by
        dsimp [t]
        field_simp [ne_of_gt hd_pos]
      linarith
    have hz_le : dist z q ≤ D := Metric.mem_closedBall.1 (hconv_ball (hr_sub hz_ball))
    have hz_eq : dist z q = dist p q + r / 2 := by
      rw [dist_eq_norm]
      have hsub : z - q = (1 + t) • (p - q) := by
        dsimp [z]
        rw [add_smul, one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm]
      have hmul : t * dist p q = r / 2 := by
        dsimp [t]
        field_simp [ne_of_gt hd_pos]
      linarith
    linarith

/-- **Closed Half-Plane Escape Release Theorem:**
If `p ∈ A` in an `n`-point minimiser (`n ≥ 2`) has no diametral partner in `A` and admits a
nonzero direction `w` with `0 ≤ ⟪p - q, w⟫` for every unit neighbor `q ∈ unitNeighbors A p`,
then sliding `p` along `w` produces an uncountable continuum of pairwise incongruent
`n`-minimisers, forcing `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_closed_halfplane_escape {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hp_nodiam : ∀ q ∈ A, dist p q < Metric.diam (A : Set Plane))
    {w : Plane} (hw : w ≠ 0)
    (hesc : ∀ q ∈ unitNeighbors A p, (0 : ℝ) ≤ inner ℝ (p - q) w) :
    h n = ⊤ := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set u : Plane := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hwnorm_pos)]
  have hu_esc : ∀ q ∈ unitNeighbors A p, (0 : ℝ) ≤ inner ℝ (p - q) u := by
    intro q hq
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.2 hwnorm_pos.le) (hesc q hq)
  set S : Finset Plane := A.erase p
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem hpA, hA.1.1]
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hS_dist_ge1 : ∀ q ∈ S, (1 : ℝ) ≤ dist p q := fun q hq =>
    hAsep hpA (Finset.mem_of_mem_erase hq) (Ne.symm (Finset.ne_of_mem_erase hq))
  have hS_dist_ltD : ∀ q ∈ S, dist p q < D := fun q hq =>
    hp_nodiam q (Finset.mem_of_mem_erase hq)
  let margin : Plane → ℝ := fun q =>
    if dist p q = 1 then D - dist p q else min (D - dist p q) (dist p q - 1)
  have hmargin_pos : ∀ q ∈ S, 0 < margin q := by
    intro q hq
    have hltD := hS_dist_ltD q hq
    have hge1 := hS_dist_ge1 q hq
    dsimp only [margin]
    split_ifs with h1
    · linarith
    · exact lt_min (by linarith) (lt_of_le_of_ne hge1 (Ne.symm h1) |> sub_pos.2)
  set ms : Finset ℝ := S.image margin
  have hms_ne : ms.Nonempty := hSne.image margin
  set δ : ℝ := ms.min' hms_ne
  have hδ_pos : 0 < δ := by
    obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.1 (ms.min'_mem hms_ne)
    change 0 < ms.min' hms_ne
    rw [← hqeq]
    exact hmargin_pos q hqS
  have hδ_le : ∀ q ∈ S, δ ≤ margin q := fun q hq =>
    ms.min'_le _ (Finset.mem_image_of_mem margin hq)
  -- For every `t ∈ (0, δ)` and `q ∈ S`, `1 < dist (p + t • u) q < D`
  have hpair_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ q ∈ S,
      (1 : ℝ) < dist (p + t • u) q ∧ dist (p + t • u) q < D := by
    intro t ht q hqS
    have ht0 : 0 < t := ht.1
    have htδ : t < δ := ht.2
    have hmq := hδ_le q hqS
    have hstep : dist (p + t • u) p = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        hu_norm, mul_one]
    have hltD : dist (p + t • u) q < D := by
      have htri : dist (p + t • u) q ≤ dist (p + t • u) p + dist p q := dist_triangle _ _ _
      have hm_le : margin q ≤ D - dist p q := by
        dsimp only [margin]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      linarith
    have hgt1 : (1 : ℝ) < dist (p + t • u) q := by
      by_cases h1 : dist p q = 1
      · have hqN : q ∈ unitNeighbors A p :=
          mem_unitNeighbors.2 ⟨Finset.mem_of_mem_erase hqS, Finset.ne_of_mem_erase hqS, h1⟩
        have hdot : (0 : ℝ) ≤ inner ℝ (p - q) u := hu_esc q hqN
        have hsq : dist (p + t • u) q ^ 2 =
            dist p q ^ 2 + 2 * t * inner ℝ (p - q) u + t ^ 2 * ‖u‖ ^ 2 :=
          dist_add_smul_sq p q u t
        rw [h1, hu_norm] at hsq
        have hsq_gt : (1 : ℝ) < dist (p + t • u) q ^ 2 := by
          have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
          have hcross : 0 ≤ 2 * t * inner ℝ (p - q) u := mul_nonneg (by linarith) hdot
          nlinarith only [hsq, ht2, hcross]
        nlinarith only [hsq_gt, dist_nonneg (x := p + t • u) (y := q)]
      · have hm_le : margin q ≤ dist p q - 1 := by
          dsimp only [margin]
          rw [ite_eq_right h1]
          exact min_le_right _ _
        have htri : dist p q ≤ dist p (p + t • u) + dist (p + t • u) q := dist_triangle _ _ _
        rw [dist_comm p (p + t • u), hstep] at htri
        linarith
    exact ⟨hgt1, hltD⟩
  -- Define perturbed family `F t = insert (p + t • u) S`
  let F : ℝ → Finset Plane := fun t => insert (p + t • u) S
  have hnot_mem : ∀ t ∈ Set.Ioo (0 : ℝ) δ, p + t • u ∉ S := by
    intro t ht hmem
    have hgt := (hpair_bounds t ht (p + t • u) hmem).1
    rw [dist_self] at hgt
    linarith
  have hopt : ∀ t ∈ Set.Ioo (0 : ℝ) δ, IsMinimiser n (F t) := by
    intro t ht
    have hcard : (F t).card = n := by
      rw [Finset.card_insert_of_notMem (hnot_mem t ht), hScard]
      omega
    have hsep : IsSeparated' 1 ((F t : Finset Plane) : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact (hpair_bounds t ht y hyS).1.le
      · rw [dist_comm]; exact (hpair_bounds t ht x hxS).1.le
      · exact hAsep (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS) hxy
    have hFmem : F t ∈ separatedSets n := ⟨hcard, hsep⟩
    have hdiam_le : Metric.diam ((F t : Finset Plane) : Set Plane) ≤ D := by
      refine Metric.diam_le_of_forall_dist_le hD_nn fun x hx y hy => ?_
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · rw [dist_self]; exact hD_nn
      · exact (hpair_bounds t ht y hyS).2.le
      · rw [dist_comm]; exact (hpair_bounds t ht x hxS).2.le
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS)
    have hdiam_ge : minDiam n ≤ Metric.diam ((F t : Finset Plane) : Set Plane) :=
      minDiam_le_of_mem hFmem
    rw [isMinimiser_iff_diam_eq]
    exact ⟨hFmem, le_antisymm (hdiam_le.trans hD_eq.le) hdiam_ge⟩
  -- Strictly monotone (or strictly antitone) quadratic `sqSum (F t)` on `(0, δ')`
  set b : ℝ := ∑ q ∈ S, inner ℝ (p - q) u
  set c : ℝ := (S.card : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; exact_mod_cast Finset.card_pos.2 hSne
  have hsqSum_formula : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      sqSum (F t) = sqSum S + 2 * (∑ q ∈ S, dist p q ^ 2) + 4 * b * t + 2 * c * t ^ 2 := by
    intro t ht
    rw [show F t = insert (p + t • u) S from rfl, sqSum_insert (hnot_mem t ht)]
    have hterm : ∀ q ∈ S,
        dist (p + t • u) q ^ 2 = dist p q ^ 2 + 2 * t * inner ℝ (p - q) u + t ^ 2 := fun q _ => by
      rw [dist_add_smul_sq, hu_norm]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    dsimp only [b, c]
    ring
  by_cases hb : 0 ≤ b
  · have hinj : Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ) := by
      refine StrictMonoOn.injOn fun s hs t ht hst => ?_
      rw [hsqSum_formula s hs, hsqSum_formula t ht]
      have hdiff :
          (sqSum S + 2 * (∑ q ∈ S, dist p q ^ 2) + 4 * b * t + 2 * c * t ^ 2) -
          (sqSum S + 2 * (∑ q ∈ S, dist p q ^ 2) + 4 * b * s + 2 * c * s ^ 2) =
          (t - s) * (4 * b + 2 * c * (t + s)) := by ring
      have hpos : 0 < (t - s) * (4 * b + 2 * c * (t + s)) := by
        have h1 : 0 < t - s := sub_pos.2 hst
        have h2 : 0 < 4 * b + 2 * c * (t + s) := by nlinarith only [hb, hc_pos, hs.1, ht.1]
        exact mul_pos h1 h2
      linarith only [hdiff, hpos]
    exact h_eq_top_of_release hδ_pos F hopt hinj
  · push Not at hb
    set δ' : ℝ := min δ (-b / c)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (div_pos (neg_pos.2 hb) hc_pos)
    have hsub : Set.Ioo (0 : ℝ) δ' ⊆ Set.Ioo (0 : ℝ) δ := fun t ht =>
      ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hopt' : ∀ t ∈ Set.Ioo (0 : ℝ) δ', IsMinimiser n (F t) := fun t ht => hopt t (hsub ht)
    have hinj' : Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ') := by
      refine StrictAntiOn.injOn fun s hs t ht hst => ?_
      rw [hsqSum_formula s (hsub hs), hsqSum_formula t (hsub ht)]
      have hdiff :
          (sqSum S + 2 * (∑ q ∈ S, dist p q ^ 2) + 4 * b * t + 2 * c * t ^ 2) -
          (sqSum S + 2 * (∑ q ∈ S, dist p q ^ 2) + 4 * b * s + 2 * c * s ^ 2) =
          (t - s) * (4 * b + 2 * c * (t + s)) := by ring
      have hs_lt : s < -b / c := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have ht_lt : t < -b / c := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have hmul_s : c * s < -b := (lt_div_iff₀' hc_pos).1 hs_lt
      have hmul_t : c * t < -b := (lt_div_iff₀' hc_pos).1 ht_lt
      have hneg : (t - s) * (4 * b + 2 * c * (t + s)) < 0 := by
        have h1 : 0 < t - s := sub_pos.2 hst
        have h2 : 4 * b + 2 * c * (t + s) < 0 := by linarith only [hmul_s, hmul_t]
        exact mul_neg_of_pos_of_neg h1 h2
      linarith only [hdiff, hneg]
    exact h_eq_top_of_release hδ'_pos F hopt' hinj'

/-- **Strict Omni-Directional Interior Caging Theorem (`∀ n ≥ 2`):**
If `Erdos103.h n < ⊤`, then every interior vertex `p ∈ A ∩ interior (convexHull ℝ A)` of
every `n`-point diameter minimiser `A` has no closed half-plane escape vector: for every
nonzero `w : Plane`, some unit neighbor `q ∈ unitNeighbors A p` satisfies `⟪p - q, w⟫ < 0`. -/
theorem no_closed_halfplane_escape_of_interior {n : ℕ} (hn : 2 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hpint : p ∈ interior (convexHull ℝ (A : Set Plane))) :
    ∀ w : Plane, w ≠ 0 → ∃ q ∈ unitNeighbors A p, inner ℝ (p - q) w < 0 := by
  intro w hw
  by_contra hno
  push Not at hno
  have htop := h_eq_top_of_closed_halfplane_escape hn hA hpA
    (dist_lt_diam_of_mem_interior hpint) hw hno
  exact hfin.ne htop

/-- Any set of at most `2` unit vectors in `ℝ²` lies in a closed half-plane (i.e. admits a
nonzero vector `w` having nonnegative inner product with all of them). -/
private lemma exists_closed_halfplane_vector_of_card_le_two {N : Finset Plane} {p : Plane}
    (hcard : N.card ≤ 2) (hunit : ∀ q ∈ N, dist p q = 1) :
    ∃ w : Plane, w ≠ 0 ∧ ∀ q ∈ N, (0 : ℝ) ≤ inner ℝ (p - q) w := by
  by_cases h0 : N = ∅
  · refine ⟨!₂[1, 0], ?_, by simp [h0]⟩
    intro heq
    have := congrArg (fun v : Plane => v 0) heq
    norm_num at this
  · obtain ⟨q₁, hq₁⟩ := Finset.nonempty_iff_ne_empty.2 h0
    set v₁ : Plane := p - q₁
    have hv₁_norm : ‖v₁‖ = 1 := by
      dsimp [v₁]; rw [← dist_eq_norm]; exact hunit q₁ hq₁
    have hv₁_ne : v₁ ≠ 0 := by
      intro h; rw [h, norm_zero] at hv₁_norm; norm_num at hv₁_norm
    by_cases h1 : N.erase q₁ = ∅
    · refine ⟨v₁, hv₁_ne, fun q hq => ?_⟩
      have hqq₁ : q = q₁ := by
        by_contra hne
        have : q ∈ N.erase q₁ := Finset.mem_erase.2 ⟨hne, hq⟩
        rw [h1] at this; exact Finset.notMem_empty _ this
      subst hqq₁
      exact real_inner_self_nonneg
    · obtain ⟨q₂, hq₂_er⟩ := Finset.nonempty_iff_ne_empty.2 h1
      have hq₂ : q₂ ∈ N := Finset.mem_of_mem_erase hq₂_er
      have hq₂_ne : q₂ ≠ q₁ := Finset.ne_of_mem_erase hq₂_er
      have hN_eq : N = {q₁, q₂} := by
        have hsub : ({q₁, q₂} : Finset Plane) ⊆ N := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair_card : ({q₁, q₂} : Finset Plane).card = 2 := Finset.card_pair hq₂_ne.symm
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      set v₂ : Plane := p - q₂
      have hv₂_norm : ‖v₂‖ = 1 := by
        dsimp [v₂]; rw [← dist_eq_norm]; exact hunit q₂ hq₂
      by_cases hsum : v₁ + v₂ ≠ 0
      · refine ⟨v₁ + v₂, hsum, fun q hq => ?_⟩
        rw [hN_eq] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        have hcs : |inner ℝ v₁ v₂| ≤ 1 := by
          have := abs_real_inner_le_norm v₁ v₂
          rwa [hv₁_norm, hv₂_norm, mul_one] at this
        have hlb : -1 ≤ inner ℝ v₁ v₂ := (abs_le.1 hcs).1
        rcases hq with rfl | rfl
        · change (0 : ℝ) ≤ inner ℝ v₁ (v₁ + v₂)
          rw [inner_add_right, real_inner_self_eq_norm_sq, hv₁_norm]
          linarith
        · change (0 : ℝ) ≤ inner ℝ v₂ (v₁ + v₂)
          rw [inner_add_right, real_inner_self_eq_norm_sq, hv₂_norm, real_inner_comm]
          linarith
      · push Not at hsum
        set w : Plane := !₂[-(v₁ 1), v₁ 0]
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h0w : -(v₁ 1) = 0 := congrArg (fun x : Plane => x 0) hw0
          have h1w : v₁ 0 = 0 := congrArg (fun x : Plane => x 1) hw0
          apply hv₁_ne
          ext i; fin_cases i
          · change v₁ 0 = 0; exact h1w
          · change v₁ 1 = 0; linarith
        have hdot1 : inner ℝ v₁ w = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp [w]; ring
        have hv₂_eq : v₂ = -v₁ := eq_neg_of_add_eq_zero_right hsum
        refine ⟨w, hw_ne, fun q hq => ?_⟩
        rw [hN_eq] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · change (0 : ℝ) ≤ inner ℝ v₁ w; linarith
        · change (0 : ℝ) ≤ inner ℝ v₂ w
          rw [hv₂_eq, inner_neg_left, hdot1, neg_zero]

/-- **Unconditional Interior Minimum Degree `≥ 3` Theorem (`∀ n ≥ 2`):**
Whenever `Erdos103.h n < ⊤`, every interior vertex `p ∈ A ∩ interior (convexHull ℝ A)` of
every `n`-point diameter minimiser `A` has at least `3` unit-distance neighbors in `A`. -/
theorem three_le_unitNeighbor_card_of_interior {n : ℕ} (hn : 2 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hpint : p ∈ interior (convexHull ℝ (A : Set Plane))) :
    3 ≤ (unitNeighbors A p).card := by
  by_contra hlt
  have hle2 : (unitNeighbors A p).card ≤ 2 := by omega
  obtain ⟨w, hw, hesc⟩ := exists_closed_halfplane_vector_of_card_le_two hle2
    (fun q hq => (mem_unitNeighbors.1 hq).2.2)
  obtain ⟨q, hq, hneg⟩ := no_closed_halfplane_escape_of_interior hn hfin hA hpA hpint w hw
  linarith [hesc q hq]

/-- **Contrapositive Interior Release Criterion (`∀ n ≥ 2`):**
If an `n`-point diameter minimiser `A` (`n ≥ 2`) contains an interior vertex with at most `2`
unit-distance neighbors, then `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_interior_deg_le_two {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hpint : p ∈ interior (convexHull ℝ (A : Set Plane)))
    (hdeg : (unitNeighbors A p).card ≤ 2) :
    h n = ⊤ := by
  by_contra hne
  have hfin : h n < ⊤ := lt_top_iff_ne_top.2 hne
  have hge3 := three_le_unitNeighbor_card_of_interior hn hfin hA hpA hpint
  omega

/-- **Interior Unit-Degree Sum Lower Bound (`∀ n ≥ 2`):**
Whenever `Erdos103.h n < ⊤`, the total sum of unit-distance degrees across any `n`-minimiser `A`
is at least `3` times the number of interior vertices of `conv A` (equivalently, since
`∑ p ∈ A, (unitNeighbors A p).card = 2 * |E₁|`, the number of unordered unit struts is at least
`(3 / 2)` times the number of interior vertices). -/
theorem three_mul_interior_card_le_sum_unitNeighbors {n : ℕ} (hn : 2 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * (A.filter (fun p => p ∈ interior (convexHull ℝ (A : Set Plane)))).card ≤
      ∑ p ∈ A, (unitNeighbors A p).card := by
  classical
  set Aint : Finset Plane := A.filter (fun p => p ∈ interior (convexHull ℝ (A : Set Plane)))
  calc 3 * Aint.card
      = ∑ _p ∈ Aint, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ Aint, (unitNeighbors A p).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpf := Finset.mem_filter.1 hp
        exact three_le_unitNeighbor_card_of_interior hn hfin hA hpf.1 hpf.2
    _ ≤ ∑ p ∈ A, (unitNeighbors A p).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Erdos103
