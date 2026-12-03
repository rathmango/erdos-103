module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Erdős Problem 103 — Free-Point Rattlers, Diametral-Hull Saturation, & Step Dichotomy

All declarations in this file are strictly `sorry`-free and build directly on
`Erdos103/Defs.lean`, `Erdos103/Minimiser.lean`, and `Erdos103/Release.lean`.

Main results:
1. `h_eq_top_of_free_point`:
   Any `n`-point minimiser (`n ≥ 2`) containing a strictly free point `p`
   (`1 < dist p q < diam A` for all `q ∈ A, q ≠ p`) forces `Erdos103.h n = ⊤`.
2. `diamHull` & `minDiam_lt_succ_iff`:
   Exact unconditional equivalence: for every `n ≥ 1`, `minDiam n < minDiam (n + 1)`
   iff every `n`-minimiser `A` unit-saturates its diametral hull
   `diamHull A := {z | ∀ x ∈ A, dist z x ≤ diam A}` (`∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1`).
3. `card_frontier_le`:
   Elementary 8-sector support-vector bound: for any non-collinear unit-separated finite set
   `Y ⊂ ℝ²` of diameter `D`, the boundary subset `H = frontierPoints Y` satisfies
   `(H.card : ℝ) ≤ 12 * D + 8`.
4. `plateau_card_interior_le`:
   Unconditional interior-deletion multiplicity bound: if `n ≥ 4`,
   `minDiam n = minDiam (n + 1)`, `Y` is an `(n + 1)`-minimiser with boundary `H` and
   interior `I = Y \ H`, and `h n ≤ (M : ℕ∞)`, then `I.card ≤ 2 * H.card * M`.
5. `step_saturation_or_multiplicity` & `eventually_strict_step_and_saturated_of_bounded_h`:
   **Unconditional Step & Saturation Dichotomy:** for every `n ≥ 4`, either
   `minDiam n < minDiam (n + 1)` (with universal diametral-hull unit saturation), OR
   `minDiam n = minDiam (n + 1)` and any finite bound `h n ≤ M` forces
   `(n + 1 : ℝ) ≤ (2 * M + 1) * (12 * √(2 * (n + 1)) + 8)` (which yields a nontrivial lower
   bound on `h n` for all `n ≥ 2640` whenever a plateau occurs).
   Consequently, for every finite `M : ℕ`, there exists an explicit `N(M) = max 4 (400 * (2*M+1)^2)`
   such that any `n ≥ N(M)` with `h n ≤ M` must satisfy `minDiam n < minDiam (n + 1)` and universal
   diametral-hull unit saturation (a structural constraint on any bounded-multiplicity counterexample
   subsequence to Erdős #103).
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103

/-! ### 1. Free-Point Rattler Theorem -/

/-- **Free-Point Rattler Theorem:** If an `n`-point minimiser `A` (`n ≥ 2`) contains a point
`p ∈ A` strictly separated from both `1` and `diam A` (`1 < dist p q < diam A` for all
`q ∈ A \ {p}`), then `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_free_point {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p : Plane} (hpA : p ∈ A)
    (hfree : ∀ q ∈ A, q ≠ p → (1 : ℝ) < dist p q ∧ dist p q < Metric.diam (A : Set Plane)) :
    h n = ⊤ := by
  classical
  set D := Metric.diam (A : Set Plane)
  set S := A.erase p
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem hpA, hA.1.1]
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hsep_dist : (A : Set Plane).Pairwise (fun x y => (1 : ℝ) ≤ dist x y) :=
    (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  -- Choose unit direction `u ∈ {±e₀}` so that `0 ≤ ∑ q ∈ S, inner ℝ (p - q) u`
  let e₀ : Plane := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let u : Plane := if (0 : ℝ) ≤ ∑ q ∈ S, inner ℝ (p - q) e₀ then e₀ else -e₀
  have hu_norm : ‖u‖ = 1 := by
    by_cases hsign : (0 : ℝ) ≤ ∑ q ∈ S, inner ℝ (p - q) e₀
    · simp [u, hsign, he₀]
    · simp [u, hsign, norm_neg, he₀]
  have hu_sum : (0 : ℝ) ≤ ∑ q ∈ S, inner ℝ (p - q) u := by
    by_cases hsign : (0 : ℝ) ≤ ∑ q ∈ S, inner ℝ (p - q) e₀
    · simp only [u, ite_eq_left hsign]; exact hsign
    · push Not at hsign
      have hneg : ∑ q ∈ S, inner ℝ (p - q) (-e₀) = -(∑ q ∈ S, inner ℝ (p - q) e₀) := by
        simp [inner_neg_right, Finset.sum_neg_distrib]
      simp only [u, ite_eq_right (not_le.2 hsign), hneg]
      linarith
  -- Compute strict positive clearance `δ = min_{q ∈ S} min (dist p q - 1) (D - dist p q)`
  let clearances : Finset ℝ := S.image (fun q => min (dist p q - 1) (D - dist p q))
  have hcne : clearances.Nonempty := ⟨_, Finset.mem_image_of_mem _ hSne.choose_spec⟩
  set δ := clearances.min' hcne
  have hδpos : 0 < δ := by
    obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.1 (clearances.min'_mem hcne)
    change 0 < clearances.min' hcne
    rw [← hqeq]
    have hqA := Finset.mem_of_mem_erase hqS
    have hqne := Finset.ne_of_mem_erase hqS
    obtain ⟨h1, h2⟩ := hfree q hqA hqne
    exact lt_min (by linarith) (by linarith)
  have hδle : ∀ q ∈ S, δ ≤ dist p q - 1 ∧ δ ≤ D - dist p q := fun q hqS => by
    have hm : δ ≤ min (dist p q - 1) (D - dist p q) :=
      Finset.min'_le clearances _ (Finset.mem_image_of_mem _ hqS)
    exact ⟨hm.trans (min_le_left _ _), hm.trans (min_le_right _ _)⟩
  let F : ℝ → Finset Plane := fun t => insert (p + t • u) S
  have hdist_shift : ∀ t : ℝ, 0 < t → t < δ → ∀ q ∈ S,
      (1 : ℝ) < dist (p + t • u) q ∧ dist (p + t • u) q < D := by
    intro t ht0 htδ q hqS
    have hstep : dist (p + t • u) p = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, hu_norm, mul_one]
    obtain ⟨hc1, hc2⟩ := hδle q hqS
    constructor
    · have htri := dist_triangle p (p + t • u) q
      rw [dist_comm p (p + t • u), hstep] at htri
      linarith
    · have htri := dist_triangle (p + t • u) p q
      rw [hstep] at htri
      linarith
  have hnot : ∀ t : ℝ, 0 < t → t < δ → p + t • u ∉ S := fun t ht0 htδ hmem => by
    have h1 := (hdist_shift t ht0 htδ (p + t • u) hmem).1
    rw [dist_self] at h1
    linarith
  have hopt : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t) := fun t ht => by
    have hcard : (F t).card = n := by
      rw [Finset.card_insert_of_notMem (hnot t ht.1 ht.2), hScard]
      omega
    have hsep : IsSeparated' 1 ((F t : Finset Plane) : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (hdist_shift t ht.1 ht.2 y hy).1.le
      · rw [dist_comm]; exact (hdist_shift t ht.1 ht.2 x hx).1.le
      · exact hsep_dist (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
    have hdiam : Metric.diam ((F t : Finset Plane) : Set Plane) ≤ D := by
      have hD0 : 0 ≤ D := Metric.diam_nonneg
      apply Metric.diam_le_of_forall_dist_le hD0
      intro x hx y hy
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simpa using hD0
      · exact (hdist_shift t ht.1 ht.2 y hy).2.le
      · rw [dist_comm]; exact (hdist_shift t ht.1 ht.2 x hx).2.le
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
    exact ⟨⟨hcard, hsep⟩, fun B hB => hdiam.trans (hA.2 hB)⟩
  have hinj : Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ) := by
    have hmono : StrictMonoOn (fun t => sqSum (F t)) (Set.Ioo 0 δ) := by
      intro s hs t ht hst
      simp only [F]
      rw [sqSum_insert (hnot s hs.1 hs.2), sqSum_insert (hnot t ht.1 ht.2)]
      have hsum_eq : ∀ r : ℝ,
          ∑ q ∈ S, dist (p + r • u) q ^ 2 =
            (∑ q ∈ S, dist p q ^ 2) + 2 * r * (∑ q ∈ S, inner ℝ (p - q) u) +
              r ^ 2 * (S.card : ℝ) := by
        intro r
        have hterm : ∀ q ∈ S,
            dist (p + r • u) q ^ 2 =
              dist p q ^ 2 + 2 * r * inner ℝ (p - q) u + r ^ 2 := fun q _ => by
          rw [dist_add_smul_sq, hu_norm]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_eq s, hsum_eq t]
      have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hSne
      have hsqlt : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs.1.le two_ne_zero
      nlinarith
    exact hmono.injOn
  exact h_eq_top_of_release hδpos F hopt hinj

/-! ### 2. Diametral Hull & Exact Unit-Saturation Equivalence -/

/-- **Unit-Saturation Equivalence:** For every `n ≥ 1`, `minDiam n < minDiam (n + 1)` holds if
and only if every `n`-point minimiser `A` unit-saturates its diametral hull `diamHull A`. -/
theorem minDiam_lt_succ_iff {n : ℕ} (hn : 1 ≤ n) :
    minDiam n < minDiam (n + 1) ↔ ∀ A : Finset Plane, IsMinimiser n A → IsUnitSaturated A := by
  classical
  constructor
  · intro hlt A hA z hz
    by_contra hno
    push Not at hno
    have hz_notMem : z ∉ A := by
      intro hmem
      have := hno z hmem
      rw [dist_self] at this
      linarith
    set Y : Finset Plane := insert z A
    have hYcard : Y.card = n + 1 := by
      rw [Finset.card_insert_of_notMem hz_notMem, hA.1.1]
    have hsepA : (A : Set Plane).Pairwise (fun p q => (1 : ℝ) ≤ dist p q) :=
      (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
    have hYsep : IsSeparated' 1 (Y : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro p hp q hq hpq
      simp only [Y, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact (hpq rfl).elim
      · exact hno q hq
      · rw [dist_comm]; exact hno p hp
      · exact hsepA hp hq hpq
    have hYdiam : Metric.diam (Y : Set Plane) ≤ Metric.diam (A : Set Plane) := by
      apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
      intro p hp q hq
      simp only [Y, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · simpa using Metric.diam_nonneg
      · exact hz q hq
      · rw [dist_comm]; exact hz p hp
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hle : minDiam (n + 1) ≤ minDiam n := by
      calc minDiam (n + 1) ≤ Metric.diam (Y : Set Plane) := minDiam_le_of_mem ⟨hYcard, hYsep⟩
        _ ≤ Metric.diam (A : Set Plane) := hYdiam
        _ = minDiam n := hA.diam_eq
    linarith
  · intro hsat
    have hle : minDiam n ≤ minDiam (n + 1) := minDiam_mono (Nat.le_succ n)
    refine lt_of_le_of_ne hle ?_
    intro heq
    obtain ⟨Y, hY⟩ := exists_isMinimiser (n + 1)
    have hYne : Y.Nonempty := Finset.card_pos.1 (by rw [hY.1.1]; omega)
    obtain ⟨y, hyY⟩ := hYne
    set X := Y.erase y
    have hXsub : (X : Set Plane) ⊆ (Y : Set Plane) := fun p hp => Finset.mem_of_mem_erase hp
    have hXcard : X.card = n := by rw [Finset.card_erase_of_mem hyY, hY.1.1]; omega
    have hXmem : X ∈ separatedSets n := ⟨hXcard, hY.1.2.mono hXsub⟩
    have hXdiam_le : Metric.diam (X : Set Plane) ≤ Metric.diam (Y : Set Plane) :=
      Metric.diam_mono hXsub Y.finite_toSet.isBounded
    have hXdiam_eq : Metric.diam (X : Set Plane) = minDiam n :=
      le_antisymm (hXdiam_le.trans (by rw [hY.diam_eq, heq])) (minDiam_le_of_mem hXmem)
    have hXmin : IsMinimiser n X := isMinimiser_iff_diam_eq.2 ⟨hXmem, hXdiam_eq⟩
    have hy_hull : y ∈ diamHull X := by
      intro x hxX
      have hxY := Finset.mem_of_mem_erase hxX
      calc dist y x ≤ Metric.diam (Y : Set Plane) :=
            Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hyY hxY
        _ = minDiam (n + 1) := hY.diam_eq
        _ = minDiam n := heq.symm
        _ = Metric.diam (X : Set Plane) := hXdiam_eq.symm
    obtain ⟨x, hxX, hlt1⟩ := hsat X hXmin y hy_hull
    have hsepY := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2
    have hge1 : (1 : ℝ) ≤ dist y x :=
      hsepY hyY (Finset.mem_of_mem_erase hxX) (Finset.ne_of_mem_erase hxX).symm
    linarith

/-! ### 3. Elementary 8-Sector Support-Vector Boundary Bound (`|H| ≤ 12 * D + 8`) -/

/-- 1D spacing bound: any finite subset of `ℝ` with pairwise distance `≥ 1` and span `≤ L`
has cardinality at most `L + 1`. -/
lemma card_real_separated_le {S : Finset ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (1 : ℝ) ≤ |a - b|)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, |a - b| ≤ L) :
    (S.card : ℝ) ≤ L + 1 := by
  classical
  by_cases hSne : S.Nonempty
  · have hspread : ∀ (T : Finset ℝ) (hTne : T.Nonempty),
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (1 : ℝ) ≤ |a - b|) →
        ((T.card : ℝ) - 1) ≤ T.max' hTne - T.min' hTne := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
      intro hTne hTsep
      by_cases h1 : T.card = 1
      · have hle : T.min' hTne ≤ T.max' hTne := Finset.min'_le _ _ (Finset.max'_mem _ _)
        rw [h1]; norm_num; linarith
      set m := T.min' hTne
      have hm : m ∈ T := Finset.min'_mem T hTne
      set T' := T.erase m
      have hT'ne : T'.Nonempty := by
        have : 1 ≤ T.card := Finset.card_pos.2 hTne
        exact Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hm]; omega)
      have hih := ih T' (Finset.erase_ssubset hm) hT'ne (fun a ha b hb hab =>
        hTsep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
      set m' := T'.min' hT'ne
      have hm'T' := Finset.min'_mem T' hT'ne
      have hm'T := Finset.mem_of_mem_erase hm'T'
      have hm'ne := Finset.ne_of_mem_erase hm'T'
      have hm_le : m ≤ m' := Finset.min'_le T m' hm'T
      have hgap : (1 : ℝ) ≤ m' - m := by
        have := hTsep m' hm'T m hm hm'ne
        rwa [abs_of_nonneg (by linarith)] at this
      have hmax_le : T'.max' hT'ne ≤ T.max' hTne :=
        Finset.le_max' T _ (Finset.mem_of_mem_erase (Finset.max'_mem T' hT'ne))
      have hcard_cast : (T'.card : ℝ) = (T.card : ℝ) - 1 := by
        have hpos : 1 ≤ T.card := Finset.card_pos.2 hTne
        rw [Finset.card_erase_of_mem hm, Nat.cast_sub hpos, Nat.cast_one]
      linarith
    have hsp := hspread S hSne hsep
    have hmin_le : S.min' hSne ≤ S.max' hSne := Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hspL := hspan (S.max' hSne) (Finset.max'_mem S hSne) (S.min' hSne) (Finset.min'_mem S hSne)
    rw [abs_of_nonneg (by linarith)] at hspL
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hSne]
    simp; linarith

/-- Helper: if a map `φ : Plane → ℝ` satisfies `1 ≤ |φ p - φ q| ≤ L` for distinct `p, q ∈ T`,
then `(T.card : ℝ) ≤ L + 1`. -/
private lemma card_le_of_real_map {T : Finset Plane} {L : ℝ} (hL : 0 ≤ L) (φ : Plane → ℝ)
    (hlo : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (1 : ℝ) ≤ |φ p - φ q|)
    (hhi : ∀ p ∈ T, ∀ q ∈ T, |φ p - φ q| ≤ L) :
    (T.card : ℝ) ≤ L + 1 := by
  classical
  have hinj : Set.InjOn φ (T : Set Plane) := by
    intro p hp q hq heq
    by_contra hpq
    have h1 := hlo p hp q hq hpq
    rw [heq, sub_self, abs_zero] at h1
    linarith
  have hcard : (T.image φ).card = T.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  refine card_real_separated_le hL ?_ ?_
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact hlo p hp q hq (fun h => hab (by rw [h]))
  · intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact hhi p hp q hq

private lemma coord_diff_le_dist (p q : Plane) :
    |p 0 - q 0| ≤ dist p q ∧ |p 1 - q 1| ≤ dist p q := by
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have hd0 : 0 ≤ dist p q := dist_nonneg
  constructor
  · have h1 : |p 0 - q 0| ^ 2 ≤ dist p q ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (p 1 - q 1)]
    nlinarith [abs_nonneg (p 0 - q 0)]
  · have h2 : |p 1 - q 1| ^ 2 ≤ dist p q ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (p 0 - q 0)]
    nlinarith [abs_nonneg (p 1 - q 1)]

private lemma dist_le_l1 (p q : Plane) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have h0 : 0 ≤ |p 0 - q 0| + |p 1 - q 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hle : dist p q ^ 2 ≤ (|p 0 - q 0| + |p 1 - q 1|) ^ 2 := by
    rw [hsq]
    nlinarith [sq_abs (p 0 - q 0), sq_abs (p 1 - q 1), abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- The boundary subset of `Y`: points of `Y` lying on `frontier (convexHull ℝ Y)`. -/
noncomputable def frontierPoints (Y : Finset Plane) : Finset Plane :=
  letI : DecidablePred (fun p : Plane => p ∈ frontier (convexHull ℝ (Y : Set Plane))) :=
    Classical.decPred _
  Y.filter (fun p => p ∈ frontier (convexHull ℝ (Y : Set Plane)))

lemma mem_frontierPoints {Y : Finset Plane} {p : Plane} :
    p ∈ frontierPoints Y ↔ p ∈ Y ∧ p ∈ frontier (convexHull ℝ (Y : Set Plane)) := by
  classical
  simp [frontierPoints]

lemma frontierPoints_subset (Y : Finset Plane) : frontierPoints Y ⊆ Y := by
  intro p hp
  exact (mem_frontierPoints.1 hp).1

private lemma abs_sub_eq_add_abs_of_not_same_sign {a b : ℝ}
    (h1 : ¬ (a < 0 ∧ b < 0)) (h2 : ¬ (0 < a ∧ 0 < b)) :
    |a - b| = |a| + |b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [abs_zero, zero_sub, abs_neg, zero_add]
    · have hb' : b = 0 := le_antisymm hb (not_lt.1 (fun h => h1 ⟨ha', h⟩))
      rw [hb', abs_zero, sub_zero, add_zero]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos ha, abs_of_nonneg hb]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg ha, abs_of_nonpos hb]; ring
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [abs_zero, zero_sub, abs_neg, zero_add]
    · have hb' : b = 0 := le_antisymm (not_lt.1 (fun h => h2 ⟨ha', h⟩)) hb
      rw [hb', abs_zero, sub_zero, add_zero]

private lemma abs_add_eq_add_abs_of_not_opp_sign {a b : ℝ}
    (h1 : ¬ (a < 0 ∧ 0 < b)) (h2 : ¬ (0 < a ∧ b < 0)) :
    |a + b| = |a| + |b| := by
  have := abs_sub_eq_add_abs_of_not_same_sign (a := a) (b := -b)
    (by intro ⟨ha, hb⟩; exact h1 ⟨ha, by linarith⟩)
    (by intro ⟨ha, hb⟩; exact h2 ⟨ha, by linarith⟩)
  simpa [sub_neg_eq_add, abs_neg] using this

/-- **Elementary 8-Sector Boundary Bound:** For any non-collinear unit-separated finite set
`Y ⊂ ℝ²`, the boundary points `H = frontierPoints Y` satisfy
`(H.card : ℝ) ≤ 12 * Metric.diam Y + 8`. -/
theorem card_frontier_le {Y : Finset Plane}
    (hsep : IsSeparated' 1 (Y : Set Plane)) (hcol : ¬ Collinear ℝ (Y : Set Plane)) :
    ((frontierPoints Y).card : ℝ) ≤ 12 * Metric.diam (Y : Set Plane) + 8 := by
  classical
  set D := Metric.diam (Y : Set Plane)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hdist : (Y : Set Plane).Pairwise (fun p q => (1 : ℝ) ≤ dist p q) :=
    (isSeparated'_one_iff_dist (Y : Set Plane)).1 hsep
  set H := frontierPoints Y
  have hsupp : ∀ p ∈ H, ∃ ν : Plane, ν ≠ 0 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p := fun p hp =>
    exists_support_vector hcol (mem_frontierPoints.1 hp).2
  have hinner2 : ∀ ν p : Plane, inner ℝ ν p = ν 0 * p 0 + ν 1 * p 1 := fun ν p => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  -- Partition H into 8 sectors by sign of supporting normal (ν 0, ν 1)
  let S_N  := H.filter (fun p => ∃ ν : Plane, ν 0 = 0 ∧ 0 < ν 1 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_S  := H.filter (fun p => ∃ ν : Plane, ν 0 = 0 ∧ ν 1 < 0 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_E  := H.filter (fun p => ∃ ν : Plane, 0 < ν 0 ∧ ν 1 = 0 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_W  := H.filter (fun p => ∃ ν : Plane, ν 0 < 0 ∧ ν 1 = 0 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_NE := H.filter (fun p => ∃ ν : Plane, 0 < ν 0 ∧ 0 < ν 1 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_SE := H.filter (fun p => ∃ ν : Plane, 0 < ν 0 ∧ ν 1 < 0 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_NW := H.filter (fun p => ∃ ν : Plane, ν 0 < 0 ∧ 0 < ν 1 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  let S_SW := H.filter (fun p => ∃ ν : Plane, ν 0 < 0 ∧ ν 1 < 0 ∧ ∀ q ∈ Y, inner ℝ ν q ≤ inner ℝ ν p)
  have hcov : H ⊆ S_N ∪ S_S ∪ S_E ∪ S_W ∪ S_NE ∪ S_SE ∪ S_NW ∪ S_SW := by
    intro p hp
    obtain ⟨ν, hν0, hle⟩ := hsupp p hp
    have hnot00 : ¬ (ν 0 = 0 ∧ ν 1 = 0) := by
      rintro ⟨h0, h1⟩
      apply hν0
      ext i; fin_cases i <;> assumption
    simp only [Finset.mem_union, Finset.mem_filter, S_N, S_S, S_E, S_W, S_NE, S_SE, S_NW, S_SW]
    rcases lt_trichotomy (ν 0) 0 with hx | hx | hx <;>
      rcases lt_trichotomy (ν 1) 0 with hy | hy | hy
    · right; exact ⟨hp, ν, hx, hy, hle⟩
    · left; left; left; left; right; exact ⟨hp, ν, hx, hy, hle⟩
    · left; right; exact ⟨hp, ν, hx, hy, hle⟩
    · left; left; left; left; left; left; right; exact ⟨hp, ν, hx, hy, hle⟩
    · exact (hnot00 ⟨hx, hy⟩).elim
    · left; left; left; left; left; left; left; exact ⟨hp, ν, hx, hy, hle⟩
    · left; left; right; exact ⟨hp, ν, hx, hy, hle⟩
    · left; left; left; left; left; right; exact ⟨hp, ν, hx, hy, hle⟩
    · left; left; left; right; exact ⟨hp, ν, hx, hy, hle⟩
  -- Axis sectors: each ≤ D + 1
  have hS_N : (S_N.card : ℝ) ≤ D + 1 := by
    refine card_le_of_real_map hD0 (fun p => p 0) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2, hνp0] at h1; rw [hinner2, hinner2, hνq0] at h2
      have hy_eq : p 1 = q 1 := by nlinarith
      have hd1 := hdist hpY hqY hpq
      have hl1 := dist_le_l1 p q
      rw [hy_eq, sub_self, abs_zero, add_zero] at hl1
      linarith
    · intro p hp q hq
      exact (coord_diff_le_dist p q).1.trans
        (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
          (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
          (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1)
  have hS_S : (S_S.card : ℝ) ≤ D + 1 := by
    refine card_le_of_real_map hD0 (fun p => p 0) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2, hνp0] at h1; rw [hinner2, hinner2, hνq0] at h2
      have hy_eq : p 1 = q 1 := by nlinarith
      have hd1 := hdist hpY hqY hpq
      have hl1 := dist_le_l1 p q
      rw [hy_eq, sub_self, abs_zero, add_zero] at hl1
      linarith
    · intro p hp q hq
      exact (coord_diff_le_dist p q).1.trans
        (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
          (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
          (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1)
  have hS_E : (S_E.card : ℝ) ≤ D + 1 := by
    refine card_le_of_real_map hD0 (fun p => p 1) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2, hνp1] at h1; rw [hinner2, hinner2, hνq1] at h2
      have hx_eq : p 0 = q 0 := by nlinarith
      have hd1 := hdist hpY hqY hpq
      have hl1 := dist_le_l1 p q
      rw [hx_eq, sub_self, abs_zero, zero_add] at hl1
      linarith
    · intro p hp q hq
      exact (coord_diff_le_dist p q).2.trans
        (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
          (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
          (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1)
  have hS_W : (S_W.card : ℝ) ≤ D + 1 := by
    refine card_le_of_real_map hD0 (fun p => p 1) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2, hνp1] at h1; rw [hinner2, hinner2, hνq1] at h2
      have hx_eq : p 0 = q 0 := by nlinarith
      have hd1 := hdist hpY hqY hpq
      have hl1 := dist_le_l1 p q
      rw [hx_eq, sub_self, abs_zero, zero_add] at hl1
      linarith
    · intro p hp q hq
      exact (coord_diff_le_dist p q).2.trans
        (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
          (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
          (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1)
  -- Helper for diagonal projections `p 0 - p 1` and `p 0 + p 1`
  have hdiff_hi : ∀ p ∈ Y, ∀ q ∈ Y, |(p 0 - p 1) - (q 0 - q 1)| ≤ 2 * D := fun p hp q hq => by
    have hd := Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hp hq
    obtain ⟨h0, h1⟩ := coord_diff_le_dist p q
    calc |(p 0 - p 1) - (q 0 - q 1)| = |(p 0 - q 0) - (p 1 - q 1)| := by ring_nf
      _ ≤ |p 0 - q 0| + |p 1 - q 1| := abs_sub _ _
      _ ≤ 2 * D := by linarith
  have hsum_hi : ∀ p ∈ Y, ∀ q ∈ Y, |(p 0 + p 1) - (q 0 + q 1)| ≤ 2 * D := fun p hp q hq => by
    have hd := Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hp hq
    obtain ⟨h0, h1⟩ := coord_diff_le_dist p q
    calc |(p 0 + p 1) - (q 0 + q 1)| = |(p 0 - q 0) + (p 1 - q 1)| := by ring_nf
      _ ≤ |p 0 - q 0| + |p 1 - q 1| := abs_add_le _ _
      _ ≤ 2 * D := by linarith
  -- Strict quadrant sectors: each ≤ 2 * D + 1
  have hS_NE : (S_NE.card : ℝ) ≤ 2 * D + 1 := by
    refine card_le_of_real_map (by linarith) (fun p => p 0 - p 1) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2] at h1 h2
      have habs : |(p 0 - p 1) - (q 0 - q 1)| = |p 0 - q 0| + |p 1 - q 1| := by
        rw [show (p 0 - p 1) - (q 0 - q 1) = (p 0 - q 0) - (p 1 - q 1) by ring]
        exact abs_sub_eq_add_abs_of_not_same_sign
          (fun ⟨hx, hy⟩ => by nlinarith) (fun ⟨hx, hy⟩ => by nlinarith)
      rw [habs]
      exact (hdist hpY hqY hpq).trans (dist_le_l1 p q)
    · intro p hp q hq
      exact hdiff_hi p (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
        q (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1
  have hS_SW : (S_SW.card : ℝ) ≤ 2 * D + 1 := by
    refine card_le_of_real_map (by linarith) (fun p => p 0 - p 1) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2] at h1 h2
      have habs : |(p 0 - p 1) - (q 0 - q 1)| = |p 0 - q 0| + |p 1 - q 1| := by
        rw [show (p 0 - p 1) - (q 0 - q 1) = (p 0 - q 0) - (p 1 - q 1) by ring]
        exact abs_sub_eq_add_abs_of_not_same_sign
          (fun ⟨hx, hy⟩ => by nlinarith) (fun ⟨hx, hy⟩ => by nlinarith)
      rw [habs]
      exact (hdist hpY hqY hpq).trans (dist_le_l1 p q)
    · intro p hp q hq
      exact hdiff_hi p (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
        q (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1
  have hS_SE : (S_SE.card : ℝ) ≤ 2 * D + 1 := by
    refine card_le_of_real_map (by linarith) (fun p => p 0 + p 1) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2] at h1 h2
      have habs : |(p 0 + p 1) - (q 0 + q 1)| = |p 0 - q 0| + |p 1 - q 1| := by
        rw [show (p 0 + p 1) - (q 0 + q 1) = (p 0 - q 0) + (p 1 - q 1) by ring]
        exact abs_add_eq_add_abs_of_not_opp_sign
          (fun ⟨hx, hy⟩ => by nlinarith) (fun ⟨hx, hy⟩ => by nlinarith)
      rw [habs]
      exact (hdist hpY hqY hpq).trans (dist_le_l1 p q)
    · intro p hp q hq
      exact hsum_hi p (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
        q (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1
  have hS_NW : (S_NW.card : ℝ) ≤ 2 * D + 1 := by
    refine card_le_of_real_map (by linarith) (fun p => p 0 + p 1) ?_ ?_
    · intro p hp q hq hpq
      obtain ⟨hpH, νp, hνp0, hνp1, hlep⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqH, νq, hνq0, hνq1, hleq⟩ := Finset.mem_filter.1 hq
      have hpY := (mem_frontierPoints.1 hpH).1
      have hqY := (mem_frontierPoints.1 hqH).1
      have h1 := hlep q hqY; have h2 := hleq p hpY
      rw [hinner2, hinner2] at h1 h2
      have habs : |(p 0 + p 1) - (q 0 + q 1)| = |p 0 - q 0| + |p 1 - q 1| := by
        rw [show (p 0 + p 1) - (q 0 + q 1) = (p 0 - q 0) + (p 1 - q 1) by ring]
        exact abs_add_eq_add_abs_of_not_opp_sign
          (fun ⟨hx, hy⟩ => by nlinarith) (fun ⟨hx, hy⟩ => by nlinarith)
      rw [habs]
      exact (hdist hpY hqY hpq).trans (dist_le_l1 p q)
    · intro p hp q hq
      exact hsum_hi p (mem_frontierPoints.1 (Finset.mem_filter.1 hp).1).1
        q (mem_frontierPoints.1 (Finset.mem_filter.1 hq).1).1
  -- Union bound over the 8 sectors
  have hcard_le : H.card ≤ S_N.card + S_S.card + S_E.card + S_W.card +
      S_NE.card + S_SE.card + S_NW.card + S_SW.card := by
    calc H.card ≤ (S_N ∪ S_S ∪ S_E ∪ S_W ∪ S_NE ∪ S_SE ∪ S_NW ∪ S_SW).card :=
          Finset.card_le_card hcov
      _ ≤ _ := by
          repeat' refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact le_rfl
  have hcast : (H.card : ℝ) ≤ (S_N.card : ℝ) + (S_S.card : ℝ) + (S_E.card : ℝ) + (S_W.card : ℝ) +
      (S_NE.card : ℝ) + (S_SE.card : ℝ) + (S_NW.card : ℝ) + (S_SW.card : ℝ) := by
    exact_mod_cast hcard_le
  change (H.card : ℝ) ≤ 12 * D + 8
  linarith

/-! ### 4. Symmetry Bound `|G_H| ≤ 2 |H|` & Interior-Deletion Plateau Theorem (Proof 2.2) -/

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- 2D Lagrange identity: `⟨u, v⟩² + det2(u, v)² = ‖u‖² ‖v‖²`. -/
private lemma lagrange_det2 (u v : Plane) :
    inner ℝ u v ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hi : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  rw [hi, hu, hv, det2]
  ring

private lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- In `ℝ²`, a vector `v` is uniquely determined by `⟨u, v⟩` and `det2 u v` whenever `u ≠ 0`. -/
private lemma eq_of_inner_det2_eq {u v₁ v₂ : Plane} (hu : u ≠ 0)
    (hi : inner ℝ u v₁ = inner ℝ u v₂) (hd : det2 u v₁ = det2 u v₂) : v₁ = v₂ := by
  have hi' : u 0 * (v₁ 0 - v₂ 0) + u 1 * (v₁ 1 - v₂ 1) = 0 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hi
    simp only [RCLike.inner_apply, conj_trivial] at hi
    linarith
  have hd' : u 0 * (v₁ 1 - v₂ 1) - u 1 * (v₁ 0 - v₂ 0) = 0 := by
    simp only [det2] at hd; linarith
  have hu2 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h0
    apply hu
    exact plane_ext (by simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
      (by simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  have hdx : (u 0 ^ 2 + u 1 ^ 2) * (v₁ 0 - v₂ 0) = 0 := by
    linear_combination u 0 * hi' - u 1 * hd'
  have hdy : (u 0 ^ 2 + u 1 ^ 2) * (v₁ 1 - v₂ 1) = 0 := by
    linear_combination u 1 * hi' + u 0 * hd'
  have hx0 : v₁ 0 = v₂ 0 := sub_eq_zero.1 ((mul_eq_zero.1 hdx).resolve_left hu2)
  have hy0 : v₁ 1 = v₂ 1 := sub_eq_zero.1 ((mul_eq_zero.1 hdy).resolve_left hu2)
  exact plane_ext hx0 hy0

/-- Two planar isometries agreeing on three non-collinear points `c, a, b` are equal everywhere. -/
private lemma isometry_eq_of_eq_on_three {f g : Plane ≃ᵢ Plane} {c a b : Plane}
    (hdet : det2 (a - c) (b - c) ≠ 0)
    (hc : f c = g c) (ha : f a = g a) (hb : f b = g b) : f = g := by
  let haff_f := f.toRealAffineIsometryEquiv
  let haff_g := g.toRealAffineIsometryEquiv
  have hfa : ∀ x : Plane, haff_f x = f x := fun _ => rfl
  have hga : ∀ x : Plane, haff_g x = g x := fun _ => rfl
  ext x
  -- Express `x - c` as `s • (a - c) + t • (b - c)` via Cramer's rule
  let u := a - c
  let v := b - c
  let D := det2 u v
  let s := det2 (x - c) v / D
  let t := det2 u (x - c) / D
  have hD : D ≠ 0 := hdet
  have hcomb : x = (1 - s - t) • c + s • a + t • b := by
    have h0 : x 0 - c 0 = s * u 0 + t * v 0 := by
      have hnum : s * u 0 + t * v 0 = (det2 (x - c) v * u 0 + det2 u (x - c) * v 0) / D := by
        simp only [s, t]; ring
      rw [hnum, eq_div_iff hD]
      simp only [D, det2, u, v, PiLp.sub_apply]; ring
    have h1 : x 1 - c 1 = s * u 1 + t * v 1 := by
      have hnum : s * u 1 + t * v 1 = (det2 (x - c) v * u 1 + det2 u (x - c) * v 1) / D := by
        simp only [s, t]; ring
      rw [hnum, eq_div_iff hD]
      simp only [D, det2, u, v, PiLp.sub_apply]; ring
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [u, v, PiLp.sub_apply] at h0; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [u, v, PiLp.sub_apply] at h1; linarith
  -- Both `haff_f` and `haff_g` preserve affine combinations of `c, a, b`
  have hmap : ∀ (φ : Plane ≃ᵃⁱ[ℝ] Plane),
      φ ((1 - s - t) • c + s • a + t • b) =
        (1 - s - t) • φ c + s • φ a + t • φ b := by
    intro φ
    have hφ_eq : ∀ y : Plane, φ y = φ.linear y + φ 0 := fun y => by
      have h := φ.map_vadd (0 : Plane) y
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    rw [hφ_eq, hφ_eq c, hφ_eq a, hφ_eq b]
    simp only [map_add, map_smul]
    module
  rw [hcomb, ← hfa, ← hga, hmap haff_f, hmap haff_g, hfa, hfa, hfa, hga, hga, hga, hc, ha, hb]

/-- Any isometry `f : Plane ≃ᵢ Plane` preserving a nonempty finite set `H` fixes its centroid. -/
private lemma isometry_fixes_centroid {H : Finset Plane} (hHne : H.Nonempty)
    {f : Plane ≃ᵢ Plane} (hfH : f '' (H : Set Plane) = (H : Set Plane)) :
    f ((H.card : ℝ)⁻¹ • ∑ x ∈ H, x) = (H.card : ℝ)⁻¹ • ∑ x ∈ H, x := by
  let φ := f.toRealAffineIsometryEquiv
  have hφ_eq : ∀ x : Plane, φ x = φ.linear x + φ 0 := fun x => by
    have h := φ.map_vadd (0 : Plane) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  have hφ_f : ∀ x : Plane, φ x = f x := fun _ => rfl
  have himg : H.image f = H := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using hfH
  have hsum_img : ∑ x ∈ H, f x = ∑ x ∈ H, x := by
    calc ∑ x ∈ H, f x = ∑ y ∈ H.image f, y :=
          (Finset.sum_image (f := id) (fun x _ y _ h => f.injective h)).symm
      _ = ∑ x ∈ H, x := by rw [himg]
  have hsum_lin : ∑ x ∈ H, f x = φ.linear (∑ x ∈ H, x) + (H.card : ℝ) • φ 0 := by
    calc ∑ x ∈ H, f x = ∑ x ∈ H, (φ.linear x + φ 0) :=
          Finset.sum_congr rfl (fun x _ => by rw [← hφ_f, hφ_eq])
      _ = (∑ x ∈ H, φ.linear x) + ∑ _x ∈ H, φ 0 := Finset.sum_add_distrib
      _ = φ.linear (∑ x ∈ H, x) + (H.card : ℝ) • φ 0 := by
          rw [map_sum, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hcard_ne : (H.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hHne).ne'
  rw [← hφ_f, hφ_eq, map_smul]
  have hscale : (H.card : ℝ)⁻¹ • (∑ x ∈ H, x) =
      (H.card : ℝ)⁻¹ • (φ.linear (∑ x ∈ H, x) + (H.card : ℝ) • φ 0) := by
    rw [← hsum_lin, hsum_img]
  rw [smul_add, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul] at hscale
  exact hscale.symm

/-- **Dihedral-Order Symmetry Bound (`|G_H| ≤ 2 |H|`):**
For any non-collinear finite set `H : Finset Plane`, there is an injection from any finite family
of isometries preserving `H` into `H × Bool`, so at most `2 * H.card` distinct planar isometries
preserve `H`. -/
lemma card_isometries_preserving_le {H : Finset Plane} (hcol : ¬ Collinear ℝ (H : Set Plane))
    {G : Finset (Plane ≃ᵢ Plane)} (hG : ∀ f ∈ G, f '' (H : Set Plane) = (H : Set Plane)) :
    G.card ≤ 2 * H.card := by
  classical
  have hHne : H.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.1 he] at hcol
    exact hcol (by simp [collinear_empty])
  set c : Plane := (H.card : ℝ)⁻¹ • ∑ x ∈ H, x
  -- Pick `a ∈ H` with `a ≠ c` and `b ∈ H` with `det2 (a - c) (b - c) ≠ 0`
  have ha_ex : ∃ a ∈ H, a ≠ c := by
    by_contra hno
    push Not at hno
    apply hcol
    refine (collinear_singleton ℝ c).subset ?_
    intro x hx; simp [hno x hx]
  obtain ⟨a, haH, hac⟩ := ha_ex
  have hb_ex : ∃ b ∈ H, det2 (a - c) (b - c) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hcol
    -- Every `x ∈ H` satisfies `det2 (a - c) (x - c) = 0`, so `H` lies on line `c + ℝ • (a - c)`
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, a - c, fun x hx => ?_⟩
    have hd0 : det2 (a - c) (x - c) = 0 := hno x hx
    set u := a - c
    have hu0 : u ≠ 0 := sub_ne_zero.2 hac
    have hu2 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      apply hu0
      exact plane_ext (by simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
        (by simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
    refine ⟨(u 0 * (x 0 - c 0) + u 1 * (x 1 - c 1)) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
    have hd0' : u 0 * (x 1 - c 1) - u 1 * (x 0 - c 0) = 0 := by
      simpa [det2, u, PiLp.sub_apply] using hd0
    apply plane_ext
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_add' _ _ _ hu2, eq_div_iff hu2]
      linear_combination -(u 1) * hd0'
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_add' _ _ _ hu2, eq_div_iff hu2]
      linear_combination (u 0) * hd0'
  obtain ⟨b, hbH, hdet_ab⟩ := hb_ex
  -- Inject `G` into `H ×ˢ (Finset.univ : Finset Bool)` via `f ↦ (f a, decide (0 ≤ det2 (f a - c) (f b - c)))`
  let Φ : (Plane ≃ᵢ Plane) → Plane × Bool :=
    fun f => (f a, decide (0 ≤ det2 (f a - c) (f b - c)))
  have hΦ_mem : ∀ f ∈ G, Φ f ∈ H ×ˢ (Finset.univ : Finset Bool) := by
    intro f hf
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    have hfa : f a ∈ (H : Set Plane) := by
      rw [← hG f hf]; exact Set.mem_image_of_mem f haH
    exact hfa
  have hΦ_inj : Set.InjOn Φ (G : Set (Plane ≃ᵢ Plane)) := by
    intro f hf g hg heq
    have hfc : f c = c := isometry_fixes_centroid hHne (hG f hf)
    have hgc : g c = c := isometry_fixes_centroid hHne (hG g hg)
    have hfa_eq : f a = g a := congrArg Prod.fst heq
    have hsign_eq : decide (0 ≤ det2 (f a - c) (f b - c)) =
        decide (0 ≤ det2 (g a - c) (g b - c)) := congrArg Prod.snd heq
    -- Compute norms & inner products of `u = f a - c`, `v₁ = f b - c`, `v₂ = g b - c`
    set u := f a - c
    set v₁ := f b - c
    set v₂ := g b - c
    have hu_ne : u ≠ 0 := by
      intro h0
      have hdist0 : dist (f a) (f c) = 0 := by
        rw [hfc, dist_eq_norm]
        change ‖u‖ = 0
        rw [h0, norm_zero]
      rw [f.dist_eq, dist_eq_zero] at hdist0
      exact hac hdist0
    have hnorm_v : ‖v₁‖ = ‖v₂‖ := by
      calc ‖v₁‖ = dist (f b) (f c) := by rw [hfc, dist_eq_norm]
        _ = dist b c := f.dist_eq b c
        _ = dist (g b) (g c) := (g.dist_eq b c).symm
        _ = ‖v₂‖ := by rw [hgc, dist_eq_norm]
    have hdist_uv : ‖u - v₁‖ = ‖u - v₂‖ := by
      have h1 : u - v₁ = f a - f b := by simp [u, v₁]
      have h2 : u - v₂ = g a - g b := by simp [u, v₂, hfa_eq]
      rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm, f.dist_eq, g.dist_eq]
    have hinner_eq : inner ℝ u v₁ = inner ℝ u v₂ := by
      have e1 : ‖u - v₁‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v₁ + ‖v₁‖ ^ 2 := norm_sub_sq_real u v₁
      have e2 : ‖u - v₂‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v₂ + ‖v₂‖ ^ 2 := norm_sub_sq_real u v₂
      rw [hdist_uv, hnorm_v] at e1
      linarith
    have hdet_sq : det2 u v₁ ^ 2 = det2 u v₂ ^ 2 := by
      have l1 := lagrange_det2 u v₁
      have l2 := lagrange_det2 u v₂
      rw [hinner_eq, hnorm_v] at l1
      linarith
    have hdet_eq : det2 u v₁ = det2 u v₂ := by
      have h_or : det2 u v₁ = det2 u v₂ ∨ det2 u v₁ = -det2 u v₂ := sq_eq_sq_iff_eq_or_eq_neg.1 hdet_sq
      rcases h_or with h | h
      · exact h
      · -- Opposite signs + same `decide (0 ≤ ·)` forces both to be 0
        have hsign' : decide (0 ≤ det2 u v₁) = decide (0 ≤ det2 u v₂) := by
          simpa [u, v₁, v₂, hfa_eq] using hsign_eq
        by_cases hpos : 0 ≤ det2 u v₁
        · have hpos2 : 0 ≤ det2 u v₂ := by
            rw [decide_eq_true hpos] at hsign'
            exact of_decide_eq_true hsign'.symm
          linarith
        · have hneg2 : ¬ (0 ≤ det2 u v₂) := by
            rw [decide_eq_false hpos] at hsign'
            exact of_decide_eq_false hsign'.symm
          linarith
    have hv_eq : v₁ = v₂ := eq_of_inner_det2_eq hu_ne hinner_eq hdet_eq
    have hfb_eq : f b = g b := by
      have : f b - c = g b - c := hv_eq
      exact sub_left_inj.1 this
    exact isometry_eq_of_eq_on_three hdet_ab (hfc.trans hgc.symm) hfa_eq hfb_eq
  calc G.card = (G.image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ (H ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card (by
        intro z hz
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hz
        exact hΦ_mem f hf)
    _ = 2 * H.card := by simp [Finset.card_product, mul_comm]

/-- Helper: deleting a point `p ∈ Y` that does NOT lie on `frontier (convexHull ℝ Y)` leaves
`convexHull ℝ (Y.erase p) = convexHull ℝ Y` unchanged. -/
private lemma convexHull_erase_eq_of_not_frontier {Y : Finset Plane} {p : Plane}
    (hp : p ∉ frontier (convexHull ℝ (Y : Set Plane))) :
    convexHull ℝ ((Y.erase p : Finset Plane) : Set Plane) = convexHull ℝ (Y : Set Plane) := by
  have hsub : ((Y.erase p : Finset Plane) : Set Plane) ⊆ (Y : Set Plane) :=
    fun x hx => Finset.mem_of_mem_erase hx
  refine le_antisymm (convexHull_mono hsub) ?_
  -- Every extreme point of `convexHull ℝ Y` lies in `Y` and on `frontier`, hence in `Y.erase p`
  have hext_sub : (convexHull ℝ (Y : Set Plane)).extremePoints ℝ ⊆
      ((Y.erase p : Finset Plane) : Set Plane) := by
    intro u hu
    have huY : u ∈ Y := extremePoints_convexHull_subset hu
    have hufr : u ∈ frontier (convexHull ℝ (Y : Set Plane)) := mem_frontier_of_mem_extremePoints hu
    have hup : u ≠ p := fun h => hp (h ▸ hufr)
    exact Finset.mem_erase.2 ⟨hup, huY⟩
  have hcomp : IsCompact (convexHull ℝ (Y : Set Plane)) :=
    Y.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hkm : closure (convexHull ℝ ((convexHull ℝ (Y : Set Plane)).extremePoints ℝ)) =
      convexHull ℝ (Y : Set Plane) :=
    closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
  have hcl_sub : closure (convexHull ℝ ((convexHull ℝ (Y : Set Plane)).extremePoints ℝ)) ⊆
      convexHull ℝ ((Y.erase p : Finset Plane) : Set Plane) := by
    refine closure_minimal (convexHull_mono hext_sub) ?_
    exact ((Y.erase p).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  rwa [hkm] at hcl_sub

private def PairwiseIncongruent (S : Finset (Finset Plane)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B

/-- **Interior-Deletion Plateau Multiplicity Theorem (Unconditional):**
If `n ≥ 4`, `minDiam n = minDiam (n + 1)`, `Y` is an `(n + 1)`-point minimiser with boundary
`H = frontierPoints Y` and interior `I = Y \ H`, and `h n ≤ (M : ℕ∞)`,
then `I.card ≤ 2 * H.card * M`. -/
theorem plateau_card_interior_le {n M : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1))
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    (hbound : h n ≤ (M : ℕ∞)) :
    (Y \ frontierPoints Y).card ≤ 2 * (frontierPoints Y).card * M := by
  classical
  set H := frontierPoints Y
  set I := Y \ H
  have hYcol : ¬ Collinear ℝ (Y : Set Plane) := not_collinear_of_isMinimiser (by omega) hY
  -- Every extreme point lies in H, so H is also non-collinear
  have hHcol : ¬ Collinear ℝ (H : Set Plane) := by
    intro hcol
    apply hYcol
    have hcomp : IsCompact (convexHull ℝ (Y : Set Plane)) :=
      Y.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hkm : closure (convexHull ℝ ((convexHull ℝ (Y : Set Plane)).extremePoints ℝ)) =
        convexHull ℝ (Y : Set Plane) :=
      closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
    have hextH : (convexHull ℝ (Y : Set Plane)).extremePoints ℝ ⊆ (H : Set Plane) := by
      intro u hu
      exact mem_frontierPoints.2 ⟨extremePoints_convexHull_subset hu, mem_frontier_of_mem_extremePoints hu⟩
    -- `H` lies in a 1D affine subspace `L`; since `L` is closed and convex, `convexHull Y ⊆ L`
    have hconvH : convexHull ℝ (Y : Set Plane) ⊆ (affineSpan ℝ (H : Set Plane) : Set Plane) := by
      rw [← hkm]
      refine closure_minimal ?_ (AffineSubspace.isClosed_of_finiteDimensional _)
      exact convexHull_min (hextH.trans (subset_affineSpan ℝ _)) (affineSpan ℝ (H : Set Plane)).convex
    have hYsub : (Y : Set Plane) ⊆ (affineSpan ℝ (H : Set Plane) : Set Plane) :=
      (subset_convexHull ℝ _).trans hconvH
    rw [collinear_iff_finrank_le_one] at hcol ⊢
    have hvs : vectorSpan ℝ (Y : Set Plane) ≤ vectorSpan ℝ (H : Set Plane) := by
      rw [← direction_affineSpan (k := ℝ) (s := (H : Set Plane)),
        ← direction_affineSpan (k := ℝ) (s := (Y : Set Plane))]
      exact AffineSubspace.direction_le (affineSpan_le.2 hYsub)
    exact (Submodule.finrank_mono hvs).trans hcol
  -- Every `p ∈ I` gives an `n`-minimiser `Y.erase p` with unchanged convex hull
  have hImin : ∀ p ∈ I, IsMinimiser n (Y.erase p) := by
    intro p hpI
    have hpY : p ∈ Y := (Finset.mem_sdiff.1 hpI).1
    have hsub : ((Y.erase p : Finset Plane) : Set Plane) ⊆ (Y : Set Plane) :=
      fun x hx => Finset.mem_of_mem_erase hx
    have hcard : (Y.erase p).card = n := by rw [Finset.card_erase_of_mem hpY, hY.1.1]; omega
    have hmem : Y.erase p ∈ separatedSets n := ⟨hcard, hY.1.2.mono hsub⟩
    have hdiam_le : Metric.diam ((Y.erase p : Finset Plane) : Set Plane) ≤ minDiam n := by
      calc Metric.diam ((Y.erase p : Finset Plane) : Set Plane)
          ≤ Metric.diam (Y : Set Plane) := Metric.diam_mono hsub Y.finite_toSet.isBounded
        _ = minDiam (n + 1) := hY.diam_eq
        _ = minDiam n := hplat.symm
    exact isMinimiser_iff_diam_eq.2 ⟨hmem, le_antisymm hdiam_le (minDiam_le_of_mem hmem)⟩
  have hIconv : ∀ p ∈ I,
      convexHull ℝ ((Y.erase p : Finset Plane) : Set Plane) = convexHull ℝ (Y : Set Plane) := by
    intro p hpI
    have hp_nfr : p ∉ frontier (convexHull ℝ (Y : Set Plane)) := by
      intro hfr
      exact (Finset.mem_sdiff.1 hpI).2 (mem_frontierPoints.2 ⟨(Finset.mem_sdiff.1 hpI).1, hfr⟩)
    exact convexHull_erase_eq_of_not_frontier hp_nfr
  -- Every congruence between `Y.erase p` and `Y.erase q` (`p, q ∈ I`) preserves `H`
  have hpresH : ∀ p ∈ I, ∀ q ∈ I, ∀ f : Plane ≃ᵢ Plane,
      f '' ((Y.erase p : Finset Plane) : Set Plane) = ((Y.erase q : Finset Plane) : Set Plane) →
      f '' (H : Set Plane) = (H : Set Plane) := by
    intro p hpI q hqI f hf
    have hconv_img : f '' convexHull ℝ (Y : Set Plane) = convexHull ℝ (Y : Set Plane) := by
      have haff := f.toRealAffineIsometryEquiv.toAffineMap.image_convexHull
        ((Y.erase p : Finset Plane) : Set Plane)
      calc f '' convexHull ℝ (Y : Set Plane)
          = f '' convexHull ℝ ((Y.erase p : Finset Plane) : Set Plane) := by rw [hIconv p hpI]
        _ = convexHull ℝ (f '' ((Y.erase p : Finset Plane) : Set Plane)) := haff
        _ = convexHull ℝ ((Y.erase q : Finset Plane) : Set Plane) := by rw [hf]
        _ = convexHull ℝ (Y : Set Plane) := hIconv q hqI
    have hfr_img : f '' frontier (convexHull ℝ (Y : Set Plane)) =
        frontier (convexHull ℝ (Y : Set Plane)) := by
      have hhom := f.toHomeomorph.image_frontier (convexHull ℝ (Y : Set Plane))
      change f.toHomeomorph '' frontier _ = _
      rw [hhom]
      exact congrArg frontier hconv_img
    have hHsub_p : (H : Set Plane) ⊆ ((Y.erase p : Finset Plane) : Set Plane) := by
      intro x hxH
      have hxY := (mem_frontierPoints.1 hxH).1
      have hxp : x ≠ p := fun h => (Finset.mem_sdiff.1 hpI).2 (h ▸ hxH)
      exact Finset.mem_erase.2 ⟨hxp, hxY⟩
    have hHsub_q : (H : Set Plane) ⊆ ((Y.erase q : Finset Plane) : Set Plane) := by
      intro x hxH
      have hxY := (mem_frontierPoints.1 hxH).1
      have hxq : x ≠ q := fun h => (Finset.mem_sdiff.1 hqI).2 (h ▸ hxH)
      exact Finset.mem_erase.2 ⟨hxq, hxY⟩
    have hH_eq_p : (H : Set Plane) =
        ((Y.erase p : Finset Plane) : Set Plane) ∩ frontier (convexHull ℝ (Y : Set Plane)) := by
      ext x
      constructor
      · intro hx; exact ⟨hHsub_p hx, (mem_frontierPoints.1 hx).2⟩
      · rintro ⟨hx, hfr⟩; exact mem_frontierPoints.2 ⟨Finset.mem_of_mem_erase hx, hfr⟩
    have hH_eq_q : (H : Set Plane) =
        ((Y.erase q : Finset Plane) : Set Plane) ∩ frontier (convexHull ℝ (Y : Set Plane)) := by
      ext x
      constructor
      · intro hx; exact ⟨hHsub_q hx, (mem_frontierPoints.1 hx).2⟩
      · rintro ⟨hx, hfr⟩; exact mem_frontierPoints.2 ⟨Finset.mem_of_mem_erase hx, hfr⟩
    calc f '' (H : Set Plane)
        = f '' (((Y.erase p : Finset Plane) : Set Plane) ∩ frontier (convexHull ℝ (Y : Set Plane))) := by
            rw [hH_eq_p]
      _ = (f '' ((Y.erase p : Finset Plane) : Set Plane)) ∩
            (f '' frontier (convexHull ℝ (Y : Set Plane))) := Set.image_inter f.injective
      _ = ((Y.erase q : Finset Plane) : Set Plane) ∩ frontier (convexHull ℝ (Y : Set Plane)) := by
            rw [hf, hfr_img]
      _ = (H : Set Plane) := hH_eq_q.symm
  -- Pick a maximal subset `S` of `I.image (fun p => Y.erase p)` of pairwise non-congruent sets
  have hmax_ex : ∃ S : Finset (Finset Plane),
      (∀ A ∈ S, IsMinimiser n A) ∧
      PairwiseIncongruent S ∧
      (∀ p ∈ I, ∃ A ∈ S, Congruent (Y.erase p) A) := by
    let P_all := I.image (fun p => Y.erase p)
    let valid := P_all.powerset.filter PairwiseIncongruent
    have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by
      intro A hA; simp at hA⟩⟩
    obtain ⟨S, hSvalid, hSmax⟩ := valid.exists_max_image Finset.card hne
    have hSsub : S ⊆ P_all := Finset.mem_powerset.1 (Finset.mem_filter.1 hSvalid).1
    have hSinc : PairwiseIncongruent S := (Finset.mem_filter.1 hSvalid).2
    refine ⟨S, ?_, hSinc, ?_⟩
    · intro A hA
      obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.1 (hSsub hA)
      exact hImin p hpI
    · intro p hpI
      by_contra hno
      push Not at hno
      have hnotS : Y.erase p ∉ S := fun hmem => hno (Y.erase p) hmem (congruent_refl _)
      have hS'_mem : insert (Y.erase p) S ∈ valid := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
        · intro A hA
          rcases Finset.mem_insert.1 hA with rfl | hA'
          · exact Finset.mem_image_of_mem _ hpI
          · exact hSsub hA'
        · intro A hA B hB hAB
          rcases Finset.mem_insert.1 hA with rfl | hA' <;>
            rcases Finset.mem_insert.1 hB with rfl | hB'
          · exact (hAB rfl).elim
          · exact hno B hB'
          · exact fun hc => hno A hA' (congruent_symm hc)
          · exact hSinc A hA' B hB' hAB
      have hle := hSmax (insert (Y.erase p) S) hS'_mem
      rw [Finset.card_insert_of_notMem hnotS] at hle
      omega
  obtain ⟨S, hSmin, hSinc, hScov⟩ := hmax_ex
  have hScard_le : S.card ≤ M := by
    have h1 : (S.card : ℕ∞) ≤ h n := le_iSup₂_of_le S ⟨hSmin, hSinc⟩ le_rfl
    exact Nat.cast_le.1 (h1.trans hbound)
  -- For each `A ∈ S`, the fiber `{q ∈ I | Congruent (Y.erase q) A}` has cardinality `≤ 2 * H.card`
  have hfiber_le : ∀ A ∈ S, (I.filter (fun q => Congruent (Y.erase q) A)).card ≤ 2 * H.card := by
    intro A _
    set F := I.filter (fun q => Congruent (Y.erase q) A)
    by_cases hFne : F.Nonempty
    · obtain ⟨p₀, hp₀F⟩ := hFne
      have hp₀I : p₀ ∈ I := (Finset.mem_filter.1 hp₀F).1
      have hp₀A : Congruent (Y.erase p₀) A := (Finset.mem_filter.1 hp₀F).2
      have hex_f : ∀ q ∈ F, ∃ f : Plane ≃ᵢ Plane,
          f '' ((Y.erase p₀ : Finset Plane) : Set Plane) =
            ((Y.erase q : Finset Plane) : Set Plane) := by
        intro q hqF
        have hqA : Congruent (Y.erase q) A := (Finset.mem_filter.1 hqF).2
        exact congruent_trans hp₀A (congruent_symm hqA)
      choose iso hiso using hex_f
      set G : Finset (Plane ≃ᵢ Plane) := F.attach.image (fun q => iso q.1 q.2)
      have hinj : Function.Injective (fun q : {x // x ∈ F} => iso q.1 q.2) := by
        intro q₁ q₂ heq
        dsimp only at heq
        apply Subtype.ext
        have h1 := hiso q₁.1 q₁.2
        have h2 := hiso q₂.1 q₂.2
        rw [heq] at h1
        have herase : ((Y.erase q₁.1 : Finset Plane) : Set Plane) =
            ((Y.erase q₂.1 : Finset Plane) : Set Plane) := h1.symm.trans h2
        by_contra hne
        have hq₁Y : q₁.1 ∈ Y := (Finset.mem_sdiff.1 (Finset.mem_filter.1 q₁.2).1).1
        have hmem2 : q₁.1 ∈ ((Y.erase q₂.1 : Finset Plane) : Set Plane) :=
          Finset.mem_erase.2 ⟨hne, hq₁Y⟩
        rw [← herase] at hmem2
        exact (Finset.mem_erase.1 hmem2).1 rfl
      have hGcard : G.card = F.card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      have hGpres : ∀ f ∈ G, f '' (H : Set Plane) = (H : Set Plane) := by
        intro f hf
        obtain ⟨⟨q, hqF⟩, _, rfl⟩ := Finset.mem_image.1 hf
        exact hpresH p₀ hp₀I q (Finset.mem_filter.1 hqF).1 (iso q hqF) (hiso q hqF)
      rw [← hGcard]
      exact card_isometries_preserving_le hHcol hGpres
    · rw [Finset.not_nonempty_iff_eq_empty.1 hFne]; simp
  -- Sum over fibers `A ∈ S`
  have hI_cov : I ⊆ S.biUnion (fun A => I.filter (fun q => Congruent (Y.erase q) A)) := by
    intro q hqI
    obtain ⟨A, hAS, hqA⟩ := hScov q hqI
    exact Finset.mem_biUnion.2 ⟨A, hAS, Finset.mem_filter.2 ⟨hqI, hqA⟩⟩
  calc I.card ≤ (S.biUnion (fun A => I.filter (fun q => Congruent (Y.erase q) A))).card :=
        Finset.card_le_card hI_cov
    _ ≤ ∑ A ∈ S, (I.filter (fun q => Congruent (Y.erase q) A)).card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ S, (2 * H.card) := Finset.sum_le_sum hfiber_le
    _ = S.card * (2 * H.card) := by simp
    _ = 2 * H.card * S.card := by ring
    _ ≤ 2 * H.card * M := Nat.mul_le_mul_left _ hScard_le

/-! ### 5. Unconditional Step & Saturation Dichotomy Theorem -/

/-- **Unconditional Step & Saturation Dichotomy Theorem:**
For EVERY `n ≥ 4`, at least one of the following holds unconditionally:
1. `minDiam n < minDiam (n + 1)` strictly **and** every `n`-point minimiser unit-saturates
   its diametral hull `diamHull A`; OR
2. `minDiam n = minDiam (n + 1)` **and** any finite upper bound `h n ≤ (M : ℕ∞)` forces
   `(n + 1 : ℝ) ≤ (2 * M + 1) * (12 * Real.sqrt (2 * (n + 1)) + 8)` (which gives a nontrivial
   lower bound on `h n` for `n ≥ 2640`). -/
theorem step_saturation_or_multiplicity {n : ℕ} (hn : 4 ≤ n) :
    (minDiam n < minDiam (n + 1) ∧ ∀ A : Finset Plane, IsMinimiser n A → IsUnitSaturated A) ∨
    (minDiam n = minDiam (n + 1) ∧
      ∀ M : ℕ, h n ≤ (M : ℕ∞) →
        ((n + 1 : ℕ) : ℝ) ≤ (2 * (M : ℝ) + 1) * (12 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) + 8)) := by
  by_cases hlt : minDiam n < minDiam (n + 1)
  · left
    exact ⟨hlt, (minDiam_lt_succ_iff (by omega)).1 hlt⟩
  · right
    have hplat : minDiam n = minDiam (n + 1) :=
      le_antisymm (minDiam_mono (Nat.le_succ n)) (not_lt.1 hlt)
    refine ⟨hplat, fun M hbound => ?_⟩
    obtain ⟨Y, hY⟩ := exists_isMinimiser (n + 1)
    set H := frontierPoints Y
    set I := Y \ H
    have hYcol : ¬ Collinear ℝ (Y : Set Plane) := not_collinear_of_isMinimiser (by omega) hY
    have hI_le : I.card ≤ 2 * H.card * M := plateau_card_interior_le hn hplat hY hbound
    have hsplit : I.card + H.card = n + 1 := by
      have hsub : H ⊆ Y := frontierPoints_subset Y
      rw [Finset.card_sdiff_of_subset hsub, Nat.sub_add_cancel (Finset.card_le_card hsub), hY.1.1]
    have htot_nat : n + 1 ≤ (2 * M + 1) * H.card := by
      calc n + 1 = I.card + H.card := hsplit.symm
        _ ≤ 2 * H.card * M + H.card := Nat.add_le_add_right hI_le H.card
        _ = (2 * M + 1) * H.card := by ring
    have hH_le_D : (H.card : ℝ) ≤ 12 * Metric.diam (Y : Set Plane) + 8 :=
      card_frontier_le hY.1.2 hYcol
    have hD_le : Metric.diam (Y : Set Plane) ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [hY.diam_eq]
      exact minDiam_le_sqrt_two_mul (n + 1)
    have hH_le : (H.card : ℝ) ≤ 12 * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) + 8 := by linarith
    have htot_R : ((n + 1 : ℕ) : ℝ) ≤ (2 * (M : ℝ) + 1) * (H.card : ℝ) := by
      exact_mod_cast htot_nat
    have hposM : (0 : ℝ) ≤ 2 * (M : ℝ) + 1 := by positivity
    exact htot_R.trans (mul_le_mul_of_nonneg_left hH_le hposM)

/-- **Unconditional Contrapositive Corollary for Erdős Problem #103:**
For every finite multiplicity bound `M : ℕ`, there exists an explicit threshold `N`
(namely `N = max 4 (400 * (2 * M + 1)^2)`) such that for EVERY `n ≥ N` with `h n ≤ (M : ℕ∞)`,
`minDiam n < minDiam (n + 1)` strictly AND every `n`-point minimiser unit-saturates its
diametral hull `diamHull A`. -/
theorem eventually_strict_step_and_saturated_of_bounded_h (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, h n ≤ (M : ℕ∞) →
      minDiam n < minDiam (n + 1) ∧ ∀ A : Finset Plane, IsMinimiser n A → IsUnitSaturated A := by
  refine ⟨max 4 (400 * (2 * M + 1) ^ 2), fun n hn hbound => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  rcases step_saturation_or_multiplicity hn4 with hgood | ⟨_, hbad⟩
  · exact hgood
  · exfalso
    have hineq := hbad M hbound
    set K : ℝ := 2 * (M : ℝ) + 1
    set N : ℝ := ((n + 1 : ℕ) : ℝ)
    set R : ℝ := Real.sqrt (2 * N)
    have hK1 : 1 ≤ K := by simp only [K]; linarith [Nat.cast_nonneg (α := ℝ) M]
    have hK2 : 1 ≤ K ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ K ^ 2 := pow_le_pow_left₀ zero_le_one hK1 2
    have hN_ge : 400 * K ^ 2 ≤ N := by
      have hnat : 400 * (2 * M + 1) ^ 2 ≤ n := (le_max_right _ _).trans hn
      have hR : ((400 * (2 * M + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      simp only [N, K]
      push_cast at hR ⊢
      linarith
    have hN400 : 400 ≤ N := by linarith
    have hNpos : 0 < N := by linarith
    have hR8 : 8 ≤ R := by
      simp only [R]
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have h13 : N ≤ 13 * K * R := by
      have h12 : 12 * R + 8 ≤ 13 * R := by linarith
      have hmul : K * (12 * R + 8) ≤ K * (13 * R) :=
        mul_le_mul_of_nonneg_left h12 (by linarith)
      have hineq' : N ≤ K * (12 * R + 8) := hineq
      linarith
    have hsq_le : N ^ 2 ≤ (13 * K * R) ^ 2 := pow_le_pow_left₀ hNpos.le h13 2
    have hRsq : R ^ 2 = 2 * N := Real.sq_sqrt (by linarith)
    have hrhs : (13 * K * R) ^ 2 = 338 * K ^ 2 * N := by
      calc (13 * K * R) ^ 2 = 169 * K ^ 2 * R ^ 2 := by ring
        _ = 169 * K ^ 2 * (2 * N) := by rw [hRsq]
        _ = 338 * K ^ 2 * N := by ring
    rw [hrhs] at hsq_le
    have hmul_N : 400 * K ^ 2 * N ≤ N ^ 2 := by
      have := mul_le_mul_of_nonneg_right hN_ge hNpos.le
      linarith
    have hstrict : 338 * K ^ 2 * N < 400 * K ^ 2 * N := by
      have hKN : 0 < K ^ 2 * N := mul_pos (by linarith) hNpos
      linarith
    linarith

end Erdos103
