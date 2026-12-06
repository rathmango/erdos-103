module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Caging
public import Erdos103.BezdekFodor8
public import Erdos103.HullDefectScaling

/-!
# Universal One-Sided Antipodal Release and `D_2` / Frontier Arch Obstructions

This module proves the general (`∀ n`, arbitrary unit degree `d ≥ 2`, zero Hahn–Banach)
transverse release theorem for antipodal unit-neighbor pairs `q₁ + q₂ = 2 • p`:

1. **Midpoint Parallelogram Margin & Cable Exclusion (`∀ A` `1`-Separated):**
   Any `p ∈ A` that is the midpoint of unit neighbors `q₁, q₂ ∈ unitNeighbors A p`
   (`q₁ + q₂ = 2 • p`) lies outside `extremePts A`, satisfies `dist p x ^ 2 ≤ diam(A)² - 1`
   for every `x ∈ A`, and carries zero incident diametral cables.
2. **Universal One-Sided Antipodal Transverse Release (`∀ n : ℕ`, Zero `h n < ⊤` Hypothesis):**
   If all unit neighbors of `p` lie in a closed half-plane `{q | inner ℝ (q - p) e_perp ≤ 0}`
   (`‖e_perp‖ = 1`), moving `p ↦ p + t • e_perp` along `(0, δ)` (`δ ≤ 1 / (2 D + 1)`) strictly
   increases every unit-strut distance (`≥ 1 + t²`), preserves all non-unit separations and the
   global diameter bound `≤ D`, and makes `sqSum` injective, forcing `Erdos103.h n = ⊤`.
3. **Strict Two-Sided X-Bracing, `4 ≤ deg`, & Complete Frontier Exclusion (`h n < ⊤`):**
   Under `h n < ⊤`, every vertex carrying an antipodal unit pair must be strictly braced on both
   open sides of `q₁ q₂`, hence has unit degree `≥ 4` (ruling out all `D_2` arches and `deg = 3`
   `T`-junctions) and cannot lie on `frontier (convexHull ℝ A)` — even at degree `4`.
-/

@[expose] public section

namespace Erdos103

open scoped RealInnerProductSpace
open Erdos103.BezdekFodor8

/-! ### 1. Private Helpers -/

private lemma plane_ext_ant {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_plane_ant (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane_ant (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_ant] at h; linarith

private lemma mem_unitNeighbors_iff {A : Finset Plane} {p q : Plane} :
    q ∈ unitNeighbors A p ↔ q ∈ A ∧ dist p q = 1 := by
  classical
  simp only [unitNeighbors, Finset.mem_filter]
  constructor
  · rintro ⟨hqA, _, hd⟩; exact ⟨hqA, hd⟩
  · rintro ⟨hqA, hd⟩
    refine ⟨hqA, ?_, hd⟩
    rintro rfl
    rw [dist_self] at hd; linarith

private lemma dist_ge_one_of_sep {A : Finset Plane} (hsep : IsSeparated' 1 (A : Set Plane))
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    (1 : ℝ) ≤ dist x y := by
  have he := hsep hx hy hne
  dsimp only at he
  rw [edist_dist] at he
  exact ENNReal.one_le_ofReal.1 he

private lemma antipodal_ne {p q₁ q₂ : Plane} (hd₁ : dist p q₁ = 1)
    (hant : q₁ + q₂ = (2 : ℝ) • p) : q₁ ≠ q₂ := by
  intro heq
  subst heq
  have hqp : q₁ = p := by
    apply plane_ext_ant
    · have := congrArg (fun v : Plane => v 0) hant; simp at this; linarith
    · have := congrArg (fun v : Plane => v 1) hant; simp at this; linarith
  rw [hqp, dist_self] at hd₁
  linarith

private lemma antipodal_dist_two {p q₁ q₂ : Plane} (hd₁ : dist p q₁ = 1)
    (hant : q₁ + q₂ = (2 : ℝ) • p) : dist q₁ q₂ = 2 := by
  have hsub : q₁ - q₂ = (2 : ℝ) • (q₁ - p) := by
    apply plane_ext_ant
    · have := congrArg (fun v : Plane => v 0) hant; simp at this ⊢; linarith
    · have := congrArg (fun v : Plane => v 1) hant; simp at this ⊢; linarith
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← dist_eq_norm, dist_comm, hd₁, mul_one]

private lemma antipodal_card_ge_three {A : Finset Plane} {p q₁ q₂ : Plane}
    (hp : p ∈ A) (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) : 3 ≤ A.card := by
  rcases mem_unitNeighbors_iff.1 hq₁ with ⟨hq₁A, hd₁⟩
  rcases mem_unitNeighbors_iff.1 hq₂ with ⟨hq₂A, hd₂⟩
  have h12 : q₁ ≠ q₂ := antipodal_ne hd₁ hant
  have hp1 : p ≠ q₁ := fun h => by rw [h, dist_self] at hd₁; linarith
  have hp2 : p ≠ q₂ := fun h => by rw [h, dist_self] at hd₂; linarith
  have hsub : ({p, q₁, q₂} : Finset Plane) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({p, q₁, q₂} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [hp1, hp2]
  exact h3 ▸ Finset.card_le_card hsub

private lemma parallelogram_midpoint_sq (x p q₁ q₂ : Plane)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    dist x q₁ ^ 2 + dist x q₂ ^ 2 = 2 * dist x p ^ 2 + 2 * dist p q₁ ^ 2 := by
  have hq2 : q₂ = (2 : ℝ) • p - q₁ := by
    apply plane_ext_ant
    · have := congrArg (fun v : Plane => v 0) hant; simp at this ⊢; linarith
    · have := congrArg (fun v : Plane => v 1) hant; simp at this ⊢; linarith
  rw [hq2]
  simp only [dist_eq_norm, norm_sq_plane_ant, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma quad_injOn_Ioo {a b c δ : ℝ} (ha : 0 < a)
    (hδ_le : b < 0 → δ ≤ -b / (2 * a)) :
    Set.InjOn (fun t : ℝ => c + b * t + a * t ^ 2) (Set.Ioo 0 δ) := by
  have hlt_ne : ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Ioo 0 δ → t₂ ∈ Set.Ioo 0 δ → t₁ < t₂ →
      c + b * t₁ + a * t₁ ^ 2 ≠ c + b * t₂ + a * t₂ ^ 2 := by
    intro t₁ t₂ ht₁ ht₂ hlt heq
    have hdiff : (t₂ - t₁) * (a * (t₁ + t₂) + b) = 0 := by linarith
    have hpos : 0 < t₂ - t₁ := sub_pos.2 hlt
    have hzero : a * (t₁ + t₂) + b = 0 := by nlinarith only [hdiff, hpos]
    by_cases hb : b < 0
    · have hδb := hδ_le hb
      have hsum_lt : t₁ + t₂ < 2 * δ := by linarith [ht₁.2, ht₂.2]
      have hmul : a * (t₁ + t₂) < a * (2 * δ) := mul_lt_mul_of_pos_left hsum_lt ha
      have h2aδ : a * (2 * δ) ≤ -b := by
        have := mul_le_mul_of_nonneg_left hδb (by positivity : (0 : ℝ) ≤ 2 * a)
        have hEq : (2 * a) * (-b / (2 * a)) = -b := by field_simp [ha.ne']
        linarith
      linarith
    · push Not at hb
      have hsum_pos : 0 < t₁ + t₂ := by linarith [ht₁.1, ht₂.1]
      nlinarith only [hzero, ha, hb, hsum_pos]
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_ne t₁ t₂ ht₁ ht₂ hlt heq
  · exact hlt_ne t₂ t₁ ht₂ ht₁ hgt heq.symm

private lemma exists_pos_slack_nonunit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    ∃ η : ℝ, 0 < η ∧ ∀ q ∈ A.erase p, dist p q ≠ 1 → 1 + η ≤ dist p q := by
  classical
  set S := (A.erase p).filter (fun q => dist p q ≠ 1)
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, zero_lt_one, fun q hq hne1 => ?_⟩
    have hmem : q ∈ S := Finset.mem_filter.2 ⟨hq, hne1⟩
    rw [hS] at hmem
    exact False.elim (Finset.notMem_empty q hmem)
  · obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image S (fun q => dist p q) hS
    have hq₀_er : q₀ ∈ A.erase p := (Finset.mem_filter.1 hq₀).1
    have hq₀_ne1 : dist p q₀ ≠ 1 := (Finset.mem_filter.1 hq₀).2
    have hq₀_ge1 : (1 : ℝ) ≤ dist p q₀ :=
      dist_ge_one_of_sep hsep hp (Finset.mem_erase.1 hq₀_er).2 (Finset.mem_erase.1 hq₀_er).1.symm
    have hgt : 1 < dist p q₀ := lt_of_le_of_ne hq₀_ge1 hq₀_ne1.symm
    refine ⟨dist p q₀ - 1, sub_pos.2 hgt, fun q hq hne1 => ?_⟩
    have hle := hmin q (Finset.mem_filter.2 ⟨hq, hne1⟩)
    linarith

private lemma perpVec_ant_norm {u : Plane} (hu : ‖u‖ = 1) :
    ‖(!₂[-u 1, u 0] : Plane)‖ = 1 := by
  have hsq : ‖(!₂[-u 1, u 0] : Plane)‖ ^ 2 = 1 := by
    rw [norm_sq_plane_ant]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_ant, hu, one_pow]
    linarith
  nlinarith only [hsq, norm_nonneg (!₂[-u 1, u 0] : Plane)]

private lemma inner_perpVec_ant (u w : Plane) :
    inner ℝ w (!₂[-u 1, u 0] : Plane) = det2 u w := by
  rw [inner_plane_ant]
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### 2. Public Main Theorems -/

/-- **Midpoint Parallelogram Diameter Margin & Cable Exclusion (`∀ A` `1`-Separated):**
Any `p ∈ A` that is the midpoint of two unit neighbors `q₁, q₂ ∈ unitNeighbors A p`
(`q₁ + q₂ = 2 • p`) lies strictly outside `extremePts A`, satisfies `dist p x ^ 2 ≤ diam(A)² - 1`
for every `x ∈ A`, and carries zero incident diametral cables. -/
theorem notMem_extremePts_and_dist_sq_le_diam_sq_sub_one_of_antipodal_unitNeighbors
    {A : Finset Plane} (hsep : IsSeparated' 1 (A : Set Plane))
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    p ∉ BezdekFodor8.extremePts A ∧
    (∀ x ∈ A, dist p x ^ 2 ≤ Metric.diam (A : Set Plane) ^ 2 - 1) ∧
    (∀ x ∈ A, s(p, x) ∉ diamEdges A) := by
  have _ := hsep
  rcases mem_unitNeighbors_iff.1 hq₁ with ⟨hq₁A, hd₁⟩
  rcases mem_unitNeighbors_iff.1 hq₂ with ⟨hq₂A, hd₂⟩
  have hp1 : p ≠ q₁ := fun h => by rw [h, dist_self] at hd₁; linarith
  have hp2 : p ≠ q₂ := fun h => by rw [h, dist_self] at hd₂; linarith
  have hnot_ext : p ∉ extremePts A := by
    classical
    intro hmem
    have hnot_hull : p ∉ convexHull ℝ ((A.erase p : Finset Plane) : Set Plane) :=
      (Finset.mem_filter.1 hmem).2
    apply hnot_hull
    have hq₁_er : q₁ ∈ ((A.erase p : Finset Plane) : Set Plane) :=
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hp1.symm, hq₁A⟩)
    have hq₂_er : q₂ ∈ ((A.erase p : Finset Plane) : Set Plane) :=
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hp2.symm, hq₂A⟩)
    have hp_mid : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ = p := by
      apply plane_ext_ant
      · have := congrArg (fun v : Plane => v 0) hant; simp at this ⊢; linarith
      · have := congrArg (fun v : Plane => v 1) hant; simp at this ⊢; linarith
    have hmid_mem : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ ∈
        convexHull ℝ ((A.erase p : Finset Plane) : Set Plane) :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ hq₁_er) (subset_convexHull ℝ _ hq₂_er)
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [hp_mid] at hmid_mem
  have hdist_sq : ∀ x ∈ A, dist p x ^ 2 ≤ Metric.diam (A : Set Plane) ^ 2 - 1 := by
    intro x hx
    have hpara := parallelogram_midpoint_sq x p q₁ q₂ hant
    have hle1 : dist x q₁ ≤ Metric.diam (A : Set Plane) :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hq₁A
    have hle2 : dist x q₂ ≤ Metric.diam (A : Set Plane) :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hq₂A
    have hsq1 : dist x q₁ ^ 2 ≤ Metric.diam (A : Set Plane) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle1 2
    have hsq2 : dist x q₂ ^ 2 ≤ Metric.diam (A : Set Plane) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle2 2
    rw [hd₁, dist_comm x p] at hpara
    nlinarith only [hpara, hsq1, hsq2]
  have hno_cable : ∀ x ∈ A, s(p, x) ∉ diamEdges A := by
    classical
    intro x hx hcab
    unfold diamEdges at hcab
    rcases Finset.mem_image.1 hcab with ⟨⟨a, b⟩, hab_filt, hab_eq⟩
    have hab_d : dist a b = Metric.diam (A : Set Plane) := (Finset.mem_filter.1 hab_filt).2.2
    have hdeq : dist p x = Metric.diam (A : Set Plane) := by
      rw [Sym2.eq_iff] at hab_eq
      rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_d
      · rw [dist_comm]; exact hab_d
    have hsq := hdist_sq x hx
    rw [hdeq] at hsq
    linarith
  exact ⟨hnot_ext, hdist_sq, hno_cable⟩

/-- **Universal One-Sided Antipodal Transverse Release (`∀ n : ℕ`, Zero `h n < ⊤` Hypothesis):**
If `p ∈ A` in an `n`-minimiser has antipodal unit neighbors `q₁ + q₂ = 2 • p` and all unit
neighbors of `p` lie in a closed half-plane `{q | inner ℝ (q - p) e_perp ≤ 0}` (`‖e_perp‖ = 1`),
then displacing `p ↦ p + t • e_perp` (`0 < t < δ`) forces `h n = ⊤`. -/
theorem h_eq_top_of_antipodal_unitNeighbors_one_sided {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ e_perp : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) (he : ‖e_perp‖ = 1)
    (hone : ∀ q ∈ unitNeighbors A p, inner ℝ (q - p) e_perp ≤ 0) :
    h n = ⊤ := by
  classical
  have hsep : IsSeparated' 1 (A : Set Plane) := hA.1.2
  have hD_eq : Metric.diam (A : Set Plane) = minDiam n := hA.diam_eq
  rcases mem_unitNeighbors_iff.1 hq₁ with ⟨hq₁A, hd₁⟩
  rcases mem_unitNeighbors_iff.1 hq₂ with ⟨hq₂A, hd₂⟩
  have h12 : q₁ ≠ q₂ := antipodal_ne hd₁ hant
  have hp1 : p ≠ q₁ := fun h => by rw [h, dist_self] at hd₁; linarith
  have hp2 : p ≠ q₂ := fun h => by rw [h, dist_self] at hd₂; linarith
  have hD_ge2 : (2 : ℝ) ≤ Metric.diam (A : Set Plane) := by
    have := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hq₁A hq₂A
    rwa [antipodal_dist_two hd₁ hant] at this
  have hD_pos : 0 < Metric.diam (A : Set Plane) := by linarith
  have hmargin := (notMem_extremePts_and_dist_sq_le_diam_sq_sub_one_of_antipodal_unitNeighbors
    hsep hp hq₁ hq₂ hant).2.1
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_slack_nonunit hsep hp
  set B : Finset Plane := A.erase p
  have hB_pos : 0 < (B.card : ℝ) := by
    have hq₁B : q₁ ∈ B := Finset.mem_erase.2 ⟨hp1.symm, hq₁A⟩
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨q₁, hq₁B⟩)
  set b_lin : ℝ := 4 * ∑ q ∈ B, inner ℝ (p - q) e_perp
  set a_quad : ℝ := 2 * (B.card : ℝ)
  have ha_pos : 0 < a_quad := by positivity
  set δ₀ : ℝ := min (1 / (2 * Metric.diam (A : Set Plane) + 1)) η
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) hη_pos
  set δ : ℝ := if b_lin < 0 then min δ₀ (-b_lin / (2 * a_quad)) else δ₀
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hb
    · exact lt_min hδ₀_pos (div_pos (neg_pos.2 hb) (by positivity))
    · exact hδ₀_pos
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    dsimp only [δ]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hδ_le_quad : b_lin < 0 → δ ≤ -b_lin / (2 * a_quad) := fun hb => by
    dsimp only [δ]; simp only [hb, ↓reduceIte]; exact min_le_right _ _
  let F : ℝ → Finset Plane := fun t => insert (p + t • e_perp) B
  have hpt_dist_ge : ∀ t ∈ Set.Ioo 0 δ, ∀ q ∈ B, (1 : ℝ) ≤ dist (p + t • e_perp) q := by
    intro t ht q hqB
    have hqA : q ∈ A := Finset.mem_of_mem_erase hqB
    by_cases hdq : dist p q = 1
    · have hq_nb : q ∈ unitNeighbors A p := mem_unitNeighbors_iff.2 ⟨hqA, hdq⟩
      have hinn_le : inner ℝ (q - p) e_perp ≤ 0 := hone q hq_nb
      have hinn_ge : 0 ≤ inner ℝ (p - q) e_perp := by
        have : p - q = -(q - p) := by abel
        rw [this, inner_neg_left]; linarith
      have hsq := dist_add_smul_sq p q e_perp t
      rw [hdq, he, one_pow, mul_one] at hsq
      have hsq_ge : (1 : ℝ) ≤ dist (p + t • e_perp) q ^ 2 := by
        nlinarith only [hsq, hinn_ge, ht.1]
      nlinarith only [hsq_ge, dist_nonneg (x := p + t • e_perp) (y := q)]
    · have hge : 1 + η ≤ dist p q := hη q hqB hdq
      have htri : dist p q ≤ dist p (p + t • e_perp) + dist (p + t • e_perp) q := dist_triangle _ _ _
      have hstep : dist p (p + t • e_perp) = t := by
        rw [dist_eq_norm, show p - (p + t • e_perp) = -(t • e_perp) by abel,
          norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg ht.1.le]
      have ht_lt_η : t < η := lt_of_lt_of_le ht.2 (hδ_le_δ₀.trans (min_le_right _ _))
      linarith
  have hpt_notMem : ∀ t ∈ Set.Ioo 0 δ, p + t • e_perp ∉ B := by
    intro t ht hmem
    have hge := hpt_dist_ge t ht (p + t • e_perp) hmem
    rw [dist_self] at hge
    linarith
  have hpt_dist_le : ∀ t ∈ Set.Ioo 0 δ, ∀ q ∈ B,
      dist (p + t • e_perp) q ≤ Metric.diam (A : Set Plane) := by
    intro t ht q hqB
    have hqA : q ∈ A := Finset.mem_of_mem_erase hqB
    have hm := hmargin q hqA
    have hsq := dist_add_smul_sq p q e_perp t
    have hcs : inner ℝ (p - q) e_perp ≤ dist p q := by
      have := real_inner_le_norm (p - q) e_perp
      rwa [he, mul_one, ← dist_eq_norm] at this
    have hpq_le : dist p q ≤ Metric.diam (A : Set Plane) :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hqA
    have ht_le_inv : t ≤ 1 / (2 * Metric.diam (A : Set Plane) + 1) :=
      ht.2.le.trans (hδ_le_δ₀.trans (min_le_left _ _))
    have ht_lt_one : t < 1 := by
      have hinv_lt : 1 / (2 * Metric.diam (A : Set Plane) + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
    have h2Dt : (2 * Metric.diam (A : Set Plane) + 1) * t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht_le_inv (by linarith : (0 : ℝ) ≤ 2 * Metric.diam (A : Set Plane) + 1)
      rwa [mul_one_div_cancel (by linarith : 2 * Metric.diam (A : Set Plane) + 1 ≠ 0)] at this
    have hsq_le : dist (p + t • e_perp) q ^ 2 ≤ Metric.diam (A : Set Plane) ^ 2 := by
      rw [he, one_pow, mul_one] at hsq
      nlinarith only [hsq, hm, hcs, hpq_le, ht.1, ht_lt_one, h2Dt]
    nlinarith only [hsq_le, hD_pos, dist_nonneg (x := p + t • e_perp) (y := q)]
  have hopt : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t) := by
    intro t ht
    have hcard : (F t).card = n := by
      dsimp only [F]
      rw [Finset.card_insert_of_notMem (hpt_notMem t ht)]
      have hB_card : B.card + 1 = A.card := Finset.card_erase_add_one hp
      have hnA : A.card = n := hA.1.1
      omega
    have hsep_t : IsSeparated' 1 ((F t : Finset Plane) : Set Plane) := by
      intro x hx y hy hne
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      show (1 : ENNReal) ≤ edist x y
      rw [edist_dist, ENNReal.one_le_ofReal]
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · exact absurd rfl hne
      · exact hpt_dist_ge t ht y hyB
      · rw [dist_comm]; exact hpt_dist_ge t ht x hxB
      · exact dist_ge_one_of_sep hsep (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB) hne
    have hmem_t : F t ∈ separatedSets n := ⟨hcard, hsep_t⟩
    have hdiam_le : Metric.diam ((F t : Finset Plane) : Set Plane) ≤ minDiam n := by
      rw [← hD_eq]
      refine Metric.diam_le_of_forall_dist_le hD_pos.le fun x hx y hy => ?_
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · rw [dist_self]; exact hD_pos.le
      · exact hpt_dist_le t ht y hyB
      · rw [dist_comm]; exact hpt_dist_le t ht x hxB
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB)
    exact ⟨hmem_t, fun S hS => hdiam_le.trans (minDiam_le_of_mem hS)⟩
  have hsq_form : ∀ t ∈ Set.Ioo 0 δ,
      sqSum (F t) = (sqSum B + 2 * ∑ q ∈ B, dist p q ^ 2) + b_lin * t + a_quad * t ^ 2 := by
    intro t ht
    dsimp only [F]
    rw [sqSum_insert (hpt_notMem t ht)]
    have hsum : ∑ q ∈ B, dist (p + t • e_perp) q ^ 2 =
        (∑ q ∈ B, dist p q ^ 2) + (2 * t) * (∑ q ∈ B, inner ℝ (p - q) e_perp) +
        (B.card : ℝ) * t ^ 2 := by
      have hterm : ∀ q ∈ B, dist (p + t • e_perp) q ^ 2 =
          dist p q ^ 2 + 2 * t * inner ℝ (p - q) e_perp + t ^ 2 := fun q _ => by
        rw [dist_add_smul_sq, he, one_pow, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    dsimp only [b_lin, a_quad]
    ring
  have hinj : Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    rw [hsq_form t₁ ht₁, hsq_form t₂ ht₂] at heq
    exact quad_injOn_Ioo ha_pos hδ_le_quad ht₁ ht₂ heq
  exact h_eq_top_of_release hδ_pos F hopt hinj

/-- **Collinear Unit-Neighbor Release Corollary (`2 ≤ deg`, Zero `h n < ⊤`):**
If `p ∈ A` in an `n`-minimiser has `2 ≤ (unitNeighbors A p).card` and
`Collinear ℝ (insert p (unitNeighbors A p : Set Plane))`, then `h n = ⊤`. -/
theorem h_eq_top_of_two_le_card_collinear_unitNeighbors {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
    (hcard : 2 ≤ (unitNeighbors A p).card)
    (hcol : Collinear ℝ (insert p (unitNeighbors A p : Set Plane))) :
    h n = ⊤ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < (unitNeighbors A p).card)
  have hd₁ : dist p q₁ = 1 := (mem_unitNeighbors_iff.1 hq₁).2
  have hd₂ : dist p q₂ = 1 := (mem_unitNeighbors_iff.1 hq₂).2
  have hu1 : ‖q₁ - p‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  have hu2 : ‖q₂ - p‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  -- Extract a collinearity relation `r - p = c • (q₁ - p)` for every `r ∈ unitNeighbors A p`.
  have hlin : ∀ r ∈ unitNeighbors A p, ∃ c : ℝ, r - p = c • (q₁ - p) := by
    intro r hr
    have htriple : Collinear ℝ ({p, q₁, r} : Set Plane) := by
      refine hcol.subset ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hq₁
      · exact Or.inr hr
    have hp1 : q₁ ≠ p := fun h => by rw [h, dist_self] at hd₁; linarith
    have hspan := (collinear_iff_exists_forall_eq_smul_vadd (s := ({p, q₁, r} : Set Plane))).1 htriple
    rcases hspan with ⟨p₀, v, hv⟩
    obtain ⟨t_p, ht_p⟩ := hv p (by simp)
    obtain ⟨t_1, ht_1⟩ := hv q₁ (by simp)
    obtain ⟨t_r, ht_r⟩ := hv r (by simp)
    have hne_t : t_1 - t_p ≠ 0 := by
      intro h0
      apply hp1
      have heq_t : t_1 = t_p := sub_eq_zero.1 h0
      rw [ht_1, ht_p, heq_t]
    refine ⟨(t_r - t_p) / (t_1 - t_p), ?_⟩
    rw [ht_r, ht_1, ht_p]
    simp only [vadd_eq_add]
    have h1 : t_1 • v + p₀ - (t_p • v + p₀) = (t_1 - t_p) • v := by
      rw [sub_smul]; abel
    have h2 : t_r • v + p₀ - (t_p • v + p₀) = (t_r - t_p) • v := by
      rw [sub_smul]; abel
    rw [h1, h2, smul_smul, div_mul_cancel₀ _ hne_t]
  obtain ⟨c₂, hc₂⟩ := hlin q₂ hq₂
  have hc₂_abs : |c₂| = 1 := by
    have := congrArg norm hc₂
    rw [hu2, norm_smul, hu1, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  have hc₂_eq : c₂ = -1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hc₂_abs with h1 | hm1
    · exfalso; apply hne
      rw [h1, one_smul] at hc₂
      have : q₂ = q₁ := by
        have := congrArg (· + p) hc₂; simpa using this
      exact this.symm
    · exact hm1
  have hant : q₁ + q₂ = (2 : ℝ) • p := by
    rw [hc₂_eq, neg_one_smul] at hc₂
    apply plane_ext_ant
    · have := congrArg (fun v : Plane => v 0) hc₂; simp at this ⊢; linarith
    · have := congrArg (fun v : Plane => v 1) hc₂; simp at this ⊢; linarith
  set u := q₁ - p
  set e_perp : Plane := !₂[-u 1, u 0]
  have he : ‖e_perp‖ = 1 := perpVec_ant_norm hu1
  have hone : ∀ q ∈ unitNeighbors A p, inner ℝ (q - p) e_perp ≤ 0 := by
    intro q hq
    obtain ⟨c, hc⟩ := hlin q hq
    rw [hc, inner_smul_left, inner_perpVec_ant]
    have hdet0 : det2 u u = 0 := by simp [det2]; ring
    rw [hdet0, mul_zero]
  exact h_eq_top_of_antipodal_unitNeighbors_one_sided hA hp hq₁ hq₂ hant he hone

/-- **Strict Two-Sided Transverse Bracing Under `h n < ⊤` (`∀ n : ℕ`):**
Every antipodal unit-neighbor pair `q₁ + q₂ = 2 • p` in an `n`-minimiser with `h n < ⊤` must be
strictly braced on both sides of `q₁ q₂` (`det2 > 0` and `det2 < 0`) by additional unit struts. -/
theorem exists_strict_both_sides_of_antipodal_unitNeighbors_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    (∃ r_pos ∈ unitNeighbors A p, 0 < BezdekFodor8.det2 (q₁ - p) (r_pos - p)) ∧
    (∃ r_neg ∈ unitNeighbors A p, BezdekFodor8.det2 (q₁ - p) (r_neg - p) < 0) := by
  have hd₁ : dist p q₁ = 1 := (mem_unitNeighbors_iff.1 hq₁).2
  have hu1 : ‖q₁ - p‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  set u := q₁ - p
  set e_perp : Plane := !₂[-u 1, u 0]
  have he : ‖e_perp‖ = 1 := perpVec_ant_norm hu1
  have hne_top : h n ≠ ⊤ := hh.ne
  constructor
  · by_contra hno
    push Not at hno
    have hone : ∀ q ∈ unitNeighbors A p, inner ℝ (q - p) e_perp ≤ 0 := fun q hq => by
      rw [inner_perpVec_ant]; exact hno q hq
    exact hne_top (h_eq_top_of_antipodal_unitNeighbors_one_sided hA hp hq₁ hq₂ hant he hone)
  · by_contra hno
    push Not at hno
    have he_neg : ‖-e_perp‖ = 1 := by rwa [norm_neg]
    have hone : ∀ q ∈ unitNeighbors A p, inner ℝ (q - p) (-e_perp) ≤ 0 := fun q hq => by
      rw [inner_neg_right, inner_perpVec_ant]; linarith [hno q hq]
    exact hne_top (h_eq_top_of_antipodal_unitNeighbors_one_sided hA hp hq₁ hq₂ hant he_neg hone)

/-- **Minimum Unit Degree `≥ 4` for Every Antipodal Vertex (`h n < ⊤`):** -/
theorem four_le_card_unitNeighbors_of_antipodal_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    4 ≤ (unitNeighbors A p).card := by
  classical
  rcases exists_strict_both_sides_of_antipodal_unitNeighbors_of_h_lt_top hh hA hp hq₁ hq₂ hant
    with ⟨⟨r_pos, hrp, hpos⟩, ⟨r_neg, hrn, hneg⟩⟩
  have hd₁ : dist p q₁ = 1 := (mem_unitNeighbors_iff.1 hq₁).2
  have h12 : q₁ ≠ q₂ := antipodal_ne hd₁ hant
  have hdet1 : det2 (q₁ - p) (q₁ - p) = 0 := by simp [det2]; ring
  have hdet2 : det2 (q₁ - p) (q₂ - p) = 0 := by
    have hq2_sub : q₂ - p = -(q₁ - p) := by
      apply plane_ext_ant
      · have := congrArg (fun v : Plane => v 0) hant; simp at this ⊢; linarith
      · have := congrArg (fun v : Plane => v 1) hant; simp at this ⊢; linarith
    rw [hq2_sub]; simp [det2]; ring
  have hrp1 : r_pos ≠ q₁ := fun h => by rw [h, hdet1] at hpos; linarith
  have hrp2 : r_pos ≠ q₂ := fun h => by rw [h, hdet2] at hpos; linarith
  have hrn1 : r_neg ≠ q₁ := fun h => by rw [h, hdet1] at hneg; linarith
  have hrn2 : r_neg ≠ q₂ := fun h => by rw [h, hdet2] at hneg; linarith
  have hrpn : r_pos ≠ r_neg := fun h => by rw [h] at hpos; linarith
  have hsub : ({q₁, q₂, r_pos, r_neg} : Finset Plane) ⊆ unitNeighbors A p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({q₁, q₂, r_pos, r_neg} : Finset Plane).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hrpn]
    · simp [hrp2.symm, hrn2.symm]
    · simp [h12, hrp1.symm, hrn1.symm]
  exact h4 ▸ Finset.card_le_card hsub

/-- **Exclusion of All `D_2` Arches and `deg = 3` `T`-Junctions (`h n < ⊤`):** -/
theorem not_antipodal_of_card_unitNeighbors_le_three_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hle : (unitNeighbors A p).card ≤ 3)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) :
    q₁ + q₂ ≠ (2 : ℝ) • p := by
  intro hant
  have h4 := four_le_card_unitNeighbors_of_antipodal_of_h_lt_top hh hA hp hq₁ hq₂ hant
  omega

/-- **Complete Exclusion of Antipodal Unit Pairs on `frontier (convexHull ℝ A)` (`∀ deg`, `h n < ⊤`):**
Even a degree-4 vertex on `frontier (convexHull ℝ A)` cannot have antipodal unit neighbors
when `h n < ⊤`. -/
theorem notMem_frontier_of_antipodal_unitNeighbors_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    p ∉ frontier (convexHull ℝ (A : Set Plane)) := by
  intro hfr
  have hn3 : 3 ≤ n := by
    have := antipodal_card_ge_three hp hq₁ hq₂ hant
    rwa [hA.1.1] at this
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn3 hA
  obtain ⟨ν, hν0, hsup⟩ := exists_support_vector hncol hfr
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν0
  set e_perp : Plane := (1 / ‖ν‖) • ν
  have he : ‖e_perp‖ = 1 := by
    dsimp only [e_perp]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hν_pos.ne']
  have hone : ∀ q ∈ unitNeighbors A p, inner ℝ (q - p) e_perp ≤ 0 := by
    intro q hq
    have hqA : q ∈ A := (mem_unitNeighbors_iff.1 hq).1
    have hle : inner ℝ ν q ≤ inner ℝ ν p := hsup q hqA
    have hdiff : inner ℝ (q - p) ν ≤ 0 := by
      rw [inner_sub_left, real_inner_comm ν q, real_inner_comm ν p]; linarith
    dsimp only [e_perp]
    rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
  exact hh.ne (h_eq_top_of_antipodal_unitNeighbors_one_sided hA hp hq₁ hq₂ hant he hone)

end Erdos103
