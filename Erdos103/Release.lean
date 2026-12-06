module

public import Erdos103.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Erdős Problem 103 — Release Mechanisms & Unconditional Plateau Theorem

All theorems in this file are strictly `sorry`-free and build directly on
`Erdos103/Defs.lean` (matching Google DeepMind `FormalConjectures/ErdosProblems/103.lean`).

Main results:
1. `sqSum_congr` & `h_eq_top_of_sqSum_infinite` / `h_eq_top_of_release`:
   Any infinite family of diameter minimisers with distinct sums of squared pairwise
   distances forces `Erdos103.h n = ⊤`.
2. `exists_diam_partner_of_frontier`:
   If `Erdos103.h n < ⊤` and `A` is a non-collinear minimiser (`n ≥ 2`), then every
   point of `A` on `frontier (convexHull ℝ (A : Set Plane))` has a diametral partner in `A`.
3. `plateau_h_eq_top_of_deg_le_one`:
   Unconditional Plateau Theorem (degree ≤ 1 case): if `4 ≤ n`, `D(n + 1) ≤ D(n)` (i.e., a
   diameter plateau `D(n) = D(n + 1)`), and some `(n + 1)`-point minimiser `Y` contains a
   frontier point `u` with at most one diametral partner in `Y`, then `Erdos103.h n = ⊤`.
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103

/-- Ordered sum of squared pairwise distances of a finite planar point set. -/
noncomputable def sqSum (A : Finset Plane) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, dist p q ^ 2

theorem sqSum_image (A : Finset Plane) (f : Plane ≃ᵢ Plane) :
    sqSum (A.image f) = sqSum A := by
  unfold sqSum
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  exact Finset.sum_congr rfl fun q _ => by simp [f.dist_eq]

theorem sqSum_congr {A B : Finset Plane} (hAB : Congruent A B) :
    sqSum A = sqSum B := by
  rcases hAB with ⟨f, hf⟩
  have himg : A.image f = B := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using hf
  rw [← himg, sqSum_image]

/-- If the set of `sqSum` values attained by `n`-point minimisers is infinite, then `h n = ⊤`. -/
theorem h_eq_top_of_sqSum_infinite {n : ℕ}
    (hinf : (sqSum '' {A : Finset Plane | IsMinimiser n A}).Infinite) :
    h n = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  let k := m + 1
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq k
  classical
  have hchoice : ∀ r ∈ T, ∃ A : Finset Plane, IsMinimiser n A ∧ sqSum A = r := fun r hr =>
    hTsub hr
  choose pick hpick_min hpick_sq using hchoice
  let S : Finset (Finset Plane) := T.attach.image (fun r => pick r.1 r.2)
  have hinj : Function.Injective (fun r : {x // x ∈ T} => pick r.1 r.2) := by
    intro r₁ r₂ heq
    apply Subtype.ext
    have h1 := hpick_sq r₁.1 r₁.2
    have h2 := hpick_sq r₂.1 r₂.2
    dsimp only at heq
    rw [heq] at h1
    exact h1.symm.trans h2
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hTcard]
  have hSmin : ∀ A ∈ S, IsMinimiser n A := by
    intro A hA
    rcases Finset.mem_image.1 hA with ⟨⟨r, hr⟩, _, rfl⟩
    exact hpick_min r hr
  have hSinc : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B := by
    intro A hA B hB hne' hcong
    rcases Finset.mem_image.1 hA with ⟨⟨r₁, hr₁⟩, _, rfl⟩
    rcases Finset.mem_image.1 hB with ⟨⟨r₂, hr₂⟩, _, rfl⟩
    have hsq := sqSum_congr hcong
    rw [hpick_sq r₁ hr₁, hpick_sq r₂ hr₂] at hsq
    subst hsq
    exact hne' rfl
  have hle : (S.card : ℕ∞) ≤ h n :=
    le_iSup₂_of_le S ⟨hSmin, hSinc⟩ le_rfl
  rw [hScard, ← hm] at hle
  have hnat : k ≤ m := Nat.cast_le.1 hle
  omega

/-- Any 1-parameter family of minimisers on `(0, δ)` with injective `sqSum` forces `h n = ⊤`. -/
theorem h_eq_top_of_release {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (F : ℝ → Finset Plane)
    (hopt : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t))
    (hinj : Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ)) :
    h n = ⊤ := by
  apply h_eq_top_of_sqSum_infinite
  have hsub : (fun t => sqSum (F t)) '' Set.Ioo 0 δ ⊆
      sqSum '' {A : Finset Plane | IsMinimiser n A} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨F t, hopt t ht, rfl⟩
  exact ((Set.Ioo_infinite hδ).image hinj).mono hsub

lemma sqSum_insert {S : Finset Plane} {z : Plane} (hz : z ∉ S) :
    sqSum (insert z S) = sqSum S + 2 * ∑ q ∈ S, dist z q ^ 2 := by
  unfold sqSum
  rw [Finset.sum_insert hz, Finset.sum_insert hz, dist_self]
  simp only [Finset.sum_insert hz, Finset.sum_add_distrib]
  have hsym : ∑ p ∈ S, dist p z ^ 2 = ∑ q ∈ S, dist z q ^ 2 :=
    Finset.sum_congr rfl fun p _ => by rw [dist_comm]
  rw [hsym]
  ring

lemma dist_add_smul_sq (x y ν : Plane) (t : ℝ) :
    dist (x + t • ν) y ^ 2 =
      dist x y ^ 2 + 2 * t * inner ℝ (x - y) ν + t ^ 2 * ‖ν‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, show x + t • ν - y = (x - y) + t • ν by abel,
    norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma affineSpan_eq_top_of_not_collinear {s : Set Plane} (h : ¬ Collinear ℝ s) :
    affineSpan ℝ s = ⊤ := by
  by_contra hne
  apply h
  rw [collinear_iff_finrank_le_one]
  have hs : s.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    subst he
    exact h (collinear_empty _ _)
  have hv : vectorSpan ℝ s ≠ ⊤ := by
    intro hv
    apply hne
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hs),
      direction_affineSpan, hv]
  have hlt := Submodule.finrank_lt hv
  simp [finrank_euclideanSpace] at hlt
  omega

lemma exists_support_vector {A : Finset Plane} (hcol : ¬ Collinear ℝ (A : Set Plane))
    {x : Plane} (hfr : x ∈ frontier (convexHull ℝ (A : Set Plane))) :
    ∃ ν : Plane, ν ≠ 0 ∧ ∀ y ∈ A, inner ℝ ν y ≤ inner ℝ ν x := by
  set K := convexHull ℝ (A : Set Plane)
  have hint : (interior K).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 (affineSpan_eq_top_of_not_collinear hcol)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hfr.2
  set ν := (InnerProductSpace.toDual ℝ Plane).symm f
  have hν : ∀ y, inner ℝ ν y = f y := fun y => InnerProductSpace.toDual_symm_apply
  refine ⟨ν, ?_, fun y hy => ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := hint
    have hfa := hf a ha
    rw [← hν, ← hν, h0, inner_zero_left, inner_zero_left] at hfa
    exact lt_irrefl _ hfa
  · have hyK : y ∈ closure (interior K) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure (subset_convexHull ℝ _ hy)
    have hcl : closure (interior K) ⊆ {a | f a ≤ f x} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    rw [hν, hν]
    exact hcl hyK

private lemma dist_le_diam_finset {A : Finset Plane} {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) :
    dist x y ≤ Metric.diam (A : Set Plane) :=
  Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy

/-- If `h n < ⊤` and `A` is a non-collinear `n`-point minimiser (`n ≥ 2`), then every point of `A`
on the frontier of `convexHull ℝ A` has a diametral partner in `A`. -/
theorem exists_diam_partner_of_frontier {n : ℕ} (hn : 2 ≤ n) (hfm : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) (hcol : ¬ Collinear ℝ (A : Set Plane))
    {x : Plane} (hx : x ∈ A) (hfr : x ∈ frontier (convexHull ℝ (A : Set Plane))) :
    ∃ y ∈ A, dist x y = Metric.diam (A : Set Plane) := by
  classical
  by_contra hcon
  push Not at hcon
  set D := Metric.diam (A : Set Plane)
  have hlt : ∀ y ∈ A, dist x y < D := fun y hy =>
    lt_of_le_of_ne (dist_le_diam_finset hx hy) (hcon y hy)
  obtain ⟨ν, hν0, hsup⟩ := exists_support_vector hcol hfr
  have hνpos : 0 < ‖ν‖ := norm_pos_iff.2 hν0
  set S := A.erase x
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem hx, hA.1.1]
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hsep_dist : (A : Set Plane).Pairwise (fun p q => (1 : ℝ) ≤ dist p q) :=
    (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hinner : ∀ y ∈ A, 0 ≤ inner ℝ (x - y) ν := fun y hy => by
    rw [real_inner_comm, inner_sub_right]
    linarith [hsup y hy]
  -- Pick small δ > 0 so pushing x along ν keeps all distances to S ≤ D
  have hε_ex : ∃ ε > 0, ∀ y ∈ A, dist x y + ε ≤ D := by
    have hAne : A.Nonempty := ⟨x, hx⟩
    let M := A.image (fun y => D - dist x y)
    have hMne : M.Nonempty := hAne.image _
    refine ⟨M.min' hMne, ?_, ?_⟩
    · obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 (M.min'_mem hMne)
      rw [← heq]
      linarith [hlt y hy]
    · intro y hy
      have hle : M.min' hMne ≤ D - dist x y :=
        Finset.min'_le M _ (Finset.mem_image_of_mem _ hy)
      linarith
  obtain ⟨ε, hεpos, hε⟩ := hε_ex
  set δ := ε / ‖ν‖
  have hδpos : 0 < δ := div_pos hεpos hνpos
  let F : ℝ → Finset Plane := fun t => insert (x + t • ν) S
  have hgrow : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ A, dist x y ≤ dist (x + t • ν) y := fun t ht y hy => by
    have hsq : dist x y ^ 2 ≤ dist (x + t • ν) y ^ 2 := by
      rw [dist_add_smul_sq]
      have := hinner y hy
      nlinarith [sq_nonneg (t * ‖ν‖)]
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x + t • ν) (y := y)]
  have hnot : ∀ t : ℝ, 0 < t → x + t • ν ∉ S := fun t ht hmem => by
    have hyA : x + t • ν ∈ A := Finset.mem_of_mem_erase hmem
    have hxy : x ≠ x + t • ν := (Finset.ne_of_mem_erase hmem).symm
    have hle := hsup (x + t • ν) hyA
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < t * ‖ν‖ ^ 2 := mul_pos ht (pow_pos hνpos 2)
    linarith
  have hopt : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t) := fun t ht => by
    have hcard : (F t).card = n := by
      rw [Finset.card_insert_of_notMem (hnot t ht.1), hScard]
      omega
    have hsep : IsSeparated' 1 ((F t : Finset Plane) : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro p hp q hq hpq
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact (hpq rfl).elim
      · have hqA := Finset.mem_of_mem_erase hq
        have hxq : x ≠ q := (Finset.ne_of_mem_erase hq).symm
        exact (hsep_dist hx hqA hxq).trans (hgrow t ht.1.le q hqA)
      · have hpA := Finset.mem_of_mem_erase hp
        have hpx : p ≠ x := Finset.ne_of_mem_erase hp
        rw [dist_comm]
        exact (hsep_dist hpA hx hpx).trans (by rw [dist_comm]; exact hgrow t ht.1.le p hpA)
      · exact hsep_dist (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hq) hpq
    have hdiam : Metric.diam ((F t : Finset Plane) : Set Plane) ≤ D := by
      have hD0 : 0 ≤ D := Metric.diam_nonneg
      have hmove : ∀ q ∈ S, dist (x + t • ν) q ≤ D := fun q hq => by
        have hqA := Finset.mem_of_mem_erase hq
        have htν : t * ‖ν‖ < ε := (lt_div_iff₀ hνpos).1 ht.2
        calc dist (x + t • ν) q ≤ dist (x + t • ν) x + dist x q := dist_triangle _ _ _
          _ = t * ‖ν‖ + dist x q := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
          _ ≤ D := by linarith [hε q hqA]
      apply Metric.diam_le_of_forall_dist_le hD0
      intro p hp q hq
      simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · simpa using hD0
      · exact hmove q hq
      · rw [dist_comm]; exact hmove p hp
      · exact dist_le_diam_finset (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hq)
    refine ⟨⟨hcard, hsep⟩, ?_⟩
    intro B hB
    exact hdiam.trans (hA.2 hB)
  have hinj : Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ) := by
    have hmono : StrictMonoOn (fun t => sqSum (F t)) (Set.Ioo 0 δ) := by
      intro s hs t ht hst
      simp only [F]
      rw [sqSum_insert (hnot s hs.1), sqSum_insert (hnot t ht.1)]
      have hsum : ∑ q ∈ S, dist (x + s • ν) q ^ 2 < ∑ q ∈ S, dist (x + t • ν) q ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty hSne
        intro q hq
        rw [dist_add_smul_sq, dist_add_smul_sq]
        have hq0 := hinner q (Finset.mem_of_mem_erase hq)
        have hsqlt : s ^ 2 * ‖ν‖ ^ 2 < t ^ 2 * ‖ν‖ ^ 2 := by
          apply mul_lt_mul_of_pos_right _ (pow_pos hνpos 2)
          exact pow_lt_pow_left₀ hst hs.1.le two_ne_zero
        nlinarith
      linarith
    exact hmono.injOn
  have htop := h_eq_top_of_release hδpos F hopt hinj
  exact hfm.ne htop

/-- Every `n`-point unit-separated collinear set has diameter at least `n - 1`. -/
lemma diam_ge_sub_one_of_collinear {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hcol : Collinear ℝ (A : Set Plane))
    (hne : A.Nonempty) :
    ((A.card : ℝ) - 1) ≤ Metric.diam (A : Set Plane) := by
  classical
  have hdist : (A : Set Plane).Pairwise (fun x y => (1 : ℝ) ≤ dist x y) :=
    (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  -- Obtain a line `p₀ + ℝ • v` with `‖v‖ = 1` containing `A`
  obtain ⟨p₀, hp₀A⟩ := hne
  by_cases hsub1 : A.card ≤ 1
  · have : (A.card : ℝ) - 1 ≤ 0 := by
      have : (A.card : ℝ) ≤ 1 := by exact_mod_cast hsub1
      linarith
    exact this.trans Metric.diam_nonneg
  have h2 : ∃ q ∈ A, q ≠ p₀ := by
    by_contra hno
    push Not at hno
    have hsub : A ⊆ {p₀} := fun x hx => Finset.mem_singleton.2 (hno x hx)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨q₀, hq₀A, hq₀ne⟩ := h2
  set d := q₀ -ᵥ p₀
  have hd0 : d ≠ 0 := vsub_ne_zero.2 hq₀ne
  set u : Plane := (‖d‖⁻¹) • d
  have hu1 : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  have hline : ∀ x ∈ A, ∃ t : ℝ, x = p₀ + t • u := by
    intro x hx
    have hcol3 : Collinear ℝ ({p₀, q₀, x} : Set Plane) :=
      hcol.subset (by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> assumption)
    rw [collinear_iff_of_mem (Set.mem_insert p₀ _)] at hcol3
    obtain ⟨v, hv⟩ := hcol3
    obtain ⟨r₁, hr₁⟩ := hv q₀ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨r₂, hr₂⟩ := hv x (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hr₁ne : r₁ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_vadd] at hr₁
      exact hq₀ne hr₁
    refine ⟨(r₂ / r₁) * ‖d‖, ?_⟩
    have hv_eq : r₁ • v = d := by
      simp only [d, hr₁, vadd_vsub]
    have hxv : x = p₀ + r₂ • v := by rw [hr₂, vadd_eq_add]; abel
    rw [hxv]
    congr 1
    calc r₂ • v = (r₂ / r₁) • (r₁ • v) := by
          rw [smul_smul, div_mul_cancel₀ _ hr₁ne]
      _ = (r₂ / r₁) • d := by rw [hv_eq]
      _ = ((r₂ / r₁) * ‖d‖) • u := by
          simp only [u, smul_smul]
          rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hd0), mul_one]
  -- Map each `x ∈ A` to its coordinate `t = inner ℝ (x - p₀) u`
  let φ : Plane → ℝ := fun x => inner ℝ (x - p₀) u
  have hφ_dist : ∀ x ∈ A, ∀ y ∈ A, dist x y = |φ x - φ y| := by
    intro x hx y hy
    obtain ⟨tx, rfl⟩ := hline x hx
    obtain ⟨ty, rfl⟩ := hline y hy
    have htx : φ (p₀ + tx • u) = tx := by
      simp [φ, inner_smul_left, hu1]
    have hty : φ (p₀ + ty • u) = ty := by
      simp [φ, inner_smul_left, hu1]
    rw [htx, hty, dist_eq_norm,
      show (p₀ + tx • u) - (p₀ + ty • u) = (tx - ty) • u by module,
      norm_smul, Real.norm_eq_abs, hu1, mul_one]
  have hφ_inj : Set.InjOn φ (A : Set Plane) := by
    intro x hx y hy hxy
    by_contra hne'
    have h1 : (1 : ℝ) ≤ dist x y := hdist hx hy hne'
    rw [hφ_dist x hx y hy, hxy, sub_self, abs_zero] at h1
    linarith
  set T : Finset ℝ := A.image φ
  have hTcard : T.card = A.card := Finset.card_image_of_injOn hφ_inj
  have hTsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 1 ≤ |a - b| := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    rw [← hφ_dist x hx y hy]
    exact hdist hx hy hxy
  -- By induction on finite subsets of `ℝ` with spacing `≥ 1`, `max - min ≥ card - 1`
  have hspread : ∀ (S : Finset ℝ) (hSne : S.Nonempty),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ |a - b|) →
      ((S.card : ℝ) - 1) ≤ S.max' hSne - S.min' hSne := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro hSne hSsep
    by_cases h1 : S.card = 1
    · have : S.min' hSne ≤ S.max' hSne := Finset.min'_le _ _ (Finset.max'_mem _ _)
      rw [h1]; norm_num; linarith
    set m := S.min' hSne
    have hm : m ∈ S := Finset.min'_mem S hSne
    set S' := S.erase m
    have hS'lt : S' ⊂ S := Finset.erase_ssubset hm
    have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hm
    have hS'ne : S'.Nonempty := by
      have : 1 ≤ S.card := Finset.card_pos.2 hSne
      exact Finset.card_pos.1 (by omega)
    have hS'sep : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → 1 ≤ |a - b| := fun a ha b hb hab =>
      hSsep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
    have hih := ih S' hS'lt hS'ne hS'sep
    set m' := S'.min' hS'ne
    have hm'S' : m' ∈ S' := Finset.min'_mem S' hS'ne
    have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'S'
    have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'S'
    have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
    have hgap : 1 ≤ m' - m := by
      have := hSsep m' hm'S m hm hm'ne
      rwa [abs_of_nonneg (by linarith)] at this
    have hmax_le : S'.max' hS'ne ≤ S.max' hSne :=
      Finset.le_max' S _ (Finset.mem_of_mem_erase (Finset.max'_mem S' hS'ne))
    have hcard_cast : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
      have hpos : 1 ≤ S.card := Finset.card_pos.2 hSne
      rw [hS'card, Nat.cast_sub hpos, Nat.cast_one]
    linarith
  have hTne : T.Nonempty := ⟨φ p₀, Finset.mem_image_of_mem _ hp₀A⟩
  have hsp := hspread T hTne hTsep
  obtain ⟨xmax, hxmax, hxmax_eq⟩ := Finset.mem_image.1 (Finset.max'_mem T hTne)
  obtain ⟨xmin, hxmin, hxmin_eq⟩ := Finset.mem_image.1 (Finset.min'_mem T hTne)
  have hle_diam : T.max' hTne - T.min' hTne ≤ Metric.diam (A : Set Plane) := by
    have hmin_le : T.min' hTne ≤ T.max' hTne := Finset.min'_le _ _ (Finset.max'_mem _ _)
    calc T.max' hTne - T.min' hTne = |φ xmax - φ xmin| := by
          rw [hxmax_eq, hxmin_eq, abs_of_nonneg (by linarith)]
      _ = dist xmax xmin := (hφ_dist xmax hxmax xmin hxmin).symm
      _ ≤ Metric.diam (A : Set Plane) := dist_le_diam_finset hxmax hxmin
  rw [hTcard] at hsp
  linarith

/-- For every `n ≥ 4`, there exists a unit-separated `n`-point set of diameter strictly less than
`n - 1` (the two-row integer grid `(k / 2, k % 2)`). -/
lemma exists_separated_diam_lt_sub_one {n : ℕ} (hn : 4 ≤ n) :
    ∃ B ∈ separatedSets n, Metric.diam (B : Set Plane) < (n : ℝ) - 1 := by
  classical
  let pt : ℕ → Plane := fun k => !₂[((k / 2 : ℕ) : ℝ), ((k % 2 : ℕ) : ℝ)]
  have hpt_dist_sq : ∀ j k : ℕ,
      dist (pt j) (pt k) ^ 2 =
        (((j / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) ^ 2 +
        (((j % 2 : ℕ) : ℝ) - ((k % 2 : ℕ) : ℝ)) ^ 2 := by
    intro j k
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [pt, Real.dist_eq, sq_abs]
  have hpt_sep : ∀ j k : ℕ, j ≠ k → (1 : ℝ) ≤ dist (pt j) (pt k) := by
    intro j k hjk
    have hne : j / 2 ≠ k / 2 ∨ j % 2 ≠ k % 2 := by
      by_contra hboth
      push Not at hboth
      have : j = k := by omega
      exact hjk this
    have hsq1 : (1 : ℝ) ≤ dist (pt j) (pt k) ^ 2 := by
      rw [hpt_dist_sq]
      rcases hne with hdiv | hmod
      · have habs : (1 : ℝ) ≤ |((j / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)| := by
          have hne_z : (j / 2 : ℤ) ≠ (k / 2 : ℤ) := by exact_mod_cast hdiv
          have h1z : (1 : ℤ) ≤ |(j / 2 : ℤ) - (k / 2 : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne_z)
          exact_mod_cast h1z
        have hsqa : (1 : ℝ) ≤ (((j / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) ^ 2 := by
          nlinarith [sq_abs (((j / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ))]
        nlinarith [sq_nonneg (((j % 2 : ℕ) : ℝ) - ((k % 2 : ℕ) : ℝ))]
      · have habs : (1 : ℝ) ≤ |((j % 2 : ℕ) : ℝ) - ((k % 2 : ℕ) : ℝ)| := by
          have hne_z : (j % 2 : ℤ) ≠ (k % 2 : ℤ) := by exact_mod_cast hmod
          have h1z : (1 : ℤ) ≤ |(j % 2 : ℤ) - (k % 2 : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne_z)
          exact_mod_cast h1z
        have hsqb : (1 : ℝ) ≤ (((j % 2 : ℕ) : ℝ) - ((k % 2 : ℕ) : ℝ)) ^ 2 := by
          nlinarith [sq_abs (((j % 2 : ℕ) : ℝ) - ((k % 2 : ℕ) : ℝ))]
        nlinarith [sq_nonneg (((j / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ))]
    nlinarith [dist_nonneg (x := pt j) (y := pt k)]
  have hpt_inj : Function.Injective pt := by
    intro j k heq
    by_contra hjk
    have h1 := hpt_sep j k hjk
    rw [heq, dist_self] at h1
    linarith
  set B : Finset Plane := (Finset.range n).image pt
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have hBsep : IsSeparated' 1 (B : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro p hp q hq hpq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hq
    exact hpt_sep j k (fun h => hpq (by rw [h]))
  set R : ℝ := Real.sqrt ((((n : ℝ) - 1) / 2) ^ 2 + 1)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hdiam_le : Metric.diam (B : Set Plane) ≤ R := by
    apply Metric.diam_le_of_forall_dist_le hR0
    intro p hp q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    have hjlt : j < n := Finset.mem_range.1 hj
    have hklt : k < n := Finset.mem_range.1 hk
    have hj_div : ((j / 2 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have hnat : 2 * (j / 2) + 1 ≤ n := by omega
      have hc : ((2 * (j / 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      push_cast at hc
      linarith
    have hk_div : ((k / 2 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have hnat : 2 * (k / 2) + 1 ≤ n := by omega
      have hc : ((2 * (k / 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      push_cast at hc
      linarith
    have hj_mod : ((j % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : j % 2 ≤ 1)
    have hk_mod : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    have hsq : dist (pt j) (pt k) ^ 2 ≤ (((n : ℝ) - 1) / 2) ^ 2 + 1 := by
      rw [hpt_dist_sq]
      have h0j : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0k : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm0j : (0 : ℝ) ≤ ((j % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm0k : (0 : ℝ) ≤ ((k % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (((j / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) ^ 2 ≤ (((n : ℝ) - 1) / 2) ^ 2 := by
        nlinarith
      have h2 : (((j % 2 : ℕ) : ℝ) - ((k % 2 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
        nlinarith
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hRlt : R < (n : ℝ) - 1 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact ⟨B, ⟨hBcard, hBsep⟩, hdiam_le.trans_lt hRlt⟩

/-- Every diameter minimiser for `n ≥ 4` points in `ℝ²` is non-collinear. -/
theorem not_collinear_of_isMinimiser {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ Collinear ℝ (A : Set Plane) := by
  intro hcol
  obtain ⟨B, hBmem, hBdiam⟩ := exists_separated_diam_lt_sub_one hn
  have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
  have hge := diam_ge_sub_one_of_collinear hA.1.2 hcol hAne
  rw [hA.1.1] at hge
  have hle : Metric.diam (A : Set Plane) ≤ Metric.diam (B : Set Plane) := hA.2 hBmem
  linarith

/-- Every extreme point of a set in `Plane` lies on its frontier (since `Plane` is nontrivial). -/
lemma mem_frontier_of_mem_extremePoints {K : Set Plane} {u : Plane}
    (hu : u ∈ K.extremePoints ℝ) : u ∈ frontier K := by
  refine ⟨subset_closure hu.1, ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hint
  let e : Plane := EuclideanSpace.single 0 (r / 2)
  have he_norm : ‖e‖ = r / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hne : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he_norm
    linarith
  have hp : u + e ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]; linarith))
  have hm : u - e ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm]; linarith))
  have hmid : u ∈ openSegment ℝ (u + e) (u - e) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := hu.2 hp hm hmid
  have h1 : e = 0 := by
    have : u + e - u = u - u := congrArg (fun z => z - u) heq
    simpa using this
  exact hne h1

/-- **Unconditional Plateau Theorem (Degree ≤ 1 Case):**
Suppose `n ≥ 4` and `Y` is an `(n + 1)`-point diameter minimiser whose diameter already attains
the `n`-point minimum (`D(n) = D(n + 1)`). If `Y` has an extreme hull point `u` with at most
one diametral partner `v ∈ Y` (`v ≠ u`), then `Erdos103.h n = ⊤`. -/
theorem plateau_h_eq_top_of_deg_le_one {n : ℕ} (hn : 4 ≤ n)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    (hplat : ∀ B ∈ separatedSets n, Metric.diam (Y : Set Plane) ≤ Metric.diam (B : Set Plane))
    {u v : Plane} (huY : u ∈ Y) (hvY : v ∈ Y) (huv : v ≠ u)
    (hext : u ∈ (convexHull ℝ (Y : Set Plane)).extremePoints ℝ)
    (hdeg : ∀ w ∈ Y, dist u w = Metric.diam (Y : Set Plane) → w = v) :
    h n = ⊤ := by
  classical
  by_contra hne
  have hfm : h n < ⊤ := lt_top_iff_ne_top.2 hne
  set X := Y.erase v
  have hXsub : (X : Set Plane) ⊆ (Y : Set Plane) := by
    intro p hp
    exact Finset.mem_of_mem_erase hp
  have hXcard : X.card = n := by
    rw [Finset.card_erase_of_mem hvY, hY.1.1]
    omega
  have hXsep : IsSeparated' 1 (X : Set Plane) :=
    hY.1.2.mono hXsub
  have hXmem : X ∈ separatedSets n := ⟨hXcard, hXsep⟩
  have hdiam_le : Metric.diam (X : Set Plane) ≤ Metric.diam (Y : Set Plane) :=
    Metric.diam_mono hXsub Y.finite_toSet.isBounded
  have hXmin : IsMinimiser n X := ⟨hXmem, fun B hB => hdiam_le.trans (hplat B hB)⟩
  have hcol : ¬ Collinear ℝ (X : Set Plane) := not_collinear_of_isMinimiser hn hXmin
  have hdiam_eq : Metric.diam (X : Set Plane) = Metric.diam (Y : Set Plane) :=
    le_antisymm hdiam_le (hplat X hXmem)
  have huX : u ∈ X := Finset.mem_erase.2 ⟨huv.symm, huY⟩
  have hu_extX : u ∈ (convexHull ℝ (X : Set Plane)).extremePoints ℝ := by
    refine ⟨subset_convexHull ℝ (X : Set Plane) huX, ?_⟩
    intro p hp q hq hseg
    have hmono : convexHull ℝ (X : Set Plane) ⊆ convexHull ℝ (Y : Set Plane) :=
      convexHull_mono hXsub
    exact hext.2 (hmono hp) (hmono hq) hseg
  have hu_frX : u ∈ frontier (convexHull ℝ (X : Set Plane)) :=
    mem_frontier_of_mem_extremePoints hu_extX
  obtain ⟨w, hwX, hdw⟩ := exists_diam_partner_of_frontier (by omega) hfm hXmin hcol huX hu_frX
  rw [hdiam_eq] at hdw
  have hwv : w = v := hdeg w (Finset.mem_of_mem_erase hwX) hdw
  exact (Finset.ne_of_mem_erase hwX) hwv

end Erdos103
