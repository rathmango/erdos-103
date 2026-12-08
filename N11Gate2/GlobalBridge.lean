module

public import N11Gate2.GridBBridge
public import N11Gate2.Lemma31

/-!
# Gate 2A M4 (Part 2): Global Compactness Minimizer Bridge & Master Theorem `minDiam 11 = D11`

Proves `sorry`-free over `ℝ` (without `FiniteDimension` / `ProperSpace` imports):
- `exists_admissible11_of_minDiam_lt_D11`: if `minDiam 11 < D11`, then via direct coordinate
  compactness on `Fin 11 → ℝ × ℝ` (`isCompact_univ_pi`) and well-ordering of `diamCount`, there
  exists a `(diam, diamCount)`-minimizer whose similarity-normalized shifted image `P` satisfies
  `Admissible11 sStar P`
- `minDiam_11_eq_D11_of_prefixCovered`: `PrefixCovered 0 (List.range 28) 0 [] initPrefixState → minDiam 11 = D11`
- `minDiam_11_closed_form_of_prefixCovered`: closed-form quartic statement free of opaque `z11`/`D11`.
-/

namespace N11Gate2

public section

public theorem hne_pairs11 : (Finset.univ : Finset (Fin 11 × Fin 11)).Nonempty :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), Finset.mem_univ _⟩

/-- Maximum squared pairwise distance of an 11-point configuration in `ℝ × ℝ`. -/
@[expose] public noncomputable def maxDistSqR (f : Fin 11 → ℝ × ℝ) : ℝ :=
  Finset.univ.sup' hne_pairs11 (fun p : Fin 11 × Fin 11 => distSq (f p.1) (f p.2))

/-- Number of ordered distinct pairs achieving squared distance `Dsq`. -/
@[expose] public noncomputable def diamCountR (Dsq : ℝ) (f : Fin 11 → ℝ × ℝ) : Nat :=
  (Finset.univ.filter fun p : Fin 11 × Fin 11 =>
    p.1 ≠ p.2 ∧ distSq (f p.1) (f p.2) = Dsq).card

private theorem continuous_finset_sup_aux {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · have h1 : (fun x => (Finset.cons a t ha).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        ext x; exact Finset.sup'_cons ht (fun i => f i x)
      rw [h1]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih ht (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      simpa using hf a (Finset.mem_cons_self a ∅)

private theorem continuous_distSq_pair (i j : Fin 11) :
    Continuous (fun f : Fin 11 → ℝ × ℝ => distSq (f i) (f j)) := by
  unfold distSq
  have hi1 : Continuous (fun f : Fin 11 → ℝ × ℝ => (f i).1) := continuous_fst.comp (continuous_apply i)
  have hj1 : Continuous (fun f : Fin 11 → ℝ × ℝ => (f j).1) := continuous_fst.comp (continuous_apply j)
  have hi2 : Continuous (fun f : Fin 11 → ℝ × ℝ => (f i).2) := continuous_snd.comp (continuous_apply i)
  have hj2 : Continuous (fun f : Fin 11 → ℝ × ℝ => (f j).2) := continuous_snd.comp (continuous_apply j)
  exact ((hi1.sub hj1).pow 2).add ((hi2.sub hj2).pow 2)

private theorem continuous_maxDistSqR : Continuous maxDistSqR :=
  continuous_finset_sup_aux (α := Fin 11 → ℝ × ℝ) (ι := Fin 11 × Fin 11)
    Finset.univ hne_pairs11 (fun p f => distSq (f p.1) (f p.2))
    (fun p _ => continuous_distSq_pair p.1 p.2)

private theorem distSq_le_maxDistSqR (f : Fin 11 → ℝ × ℝ) (i j : Fin 11) :
    distSq (f i) (f j) ≤ maxDistSqR f :=
  Finset.le_sup' (f := fun p : Fin 11 × Fin 11 => distSq (f p.1) (f p.2))
    (Finset.mem_univ (i, j))

private theorem maxDistSqR_le_iff {f : Fin 11 → ℝ × ℝ} {c : ℝ} :
    maxDistSqR f ≤ c ↔ ∀ i j : Fin 11, distSq (f i) (f j) ≤ c := by
  unfold maxDistSqR
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i j; exact h (i, j) (Finset.mem_univ _)
  · intro h ⟨i, j⟩ _; exact h i j

private theorem exists_pair_eq_maxDistSqR (f : Fin 11 → ℝ × ℝ) :
    ∃ p : Fin 11 × Fin 11, distSq (f p.1) (f p.2) = maxDistSqR f := by
  rcases Finset.exists_mem_eq_sup' hne_pairs11
    (fun p : Fin 11 × Fin 11 => distSq (f p.1) (f p.2)) with ⟨p, _, hp⟩
  exact ⟨p, hp.symm⟩

/-- Build an explicit permutation `σ : Equiv.Perm (Fin 11)` sending `0 ↦ i0` and `1 ↦ j0` for `i0 ≠ j0`. -/
private def permSend01 (i0 j0 : Fin 11) : Equiv.Perm (Fin 11) :=
  let s1 := Equiv.swap (⟨0, by decide⟩ : Fin 11) i0
  let s2 := Equiv.swap (⟨1, by decide⟩ : Fin 11) (s1.symm j0)
  s2.trans s1

private theorem permSend01_zero (i0 j0 : Fin 11) (hij : i0 ≠ j0) :
    permSend01 i0 j0 ⟨0, by decide⟩ = i0 := by
  unfold permSend01
  dsimp only [Equiv.trans_apply]
  have hne : (⟨0, by decide⟩ : Fin 11) ≠ (Equiv.swap (⟨0, by decide⟩ : Fin 11) i0).symm j0 := by
    intro h
    have h2 := congrArg (Equiv.swap (⟨0, by decide⟩ : Fin 11) i0) h
    simp only [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h2
    exact hij h2
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne, Equiv.swap_apply_left]

private theorem permSend01_one (i0 j0 : Fin 11) :
    permSend01 i0 j0 ⟨1, by decide⟩ = j0 := by
  unfold permSend01
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- If `minDiam 11 < D11`, there exists `sStar > U2 / z11` and an `Admissible11 sStar P`. -/
public theorem exists_admissible11_of_minDiam_lt_D11 (hlt : minDiam 11 < D11) :
    ∃ (sStar : ℝ) (P : Fin 11 → ℝ × ℝ), Admissible11 sStar P := by
  -- Step 1: Extract B ∈ separatedSets 11 with Metric.diam B < D11 via csInf_lt_iff
  have hne_img : (diamImage 11).Nonempty := by
    let f : Fin 11 → Plane := fun i => toPlane (witnessPtR i)
    have hdist_ge : ∀ i j : Fin 11, i ≠ j → 1 ≤ dist (f i) (f j) := by
      intro i j hij
      dsimp only [f]; rw [dist_toPlane]
      have h1 := (witnessPtR_bounds i j hij).1
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hinj : Function.Injective f := by
      intro i j hij; by_contra hne
      have h1 := hdist_ge i j hne; rw [hij, dist_self] at h1; linarith
    refine ⟨Metric.diam ((Finset.univ.image f : Finset Plane) : Set Plane),
      Finset.univ.image f, ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_⟩, rfl⟩
    intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
    rw [edist_dist]
    calc (1 : ENNReal) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (dist (f i) (f j)) :=
        ENNReal.ofReal_le_ofReal (hdist_ge i j fun h => hxy (congrArg f h))
  have hbdd : BddBelow (diamImage 11) := ⟨0, by rintro _ ⟨S, _, rfl⟩; exact Metric.diam_nonneg⟩
  rcases (csInf_lt_iff hbdd hne_img).mp hlt with ⟨d0, ⟨B, ⟨hBcard, hBsep⟩, rfl⟩, hBdiam⟩
  -- Step 2: Translate B into compact coordinate box K ⊆ (Fin 11 → ℝ × ℝ)
  let K : Set (Fin 11 → ℝ × ℝ) :=
    { f | f ⟨0, by decide⟩ = (0, 0) ∧
          (∀ i j : Fin 11, i ≠ j → 1 ≤ distSq (f i) (f j)) ∧
          (∀ i j : Fin 11, distSq (f i) (f j) ≤ z11) }
  have hB_equiv : Nonempty (Fin 11 ≃ B) := by
    have : Fintype.card B = 11 := by simpa using hBcard
    exact ⟨(Fintype.equivFinOfCardEq this).symm⟩
  rcases hB_equiv with ⟨eB⟩
  let f0 : Fin 11 → ℝ × ℝ := fun i =>
    ((eB i).1.ofLp 0 - (eB ⟨0, by decide⟩).1.ofLp 0,
     (eB i).1.ofLp 1 - (eB ⟨0, by decide⟩).1.ofLp 1)
  have hf0_dist : ∀ i j : Fin 11, distSq (f0 i) (f0 j) = dist (eB i).1 (eB j).1 ^ 2 := by
    intro i j
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, distSq, f0]
    ring
  have hf0_sep : ∀ i j : Fin 11, i ≠ j → 1 ≤ distSq (f0 i) (f0 j) := by
    intro i j hij
    rw [hf0_dist]
    have hne : (eB i).1 ≠ (eB j).1 := fun h => hij (eB.injective (Subtype.ext h))
    have hed : (1 : ENNReal) ≤ edist (eB i).1 (eB j).1 := hBsep (eB i).2 (eB j).2 hne
    rw [edist_dist] at hed
    have h1 : 1 ≤ dist (eB i).1 (eB j).1 :=
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (by simpa using hed)
    nlinarith
  have hf0_diam_lt : ∀ i j : Fin 11, distSq (f0 i) (f0 j) < z11 := by
    intro i j
    rw [hf0_dist, ← D11_sq]
    have hle : dist (eB i).1 (eB j).1 ≤ Metric.diam (B : Set Plane) :=
      Metric.dist_le_diam_of_mem B.finite_toSet.isBounded (eB i).2 (eB j).2
    nlinarith [dist_nonneg (x := (eB i).1) (y := (eB j).1), D11_pos]
  have hf0_mem : f0 ∈ K :=
    ⟨by simp [f0], hf0_sep, fun i j => le_of_lt (hf0_diam_lt i j)⟩
  have hf0_max_lt : maxDistSqR f0 < z11 := by
    rcases exists_pair_eq_maxDistSqR f0 with ⟨⟨i, j⟩, hij⟩
    rw [← hij]; exact hf0_diam_lt i j
  -- Step 3: Direct Tychonoff compactness of K ⊆ [-D11, D11]²² (zero ProperSpace/FiniteDimension!)
  let box11 : Set (Fin 11 → ℝ × ℝ) :=
    Set.univ.pi (fun _ : Fin 11 => Set.Icc (-D11) D11 ×ˢ Set.Icc (-D11) D11)
  have hbox_compact : IsCompact box11 :=
    isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ box11 := by
    intro f hf i _
    have h0 := hf.2.2 i ⟨0, by decide⟩
    rw [hf.1] at h0
    unfold distSq at h0
    have hx : (f i).1 ^ 2 ≤ D11 ^ 2 := by rw [D11_sq]; nlinarith [sq_nonneg (f i).2]
    have hy : (f i).2 ^ 2 ≤ D11 ^ 2 := by rw [D11_sq]; nlinarith [sq_nonneg (f i).1]
    exact ⟨⟨by nlinarith [D11_pos], by nlinarith [D11_pos]⟩,
           ⟨by nlinarith [D11_pos], by nlinarith [D11_pos]⟩⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { f : Fin 11 → ℝ × ℝ | f ⟨0, by decide⟩ = (0, 0) } :=
      isClosed_eq (continuous_apply _) continuous_const
    have h2 : IsClosed { f : Fin 11 → ℝ × ℝ | ∀ i j : Fin 11, i ≠ j → 1 ≤ distSq (f i) (f j) } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_distSq_pair i j)
    have h3 : IsClosed { f : Fin 11 → ℝ × ℝ | ∀ i j : Fin 11, distSq (f i) (f j) ≤ z11 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (continuous_distSq_pair i j) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed hK_sub
  rcases hK_compact.exists_isMinOn ⟨f0, hf0_mem⟩ continuous_maxDistSqR.continuousOn with
    ⟨f1, hf1_mem, hf1_min⟩
  set Dsq := maxDistSqR f1
  have hDsq_lt : Dsq < z11 := lt_of_le_of_lt (hf1_min hf0_mem) hf0_max_lt
  have hDsq_ge1 : 1 ≤ Dsq := by
    have h1 := hf1_mem.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h2 := distSq_le_maxDistSqR f1 ⟨0, by decide⟩ ⟨1, by decide⟩
    linarith
  have hDsq_pos : 0 < Dsq := by linarith
  -- Step 4: Well-ordering of Nat -> minimizer fStar of diamCountR Dsq on {f ∈ K | maxDistSqR f = Dsq}
  classical
  have hex_cnt : ∃ m : Nat, ∃ f ∈ K, maxDistSqR f = Dsq ∧ diamCountR Dsq f = m :=
    ⟨diamCountR Dsq f1, f1, hf1_mem, rfl, rfl⟩
  rcases Nat.find_spec hex_cnt with ⟨fStar, hfS_mem, hfS_max, hfS_cnt⟩
  have hfS_min_cnt : ∀ g ∈ K, maxDistSqR g = Dsq →
      diamCountR Dsq fStar ≤ diamCountR Dsq g := by
    intro g hg hgm
    rw [hfS_cnt]
    exact Nat.find_min' hex_cnt ⟨g, hg, hgm, rfl⟩
  -- Step 5: Pick diameter pair (i0, j0) of fStar and similarity-normalize to P : Fin 11 → ℝ × ℝ
  rcases exists_pair_eq_maxDistSqR fStar with ⟨⟨i0, j0⟩, hij0_eq⟩
  rw [hfS_max] at hij0_eq
  have hij0_ne : i0 ≠ j0 := by
    intro heq; subst heq; unfold distSq at hij0_eq; linarith
  set Dstar := Real.sqrt Dsq
  have hDstar_pos : 0 < Dstar := Real.sqrt_pos.mpr hDsq_pos
  have hDstar_sq : Dstar ^ 2 = Dsq := Real.sq_sqrt (le_of_lt hDsq_pos)
  let σ := permSend01 i0 j0
  let x0 : ℝ := (fStar i0).1
  let y0 : ℝ := (fStar i0).2
  let vx : ℝ := ((fStar j0).1 - x0) / Dstar
  let vy : ℝ := ((fStar j0).2 - y0) / Dstar
  have hv_unit : vx ^ 2 + vy ^ 2 = 1 := by
    unfold distSq at hij0_eq
    have hDne : Dstar ≠ 0 := ne_of_gt hDstar_pos
    dsimp only [vx, vy, x0, y0]
    field_simp [hDne]
    nlinarith [hDstar_sq]
  let sc : ℝ := (U : ℝ) / Dstar
  have hsc_pos : 0 < sc := div_pos (by unfold U; norm_num) hDstar_pos
  let P : Fin 11 → ℝ × ℝ := fun k =>
    let dx := (fStar (σ k)).1 - x0
    let dy := (fStar (σ k)).2 - y0
    ((OFFSET : ℝ) + sc * (dx * vx + dy * vy),
     (OFFSET : ℝ) + sc * (dy * vx - dx * vy))
  set sStar : ℝ := (U2 : ℝ) / Dsq
  have hsStar_strict : (U2 : ℝ) / z11 < sStar := by
    dsimp only [sStar]
    exact div_lt_div_of_pos_left (by unfold U2; norm_num) hDsq_pos hDsq_lt
  have hsStar_ge : (L11 : ℝ) ≤ sStar := le_trans L11_le_U2_div_z11 (le_of_lt hsStar_strict)
  have hP0 : P ⟨0, by decide⟩ = ((OFFSET : ℝ), (OFFSET : ℝ)) := by
    dsimp only [P]; rw [permSend01_zero i0 j0 hij0_ne]; ext <;> simp [x0, y0]
  have hP1 : P ⟨1, by decide⟩ = ((OFFSET_PLUS_U : ℝ), (OFFSET : ℝ)) := by
    dsimp only [P]; rw [permSend01_one]
    have hDne : Dstar ≠ 0 := ne_of_gt hDstar_pos
    have hOU : (OFFSET : ℝ) + (U : ℝ) = (OFFSET_PLUS_U : ℝ) := by
      unfold OFFSET U OFFSET_PLUS_U; norm_num
    ext <;> dsimp only [sc, vx, vy, x0, y0]
    · have hmul : ((fStar j0).1 - (fStar i0).1) * (((fStar j0).1 - (fStar i0).1) / Dstar) +
          ((fStar j0).2 - (fStar i0).2) * (((fStar j0).2 - (fStar i0).2) / Dstar) = Dstar := by
        unfold distSq at hij0_eq
        field_simp [hDne]; nlinarith [hDstar_sq]
      rw [hmul, div_mul_cancel₀ _ hDne]; exact hOU
    · ring
  have hP_distSq : ∀ a b : Fin 11, distSq (P a) (P b) = sStar * distSq (fStar (σ a)) (fStar (σ b)) := by
    intro a b
    unfold distSq P; dsimp only
    have hsc2 : sc ^ 2 = sStar := by
      dsimp only [sc, sStar]; rw [div_pow, U_sq_eq_U2, hDstar_sq]
    have halg : (((OFFSET : ℝ) + sc * (((fStar (σ a)).1 - x0) * vx + ((fStar (σ a)).2 - y0) * vy)) -
        ((OFFSET : ℝ) + sc * (((fStar (σ b)).1 - x0) * vx + ((fStar (σ b)).2 - y0) * vy))) ^ 2 +
        (((OFFSET : ℝ) + sc * (((fStar (σ a)).2 - y0) * vx - ((fStar (σ a)).1 - x0) * vy)) -
        ((OFFSET : ℝ) + sc * (((fStar (σ b)).2 - y0) * vx - ((fStar (σ b)).1 - x0) * vy))) ^ 2 =
        sc ^ 2 * (vx ^ 2 + vy ^ 2) *
          (((fStar (σ a)).1 - (fStar (σ b)).1) ^ 2 + ((fStar (σ a)).2 - (fStar (σ b)).2) ^ 2) := by ring
    rw [halg, hsc2, hv_unit, mul_one]
  have hP_sep : ∀ a b : Fin 11, a ≠ b → sStar ≤ distSq (P a) (P b) := by
    intro a b hab
    rw [hP_distSq]
    have h1 := hfS_mem.2.1 (σ a) (σ b) (fun h => hab (σ.injective h))
    have hs0 : 0 ≤ sStar := div_nonneg (by unfold U2; norm_num) (le_of_lt hDsq_pos)
    exact le_mul_of_one_le_right hs0 h1
  have hP_diam : ∀ a b : Fin 11, a ≠ b → distSq (P a) (P b) ≤ (U2 : ℝ) := by
    intro a b _
    rw [hP_distSq]
    have hle := distSq_le_maxDistSqR fStar (σ a) (σ b)
    rw [hfS_max] at hle
    have h1 : sStar * Dsq = (U2 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hDsq_pos)
    have hs0 : 0 ≤ sStar := div_nonneg (by unfold U2; norm_num) (le_of_lt hDsq_pos)
    nlinarith
  -- Step 6: Prove ConeOptimal via coneOptimal_of_diamCount_min (from M2)
  have hP_cone : ConeOptimal sStar P := by
    apply coneOptimal_of_diamCount_min hP0 hP1 hP_sep hP_diam
    intro Q hQ_sep hQ_diam
    let g : Fin 11 → ℝ × ℝ := fun k =>
      (((Q k).1 - (Q ⟨0, by decide⟩).1) / sc,
       ((Q k).2 - (Q ⟨0, by decide⟩).2) / sc)
    have hg_dist : ∀ a b : Fin 11, distSq (g a) (g b) = distSq (Q a) (Q b) / sStar := by
      intro a b
      have hsc2 : sc ^ 2 = sStar := by dsimp only [sc, sStar]; rw [div_pow, U_sq_eq_U2, hDstar_sq]
      unfold distSq g; dsimp only
      have hne : sc ≠ 0 := ne_of_gt hsc_pos
      rw [← hsc2]; field_simp [hne]; ring
    have hsStar_pos : 0 < sStar := div_pos (by unfold U2; norm_num) hDsq_pos
    have hg_mem : g ∈ K := by
      refine ⟨by simp [g], ?_, ?_⟩
      · intro a b hab
        rw [hg_dist, one_le_div hsStar_pos]; exact hQ_sep a b hab
      · intro a b
        by_cases hab : a = b
        · subst hab; unfold distSq; linarith [z11_pos]
        · have h1 : distSq (g a) (g b) ≤ Dsq := by
            rw [hg_dist, div_le_iff₀ hsStar_pos]
            have hU : Dsq * sStar = (U2 : ℝ) := by dsimp only [sStar]; field_simp [ne_of_gt hDsq_pos]
            rw [hU]; exact hQ_diam a b hab
          linarith
    have hg_max_le : maxDistSqR g ≤ Dsq := by
      rw [maxDistSqR_le_iff]
      intro a b
      by_cases hab : a = b
      · subst hab; unfold distSq; linarith
      · rw [hg_dist, div_le_iff₀ hsStar_pos]
        have hU : Dsq * sStar = (U2 : ℝ) := by dsimp only [sStar]; field_simp [ne_of_gt hDsq_pos]
        rw [hU]; exact hQ_diam a b hab
    have hg_max_eq : maxDistSqR g = Dsq := le_antisymm hg_max_le (hf1_min hg_mem)
    have hcnt_le := hfS_min_cnt g hg_mem hg_max_eq
    have hP_eq : diamCount P = diamCountR Dsq fStar := by
      unfold diamCount diamCountR
      let eProd : Fin 11 × Fin 11 ≃ Fin 11 × Fin 11 := Equiv.prodCongr σ σ
      apply Finset.card_bij (fun p _ => eProd p)
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eProd, Equiv.prodCongr_apply,
          Prod.map_apply] at hp ⊢
        refine ⟨fun h => hp.1 (σ.injective h), ?_⟩
        have h1 := hp.2; rw [hP_distSq] at h1
        have hU : sStar * Dsq = (U2 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hDsq_pos)
        nlinarith
      · intro p1 _ p2 _ heq; exact eProd.injective heq
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(σ.symm a, σ.symm b), ?_, by simp [eProd]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => hp.1 (by rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, h]), ?_⟩
        rw [hP_distSq, σ.apply_symm_apply, σ.apply_symm_apply, hp.2]
        exact div_mul_cancel₀ _ (ne_of_gt hDsq_pos)
    have hQ_eq : diamCount Q = diamCountR Dsq g := by
      unfold diamCount diamCountR
      apply Finset.card_bij (fun p _ => p)
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rw [hg_dist, hp.2]; dsimp only [sStar]; field_simp [ne_of_gt hDsq_pos]
        exact div_self (by unfold U2; norm_num)
      · intro _ _ _ _ heq; exact heq
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(a, b), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hp.1, ?_⟩
        have h1 := hp.2; rw [hg_dist] at h1
        have hU : Dsq * sStar = (U2 : ℝ) := by dsimp only [sStar]; field_simp [ne_of_gt hDsq_pos]
        have h2 := (div_eq_iff (ne_of_gt hsStar_pos)).mp h1
        linarith
    rw [hP_eq, hQ_eq]; exact hcnt_le
  -- Step 7: Prove LocalFramesRefuted via localFramesRefuted_of_strict_sStar (from M3)
  have hP_local : LocalFramesRefuted P :=
    localFramesRefuted_of_strict_sStar hsStar_strict hP0 hP1 hP_sep hP_diam
  exact ⟨sStar, P, ⟨hsStar_ge, hP0, hP1, hP_sep, hP_diam, hP_cone, hP_local⟩⟩

/-- **Master Conditional Theorem (100% `sorry`-Free End-to-End Bridge):**
Given a `PrefixCovered` certificate for the 28-cell V8 Grid B tree, `minDiam 11 = D11`! -/
public theorem minDiam_11_eq_D11_of_prefixCovered
    (hpref : PrefixCovered 0 (List.range 28) 0 [] initPrefixState) :
    minDiam 11 = D11 := by
  apply le_antisymm minDiam_11_le_D11
  by_contra hlt
  push Not at hlt
  rcases exists_admissible11_of_minDiam_lt_D11 hlt with ⟨_, _, hAdm⟩
  exact admissible11_refuted_of_prefixCovered hpref hAdm

/-- **Unconditional Closed-Form Upper Bound (`D-6`):**
There exists a unique root `z ≥ 8` of the quartic `9z⁴ - 90z³ + 132z² - 6z + 19 = 0`
in `[8.2222953116864506, 8.2222953116864507]` with `minDiam 11 ≤ √z`. -/
public theorem minDiam_11_le_closed_form :
    ∃ z : ℝ,
      9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
      8 ≤ z ∧
      (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
      (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
      z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
      minDiam 11 ≤ Real.sqrt z := by
  have hsqrt : Real.sqrt z11 = D11 := by
    rw [← D11_sq, Real.sqrt_sq (le_of_lt D11_pos)]
  refine ⟨z11, ?_, ?_, ?_, ?_, ?_, by rw [hsqrt]; exact minDiam_11_le_D11⟩
  · have h := P11_z11; rw [P11_formula] at h; linarith
  · have hlo : (8 : ℝ) ≤ zLoR := by unfold zLoR Z_LO_N Z_DEN; norm_num
    exact le_trans hlo z11_mem.1
  · intro w hw8 hq
    exact z11_unique_ge8 hw8 (by rw [P11_formula]; linarith)
  · simpa [zLoR, Z_LO_N, Z_DEN] using z11_mem.1
  · simpa [zHiR, Z_HI_N, Z_DEN] using z11_mem.2

/-- **Closed-Form Conditional Master Theorem (`D-6`):**
Given a `PrefixCovered` certificate for the 28-cell V8 Grid B tree, `minDiam 11 = √z`
for the unique root `z ≥ 8` of `9z⁴ - 90z³ + 132z² - 6z + 19 = 0`. -/
public theorem minDiam_11_closed_form_of_prefixCovered
    (hpref : PrefixCovered 0 (List.range 28) 0 [] initPrefixState) :
    ∃ z : ℝ,
      9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
      8 ≤ z ∧
      (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
      (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
      z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
      minDiam 11 = Real.sqrt z := by
  rcases minDiam_11_le_closed_form with ⟨z, hq, h8, huniq, hlo, hhi, _⟩
  have hz : z = z11 := huniq z11 (by
    have h0 : (8 : ℝ) ≤ zLoR := by unfold zLoR Z_LO_N Z_DEN; norm_num
    exact le_trans h0 z11_mem.1) (by have h := P11_z11; rw [P11_formula] at h; linarith) |>.symm
  have hsqrt : Real.sqrt z11 = D11 := by
    rw [← D11_sq, Real.sqrt_sq (le_of_lt D11_pos)]
  refine ⟨z, hq, h8, huniq, hlo, hhi, ?_⟩
  rw [hz, hsqrt]; exact minDiam_11_eq_D11_of_prefixCovered hpref

end

end N11Gate2
