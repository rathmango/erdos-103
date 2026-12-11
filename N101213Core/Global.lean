module

public import N101213Core.Cone
public import N101213Core.LocalLeaf
public import N101213Core.Congruence
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Card

/-!
# `n = 10, 12, 13` core (M2): zero-rattler global soundness synthesis

Size-generic formalization of paper Section "Zero-Rattler Global Soundness Synthesis"
(Theorem `global-soundness`), of the minimiser half of Lemma `cone`, and of the normalization
of Lock 1 with the `V₄` transport of Lock 2.

* `z0 A` — the rattler count of a finite planar set: the number of points with no partner at
  distance exactly `1` or exactly `diam A`. Defined on `Finset Plane`, hence independent of any
  labelling; `z0_eq_of_congruent` shows invariance under planar isometries.
* `IsFrameOf c X A` — `X` is a labelled copy of `A` whose squared distances are scaled by `c`;
  `IsFrameOf.exists_isometry` restates this as "isometry + scaling + labelling".
* `exists_normalized_frame` — **normalization**: every minimiser `A` of size `k + 2` has an
  anchored frame `X` (`X 0 = (0, 0)`, `X 1 = (U, 0)`) with scale `s* = U² / D(n)²`, and that
  frame is `Admissible U s*`.
* `GridEquiv`, `flipX`, `flipY`, `Admissible.flipX`, … — **`V₄` transport**: `x ↦ U - x` with
  anchor swap, `y ↦ -y`, and relabelling of the free points preserve admissibility and
  `IsFrameOf`.
* `cone_step` — **Lemma `cone`**: a minimiser with a `ConeImprovable` normalized frame yields a
  minimiser with strictly larger `z0` (the branch "the moved anchor was the only diameter pair"
  is excluded inside the proof: the moved configuration has diameter `≤ D(n)`, hence `= D(n)`
  by minimality).
* `FrameIdentified`, `frame_step` — an `"L"` outcome gives `D(n)² = z` and congruence to the
  candidate.
* `BoxClosed` and the leaf rules `boxClosed_*` — the certificate-facing interface.
* `global_soundness`, `global_soundness_of_boxCover` — **closing theorem**:
  `minDiam n = √z` and `h n = 1`.
-/

@[expose] public section

namespace N101213Core

open Erdos103

/-! ### Small helpers on labelled planar families -/

theorem eq_of_sq_eq_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, h]

theorem dist_le_diam_image {n : ℕ} (e : Fin n → Plane) (i j : Fin n) :
    dist (e i) (e j) ≤ Metric.diam ((Finset.univ.image e : Finset Plane) : Set Plane) :=
  Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ i)))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ j)))

theorem diam_image_le {n : ℕ} {e : Fin n → Plane} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i j, dist (e i) (e j) ≤ D) :
    Metric.diam ((Finset.univ.image e : Finset Plane) : Set Plane) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le hD fun x hx y hy => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact h i j

/-- A labelled family with pairwise distances `≥ 1` is injective and its image is a
unit-separated `n`-point set. -/
theorem mem_separatedSets_image {n : ℕ} {e : Fin n → Plane}
    (h : ∀ i j, i ≠ j → 1 ≤ dist (e i) (e j)) :
    Function.Injective e ∧ Finset.univ.image e ∈ separatedSets n := by
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have := h i j hne
    rw [hij, dist_self] at this
    linarith
  refine ⟨hinj, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact h i j fun hij => hxy (by rw [hij])

/-- `1 ≤ D(n)` for `n = k + 2 ≥ 2`. -/
theorem one_le_minDiam (k : ℕ) : 1 ≤ minDiam (k + 2) := by
  obtain ⟨A, hA⟩ := exists_isMinimiser (k + 2)
  have hcard : 1 < A.card := by rw [hA.1.1]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hsep := (isSeparated'_one_iff_dist _).mp hA.1.2 (Finset.mem_coe.mpr hx)
    (Finset.mem_coe.mpr hy) hxy
  rw [← hA.diam_eq]
  exact hsep.trans (Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded
    (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy))

/-! ### The rattler count `z₀` -/

open Classical in
/-- **Rattler count** `z₀(A)`: the number of points of `A` with active degree `0`, i.e. with no
other point of `A` at distance exactly `1` (unit edge) or exactly `diam A` (diameter edge).
The definition refers to the finite set only, so it does not depend on any labelling. -/
noncomputable def z0 (A : Finset Plane) : ℕ :=
  (A.filter fun x => ∀ y ∈ A, y ≠ x →
    dist x y ≠ 1 ∧ dist x y ≠ Metric.diam (A : Set Plane)).card

theorem z0_le_card (A : Finset Plane) : z0 A ≤ A.card := Finset.card_filter_le _ _

open Classical in
/-- `z₀` is invariant under planar isometries. -/
theorem z0_image_isometry (f : Plane ≃ᵢ Plane) (A : Finset Plane) : z0 (A.image f) = z0 A := by
  unfold z0
  have hdiam : Metric.diam ((A.image f : Finset Plane) : Set Plane) =
      Metric.diam (A : Set Plane) := by
    rw [Finset.coe_image]; exact f.isometry.diam_image _
  rw [Finset.filter_image, Finset.card_image_of_injective _ f.injective, hdiam]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y hy hne
    have := h (f y) (Finset.mem_image_of_mem f hy) fun heq => hne (f.injective heq)
    rwa [f.dist_eq] at this
  · intro h y hy hne
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [f.dist_eq]
    exact h w hw fun hwx => hne (by rw [hwx])

/-- `z₀` is a congruence invariant. -/
theorem z0_eq_of_congruent {A B : Finset Plane} (h : Congruent A B) : z0 A = z0 B := by
  obtain ⟨f, hf⟩ := h
  have hB : B = A.image f := Finset.coe_injective (by rw [Finset.coe_image, hf])
  rw [hB, z0_image_isometry]

open Classical in
/-- Labelled form of `z₀`: for an injective labelling `e` of `A`, `z₀(A)` counts the indices
`i` all of whose distances avoid `1` and `diam A`. -/
theorem z0_image_univ {n : ℕ} (e : Fin n → Plane) (he : Function.Injective e) :
    z0 (Finset.univ.image e) = (Finset.univ.filter fun i : Fin n => ∀ j, j ≠ i →
      dist (e i) (e j) ≠ 1 ∧
        dist (e i) (e j) ≠ Metric.diam ((Finset.univ.image e : Finset Plane) : Set Plane)).card := by
  unfold z0
  rw [Finset.filter_image, Finset.card_image_of_injective _ he]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    exact h (e j) (Finset.mem_image_of_mem e (Finset.mem_univ j)) fun heq => hj (he heq)
  · intro h y hy hne
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact h j fun hji => hne (by rw [hji])

/-- Among the minimisers of size `n`, one maximises the rattler count. -/
theorem exists_max_z0 (n : ℕ) :
    ∃ A, IsMinimiser n A ∧ ∀ A', IsMinimiser n A' → z0 A' ≤ z0 A := by
  classical
  obtain ⟨A0, hA0⟩ := exists_isMinimiser n
  have hbound : ∀ A, IsMinimiser n A → z0 A ≤ n := fun A hA =>
    (z0_le_card A).trans hA.1.1.le
  let P : ℕ → Prop := fun m => ∃ A, IsMinimiser n A ∧ z0 A = m
  have hP : P (Nat.findGreatest P n) := Nat.findGreatest_spec (hbound A0 hA0) ⟨A0, hA0, rfl⟩
  obtain ⟨A, hA, hz⟩ := hP
  refine ⟨A, hA, fun A' hA' => ?_⟩
  rw [hz]
  exact Nat.le_findGreatest (hbound A' hA') ⟨A', hA', rfl⟩

/-! ### Frames of a finite planar set -/

/-- `IsFrameOf c X A`: the configuration `X` is a labelled copy of the finite set `A` in which
all squared distances are multiplied by `c` (so `X` is the image of `A` under a labelling, an
isometry and a scaling of ratio `√c`; see `IsFrameOf.exists_isometry`). -/
def IsFrameOf {n : ℕ} (c : ℝ) (X : Fin n → ℝ × ℝ) (A : Finset Plane) : Prop :=
  ∃ e : Fin n → Plane, Function.Injective e ∧ Finset.univ.image e = A ∧
    ∀ i j, distSq (X i) (X j) = c * dist (e i) (e j) ^ 2

/-- `X'` has the distance matrix of `X` up to a relabelling `π` — equivalently
(`exists_isometryEquiv_of_distSq_eq`) `X'` is the image of `X` under a relabelling and a planar
isometry. -/
def GridEquiv {n : ℕ} (X X' : Fin n → ℝ × ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i j, distSq (X' i) (X' j) = distSq (X (π i)) (X (π j))

theorem GridEquiv.refl {n : ℕ} (X : Fin n → ℝ × ℝ) : GridEquiv X X :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem GridEquiv.trans {n : ℕ} {X X' X'' : Fin n → ℝ × ℝ} (h : GridEquiv X X')
    (h' : GridEquiv X' X'') : GridEquiv X X'' := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨π', hπ'⟩ := h'
  exact ⟨π'.trans π, fun i j => by rw [hπ', hπ]; rfl⟩

theorem IsFrameOf.of_gridEquiv {n : ℕ} {c : ℝ} {X X' : Fin n → ℝ × ℝ} {A : Finset Plane}
    (h : IsFrameOf c X A) (hg : GridEquiv X X') : IsFrameOf c X' A := by
  obtain ⟨e, heinj, heimg, hed⟩ := h
  obtain ⟨π, hπ⟩ := hg
  refine ⟨e ∘ π, heinj.comp π.injective, ?_, fun i j => by rw [hπ, hed]; rfl⟩
  rw [← heimg]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨π i, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨π.symm j, by rw [Equiv.apply_symm_apply]⟩

/-- "Isometry + scaling + labelling": a frame of `A` with scale `c > 0` is, index by index, the
image of a labelling `e` of `A` under a planar isometry `φ` followed by the scaling of ratio
`√c`. -/
theorem IsFrameOf.exists_isometry {n : ℕ} {c : ℝ} (hc : 0 < c) {X : Fin n → ℝ × ℝ}
    {A : Finset Plane} (h : IsFrameOf c X A) :
    ∃ (e : Fin n → Plane) (φ : Plane ≃ᵢ Plane), Function.Injective e ∧
      Finset.univ.image e = A ∧
      ∀ i, toPlane (X i) = toPlane (smulPt (Real.sqrt c) (ofPlane (φ (e i)))) := by
  obtain ⟨e, heinj, heimg, hed⟩ := h
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_of_dist_eq e
    (fun i => toPlane (smulPt (1 / Real.sqrt c) (X i))) (fun i j => by
      refine eq_of_sq_eq_sq_nonneg dist_nonneg dist_nonneg ?_
      rw [dist_toPlane_sq, distSq_smulPt, hed, div_pow, hsc2]
      field_simp)
  refine ⟨e, φ, heinj, heimg, fun i => ?_⟩
  rw [hφ i, ofPlane_toPlane]
  congr 1
  unfold smulPt
  ext <;> field_simp

/-! ### Normalization (Lock 1) -/

/-- In a nonempty labelled family some pair realizes the diameter of the image. -/
theorem exists_dist_eq_diam_image {n : ℕ} (e : Fin (n + 1) → Plane) :
    ∃ i j, dist (e i) (e j) =
      Metric.diam ((Finset.univ.image e : Finset Plane) : Set Plane) := by
  have hne : (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty :=
    ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_mem_eq_sup' hne
    (fun p : Fin (n + 1) × Fin (n + 1) => dist (e p.1) (e p.2))
  refine ⟨i, j, le_antisymm (dist_le_diam_image e i j) ?_⟩
  refine diam_image_le dist_nonneg fun a b => ?_
  exact (Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) => dist (e p.1) (e p.2))
    (Finset.mem_univ (a, b))).trans hmax.le

/-- A permutation of `Fin (k + 2)` sending `0 ↦ i0` and `1 ↦ j0`. -/
theorem exists_perm_zero_one {k : ℕ} {i0 j0 : Fin (k + 2)} (hij : i0 ≠ j0) :
    ∃ σ : Equiv.Perm (Fin (k + 2)), σ 0 = i0 ∧ σ 1 = j0 := by
  refine ⟨(Equiv.swap 1 ((Equiv.swap 0 i0).symm j0)).trans (Equiv.swap 0 i0), ?_, ?_⟩
  · have hne : (0 : Fin (k + 2)) ≠ (Equiv.swap 0 i0).symm j0 := by
      intro h
      have h2 := congrArg (Equiv.swap 0 i0) h
      rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h2
      exact hij h2
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (zero_ne_one_fin k) hne,
      Equiv.swap_apply_left]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- **Normalization** (paper Lock 1, eq. (box-bounds)). Every minimiser `A` of size `k + 2` has
a frame `X` anchored at `X 0 = (0, 0)`, `X 1 = (U, 0)` (the images of a diameter pair), with
squared-distance scale `s* = U² / D(n)²`; all pairs of `X` satisfy `s* ≤ ‖X_i - X_j‖² ≤ U²`. -/
theorem exists_normalized_frame {k : ℕ} {U : Int} (hU : 0 < U) {A : Finset Plane}
    (hA : IsMinimiser (k + 2) A) :
    ∃ X : Fin (k + 2) → ℝ × ℝ,
      IsFrameOf ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X A ∧
        Admissible U ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X := by
  classical
  have hD1 := one_le_minDiam k
  set D : ℝ := minDiam (k + 2) with hDdef
  have hD : 0 < D := by linarith
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  obtain ⟨hcard, hsep⟩ := hA.1
  have hsep' := (isSeparated'_one_iff_dist _).mp hsep
  -- an arbitrary labelling
  let eq0 : A ≃ Fin (k + 2) := Finset.equivFinOfCardEq hcard
  let e0 : Fin (k + 2) → Plane := fun i => ((eq0.symm i : A) : Plane)
  have he0inj : Function.Injective e0 := Subtype.val_injective.comp eq0.symm.injective
  have he0img : Finset.univ.image e0 = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (eq0.symm i).2
    · intro hx; exact ⟨eq0 ⟨x, hx⟩, by simp [e0]⟩
  -- a diameter pair
  obtain ⟨i0, j0, hij⟩ := exists_dist_eq_diam_image e0
  rw [he0img, hA.diam_eq] at hij
  have hij_ne : i0 ≠ j0 := by
    rintro rfl
    rw [dist_self] at hij
    linarith
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hij_ne
  let e : Fin (k + 2) → Plane := e0 ∘ σ
  have heinj : Function.Injective e := he0inj.comp σ.injective
  have heimg : Finset.univ.image e = A := by
    rw [← he0img]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, e, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, by rw [Equiv.apply_symm_apply]⟩
  have he01 : dist (e 0) (e 1) = D := by
    show dist (e0 (σ 0)) (e0 (σ 1)) = D
    rw [hσ0, hσ1]; exact hij
  have hsepe : ∀ i j, i ≠ j → 1 ≤ dist (e i) (e j) := by
    intro i j hne
    have hmem : ∀ m, e m ∈ (A : Set Plane) := fun m => by
      rw [← heimg]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ m))
    exact hsep' (hmem i) (hmem j) (heinj.ne hne)
  have hdiame : ∀ i j, dist (e i) (e j) ≤ D := by
    intro i j
    have := dist_le_diam_image e i j
    rwa [heimg, hA.diam_eq] at this
  -- the rigid motion and the scaling
  have hpos : 0 < distSq (ofPlane (e 0)) (ofPlane (e 1)) := by
    rw [← dist_sq_eq_distSq_ofPlane, he01]; positivity
  obtain ⟨F, G, -, hF, hF0, hF1⟩ := exists_normalizing_map (ofPlane (e 0)) (ofPlane (e 1)) hpos
  have hsqrt : Real.sqrt (distSq (ofPlane (e 0)) (ofPlane (e 1))) = D := by
    rw [← dist_sq_eq_distSq_ofPlane, he01, Real.sqrt_sq hD.le]
  rw [hsqrt] at hF1
  let X : Fin (k + 2) → ℝ × ℝ := fun i => smulPt ((U : ℝ) / D) (F (ofPlane (e i)))
  have hXd : ∀ i j, distSq (X i) (X j) = (U : ℝ) ^ 2 / D ^ 2 * dist (e i) (e j) ^ 2 := by
    intro i j
    show distSq (smulPt ((U : ℝ) / D) (F (ofPlane (e i))))
      (smulPt ((U : ℝ) / D) (F (ofPlane (e j)))) = _
    rw [distSq_smulPt, hF, ← dist_sq_eq_distSq_ofPlane, div_pow]
  have hc : 0 < (U : ℝ) ^ 2 / D ^ 2 := by positivity
  refine ⟨X, ⟨e, heinj, heimg, hXd⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · show smulPt ((U : ℝ) / D) (F (ofPlane (e 0))) = (0, 0)
    rw [hF0]; simp [smulPt]
  · show smulPt ((U : ℝ) / D) (F (ofPlane (e 1))) = ((U : ℝ), 0)
    rw [hF1]
    unfold smulPt
    ext
    · show (U : ℝ) / D * D = (U : ℝ)
      field_simp
    · show (U : ℝ) / D * 0 = 0
      ring
  · intro i j hne
    rw [hXd]
    have h1 := hsepe i j hne
    have h2 : (1 : ℝ) ≤ dist (e i) (e j) ^ 2 := by nlinarith
    nlinarith
  · intro i j
    rw [hXd, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 := hdiame i j
    have h0 := dist_nonneg (x := e i) (y := e j)
    have h2 : dist (e i) (e j) ^ 2 ≤ D ^ 2 := by nlinarith
    nlinarith [sq_nonneg (U : ℝ)]

/-! ### `V₄` transport (Lock 2) -/

/-- An anchored configuration with the distance matrix of an admissible one (up to
relabelling) is admissible with the same scale. -/
theorem Admissible.of_gridEquiv {k : ℕ} {U : Int} {s : ℝ} {X X' : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) (hg : GridEquiv X X') (h0 : X' 0 = (0, 0))
    (h1 : X' 1 = ((U : ℝ), 0)) : Admissible U s X' := by
  obtain ⟨π, hπ⟩ := hg
  exact ⟨h0, h1, fun i j hij => by rw [hπ]; exact h.lower _ _ (π.injective.ne hij),
    fun i j => by rw [hπ]; exact h.upper _ _⟩

/-- `σ_x`: reflection `x ↦ U - x` together with the swap of the two anchor labels. -/
def flipX {k : ℕ} (U : Int) (X : Fin (k + 2) → ℝ × ℝ) : Fin (k + 2) → ℝ × ℝ :=
  fun i => ((U : ℝ) - (X (Equiv.swap 0 1 i)).1, (X (Equiv.swap 0 1 i)).2)

/-- `σ_y`: reflection `y ↦ -y`. -/
def flipY {k : ℕ} (X : Fin (k + 2) → ℝ × ℝ) : Fin (k + 2) → ℝ × ℝ :=
  fun i => ((X i).1, -(X i).2)

theorem gridEquiv_flipX {k : ℕ} (U : Int) (X : Fin (k + 2) → ℝ × ℝ) :
    GridEquiv X (flipX U X) :=
  ⟨Equiv.swap 0 1, fun i j => by simp only [flipX, distSq]; ring⟩

theorem gridEquiv_flipY {k : ℕ} (X : Fin (k + 2) → ℝ × ℝ) : GridEquiv X (flipY X) :=
  ⟨Equiv.refl _, fun i j => by simp only [flipY, distSq, Equiv.refl_apply]; ring⟩

theorem gridEquiv_relabel {n : ℕ} (X : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n)) :
    GridEquiv X (X ∘ π) :=
  ⟨π, fun _ _ => rfl⟩

/-- `V₄` transport, `σ_x`: admissibility is preserved by `x ↦ U - x` with anchor swap. -/
theorem Admissible.flipX {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) : Admissible U s (flipX U X) := by
  refine h.of_gridEquiv (gridEquiv_flipX U X) ?_ ?_
  · simp [N101213Core.flipX, h.anchor1]
  · simp [N101213Core.flipX, h.anchor0]

/-- `V₄` transport, `σ_y`: admissibility is preserved by `y ↦ -y`. -/
theorem Admissible.flipY {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) : Admissible U s (flipY X) := by
  refine h.of_gridEquiv (gridEquiv_flipY X) ?_ ?_
  · simp [N101213Core.flipY, h.anchor0]
  · simp [N101213Core.flipY, h.anchor1]

/-- Relabelling of the free points (any permutation fixing the anchors `0`, `1`) preserves
admissibility. -/
theorem Admissible.relabel {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) (π : Equiv.Perm (Fin (k + 2))) (h0 : π 0 = 0) (h1 : π 1 = 1) :
    Admissible U s (X ∘ π) := by
  refine h.of_gridEquiv (gridEquiv_relabel X π) ?_ ?_
  · show X (π 0) = _; rw [h0]; exact h.anchor0
  · show X (π 1) = _; rw [h1]; exact h.anchor1

/-- The image of a box under `x ↦ U - x`. -/
def IntBox.flipX (U : Int) (b : IntBox) : IntBox := ⟨U - b.xHi, U - b.xLo, b.yLo, b.yHi⟩

/-- The image of a box under `y ↦ -y`. -/
def IntBox.flipY (b : IntBox) : IntBox := ⟨b.xLo, b.xHi, -b.yHi, -b.yLo⟩

theorem inBoxes_flipX {k : ℕ} {U : Int} {B : Fin (k + 2) → IntBox} {X : Fin (k + 2) → ℝ × ℝ}
    (h : InBoxes B X) :
    InBoxes (fun i => (B (Equiv.swap 0 1 i)).flipX U) (N101213Core.flipX U X) := by
  intro i
  have hi := h (Equiv.swap 0 1 i)
  unfold InBox IntBox.flipX N101213Core.flipX
  push_cast
  exact ⟨by linarith [hi.2.1], by linarith [hi.1], hi.2.2.1, hi.2.2.2⟩

theorem inBoxes_flipY {k : ℕ} {B : Fin (k + 2) → IntBox} {X : Fin (k + 2) → ℝ × ℝ}
    (h : InBoxes B X) : InBoxes (fun i => (B i).flipY) (N101213Core.flipY X) := by
  intro i
  have hi := h i
  unfold InBox IntBox.flipY N101213Core.flipY
  push_cast
  exact ⟨hi.1, hi.2.1, by linarith [hi.2.2.2], by linarith [hi.2.2.1]⟩

theorem inBoxes_relabel {n : ℕ} {B : Fin n → IntBox} {X : Fin n → ℝ × ℝ} (h : InBoxes B X)
    (π : Equiv.Perm (Fin n)) : InBoxes (B ∘ π) (X ∘ π) :=
  fun i => h (π i)

/-! ### Lemma `cone`: a minimiser with more rattlers -/

/-- **Lemma `cone`** (scale-free anchor active-cone pruning), minimiser form. Let `A` be a
minimiser of size `k + 2` and `X` a normalized frame of `A` (scale `s* = U² / D(n)²`). If `X`
is `ConeImprovable`, there is a minimiser `A'` with `z₀(A') > z₀(A)`.

Proof idea (paper): move the anchor `a` to `p = X_a + ε h`; all pairs at `a` become strictly
inactive, all other pairs are unchanged; the new set is unit-separated with diameter
`≤ D(n)`, hence a minimiser of diameter exactly `D(n)` (so the moved anchor was *not* the only
diameter pair); the moved point is a new rattler and no old rattler is lost. -/
theorem cone_step {k : ℕ} {U : Int} (hU : 0 < U) {A : Finset Plane}
    (hA : IsMinimiser (k + 2) A) {X : Fin (k + 2) → ℝ × ℝ}
    (hfr : IsFrameOf ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X A)
    (hX : Admissible U ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X)
    (hcone : ConeImprovable U ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X) :
    ∃ A', IsMinimiser (k + 2) A' ∧ z0 A < z0 A' := by
  classical
  have hD1 := one_le_minDiam k
  have hAdiam := hA.diam_eq
  set D : ℝ := minDiam (k + 2) with hDdef
  have hD : 0 < D := by linarith
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  set c : ℝ := (U : ℝ) ^ 2 / D ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hcD : c * D ^ 2 = (U : ℝ) ^ 2 := by rw [hcdef]; field_simp
  obtain ⟨e, heinj, heimg, hed⟩ := hfr
  obtain ⟨a, ha, p, hp⟩ := cone_perturb hX hcone
  subst heimg
  have hAsep : ∀ i j, i ≠ j → 1 ≤ dist (e i) (e j) := by
    intro i j hne
    exact (isSeparated'_one_iff_dist _).mp hA.1.2
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ i)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ j))) (heinj.ne hne)
  have hAle : ∀ i j, dist (e i) (e j) ≤ D := by
    intro i j; rw [← hAdiam]; exact dist_le_diam_image e i j
  -- the perturbed frame and its planar copy
  let X' : Fin (k + 2) → ℝ × ℝ := Function.update X a p
  have hX'a : X' a = p := Function.update_self a p X
  have hX'ne : ∀ j, j ≠ a → X' j = X j := fun j hj => Function.update_of_ne hj p X
  let e' : Fin (k + 2) → Plane := fun i => toPlane (smulPt (D / (U : ℝ)) (X' i))
  have hd' : ∀ i j, dist (e' i) (e' j) ^ 2 = distSq (X' i) (X' j) / c := by
    intro i j
    show dist (toPlane (smulPt (D / (U : ℝ)) (X' i))) (toPlane (smulPt (D / (U : ℝ)) (X' j))) ^ 2
      = _
    rw [dist_toPlane_sq, distSq_smulPt, hcdef]
    field_simp
  have hsame : ∀ i j, i ≠ a → j ≠ a → dist (e' i) (e' j) = dist (e i) (e j) := by
    intro i j hi hj
    refine eq_of_sq_eq_sq_nonneg dist_nonneg dist_nonneg ?_
    rw [hd', hX'ne i hi, hX'ne j hj, hed]
    field_simp
  have hnear : ∀ j, j ≠ a → 1 < dist (e' a) (e' j) ∧ dist (e' a) (e' j) < D := by
    intro j hj
    have h1 := hd' a j
    rw [hX'a, hX'ne j hj] at h1
    obtain ⟨hlo, hhi⟩ := hp j hj
    have hsq1 : 1 < dist (e' a) (e' j) ^ 2 := by
      rw [h1, lt_div_iff₀ hc]; linarith
    have hsq2 : dist (e' a) (e' j) ^ 2 < D ^ 2 := by
      rw [h1, div_lt_iff₀ hc]; linarith
    have hnn := dist_nonneg (x := e' a) (y := e' j)
    constructor
    · by_contra hle
      push Not at hle
      nlinarith
    · by_contra hle
      push Not at hle
      nlinarith
  have he'sep : ∀ i j, i ≠ j → 1 ≤ dist (e' i) (e' j) := by
    intro i j hne
    by_cases hi : i = a
    · subst hi; exact (hnear j (Ne.symm hne)).1.le
    · by_cases hj : j = a
      · subst hj; rw [dist_comm]; exact (hnear i hi).1.le
      · rw [hsame i j hi hj]; exact hAsep i j hne
  have he'le : ∀ i j, dist (e' i) (e' j) ≤ D := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [dist_self]; exact hD.le
    · by_cases hi : i = a
      · subst hi; exact (hnear j (Ne.symm hij)).2.le
      · by_cases hj : j = a
        · subst hj; rw [dist_comm]; exact (hnear i hi).2.le
        · rw [hsame i j hi hj]; exact hAle i j
  obtain ⟨he'inj, hA'mem⟩ := mem_separatedSets_image he'sep
  have hA'le : Metric.diam ((Finset.univ.image e' : Finset Plane) : Set Plane) ≤ D :=
    diam_image_le hD.le he'le
  have hA'diam : Metric.diam ((Finset.univ.image e' : Finset Plane) : Set Plane) = D :=
    le_antisymm hA'le (minDiam_le_of_mem hA'mem)
  have hA'min : IsMinimiser (k + 2) (Finset.univ.image e') :=
    isMinimiser_iff_diam_eq.mpr ⟨hA'mem, hA'diam⟩
  -- the moved anchor had a diameter partner in `A`
  obtain ⟨b', hb'ne, hb'd⟩ : ∃ b', b' ≠ a ∧ dist (e a) (e b') = D := by
    have hd01 : dist (e 0) (e 1) = D := by
      have h01 := hX.distSq_anchors
      have h2 : c * dist (e 0) (e 1) ^ 2 = c * D ^ 2 := by rw [← hed, h01, hcD]
      exact eq_of_sq_eq_sq_nonneg dist_nonneg hD.le (mul_left_cancel₀ hc.ne' h2)
    rcases ha with rfl | rfl
    · exact ⟨1, (zero_ne_one_fin k).symm, hd01⟩
    · exact ⟨0, zero_ne_one_fin k, by rw [dist_comm]; exact hd01⟩
  refine ⟨Finset.univ.image e', hA'min, ?_⟩
  rw [z0_image_univ e heinj, z0_image_univ e' he'inj, hAdiam, hA'diam]
  refine Finset.card_lt_card ?_
  have hsub : (Finset.univ.filter fun i : Fin (k + 2) => ∀ j, j ≠ i →
        dist (e i) (e j) ≠ 1 ∧ dist (e i) (e j) ≠ D) ⊆
      (Finset.univ.filter fun i : Fin (k + 2) => ∀ j, j ≠ i →
        dist (e' i) (e' j) ≠ 1 ∧ dist (e' i) (e' j) ≠ D) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hia : i ≠ a := by
      rintro rfl
      exact (hi b' hb'ne).2 hb'd
    intro j hj
    by_cases hja : j = a
    · subst hja
      rw [dist_comm]
      exact ⟨(hnear i hia).1.ne', (hnear i hia).2.ne⟩
    · rw [hsame i j hia hja]; exact hi j hj
  refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨a, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    exact ⟨(hnear j hj).1.ne', (hnear j hj).2.ne⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    exact ⟨b', hb'ne, fun h => h.2 hb'd⟩

/-! ### Frame identification (`"L"` outcome) -/

/-- The finite planar set of a labelled candidate configuration. -/
noncomputable def candidateSet {n : ℕ} (S : Fin n → ℝ × ℝ) : Finset Plane :=
  Finset.univ.image fun i => toPlane (S i)

/-- `FrameIdentified U z S s X` (the conclusion of Lemma 3.1(b)): the scale is recovered,
`s = U² / z`, and `X` is, up to a bijective relabelling `τ`, the candidate `S` with squared
distances scaled by `U² / z`. -/
def FrameIdentified {k : ℕ} (U : Int) (z : ℝ) (S : Fin (k + 2) → ℝ × ℝ) (s : ℝ)
    (X : Fin (k + 2) → ℝ × ℝ) : Prop :=
  s = (U : ℝ) ^ 2 / z ∧ ∃ τ : Fin (k + 2) → Fin (k + 2), Function.Bijective τ ∧
    ∀ i j, distSq (X i) (X j) = (U : ℝ) ^ 2 / z * distSq (S (τ i)) (S (τ j))

theorem FrameIdentified.of_gridEquiv {k : ℕ} {U : Int} {z s : ℝ} {S X X' : Fin (k + 2) → ℝ × ℝ}
    (h : FrameIdentified U z S s X) (hg : GridEquiv X X') : FrameIdentified U z S s X' := by
  obtain ⟨hs, τ, hτ, hd⟩ := h
  obtain ⟨π, hπ⟩ := hg
  exact ⟨hs, τ ∘ π, hτ.comp π.bijective, fun i j => by rw [hπ, hd]; rfl⟩

/-- An `"L"` outcome on a normalized frame of a minimiser `A` gives `D(n)² = z` and
`A ≅ S*`. -/
theorem frame_step {k : ℕ} {U : Int} (hU : 0 < U) {z : ℝ} (hz : 0 < z)
    {S : Fin (k + 2) → ℝ × ℝ} {A : Finset Plane} {X : Fin (k + 2) → ℝ × ℝ}
    (hfr : IsFrameOf ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X A)
    (hid : FrameIdentified U z S ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X) :
    minDiam (k + 2) ^ 2 = z ∧ Congruent A (candidateSet S) := by
  have hD1 := one_le_minDiam k
  set D : ℝ := minDiam (k + 2) with hDdef
  have hD : 0 < D := by linarith
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  obtain ⟨hs, τ, hτ, hXd⟩ := hid
  have hDz : D ^ 2 = z := by
    have hU2 : (U : ℝ) ^ 2 ≠ 0 := by positivity
    have hD2 : D ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hD2 hz.ne'] at hs
    exact (mul_left_cancel₀ hU2 hs).symm
  refine ⟨hDz, ?_⟩
  obtain ⟨e, heinj, heimg, hed⟩ := hfr
  have hc : 0 < (U : ℝ) ^ 2 / z := by positivity
  have hdist : ∀ i j, dist (e i) (e j) = dist (toPlane (S (τ i))) (toPlane (S (τ j))) := by
    intro i j
    refine eq_of_sq_eq_sq_nonneg dist_nonneg dist_nonneg ?_
    rw [dist_toPlane_sq]
    have h1 := hed i j
    rw [hXd, hDz] at h1
    exact (mul_left_cancel₀ hc.ne' h1).symm
  have hcong := congruent_image_of_dist_eq e (fun i => toPlane (S (τ i))) hdist
  rw [heimg] at hcong
  have himg : Finset.univ.image (fun i => toPlane (S (τ i))) = candidateSet S := by
    unfold candidateSet
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨τ i, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := hτ.2 j
      exact ⟨i, rfl⟩
  rwa [himg] at hcong

/-! ### Certified boxes: the certificate-facing interface -/

/-- `BoxClosed U z S B`: every admissible configuration in the box `B` whose scale satisfies
`U² / z ≤ s` is `ConeImprovable` (a `"C"` outcome) or `FrameIdentified` (an `"L"` outcome).
Empty boxes (interval leaves `0`, Farkas leaves `"F"`) are closed vacuously. -/
def BoxClosed {k : ℕ} (U : Int) (z : ℝ) (S : Fin (k + 2) → ℝ × ℝ) (B : Fin (k + 2) → IntBox) :
    Prop :=
  ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X → InBoxes B X →
    ConeImprovable U s X ∨ FrameIdentified U z S s X

section Leaves

variable {k : ℕ} {U : Int} {z : ℝ} {S : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}

/-- A box containing no admissible configuration is closed. -/
theorem boxClosed_of_empty
    (h : ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      InBoxes B X → False) : BoxClosed U z S B :=
  fun s X hs hX hB => (h s X hs hX hB).elim

/-- A box all of whose admissible configurations lie in a closed box is closed
(monotonicity; this is the form in which outward FBBT contraction is used). -/
theorem BoxClosed.of_imp {B' : Fin (k + 2) → IntBox} (hB' : BoxClosed U z S B')
    (h : ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      InBoxes B X → InBoxes B' X) : BoxClosed U z S B :=
  fun s X hs hX hB => hB' s X hs hX (h s X hs hX hB)

/-- Interval leaf `0`, gap form. -/
theorem boxClosed_interval_gap (i j : Fin (k + 2)) (h : U ^ 2 < gapSq (B i) (B j)) :
    BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ _ hX hB => interval_leaf_gap hX hB i j h

/-- Interval leaf `0`, reach form (integer cutoff `L ≤ U² / z`). -/
theorem boxClosed_interval_reach {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z)
    {i j : Fin (k + 2)} (hij : i ≠ j) (h : reachSq (B i) (B j) < L) : BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ hs hX hB => interval_leaf_reach hX (hL.trans hs) hB i j hij h

/-- Interval leaf `0`, empty `x`-interval. -/
theorem boxClosed_empty_x (i : Fin (k + 2)) (h : (B i).xHi < (B i).xLo) : BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ _ _ hB => interval_leaf_empty_x hB i h

/-- Interval leaf `0`, empty `y`-interval. -/
theorem boxClosed_empty_y (i : Fin (k + 2)) (h : (B i).yHi < (B i).yLo) : BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ _ _ hB => interval_leaf_empty_y hB i h

/-- Farkas leaf `"F"`. -/
theorem boxClosed_farkas {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z)
    {es : List (FarkasEntry (k + 2))} (hchk : farkasCheck L (U ^ 2) B es = true) :
    BoxClosed U z S B :=
  boxClosed_of_empty fun _ _ hs hX hB => farkas_leaf hX (hL.trans hs) hB hchk

/-- Cone leaf `"C"` with the box-only candidate rule. -/
theorem boxClosed_cone {a : Fin (k + 2)} {hx hy : Int}
    (hchk : coneCheck U B a hx hy = true) : BoxClosed U z S B :=
  fun _ _ _ hX hB => Or.inl (coneCheck_sound hX hB hchk)

/-- Local leaf `"L"`: the frame certificate `F` passes Lemma 3.1, `q*` is the exact normalized
frame of the candidate `S` (`‖q*_v - q*_w‖² = ‖S_v - S_w‖² / z`, anchors at `(0, 0)`, `(1, 0)`,
unit edges at squared length `1 / z`, diameter edges at squared length `1`), and the local-leaf
containment check passes on `B`. -/
theorem boxClosed_local (hz : 0 < z) (F : Frame31 (k + 2)) (hF : F.check = true)
    {qs : Fin (k + 2) → ℝ × ℝ} (hQ : ∀ m, InQBox (F.Q m) (qs m))
    (hqa : qs F.a = (0, 0)) (hqb : qs F.b = (1, 0))
    (hunit : ∀ e ∈ F.edges, e.diam = false → distSq (qs e.i) (qs e.j) = 1 / z)
    (hdiam : ∀ e ∈ F.edges, e.diam = true → distSq (qs e.i) (qs e.j) = 1)
    (hframe : ∀ v w, distSq (qs v) (qs w) = distSq (S v) (S w) / z)
    {sx sy : Bool} {τ : Fin (k + 2) → Fin (k + 2)} (hchk : localCheck F U B sx sy τ = true) :
    BoxClosed U z S B := by
  intro s X hs hX hB
  have hs' : (U : ℝ) ^ 2 * (1 / z) ≤ s := by rwa [mul_one_div]
  obtain ⟨hscale, hτ, -, hd⟩ :=
    local_leaf_sound F hF hQ hqa hqb (one_div_pos.mpr hz) hunit hdiam hX hs' hB hchk
  refine Or.inr ⟨by rw [hscale, mul_one_div], τ, hτ, fun i j => ?_⟩
  rw [hd, hframe]
  ring

/-- Closed split along `x`: if both children are closed, so is the parent. -/
theorem boxClosed_split_x (i : Fin (k + 2)) (cut : Int)
    (hl : BoxClosed U z S (Function.update B i { B i with xHi := cut }))
    (hr : BoxClosed U z S (Function.update B i { B i with xLo := cut })) : BoxClosed U z S B := by
  intro s X hs hX hB
  rcases inBoxes_split_x hB i cut with h | h
  · exact hl s X hs hX h
  · exact hr s X hs hX h

/-- Closed split along `y`. -/
theorem boxClosed_split_y (i : Fin (k + 2)) (cut : Int)
    (hl : BoxClosed U z S (Function.update B i { B i with yHi := cut }))
    (hr : BoxClosed U z S (Function.update B i { B i with yLo := cut })) : BoxClosed U z S B := by
  intro s X hs hX hB
  rcases inBoxes_split_y hB i cut with h | h
  · exact hl s X hs hX h
  · exact hr s X hs hX h

/-- FBBT step on the `x`-axis: if the narrowed box is closed, so is the original. -/
theorem boxClosed_narrowX {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z) {i j : Fin (k + 2)}
    (hij : i ≠ j) {up lk : Option Int}
    (hup : ∀ u, up = some u → 0 ≤ u ∧
      U ^ 2 - gap1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi *
        gap1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi *
        reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi)
    (h : BoxClosed U z S (Function.update B i (narrowX (B i) (B j) up lk))) :
    BoxClosed U z S B :=
  h.of_imp fun _ _ hs hX hB => fbbt_stepX_sound hX (hL.trans hs) hB hij hup hlk

/-- FBBT step on the `y`-axis. -/
theorem boxClosed_narrowY {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z) {i j : Fin (k + 2)}
    (hij : i ≠ j) {up lk : Option Int}
    (hup : ∀ u, up = some u → 0 ≤ u ∧
      U ^ 2 - gap1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi *
        gap1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi *
        reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi)
    (h : BoxClosed U z S (Function.update B i (narrowY (B i) (B j) up lk))) :
    BoxClosed U z S B :=
  h.of_imp fun _ _ hs hX hB => fbbt_stepY_sound hX (hL.trans hs) hB hij hup hlk

end Leaves

/-! ### The closing theorem -/

/-- The candidate set of a labelled configuration with pairwise squared distances in `[1, z]`
is a unit-separated set of diameter `≤ √z`. -/
theorem candidateSet_mem {n : ℕ} {S : Fin n → ℝ × ℝ} {z : ℝ}
    (hS1 : ∀ i j, i ≠ j → 1 ≤ distSq (S i) (S j)) (hS2 : ∀ i j, distSq (S i) (S j) ≤ z) :
    Function.Injective (fun i => toPlane (S i)) ∧ candidateSet S ∈ separatedSets n ∧
      Metric.diam (candidateSet S : Set Plane) ≤ Real.sqrt z := by
  have hsep : ∀ i j, i ≠ j → 1 ≤ dist (toPlane (S i)) (toPlane (S j)) := by
    intro i j hij
    rw [dist_toPlane]
    exact (Real.le_sqrt' zero_lt_one).mpr (by simpa using hS1 i j hij)
  obtain ⟨hinj, hmem⟩ := mem_separatedSets_image hsep
  refine ⟨hinj, hmem, diam_image_le (Real.sqrt_nonneg z) fun i j => ?_⟩
  rw [dist_toPlane]
  exact Real.sqrt_le_sqrt (hS2 i j)

/-- **Zero-rattler global soundness synthesis** (paper Theorem `global-soundness`), generic in
`n = k + 2`, in its abstract form.

Hypotheses:

* an explicit labelled candidate `S` with all pairwise squared distances in `[1, z]`
  (so `candidateSet S ∈ separatedSets n` and `diam ≤ √z`), in which every vertex has an active
  edge — a partner at squared distance exactly `1` or exactly `z` (`z₀(S*) = 0`);
* a cover: every admissible normalized configuration `X` with scale `s ≥ U² / z` is
  `GridEquiv` (relabelling and planar isometry, e.g. a `V₄` image with sorted free points) to
  an admissible configuration `X'` that is `ConeImprovable` or `FrameIdentified`.

Conclusion: `D(n) = √z`, the candidate is a minimiser, every minimiser is congruent to it, and
`h n = 1`. -/
theorem global_soundness {k : ℕ} {U : Int} (hU : 0 < U) {z : ℝ} (hz : 0 < z)
    (S : Fin (k + 2) → ℝ × ℝ)
    (hS1 : ∀ i j, i ≠ j → 1 ≤ distSq (S i) (S j))
    (hS2 : ∀ i j, distSq (S i) (S j) ≤ z)
    (hSact : ∀ i, ∃ j, j ≠ i ∧ (distSq (S i) (S j) = 1 ∨ distSq (S i) (S j) = z))
    (hcover : ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      ∃ X', GridEquiv X X' ∧ Admissible U s X' ∧
        (ConeImprovable U s X' ∨ FrameIdentified U z S s X')) :
    minDiam (k + 2) = Real.sqrt z ∧ IsMinimiser (k + 2) (candidateSet S) ∧
      (∀ A, IsMinimiser (k + 2) A → Congruent A (candidateSet S)) ∧ h (k + 2) = 1 := by
  classical
  have hD1 := one_le_minDiam k
  obtain ⟨hSinj, hSmem, hSdiam⟩ := candidateSet_mem hS1 hS2
  have hDle : minDiam (k + 2) ≤ Real.sqrt z := (minDiam_le_of_mem hSmem).trans hSdiam
  have hD : 0 < minDiam (k + 2) := by linarith
  have hD2le : minDiam (k + 2) ^ 2 ≤ z := by
    have := pow_le_pow_left₀ hD.le hDle 2
    rwa [Real.sq_sqrt hz.le] at this
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hcz : (U : ℝ) ^ 2 / z ≤ (U : ℝ) ^ 2 / minDiam (k + 2) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hD2le
  -- the dichotomy at every minimiser
  have key : ∀ A, IsMinimiser (k + 2) A →
      (∃ A', IsMinimiser (k + 2) A' ∧ z0 A < z0 A') ∨
        (minDiam (k + 2) ^ 2 = z ∧ Congruent A (candidateSet S)) := by
    intro A hA
    obtain ⟨X, hfr, hX⟩ := exists_normalized_frame hU hA
    obtain ⟨X', hge, hX', hout⟩ := hcover _ X hcz hX
    have hfr' := hfr.of_gridEquiv hge
    rcases hout with hcone | hid
    · exact Or.inl (cone_step hU hA hfr' hX' hcone)
    · exact Or.inr (frame_step hU hz hfr' hid)
  -- a minimiser with the maximal rattler count lands in an `"L"` leaf
  obtain ⟨Am, hAm, hmax⟩ := exists_max_z0 (k + 2)
  have hAmL : minDiam (k + 2) ^ 2 = z ∧ Congruent Am (candidateSet S) := by
    rcases key Am hAm with ⟨A', hA', hlt⟩ | h
    · exact absurd (hmax A' hA') (not_le.mpr hlt)
    · exact h
  have hDeq : minDiam (k + 2) = Real.sqrt z := by
    rw [← hAmL.1, Real.sqrt_sq hD.le]
  have hSdiamEq : Metric.diam (candidateSet S : Set Plane) = minDiam (k + 2) :=
    le_antisymm (hSdiam.trans hDeq.ge) (minDiam_le_of_mem hSmem)
  have hSmin : IsMinimiser (k + 2) (candidateSet S) :=
    isMinimiser_iff_diam_eq.mpr ⟨hSmem, hSdiamEq⟩
  -- the candidate has no rattler
  have hz0S : z0 (candidateSet S) = 0 := by
    unfold candidateSet
    rw [z0_image_univ _ hSinj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    obtain ⟨j, hji, hact⟩ := hSact i
    have h1 := hi j hji
    rw [dist_toPlane] at h1
    rcases hact with h | h
    · exact h1.1 (by rw [h, Real.sqrt_one])
    · refine h1.2 ?_
      have : Metric.diam ((Finset.univ.image fun i => toPlane (S i) : Finset Plane) : Set Plane) =
          Real.sqrt z := hSdiamEq.trans hDeq
      rw [h, this]
  have hz0all : ∀ A, IsMinimiser (k + 2) A → z0 A = 0 := by
    intro A hA
    have h1 := hmax A hA
    rw [z0_eq_of_congruent hAmL.2, hz0S] at h1
    exact Nat.le_zero.mp h1
  -- every minimiser lands in an `"L"` leaf
  have hall : ∀ A, IsMinimiser (k + 2) A → Congruent A (candidateSet S) := by
    intro A hA
    rcases key A hA with ⟨A', hA', hlt⟩ | h
    · rw [hz0all A' hA'] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    · exact h.2
  refine ⟨hDeq, hSmin, hall, le_antisymm ?_ (one_le_h (k + 2))⟩
  unfold h
  refine iSup₂_le fun T hT => ?_
  have hcard : T.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hA B hB => ?_
    by_contra hne
    exact hT.2 A hA B hB hne
      (congruent_trans (hall A (hT.1 A hA)) (congruent_symm (hall B (hT.1 B hB))))
  exact_mod_cast hcard

/-- **Closing theorem, box-cover form.** As `global_soundness`, with the cover stated through
certified boxes: every admissible normalized configuration is `GridEquiv` to an admissible
configuration lying in some box `B` that is `BoxClosed` — i.e. (by the leaf rules
`boxClosed_*`) empty, Farkas-empty, cone-improvable or local-frame-identified, possibly after
FBBT contraction and closed splits. -/
theorem global_soundness_of_boxCover {k : ℕ} {U : Int} (hU : 0 < U) {z : ℝ} (hz : 0 < z)
    (S : Fin (k + 2) → ℝ × ℝ)
    (hS1 : ∀ i j, i ≠ j → 1 ≤ distSq (S i) (S j))
    (hS2 : ∀ i j, distSq (S i) (S j) ≤ z)
    (hSact : ∀ i, ∃ j, j ≠ i ∧ (distSq (S i) (S j) = 1 ∨ distSq (S i) (S j) = z))
    (hcover : ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      ∃ X', GridEquiv X X' ∧ Admissible U s X' ∧
        ∃ B : Fin (k + 2) → IntBox, InBoxes B X' ∧ BoxClosed U z S B) :
    minDiam (k + 2) = Real.sqrt z ∧ IsMinimiser (k + 2) (candidateSet S) ∧
      (∀ A, IsMinimiser (k + 2) A → Congruent A (candidateSet S)) ∧ h (k + 2) = 1 :=
  global_soundness hU hz S hS1 hS2 hSact fun s X hs hX => by
    obtain ⟨X', hge, hX', B, hB, hclosed⟩ := hcover s X hs hX
    exact ⟨X', hge, hX', hclosed s X' hs hX' hB⟩

end N101213Core
