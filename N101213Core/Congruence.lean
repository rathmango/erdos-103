module

public import N101213Core.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# `n = 10, 12, 13` core (M2): planar congruence from labelled distances

The global synthesis works with *labelled distance matrices* only; this file supplies the
bridge back to `Erdos103.Congruent`:

* `planeIso` — the isometry of `Erdos103.Plane` induced by a `distSq`-preserving coordinate map
  with a right inverse;
* `exists_normalizing_map` — a rigid motion sending a prescribed pair of distinct points to
  `(0, 0)` and `(d, 0)`;
* `exists_isometryEquiv_of_distSq_eq` / `exists_isometryEquiv_of_dist_eq` — two labelled planar
  families with equal pairwise distances differ by a global isometry of the plane (possibly
  orientation-reversing);
* `congruent_image_of_dist_eq` — hence their images are `Erdos103.Congruent`.
-/

@[expose] public section

namespace N101213Core

open Erdos103

/-- The isometry of the plane induced by a `distSq`-preserving coordinate map `F` with right
inverse `G`. -/
noncomputable def planeIso (F G : ℝ × ℝ → ℝ × ℝ) (hFG : ∀ p, F (G p) = p)
    (hF : ∀ p q, distSq (F p) (F q) = distSq p q) : Plane ≃ᵢ Plane :=
  IsometryEquiv.mk' (fun P => toPlane (F (ofPlane P))) (fun P => toPlane (G (ofPlane P)))
    (fun P => by simp only [ofPlane_toPlane, hFG, toPlane_ofPlane])
    (Isometry.of_dist_eq fun P Q => by
      rw [dist_toPlane, hF, ← dist_toPlane, toPlane_ofPlane, toPlane_ofPlane])

theorem planeIso_toPlane (F G : ℝ × ℝ → ℝ × ℝ) (hFG : ∀ p, F (G p) = p)
    (hF : ∀ p q, distSq (F p) (F q) = distSq p q) (p : ℝ × ℝ) :
    planeIso F G hFG hF (toPlane p) = toPlane (F p) := by
  show toPlane (F (ofPlane (toPlane p))) = toPlane (F p)
  rw [ofPlane_toPlane]

/-- A rigid motion of `ℝ × ℝ` sending `p0 ↦ (0, 0)` and `p1 ↦ (‖p0 - p1‖, 0)`. -/
theorem exists_normalizing_map (p0 p1 : ℝ × ℝ) (hpos : 0 < distSq p0 p1) :
    ∃ F G : ℝ × ℝ → ℝ × ℝ, (∀ p, F (G p) = p) ∧ (∀ p q, distSq (F p) (F q) = distSq p q) ∧
      F p0 = (0, 0) ∧ F p1 = (Real.sqrt (distSq p0 p1), 0) := by
  set D : ℝ := Real.sqrt (distSq p0 p1) with hDdef
  have hD : 0 < D := Real.sqrt_pos.mpr hpos
  have hD2 : D ^ 2 = (p1.1 - p0.1) ^ 2 + (p1.2 - p0.2) ^ 2 := by
    rw [hDdef, Real.sq_sqrt hpos.le]; unfold distSq; ring
  set a : ℝ := (p1.1 - p0.1) / D with ha
  set b : ℝ := (p1.2 - p0.2) / D with hb
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [ha, hb, div_pow, div_pow, ← add_div, ← hD2]
    exact div_self (pow_ne_zero 2 hD.ne')
  refine ⟨fun p => (a * (p.1 - p0.1) + b * (p.2 - p0.2), -b * (p.1 - p0.1) + a * (p.2 - p0.2)),
    fun p => (a * p.1 - b * p.2 + p0.1, b * p.1 + a * p.2 + p0.2), ?_, ?_, ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ ?_
    · show a * (a * p.1 - b * p.2 + p0.1 - p0.1) + b * (b * p.1 + a * p.2 + p0.2 - p0.2) = p.1
      linear_combination p.1 * hab
    · show -b * (a * p.1 - b * p.2 + p0.1 - p0.1) + a * (b * p.1 + a * p.2 + p0.2 - p0.2) = p.2
      linear_combination p.2 * hab
  · intro p q
    unfold distSq
    show (a * (p.1 - p0.1) + b * (p.2 - p0.2) - (a * (q.1 - p0.1) + b * (q.2 - p0.2))) ^ 2 +
      (-b * (p.1 - p0.1) + a * (p.2 - p0.2) - (-b * (q.1 - p0.1) + a * (q.2 - p0.2))) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
    linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * hab
  · refine Prod.ext ?_ ?_
    · show a * (p0.1 - p0.1) + b * (p0.2 - p0.2) = 0
      ring
    · show -b * (p0.1 - p0.1) + a * (p0.2 - p0.2) = 0
      ring
  · refine Prod.ext ?_ ?_
    · show a * (p1.1 - p0.1) + b * (p1.2 - p0.2) = D
      rw [ha, hb]
      field_simp
      linear_combination -hD2
    · show -b * (p1.1 - p0.1) + a * (p1.2 - p0.2) = 0
      rw [ha, hb]
      field_simp
      ring

/-- **Labelled distances determine the configuration up to a planar isometry.** If two families
of points of `ℝ × ℝ` have the same pairwise squared distances, some isometry of the plane maps
the first family to the second, index by index. -/
theorem exists_isometryEquiv_of_distSq_eq {ι : Type*} (f g : ι → ℝ × ℝ)
    (h : ∀ i j, distSq (f i) (f j) = distSq (g i) (g j)) :
    ∃ φ : Plane ≃ᵢ Plane, ∀ i, φ (toPlane (f i)) = toPlane (g i) := by
  by_cases hdeg : ∃ i0 i1, f i0 ≠ f i1
  · obtain ⟨i0, i1, hne⟩ := hdeg
    have hpos : 0 < distSq (f i0) (f i1) :=
      lt_of_le_of_ne (distSq_nonneg _ _) fun h0 => hne (eq_of_distSq_eq_zero h0.symm)
    have hposg : 0 < distSq (g i0) (g i1) := by rw [← h]; exact hpos
    obtain ⟨F, G, hFG, hF, hF0, hF1⟩ := exists_normalizing_map (f i0) (f i1) hpos
    obtain ⟨F', G', hFG', hF', hF0', hF1'⟩ := exists_normalizing_map (g i0) (g i1) hposg
    rw [← h i0 i1] at hF1'
    set D : ℝ := Real.sqrt (distSq (f i0) (f i1)) with hDdef
    have hD : 0 < D := Real.sqrt_pos.mpr hpos
    -- both normalized families share the `x`-coordinates and the squares of the `y`-coordinates
    have hx : ∀ i, (F' (g i)).1 = (F (f i)).1 := by
      intro i
      have e0 : distSq (F (f i)) (F (f i0)) = distSq (F' (g i)) (F' (g i0)) := by
        rw [hF, hF', h]
      have e1 : distSq (F (f i)) (F (f i1)) = distSq (F' (g i)) (F' (g i1)) := by
        rw [hF, hF', h]
      rw [hF0, hF0'] at e0
      rw [hF1, hF1'] at e1
      unfold distSq at e0 e1
      simp only at e0 e1
      have hd : D * ((F (f i)).1 - (F' (g i)).1) = 0 := by linear_combination (e0 - e1) / 2
      rcases mul_eq_zero.mp hd with h0 | h0
      · exact absurd h0 hD.ne'
      · linarith
    have hy : ∀ i, (F' (g i)).2 ^ 2 = (F (f i)).2 ^ 2 := by
      intro i
      have e0 : distSq (F (f i)) (F (f i0)) = distSq (F' (g i)) (F' (g i0)) := by
        rw [hF, hF', h]
      rw [hF0, hF0'] at e0
      unfold distSq at e0
      simp only at e0
      have := hx i
      rw [this] at e0
      linarith
    by_cases hall : ∀ i, (F' (g i)).2 = (F (f i)).2
    · refine ⟨(planeIso F G hFG hF).trans (planeIso F' G' hFG' hF').symm, fun i => ?_⟩
      rw [IsometryEquiv.trans_apply, planeIso_toPlane,
        show F (f i) = F' (g i) from Prod.ext (hx i).symm (hall i).symm,
        ← planeIso_toPlane F' G' hFG' hF', IsometryEquiv.symm_apply_apply]
    · push Not at hall
      obtain ⟨i2, hi2⟩ := hall
      have hy2 : (F' (g i2)).2 = -(F (f i2)).2 := by
        have h2 := hy i2
        have hfac : ((F' (g i2)).2 - (F (f i2)).2) * ((F' (g i2)).2 + (F (f i2)).2) = 0 := by
          linear_combination h2
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd (by linarith) hi2
        · linarith
      have hy2ne : (F (f i2)).2 ≠ 0 := by
        intro h0
        rw [h0, neg_zero] at hy2
        exact hi2 (by rw [hy2, h0])
      have hneg : ∀ i, (F' (g i)).2 = -(F (f i)).2 := by
        intro i
        have e2 : distSq (F (f i)) (F (f i2)) = distSq (F' (g i)) (F' (g i2)) := by
          rw [hF, hF', h]
        unfold distSq at e2
        rw [hx i, hx i2, hy2] at e2
        have hyy := hy i
        have hk : (F (f i2)).2 * ((F (f i)).2 + (F' (g i)).2) = 0 := by
          linear_combination (-1 / 2 : ℝ) * e2 + (-1 / 2 : ℝ) * hyy
        rcases mul_eq_zero.mp hk with h0 | h0
        · exact absurd h0 hy2ne
        · linarith
      let Rf : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
      have hRR : ∀ p, Rf (Rf p) = p := fun p => by simp [Rf]
      have hRd : ∀ p q, distSq (Rf p) (Rf q) = distSq p q := fun p q => by
        simp only [Rf, distSq]; ring
      refine ⟨(planeIso F G hFG hF).trans
        ((planeIso Rf Rf hRR hRd).trans (planeIso F' G' hFG' hF').symm), fun i => ?_⟩
      rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, planeIso_toPlane,
        planeIso_toPlane,
        show Rf (F (f i)) = F' (g i) from Prod.ext (hx i).symm (hneg i).symm,
        ← planeIso_toPlane F' G' hFG' hF', IsometryEquiv.symm_apply_apply]
  · push Not at hdeg
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
    · exact ⟨IsometryEquiv.refl _, fun i => isEmptyElim i⟩
    · have hg : ∀ i, g i = g i0 := by
        intro i
        refine eq_of_distSq_eq_zero ?_
        rw [← h, hdeg i i0, distSq_self]
      let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + ((g i0).1 - (f i0).1), p.2 + ((g i0).2 - (f i0).2))
      let T' : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - ((g i0).1 - (f i0).1), p.2 - ((g i0).2 - (f i0).2))
      have hTT : ∀ p, T (T' p) = p := fun p => by simp [T, T']
      have hTd : ∀ p q, distSq (T p) (T q) = distSq p q := fun p q => by
        simp only [T, distSq]; ring
      refine ⟨planeIso T T' hTT hTd, fun i => ?_⟩
      rw [planeIso_toPlane, hdeg i i0, hg i]
      congr 1
      simp [T]

/-- Plane version of `exists_isometryEquiv_of_distSq_eq`. -/
theorem exists_isometryEquiv_of_dist_eq {ι : Type*} (e e' : ι → Plane)
    (h : ∀ i j, dist (e i) (e j) = dist (e' i) (e' j)) :
    ∃ φ : Plane ≃ᵢ Plane, ∀ i, φ (e i) = e' i := by
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_of_distSq_eq (fun i => ofPlane (e i))
    (fun i => ofPlane (e' i)) (fun i j => by
      rw [← dist_sq_eq_distSq_ofPlane, ← dist_sq_eq_distSq_ofPlane, h])
  refine ⟨φ, fun i => ?_⟩
  have := hφ i
  simpa only [toPlane_ofPlane] using this

/-- Two labelled families of the plane with equal pairwise distances have congruent images. -/
theorem congruent_image_of_dist_eq {n : ℕ} (e e' : Fin n → Plane)
    (h : ∀ i j, dist (e i) (e j) = dist (e' i) (e' j)) :
    Congruent (Finset.univ.image e) (Finset.univ.image e') := by
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_of_dist_eq e e' h
  refine ⟨φ, ?_⟩
  rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.image_univ,
    ← Set.range_comp]
  exact congrArg Set.range (funext hφ)

end N101213Core
