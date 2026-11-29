module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Plateau
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Erdős Problem 103 — Exact Small-`n` Baselines (`n = 0..4`) and `n = 8` Continuum Witness

All declarations in this file are strictly `sorry`-free and build directly on
`Erdos103/Defs.lean`, `Erdos103/Minimiser.lean`, `Erdos103/Release.lean`, and
`Erdos103/Plateau.lean`.

Main results:
1. `orthoFrameIsometry`: explicit planar isometry `Plane ≃ᵢ Plane` built from any basepoint `a`
   and orthonormal frame `(e₁, e₂)` in `ℝ²`.
2. Exact small-`n` diameters and uniqueness (`h n = 1`):
   - `minDiam_zero`, `h_zero : h 0 = 1`
   - `minDiam_one`, `h_one : h 1 = 1`
   - `minDiam_two`, `h_two : h 2 = 1`
   - `minDiam_three`, `h_three : h 3 = 1`
   - `minDiam_four : minDiam 4 = √2`, `h_four : h 4 = 1` (pure affine-dependence quadratic-form
     proof without angles or convex-hull casework).
3. Regular unit-side heptagon + free central rattler (`n = 8`):
   - `minDiam_eight_le : minDiam 8 ≤ 1 / (2 * Real.sin (Real.pi / 14))` (unconditional)
   - `h_eight_eq_top_of_minDiam_eq : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14)) → h 8 = ⊤`
     (direct application of `h_eq_top_of_free_point`, conditional on Bezdek–Fodor 1999).
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103

/-! ### 1. General Uniqueness Criterion & Explicit Planar Isometries -/

private lemma plane_ext' {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- If every `n`-minimiser is congruent to a fixed configuration `A₀`, then `h n = 1`. -/
theorem h_eq_one_of_forall_congruent {n : ℕ} (A₀ : Finset Plane)
    (hall : ∀ A : Finset Plane, IsMinimiser n A → Congruent A A₀) :
    h n = 1 := by
  refine le_antisymm ?_ (one_le_h n)
  unfold h
  refine iSup₂_le fun S hS => ?_
  have hcard : S.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1lt : 1 < S.card := hgt
    obtain ⟨A, hAS, B, hBS, hAB⟩ := Finset.one_lt_card.1 h1lt
    have hcongr : Congruent A B :=
      congruent_trans (hall A (hS.1 A hAS)) (congruent_symm (hall B (hS.1 B hBS)))
    exact hS.2 A hAS B hBS hAB hcongr
  exact_mod_cast hcard

/-- Explicit planar isometry mapping `!₂[x, y] ↦ a + x • e₁ + y • e₂` for any orthonormal
basis `(e₁, e₂)` of `ℝ²`. -/
noncomputable def orthoFrameIsometry (a e₁ e₂ : Plane)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) : Plane ≃ᵢ Plane := by
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e₁
    rw [he₁, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h2sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e₂
    rw [he₂, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    linarith
  -- A 2×2 matrix with orthonormal columns has orthonormal rows (`Q Qᵀ = I`)
  have hdet_sq : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 := by
    have h : (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 + (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 =
        (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) := by ring
    rw [h12, h1sq, h2sq] at h
    linarith
  have hdet_or : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = 1 ∨ e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = -1 := by
    have h : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h
  have hrow0 : e₁ 0 ^ 2 + e₂ 0 ^ 2 = 1 := by
    rcases hdet_or with hd | hd
    · have h2 : e₂ 0 = -e₁ 1 := by linear_combination e₁ 0 * h12 - e₁ 1 * hd - e₂ 0 * h1sq
      rw [h2]; linarith
    · have h2 : e₂ 0 = e₁ 1 := by linear_combination e₁ 0 * h12 - e₁ 1 * hd - e₂ 0 * h1sq
      rw [h2]; linarith
  have hrow1 : e₁ 1 ^ 2 + e₂ 1 ^ 2 = 1 := by linarith
  have hrow01 : e₁ 0 * e₁ 1 + e₂ 0 * e₂ 1 = 0 := by
    rcases hdet_or with hd | hd
    · have h1 : e₂ 1 = e₁ 0 := by linear_combination e₁ 0 * hd + e₁ 1 * h12 - e₂ 1 * h1sq
      have h2 : e₂ 0 = -e₁ 1 := by linear_combination e₁ 0 * h12 - e₁ 1 * hd - e₂ 0 * h1sq
      rw [h1, h2]; ring
    · have h1 : e₂ 1 = -e₁ 0 := by linear_combination e₁ 0 * hd + e₁ 1 * h12 - e₂ 1 * h1sq
      have h2 : e₂ 0 = e₁ 1 := by linear_combination e₁ 0 * h12 - e₁ 1 * hd - e₂ 0 * h1sq
      rw [h1, h2]; ring
  let toFun : Plane → Plane := fun x => a + (x 0) • e₁ + (x 1) • e₂
  let invFun : Plane → Plane := fun y =>
    !₂[(y 0 - a 0) * e₁ 0 + (y 1 - a 1) * e₁ 1, (y 0 - a 0) * e₂ 0 + (y 1 - a 1) * e₂ 1]
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        apply plane_ext'
        · simp only [invFun, toFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]
          linear_combination x 0 * h1sq + x 1 * h12
        · simp only [invFun, toFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          linear_combination x 0 * h12 + x 1 * h2sq
      right_inv := fun y => by
        apply plane_ext'
        · simp only [invFun, toFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination (y 0 - a 0) * hrow0 + (y 1 - a 1) * hrow01
        · simp only [invFun, toFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination (y 0 - a 0) * hrow01 + (y 1 - a 1) * hrow1
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        have hsq : dist (toFun x) (toFun y) ^ 2 = dist x y ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [toFun, Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (x 0 - y 0) ^ 2 * h1sq + (x 1 - y 1) ^ 2 * h2sq +
            2 * (x 0 - y 0) * (x 1 - y 1) * h12
        nlinarith [dist_nonneg (x := toFun x) (y := toFun y), dist_nonneg (x := x) (y := y)] }

@[simp]
lemma orthoFrameIsometry_apply (a e₁ e₂ : Plane)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : inner ℝ e₁ e₂ = 0) (x : Plane) :
    orthoFrameIsometry a e₁ e₂ he₁ he₂ horth x = a + (x 0) • e₁ + (x 1) • e₂ := rfl

/-- Given any unit vector `e₁ : Plane`, `!₂[-e₁ 1, e₁ 0]` completes it to an orthonormal frame. -/
private lemma perpUnit_spec {e₁ : Plane} (he₁ : ‖e₁‖ = 1) :
    ‖(!₂[-e₁ 1, e₁ 0] : Plane)‖ = 1 ∧ inner ℝ e₁ (!₂[-e₁ 1, e₁ 0] : Plane) = 0 := by
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e₁
    rw [he₁, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  constructor
  · have hsq : ‖(!₂[-e₁ 1, e₁ 0] : Plane)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
      linarith
    nlinarith [norm_nonneg (!₂[-e₁ 1, e₁ 0] : Plane)]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring

/-! ### 2. Exact Values for `n = 0, 1, 2, 3` -/

theorem minDiam_zero : minDiam 0 = 0 := by
  refine le_antisymm ?_ (minDiam_nonneg 0)
  have hmem : (∅ : Finset Plane) ∈ separatedSets 0 := ⟨rfl, by simp [IsSeparated']⟩
  simpa using minDiam_le_of_mem hmem

theorem h_zero : h 0 = 1 := by
  refine h_eq_one_of_forall_congruent ∅ (fun A hA => ?_)
  have hAe : A = ∅ := Finset.card_eq_zero.1 hA.1.1
  subst hAe
  exact congruent_refl ∅

theorem minDiam_one : minDiam 1 = 0 := by
  refine le_antisymm ?_ (minDiam_nonneg 1)
  have hmem : ({(0 : Plane)} : Finset Plane) ∈ separatedSets 1 := ⟨by simp, by simp [IsSeparated']⟩
  simpa using minDiam_le_of_mem hmem

theorem h_one : h 1 = 1 := by
  refine h_eq_one_of_forall_congruent {0} (fun A hA => ?_)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA.1.1
  let e₁ : Plane := !₂[1, 0]
  have he₁ : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  obtain ⟨he₂, horth⟩ := perpUnit_spec he₁
  refine congruent_symm ⟨orthoFrameIsometry a e₁ !₂[-e₁ 1, e₁ 0] he₁ he₂ horth, ?_⟩
  ext x
  simp [orthoFrameIsometry_apply]

/-- Canonical unit segment `{(0,0), (1,0)}`. -/
noncomputable def unitSegment : Finset Plane := {!₂[0, 0], !₂[1, 0]}

theorem minDiam_two : minDiam 2 = 1 := by
  have h01 : (!₂[0, 0] : Plane) ≠ !₂[1, 0] := by
    intro h; have := congrArg (fun p : Plane => p 0) h; simp at this
  have hd01 : dist (!₂[0, 0] : Plane) !₂[1, 0] = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp
  have hmem : unitSegment ∈ separatedSets 2 := by
    refine ⟨by simp [unitSegment, h01], ?_⟩
    rw [isSeparated'_one_iff_dist]
    intro p hp q hq hpq
    simp only [unitSegment, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · rw [hd01]
    · rw [dist_comm, hd01]
    · exact (hpq rfl).elim
  have hle : minDiam 2 ≤ 1 := by
    refine (minDiam_le_of_mem hmem).trans ?_
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    intro p hp q hq
    simp only [unitSegment, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · simp
    · rw [hd01]
    · rw [dist_comm, hd01]
    · simp
  have hge : 1 ≤ minDiam 2 := by
    obtain ⟨A, hA⟩ := exists_isMinimiser 2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA.1.1
    have hsep := (isSeparated'_one_iff_dist _).1 hA.1.2
    have h1 : (1 : ℝ) ≤ dist a b := hsep (by simp) (by simp) hab
    have h2 : dist a b ≤ Metric.diam (({a, b} : Finset Plane) : Set Plane) :=
      Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded (by simp) (by simp)
    rw [hA.diam_eq] at h2
    linarith
  exact le_antisymm hle hge

theorem h_two : h 2 = 1 := by
  refine h_eq_one_of_forall_congruent unitSegment (fun A hA => ?_)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA.1.1
  have hsep := (isSeparated'_one_iff_dist _).1 hA.1.2
  have hge1 : (1 : ℝ) ≤ dist a b := hsep (by simp) (by simp) hab
  have hle1 : dist a b ≤ 1 := by
    have h := Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
      (show a ∈ (({a, b} : Finset Plane) : Set Plane) by simp)
      (show b ∈ (({a, b} : Finset Plane) : Set Plane) by simp)
    rwa [hA.diam_eq, minDiam_two] at h
  have hdab : dist a b = 1 := le_antisymm hle1 hge1
  set e₁ : Plane := b - a
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm, hdab]
  obtain ⟨he₂, horth⟩ := perpUnit_spec he₁
  refine congruent_symm ⟨orthoFrameIsometry a e₁ !₂[-e₁ 1, e₁ 0] he₁ he₂ horth, ?_⟩
  ext x
  simp only [unitSegment, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, orthoFrameIsometry_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, add_zero, e₁]
  have hab_eq : a + (b - a) = b := by abel
  rw [hab_eq]

/-- Canonical unit equilateral triangle `{(0,0), (1,0), (1/2, √3/2)}`. -/
noncomputable def unitTriangle : Finset Plane :=
  {!₂[0, 0], !₂[1, 0], !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]}

theorem minDiam_three : minDiam 3 = 1 := by
  set p₀ : Plane := !₂[0, 0]
  set p₁ : Plane := !₂[1, 0]
  set p₂ : Plane := !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]
  have hd01 : dist p₀ p₁ = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [p₀, p₁]
  have hd02 : dist p₀ p₂ = 1 := by
    have hsq : dist p₀ p₂ ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [p₀, p₂, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
        neg_sq]
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith [dist_nonneg (x := p₀) (y := p₂)]
  have hd12 : dist p₁ p₂ = 1 := by
    have hsq : dist p₁ p₂ ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [p₁, p₂, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
        neg_sq]
      rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith [dist_nonneg (x := p₁) (y := p₂)]
  have h01 : p₀ ≠ p₁ := fun h => by rw [h, dist_self] at hd01; norm_num at hd01
  have h02 : p₀ ≠ p₂ := fun h => by rw [h, dist_self] at hd02; norm_num at hd02
  have h12 : p₁ ≠ p₂ := fun h => by rw [h, dist_self] at hd12; norm_num at hd12
  have hmem : unitTriangle ∈ separatedSets 3 := by
    refine ⟨?_, ?_⟩
    · change ({p₀, p₁, p₂} : Finset Plane).card = 3
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    · rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      simp only [unitTriangle, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      change x = p₀ ∨ x = p₁ ∨ x = p₂ at hx
      change y = p₀ ∨ y = p₁ ∨ y = p₂ at hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · rw [hd01]
      · rw [hd02]
      · rw [dist_comm, hd01]
      · exact (hxy rfl).elim
      · rw [hd12]
      · rw [dist_comm, hd02]
      · rw [dist_comm, hd12]
      · exact (hxy rfl).elim
  have hle : minDiam 3 ≤ 1 := by
    refine (minDiam_le_of_mem hmem).trans ?_
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    intro x hx y hy
    simp only [unitTriangle, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    change x = p₀ ∨ x = p₁ ∨ x = p₂ at hx
    change y = p₀ ∨ y = p₁ ∨ y = p₂ at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hd01, hd02, hd12, dist_comm]
  have hge : 1 ≤ minDiam 3 := minDiam_two ▸ minDiam_mono (by omega : 2 ≤ 3)
  exact le_antisymm hle hge

theorem h_three : h 3 = 1 := by
  refine h_eq_one_of_forall_congruent unitTriangle (fun A hA => ?_)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hA.1.1
  have hsep := (isSeparated'_one_iff_dist _).1 hA.1.2
  have hd_eq : ∀ x ∈ ({a, b, c} : Finset Plane), ∀ y ∈ ({a, b, c} : Finset Plane), x ≠ y →
      dist x y = 1 := fun x hx y hy hxy => by
    have h1 : (1 : ℝ) ≤ dist x y := hsep hx hy hxy
    have h2 : dist x y ≤ 1 := by
      have h := Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded hx hy
      rwa [hA.diam_eq, minDiam_three] at h
    exact le_antisymm h2 h1
  have hdab : dist a b = 1 := hd_eq a (by simp) b (by simp) hab
  have hdac : dist a c = 1 := hd_eq a (by simp) c (by simp) hac
  have hdbc : dist b c = 1 := hd_eq b (by simp) c (by simp) hbc
  set e₁ : Plane := b - a
  set v : Plane := c - a
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm, hdab]
  have hv : ‖v‖ = 1 := by rw [← dist_eq_norm, dist_comm, hdac]
  have hv_e₁ : ‖v - e₁‖ = 1 := by
    have hsub : v - e₁ = c - b := by simp [v, e₁]
    rw [hsub, ← dist_eq_norm, dist_comm, hdbc]
  have hinner : inner ℝ e₁ v = (1 : ℝ) / 2 := by
    have h := norm_sub_sq_real v e₁
    rw [hv_e₁, hv, he₁, real_inner_comm] at h
    linarith
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set w : Plane := v - ((1 : ℝ) / 2) • e₁
  set e₂ : Plane := (2 / Real.sqrt 3) • w
  have hw_orth : inner ℝ e₁ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, hinner]
    ring
  have hw_norm_sq : ‖w‖ ^ 2 = 3 / 4 := by
    simp only [w]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      inner_smul_right, real_inner_comm, hv, he₁, hinner]
    ring
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      have hnorm_e2 : ‖e₂‖ = (2 / Real.sqrt 3) * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hnorm_e2, mul_pow, div_pow, Real.sq_sqrt (by norm_num), hw_norm_sq]
      ring
    nlinarith [norm_nonneg e₂]
  have horth : inner ℝ e₁ e₂ = 0 := by
    simp only [e₂, inner_smul_right, hw_orth, mul_zero]
  refine congruent_symm ⟨orthoFrameIsometry a e₁ e₂ he₁ he₂ horth, ?_⟩
  have h0 : orthoFrameIsometry a e₁ e₂ he₁ he₂ horth !₂[0, 0] = a := by
    simp [orthoFrameIsometry_apply]
  have h1 : orthoFrameIsometry a e₁ e₂ he₁ he₂ horth !₂[1, 0] = b := by
    simp only [orthoFrameIsometry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      zero_smul, add_zero, e₁]
    abel
  have h2 : orthoFrameIsometry a e₁ e₂ he₁ he₂ horth !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2] = c := by
    simp only [orthoFrameIsometry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e₂, smul_smul]
    have hcoeff : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by field_simp [hsq3.ne']
    rw [hcoeff, one_smul]
    simp only [w, v]
    abel
  ext x
  simp only [unitTriangle, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, h0, h1, h2]

/-! ### 3. Pure Algebraic Proof of `minDiam 4 = √2` and `h 4 = 1` -/

/-- Canonical unit square `{(0,0), (1,0), (0,1), (1,1)}`. -/
noncomputable def unitSquare : Finset Plane := {!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]}

/-- Fundamental quadratic-form identity for any balanced weights (`∑ c_i = 0`) on 4 points:
`‖∑ c_i p_i‖² = -(∑_{i < j} c_i c_j dist(p_i, p_j)²)`. -/
private lemma four_point_balanced_sq_identity (p : Fin 4 → Plane) (c : Fin 4 → ℝ)
    (hsum : c 0 + c 1 + c 2 + c 3 = 0)
    (hvec : c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + c 3 • p 3 = 0) :
    c 0 * c 1 * dist (p 0) (p 1) ^ 2 + c 0 * c 2 * dist (p 0) (p 2) ^ 2 +
    c 0 * c 3 * dist (p 0) (p 3) ^ 2 + c 1 * c 2 * dist (p 1) (p 2) ^ 2 +
    c 1 * c 3 * dist (p 1) (p 3) ^ 2 + c 2 * c 3 * dist (p 2) (p 3) ^ 2 = 0 := by
  have hx : c 0 * p 0 0 + c 1 * p 1 0 + c 2 * p 2 0 + c 3 * p 3 0 = 0 := by
    have h := congrArg (fun v : Plane => v 0) hvec
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hy : c 0 * p 0 1 + c 1 * p 1 1 + c 2 * p 2 1 + c 3 * p 3 1 = 0 := by
    have h := congrArg (fun v : Plane => v 1) hvec
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hdist : ∀ i j : Fin 4, dist (p i) (p j) ^ 2 =
      (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 := fun i j => by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  simp only [hdist]
  -- Algebraic identity: LHS = (∑ c_i)(∑ c_i (x_i² + y_i²)) - (∑ c_i x_i)² - (∑ c_i y_i)²
  have hid :
      c 0 * c 1 * ((p 0 0 - p 1 0) ^ 2 + (p 0 1 - p 1 1) ^ 2) +
      c 0 * c 2 * ((p 0 0 - p 2 0) ^ 2 + (p 0 1 - p 2 1) ^ 2) +
      c 0 * c 3 * ((p 0 0 - p 3 0) ^ 2 + (p 0 1 - p 3 1) ^ 2) +
      c 1 * c 2 * ((p 1 0 - p 2 0) ^ 2 + (p 1 1 - p 2 1) ^ 2) +
      c 1 * c 3 * ((p 1 0 - p 3 0) ^ 2 + (p 1 1 - p 3 1) ^ 2) +
      c 2 * c 3 * ((p 2 0 - p 3 0) ^ 2 + (p 2 1 - p 3 1) ^ 2) =
      (c 0 + c 1 + c 2 + c 3) *
        (c 0 * (p 0 0 ^ 2 + p 0 1 ^ 2) + c 1 * (p 1 0 ^ 2 + p 1 1 ^ 2) +
         c 2 * (p 2 0 ^ 2 + p 2 1 ^ 2) + c 3 * (p 3 0 ^ 2 + p 3 1 ^ 2)) -
      (c 0 * p 0 0 + c 1 * p 1 0 + c 2 * p 2 0 + c 3 * p 3 0) ^ 2 -
      (c 0 * p 0 1 + c 1 * p 1 1 + c 2 * p 2 1 + c 3 * p 3 1) ^ 2 := by ring
  rw [hid, hsum, hx, hy]
  ring

/-- Core 4-point dichotomy: for any 4 unit-separated points `p : Fin 4 → Plane` of diameter `≤ D`,
we have `2 ≤ D ^ 2`; moreover, if `D ^ 2 = 2`, then there exists a permutation `(i₀, i₁, j₀, j₁)`
of `Fin 4` forming a unit square (`p i₀ + p i₁ = p j₀ + p j₁`, unit edges, diagonals `√2`). -/
private lemma four_point_diam_sq_ge_two (p : Fin 4 → Plane) {D : ℝ} (hD0 : 0 ≤ D)
    (hsep : ∀ i j : Fin 4, i ≠ j → (1 : ℝ) ≤ dist (p i) (p j))
    (hdiam : ∀ i j : Fin 4, dist (p i) (p j) ≤ D) :
    2 ≤ D ^ 2 ∧ (D ^ 2 = 2 →
      ∃ (i₀ i₁ j₀ j₁ : Fin 4),
        ({i₀, i₁, j₀, j₁} : Finset (Fin 4)) = Finset.univ ∧
        p i₀ + p i₁ = p j₀ + p j₁ ∧
        dist (p i₀) (p j₀) = 1 ∧ dist (p i₀) (p j₁) = 1 ∧ dist (p j₀) (p j₁) ^ 2 = 2) := by
  classical
  have h1sq : ∀ i j : Fin 4, i ≠ j → (1 : ℝ) ≤ dist (p i) (p j) ^ 2 := fun i j hij => by
    have h1 := hsep i j hij; nlinarith
  have hDsq : ∀ i j : Fin 4, dist (p i) (p j) ^ 2 ≤ D ^ 2 := fun i j =>
    pow_le_pow_left₀ dist_nonneg (hdiam i j) 2
  -- Compute explicit planar affine-dependence coefficients via 2×2 determinants
  let d2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0
  let u₁ := p 1 - p 0
  let u₂ := p 2 - p 0
  let u₃ := p 3 - p 0
  let c₁ : ℝ := d2 u₂ u₃
  let c₂ : ℝ := d2 u₃ u₁
  let c₃ : ℝ := d2 u₁ u₂
  let c₀ : ℝ := -(c₁ + c₂ + c₃)
  by_cases hall0 : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0
  · -- All 4 points are collinear on line `p 0 + ℝ • u₁` ⇒ `D ≥ 3`, so `D² ≥ 9 > 2`
    obtain ⟨hc1, hc2, hc3⟩ := hall0
    have hu1_ge1 : (1 : ℝ) ≤ ‖u₁‖ := by
      have h := hsep 1 0 (by decide); rwa [dist_eq_norm] at h
    have hu1_pos : 0 < ‖u₁‖ := by linarith
    let e : Plane := ‖u₁‖⁻¹ • u₁
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hu1_pos.ne']
    have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq e
      rw [he_norm, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hdet_e : ∀ i : Fin 4, d2 e (p i - p 0) = 0 := by
      intro i
      fin_cases i
      · change d2 e (p 0 - p 0) = 0; simp [d2]
      · change d2 e (p 1 - p 0) = 0
        simp only [d2, e, PiLp.smul_apply, smul_eq_mul, u₁]; ring
      · change d2 e (p 2 - p 0) = 0
        have : d2 u₁ u₂ = 0 := hc3
        simp only [d2, e, PiLp.smul_apply, smul_eq_mul]
        simp only [d2, u₁, u₂] at this
        linear_combination ‖u₁‖⁻¹ * this
      · change d2 e (p 3 - p 0) = 0
        have : d2 u₃ u₁ = 0 := hc2
        simp only [d2, e, PiLp.smul_apply, smul_eq_mul]
        simp only [d2, u₁, u₃] at this
        linear_combination -(‖u₁‖⁻¹) * this
    let φ : Fin 4 → ℝ := fun i => inner ℝ e (p i - p 0)
    have hφ_dist : ∀ i j : Fin 4, |φ i - φ j| = dist (p i) (p j) := by
      intro i j
      have hd_sub : d2 e (p i - p j) = 0 := by
        have hi := hdet_e i; have hj := hdet_e j
        simp only [d2, PiLp.sub_apply] at hi hj ⊢; linarith
      have hdiff : φ i - φ j = inner ℝ e (p i - p j) := by
        simp only [φ, ← inner_sub_right]
        congr 1; abel
      have hsq : (φ i - φ j) ^ 2 = dist (p i) (p j) ^ 2 := by
        rw [hdiff, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, Real.dist_eq, sq_abs, PiLp.sub_apply]
        simp only [d2, PiLp.sub_apply] at hd_sub
        have hlag : (e 0 * (p i 0 - p j 0) + e 1 * (p i 1 - p j 1)) ^ 2 +
            (e 0 * (p i 1 - p j 1) - e 1 * (p i 0 - p j 0)) ^ 2 =
            (e 0 ^ 2 + e 1 ^ 2) * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by ring
        rw [hd_sub, he_sq] at hlag
        linarith
      rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq dist_nonneg]
    have hφ_inj : Function.Injective φ := by
      intro i j heq
      by_contra hij
      have h1 := hsep i j hij
      rw [← hφ_dist i j, heq, sub_self, abs_zero] at h1
      linarith
    have hcard4 : (Finset.univ.image φ).card = 4 := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
    have hbound : ((Finset.univ.image φ).card : ℝ) ≤ D + 1 := by
      refine card_real_separated_le hD0 ?_ ?_
      · intro a ha b hb hab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
        rw [hφ_dist i j]
        exact hsep i j (fun h => hab (by rw [h]))
      · intro a ha b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
        rw [hφ_dist i j]
        exact hdiam i j
    rw [hcard4] at hbound
    have hD3 : 3 ≤ D := by norm_num at hbound; linarith
    exact ⟨by nlinarith, fun h => by nlinarith⟩
  · -- Non-degenerate affine dependence `c : Fin 4 → ℝ`
    let c : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
    have hc0 : c 0 = c₀ := rfl
    have hc1 : c 1 = c₁ := rfl
    have hc2 : c 2 = c₂ := rfl
    have hc3 : c 3 = c₃ := rfl
    have hc_sum : c 0 + c 1 + c 2 + c 3 = 0 := by
      rw [hc0, hc1, hc2, hc3]; simp only [c₀]; ring
    have hc_vec : c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + c 3 • p 3 = 0 := by
      rw [hc0, hc1, hc2, hc3]
      apply plane_ext'
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          c₀, c₁, c₂, c₃, d2, u₁, u₂, u₃, PiLp.sub_apply]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          c₀, c₁, c₂, c₃, d2, u₁, u₂, u₃, PiLp.sub_apply]
        ring
    have hc_ne : ∃ i : Fin 4, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hall0 ⟨h 1, h 2, h 3⟩
    -- Core sign-partition lemma applicable to both `c` and `-c`
    have hcore : ∀ w : Fin 4 → ℝ,
        w 0 + w 1 + w 2 + w 3 = 0 →
        w 0 • p 0 + w 1 • p 1 + w 2 • p 2 + w 3 • p 3 = 0 →
        (∃ i, w i ≠ 0) →
        (Finset.univ.filter (fun i => 0 < w i)).card ≤
          (Finset.univ.filter (fun i => w i < 0)).card →
        2 ≤ D ^ 2 ∧ (D ^ 2 = 2 →
          ∃ (i₀ i₁ j₀ j₁ : Fin 4),
            ({i₀, i₁, j₀, j₁} : Finset (Fin 4)) = Finset.univ ∧
            p i₀ + p i₁ = p j₀ + p j₁ ∧
            dist (p i₀) (p j₀) = 1 ∧ dist (p i₀) (p j₁) = 1 ∧ dist (p j₀) (p j₁) ^ 2 = 2) := by
      intro w hw_sum hw_vec hw_ne hP_le_N
      set P := Finset.univ.filter (fun i : Fin 4 => 0 < w i)
      set N := Finset.univ.filter (fun i : Fin 4 => w i < 0)
      have hPN_disj : Disjoint P N := by
        rw [Finset.disjoint_left]
        intro i hiP hiN
        have h1 := (Finset.mem_filter.1 hiP).2
        have h2 := (Finset.mem_filter.1 hiN).2
        linarith
      have hPN_card : P.card + N.card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hPN_disj]
        exact (Finset.card_le_univ _).trans (by simp)
      -- Both `P` and `N` are nonempty because `∑ w = 0` and `w ≠ 0`
      have hsum_all : ∑ i : Fin 4, w i = 0 := by
        rw [Fin.sum_univ_four]; exact hw_sum
      have hsum_PN : ∑ i ∈ P, w i = ∑ j ∈ N, (-w j) := by
        have hsplit : ∑ i : Fin 4, w i = (∑ i ∈ P, w i) + (∑ j ∈ N, w j) := by
          rw [← Finset.sum_union hPN_disj]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi
          push Not at hi
          linarith
        rw [Finset.sum_neg_distrib]
        linarith
      have hPne : P.Nonempty := by
        by_contra hPe
        rw [Finset.not_nonempty_iff_eq_empty.1 hPe, Finset.sum_empty] at hsum_PN
        have hN_zero : ∀ j ∈ N, -w j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by
            have := (Finset.mem_filter.1 hj).2; linarith)).1 hsum_PN.symm
        obtain ⟨i, hi⟩ := hw_ne
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have := hN_zero i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩); linarith
        · exact hPe ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩⟩
      have hPpos : 1 ≤ P.card := Finset.card_pos.2 hPne
      have hNpos : 1 ≤ N.card := hPpos.trans hP_le_N
      set S : ℝ := ∑ i ∈ P, w i
      have hSpos : 0 < S :=
        Finset.sum_pos (fun i hi => (Finset.mem_filter.1 hi).2) hPne
      -- Rewrite the 4-point identity using `∑_{i, j : Fin 4} w i * w j * dist(p i, p j)^2 = 0`
      have hdouble : ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * dist (p i) (p j) ^ 2 = 0 := by
        have hid4 := four_point_balanced_sq_identity p w hw_sum hw_vec
        simp only [Fin.sum_univ_four, dist_self, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
        have hsym : ∀ a b : Fin 4, dist (p b) (p a) ^ 2 = dist (p a) (p b) ^ 2 :=
          fun a b => by rw [dist_comm]
        simp only [hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
        linarith
      -- Restrict the double sum to `P ∪ N` since `w i = 0` outside `P ∪ N`
      have hzero_out : ∀ i : Fin 4, i ∉ P ∪ N → w i = 0 := fun i hi => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi
        push Not at hi; linarith
      have hdouble_PN :
          (∑ i ∈ P, ∑ j ∈ P, w i * w j * dist (p i) (p j) ^ 2) +
          (∑ i ∈ N, ∑ j ∈ N, (-w i) * (-w j) * dist (p i) (p j) ^ 2) =
          2 * ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) * dist (p i) (p j) ^ 2 := by
        have h2 : ∑ i ∈ P ∪ N, ∑ j ∈ P ∪ N, w i * w j * dist (p i) (p j) ^ 2 =
            (∑ i ∈ P, ∑ j ∈ P, w i * w j * dist (p i) (p j) ^ 2) +
            (∑ i ∈ P, ∑ j ∈ N, w i * w j * dist (p i) (p j) ^ 2) +
            (∑ i ∈ N, ∑ j ∈ P, w i * w j * dist (p i) (p j) ^ 2) +
            (∑ i ∈ N, ∑ j ∈ N, w i * w j * dist (p i) (p j) ^ 2) := by
          rw [Finset.sum_union hPN_disj]
          simp only [Finset.sum_union hPN_disj, Finset.sum_add_distrib]
          ring
        have hswap : ∑ i ∈ N, ∑ j ∈ P, w i * w j * dist (p i) (p j) ^ 2 =
            ∑ i ∈ P, ∑ j ∈ N, w i * w j * dist (p i) (p j) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [dist_comm]; ring
        have hnegPN : ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) * dist (p i) (p j) ^ 2 =
            -(∑ i ∈ P, ∑ j ∈ N, w i * w j * dist (p i) (p j) ^ 2) := by
          simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
        have hnegNN : ∑ i ∈ N, ∑ j ∈ N, (-w i) * (-w j) * dist (p i) (p j) ^ 2 =
            ∑ i ∈ N, ∑ j ∈ N, w i * w j * dist (p i) (p j) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
        have hzero_eq : ∑ i ∈ P ∪ N, ∑ j ∈ P ∪ N, w i * w j * dist (p i) (p j) ^ 2 = 0 := by
          have := hdouble
          have hsub : ∑ i ∈ P ∪ N, ∑ j ∈ P ∪ N, w i * w j * dist (p i) (p j) ^ 2 =
              ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * dist (p i) (p j) ^ 2 := by
            calc ∑ i ∈ P ∪ N, ∑ j ∈ P ∪ N, w i * w j * dist (p i) (p j) ^ 2
                = ∑ i ∈ P ∪ N, ∑ j : Fin 4, w i * w j * dist (p i) (p j) ^ 2 :=
                  Finset.sum_congr rfl (fun i _ =>
                    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
                      simp [hzero_out j hj]))
              _ = ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * dist (p i) (p j) ^ 2 :=
                  Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
                    simp [hzero_out i hi])
          rw [hsub, this]
        rw [h2, hswap] at hzero_eq
        rw [hnegNN, hnegPN]
        linarith
      -- Lower bound on the cross sum: `≥ S²`
      have hcross_ge : S ^ 2 ≤ ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) * dist (p i) (p j) ^ 2 := by
        have hS2 : S ^ 2 = ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) := by
          calc S ^ 2 = (∑ i ∈ P, w i) * (∑ j ∈ N, (-w j)) := by rw [← hsum_PN, sq]
            _ = ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
        rw [hS2]
        refine Finset.sum_le_sum (fun i hiP => Finset.sum_le_sum (fun j hjN => ?_))
        have hwi : 0 < w i := (Finset.mem_filter.1 hiP).2
        have hwj : 0 < -w j := by have := (Finset.mem_filter.1 hjN).2; linarith
        have hprod : 0 < w i * (-w j) := mul_pos hwi hwj
        have hij : i ≠ j := fun h => Finset.disjoint_left.1 hPN_disj hiP (h ▸ hjN)
        have h1 := h1sq i j hij
        nlinarith
      -- Upper bound on diagonal sums via Cauchy–Schwarz:
      -- `∑_{i,j ∈ T} x_i x_j d_{ij}² ≤ D² * (S² - ∑_{i ∈ T} x_i²) ≤ D² * (1 - 1/|T|) * S²`
      have hdiag_le : ∀ (T : Finset (Fin 4)) (x : Fin 4 → ℝ),
          (∀ i ∈ T, 0 ≤ x i) →
          ∑ i ∈ T, x i = S →
          ∑ i ∈ T, ∑ j ∈ T, x i * x j * dist (p i) (p j) ^ 2 ≤
            D ^ 2 * (S ^ 2 - ∑ i ∈ T, x i ^ 2) := by
        intro T x hx0 hxS
        have hterm : ∀ i ∈ T, ∑ j ∈ T, x i * x j * dist (p i) (p j) ^ 2 ≤
            D ^ 2 * (x i * S - x i ^ 2) := fun i hi => by
          have h1 : ∑ j ∈ T, x i * x j * dist (p i) (p j) ^ 2 ≤
              ∑ j ∈ T, (if j = i then 0 else x i * x j * D ^ 2) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            split_ifs with hji
            · subst hji; simp
            · have := hDsq i j
              have hprod : 0 ≤ x i * x j := mul_nonneg (hx0 i hi) (hx0 j hj)
              nlinarith
          have h2 : ∑ j ∈ T, (if j = i then 0 else x i * x j * D ^ 2) =
              D ^ 2 * (x i * S - x i ^ 2) := by
            have hadd : ∑ j ∈ T, (if j = i then 0 else x i * x j * D ^ 2) + x i * x i * D ^ 2 =
                ∑ j ∈ T, x i * x j * D ^ 2 := by
              rw [← Finset.add_sum_erase T (fun j => if j = i then 0 else x i * x j * D ^ 2) hi,
                ← Finset.add_sum_erase T (fun j => x i * x j * D ^ 2) hi,
                ite_eq_left rfl, zero_add, add_comm]
              congr 1
              refine Finset.sum_congr rfl (fun j hj => by
                rw [ite_eq_right (Finset.ne_of_mem_erase hj)])
            have hfull : ∑ j ∈ T, x i * x j * D ^ 2 = D ^ 2 * (x i * S) := by
              rw [← hxS, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by ring)
            linarith
          linarith
        calc ∑ i ∈ T, ∑ j ∈ T, x i * x j * dist (p i) (p j) ^ 2
            ≤ ∑ i ∈ T, D ^ 2 * (x i * S - x i ^ 2) := Finset.sum_le_sum hterm
          _ = D ^ 2 * ((∑ i ∈ T, x i) * S - ∑ i ∈ T, x i ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = D ^ 2 * (S ^ 2 - ∑ i ∈ T, x i ^ 2) := by rw [hxS]; ring
      -- Case split on `(P.card, N.card) ∈ {(1,1), (1,2), (1,3), (2,2)}`
      have hcases : (P.card = 1 ∧ N.card ≤ 3) ∨ (P.card = 2 ∧ N.card = 2) := by omega
      rcases hcases with ⟨hP1, hN3⟩ | ⟨hP2, hN2⟩
      · -- Case `|P| = 1`: `P`-sum is 0, `N`-sum `≤ D² * (2/3) * S²`, so `2 S² ≤ (2/3) D² S² ⇒ D² ≥ 3`
        obtain ⟨i₀, hPeq⟩ := Finset.card_eq_one.1 hP1
        have hP_sum_zero : ∑ i ∈ P, ∑ j ∈ P, w i * w j * dist (p i) (p j) ^ 2 = 0 := by
          simp [hPeq]
        have hN_sq : S ^ 2 ≤ (N.card : ℝ) * ∑ j ∈ N, (-w j) ^ 2 := by
          have hnn : 0 ≤ ∑ i ∈ N, ∑ j ∈ N, ((-w i) - (-w j)) ^ 2 :=
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          have hexp : ∑ i ∈ N, ∑ j ∈ N, ((-w i) - (-w j)) ^ 2 =
              2 * (N.card : ℝ) * (∑ j ∈ N, (-w j) ^ 2) - 2 * (∑ j ∈ N, (-w j)) ^ 2 := by
            have hinner : ∀ i ∈ N, ∑ j ∈ N, ((-w i) - (-w j)) ^ 2 =
                (N.card : ℝ) * (-w i) ^ 2 - 2 * (-w i) * (∑ j ∈ N, (-w j)) +
                  ∑ j ∈ N, (-w j) ^ 2 := fun i _ => by
              have h1 : ∀ j ∈ N, ((-w i) - (-w j)) ^ 2 =
                  (-w i) ^ 2 - 2 * (-w i) * (-w j) + (-w j) ^ 2 := fun j _ => by ring
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
          rw [hexp, ← hsum_PN] at hnn
          linarith
        have hN_le3 : (N.card : ℝ) ≤ 3 := by exact_mod_cast hN3
        have hN_sum_sq : S ^ 2 / 3 ≤ ∑ j ∈ N, (-w j) ^ 2 := by
          have hnn : 0 ≤ ∑ j ∈ N, (-w j) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          nlinarith only [hN_sq, hN_le3, hnn]
        have hN_diag := hdiag_le N (fun j => -w j)
          (fun j hj => by have := (Finset.mem_filter.1 hj).2; linarith) hsum_PN.symm
        have hD2_ge3 : 3 ≤ D ^ 2 := by
          have hS2pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
          have hcomb : 2 * S ^ 2 ≤ D ^ 2 * (2 / 3 * S ^ 2) := by
            calc 2 * S ^ 2
                ≤ 2 * ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) * dist (p i) (p j) ^ 2 := by
                  linarith only [hcross_ge]
              _ = ∑ i ∈ N, ∑ j ∈ N, (-w i) * (-w j) * dist (p i) (p j) ^ 2 := by
                  linarith only [hdouble_PN, hP_sum_zero]
              _ ≤ D ^ 2 * (S ^ 2 - ∑ j ∈ N, (-w j) ^ 2) := hN_diag
              _ ≤ D ^ 2 * (2 / 3 * S ^ 2) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hN_sum_sq]) (sq_nonneg D)
          nlinarith only [hcomb, hS2pos]
        exact ⟨by linarith only [hD2_ge3], fun h => by linarith only [hD2_ge3, h]⟩
      · -- Case `|P| = 2, |N| = 2`: exact 2+2 case!
        obtain ⟨i₀, i₁, hi01, hPeq⟩ := Finset.card_eq_two.1 hP2
        obtain ⟨j₀, j₁, hj01, hNeq⟩ := Finset.card_eq_two.1 hN2
        set a₀ := w i₀; set a₁ := w i₁; set b₀ := -w j₀; set b₁ := -w j₁
        have hi0P : i₀ ∈ P := by rw [hPeq]; simp
        have hi1P : i₁ ∈ P := by rw [hPeq]; simp
        have hj0N : j₀ ∈ N := by rw [hNeq]; simp
        have hj1N : j₁ ∈ N := by rw [hNeq]; simp
        have ha0 : 0 < a₀ := (Finset.mem_filter.1 hi0P).2
        have ha1 : 0 < a₁ := (Finset.mem_filter.1 hi1P).2
        have hb0 : 0 < b₀ := by have := (Finset.mem_filter.1 hj0N).2; linarith
        have hb1 : 0 < b₁ := by have := (Finset.mem_filter.1 hj1N).2; linarith
        have haS : a₀ + a₁ = S := by
          simp [S, hPeq, Finset.sum_pair hi01, a₀, a₁]
        have hbS : b₀ + b₁ = S := by
          have h := hsum_PN.symm
          simpa [S, hNeq, Finset.sum_pair hj01, b₀, b₁] using h
        have hP_exact : ∑ i ∈ P, ∑ j ∈ P, w i * w j * dist (p i) (p j) ^ 2 =
            2 * a₀ * a₁ * dist (p i₀) (p i₁) ^ 2 := by
          simp only [hPeq, Finset.sum_pair hi01, dist_self, zero_pow two_ne_zero, mul_zero,
            add_zero, zero_add, dist_comm (p i₁) (p i₀)]
          ring
        have hN_exact : ∑ i ∈ N, ∑ j ∈ N, (-w i) * (-w j) * dist (p i) (p j) ^ 2 =
            2 * b₀ * b₁ * dist (p j₀) (p j₁) ^ 2 := by
          simp only [hNeq, Finset.sum_pair hj01, dist_self, zero_pow two_ne_zero, mul_zero,
            add_zero, zero_add, dist_comm (p j₁) (p j₀)]
          ring
        have hcross_exact : ∑ i ∈ P, ∑ j ∈ N, w i * (-w j) * dist (p i) (p j) ^ 2 =
            a₀ * b₀ * dist (p i₀) (p j₀) ^ 2 + a₀ * b₁ * dist (p i₀) (p j₁) ^ 2 +
            a₁ * b₀ * dist (p i₁) (p j₀) ^ 2 + a₁ * b₁ * dist (p i₁) (p j₁) ^ 2 := by
          simp only [hPeq, hNeq, Finset.sum_pair hi01, Finset.sum_pair hj01, a₀, a₁, b₀, b₁]
          ring
        have hbal : a₀ * a₁ * dist (p i₀) (p i₁) ^ 2 + b₀ * b₁ * dist (p j₀) (p j₁) ^ 2 =
            a₀ * b₀ * dist (p i₀) (p j₀) ^ 2 + a₀ * b₁ * dist (p i₀) (p j₁) ^ 2 +
            a₁ * b₀ * dist (p i₁) (p j₀) ^ 2 + a₁ * b₁ * dist (p i₁) (p j₁) ^ 2 := by
          linarith [hdouble_PN, hP_exact, hN_exact, hcross_exact]
        have hab_le : 4 * (a₀ * a₁) ≤ S ^ 2 := by rw [← haS]; nlinarith only [sq_nonneg (a₀ - a₁)]
        have hbb_le : 4 * (b₀ * b₁) ≤ S ^ 2 := by rw [← hbS]; nlinarith only [sq_nonneg (b₀ - b₁)]
        have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
        have ha0a1_pos : 0 < a₀ * a₁ := mul_pos ha0 ha1
        have hb0b1_pos : 0 < b₀ * b₁ := mul_pos hb0 hb1
        have hD2_ge2 : 2 ≤ D ^ 2 := by
          have h1 : S ^ 2 ≤ a₀ * a₁ * D ^ 2 + b₀ * b₁ * D ^ 2 := by
            have hd1 := hDsq i₀ i₁; have hd2 := hDsq j₀ j₁
            nlinarith only [hcross_ge, hcross_exact, hbal, hd1, hd2, ha0a1_pos, hb0b1_pos]
          nlinarith only [h1, hab_le, hbb_le, hS2_pos, sq_nonneg D]
        refine ⟨hD2_ge2, fun hD2 => ?_⟩
        -- Equality forces `a₀ = a₁ = b₀ = b₁ = S/2`, unit edges, and diagonals `√2`!
        have hne_i0j0 : i₀ ≠ j₀ := fun h => Finset.disjoint_left.1 hPN_disj hi0P (h ▸ hj0N)
        have hne_i0j1 : i₀ ≠ j₁ := fun h => Finset.disjoint_left.1 hPN_disj hi0P (h ▸ hj1N)
        have hne_i1j0 : i₁ ≠ j₀ := fun h => Finset.disjoint_left.1 hPN_disj hi1P (h ▸ hj0N)
        have hne_i1j1 : i₁ ≠ j₁ := fun h => Finset.disjoint_left.1 hPN_disj hi1P (h ▸ hj1N)
        have hd_i0i1 : dist (p i₀) (p i₁) ^ 2 ≤ 2 := hD2 ▸ hDsq i₀ i₁
        have hd_j0j1 : dist (p j₀) (p j₁) ^ 2 ≤ 2 := hD2 ▸ hDsq j₀ j₁
        have hd_i0j0_ge : 1 ≤ dist (p i₀) (p j₀) ^ 2 := h1sq i₀ j₀ hne_i0j0
        have hd_i0j1_ge : 1 ≤ dist (p i₀) (p j₁) ^ 2 := h1sq i₀ j₁ hne_i0j1
        have hd_i1j0_ge : 1 ≤ dist (p i₁) (p j₀) ^ 2 := h1sq i₁ j₀ hne_i1j0
        have hd_i1j1_ge : 1 ≤ dist (p i₁) (p j₁) ^ 2 := h1sq i₁ j₁ hne_i1j1
        have htight : a₀ * a₁ * 2 + b₀ * b₁ * 2 = S ^ 2 := by
          have h1 : S ^ 2 ≤ a₀ * a₁ * dist (p i₀) (p i₁) ^ 2 + b₀ * b₁ * dist (p j₀) (p j₁) ^ 2 := by
            linarith only [hcross_ge, hcross_exact, hbal]
          nlinarith only [h1, hd_i0i1, hd_j0j1, ha0a1_pos, hb0b1_pos, hab_le, hbb_le]
        have ha_sq : (a₀ + a₁) ^ 2 = S ^ 2 := by rw [haS]
        have hb_sq : (b₀ + b₁) ^ 2 = S ^ 2 := by rw [hbS]
        have ha_eq : a₀ = a₁ := by nlinarith only [htight, ha_sq, hb_sq, sq_nonneg (a₀ - a₁), sq_nonneg (b₀ - b₁)]
        have hb_eq : b₀ = b₁ := by nlinarith only [htight, ha_sq, hb_sq, sq_nonneg (a₀ - a₁), sq_nonneg (b₀ - b₁)]
        have hab_eq : a₀ = b₀ := by linarith only [haS, hbS, ha_eq, hb_eq]
        have hdj0j1 : dist (p j₀) (p j₁) ^ 2 = 2 := by
          have h1 : S ^ 2 ≤ a₀ * a₁ * dist (p i₀) (p i₁) ^ 2 + b₀ * b₁ * dist (p j₀) (p j₁) ^ 2 := by
            linarith only [hcross_ge, hcross_exact, hbal]
          nlinarith only [h1, htight, hd_i0i1, hd_j0j1, ha0a1_pos, hb0b1_pos]
        have hsum_excess : a₀ * b₀ * (dist (p i₀) (p j₀) ^ 2 - 1) + a₀ * b₁ * (dist (p i₀) (p j₁) ^ 2 - 1) +
            a₁ * b₀ * (dist (p i₁) (p j₀) ^ 2 - 1) + a₁ * b₁ * (dist (p i₁) (p j₁) ^ 2 - 1) ≤ 0 := by
          have hS2eq : a₀ * b₀ + a₀ * b₁ + a₁ * b₀ + a₁ * b₁ = S ^ 2 := by
            calc a₀ * b₀ + a₀ * b₁ + a₁ * b₀ + a₁ * b₁ = (a₀ + a₁) * (b₀ + b₁) := by ring
              _ = S ^ 2 := by rw [haS, hbS, sq]
          nlinarith only [hbal, htight, hS2eq, hd_i0i1, hd_j0j1, ha0a1_pos, hb0b1_pos]
        have ha0b0 : 0 < a₀ * b₀ := mul_pos ha0 hb0
        have ha0b1 : 0 < a₀ * b₁ := mul_pos ha0 hb1
        have ha1b0 : 0 < a₁ * b₀ := mul_pos ha1 hb0
        have ha1b1 : 0 < a₁ * b₁ := mul_pos ha1 hb1
        have hdi0j0_sq : dist (p i₀) (p j₀) ^ 2 = 1 := by
          nlinarith only [hsum_excess, hd_i0j0_ge, hd_i0j1_ge, hd_i1j0_ge, hd_i1j1_ge,
            ha0b0, ha0b1, ha1b0, ha1b1]
        have hdi0j1_sq : dist (p i₀) (p j₁) ^ 2 = 1 := by
          nlinarith only [hsum_excess, hd_i0j0_ge, hd_i0j1_ge, hd_i1j0_ge, hd_i1j1_ge,
            ha0b0, ha0b1, ha1b0, ha1b1]
        have hdi0j0 : dist (p i₀) (p j₀) = 1 := by
          nlinarith only [hdi0j0_sq, dist_nonneg (x := p i₀) (y := p j₀)]
        have hdi0j1 : dist (p i₀) (p j₁) = 1 := by
          nlinarith only [hdi0j1_sq, dist_nonneg (x := p i₀) (y := p j₁)]
        have huniv : ({i₀, i₁, j₀, j₁} : Finset (Fin 4)) = Finset.univ := by
          have hPN_eq : P ∪ N = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [Finset.card_union_of_disjoint hPN_disj, hP2, hN2]; simp)
          rw [← hPN_eq, hPeq, hNeq]
          ext k
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
        have hpara : p i₀ + p i₁ = p j₀ + p j₁ := by
          have hsum_vec : ∑ k : Fin 4, w k • p k = 0 := by
            rw [Fin.sum_univ_four]; exact hw_vec
          have hPN_eq : P ∪ N = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [Finset.card_union_of_disjoint hPN_disj, hP2, hN2]; simp)
          rw [← hPN_eq, Finset.sum_union hPN_disj, hPeq, hNeq,
            Finset.sum_pair hi01, Finset.sum_pair hj01] at hsum_vec
          have hstep : a₀ • (p i₀ + p i₁) = a₀ • (p j₀ + p j₁) := by
            have h1 : w i₀ = a₀ := rfl
            have h2 : w i₁ = a₀ := ha_eq.symm
            have h3 : w j₀ = -a₀ := by linarith only [hab_eq]
            have h4 : w j₁ = -a₀ := by linarith only [hab_eq, hb_eq]
            rw [h1, h2, h3, h4] at hsum_vec
            apply sub_eq_zero.1
            rw [smul_add, smul_add]
            simp only [neg_smul] at hsum_vec
            rw [← hsum_vec]
            abel
          exact smul_right_injective Plane ha0.ne' hstep
        exact ⟨i₀, i₁, j₀, j₁, huniv, hpara, hdi0j0, hdi0j1, hdj0j1⟩
    -- Apply `hcore` to `c` or `-c` depending on whether `|P| ≤ |N|`
    by_cases hle : (Finset.univ.filter (fun i : Fin 4 => 0 < c i)).card ≤
        (Finset.univ.filter (fun i : Fin 4 => c i < 0)).card
    · exact hcore c hc_sum hc_vec hc_ne hle
    · refine hcore (fun i => -c i) (by linarith) ?_ ?_ ?_
      · simp only [neg_smul]
        have h0 : -(c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + c 3 • p 3) = 0 := by rw [hc_vec, neg_zero]
        rw [← h0]; abel
      · obtain ⟨i, hi⟩ := hc_ne; exact ⟨i, neg_ne_zero.2 hi⟩
      · have h1 : Finset.univ.filter (fun i : Fin 4 => 0 < -c i) =
            Finset.univ.filter (fun i : Fin 4 => c i < 0) := by
          ext i; simp
        have h2 : Finset.univ.filter (fun i : Fin 4 => -c i < 0) =
            Finset.univ.filter (fun i : Fin 4 => 0 < c i) := by
          ext i; simp
        rw [h1, h2]; omega

theorem minDiam_four : minDiam 4 = Real.sqrt 2 := by
  set q₀ : Plane := !₂[0, 0]
  set q₁ : Plane := !₂[1, 0]
  set q₂ : Plane := !₂[0, 1]
  set q₃ : Plane := !₂[1, 1]
  have hd01 : dist q₀ q₁ = 1 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [q₀, q₁]
  have hd02 : dist q₀ q₂ = 1 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [q₀, q₂]
  have hd13 : dist q₁ q₃ = 1 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [q₁, q₃]
  have hd23 : dist q₂ q₃ = 1 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [q₂, q₃]
  have hd03 : dist q₀ q₃ = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [q₀, q₃]; norm_num
  have hd12 : dist q₁ q₂ = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [q₁, q₂]; norm_num
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hmem : unitSquare ∈ separatedSets 4 := by
    have h01 : q₀ ≠ q₁ := fun h => by rw [h, dist_self] at hd01; norm_num at hd01
    have h02 : q₀ ≠ q₂ := fun h => by rw [h, dist_self] at hd02; norm_num at hd02
    have h03 : q₀ ≠ q₃ := fun h => by rw [h, dist_self] at hd03; linarith
    have h12 : q₁ ≠ q₂ := fun h => by rw [h, dist_self] at hd12; linarith
    have h13 : q₁ ≠ q₃ := fun h => by rw [h, dist_self] at hd13; norm_num at hd13
    have h23 : q₂ ≠ q₃ := fun h => by rw [h, dist_self] at hd23; norm_num at hd23
    refine ⟨?_, ?_⟩
    · change ({q₀, q₁, q₂, q₃} : Finset Plane).card = 4
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    · rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      simp only [unitSquare, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      change x = q₀ ∨ x = q₁ ∨ x = q₂ ∨ x = q₃ at hx
      change y = q₀ ∨ y = q₁ ∨ y = q₂ ∨ y = q₃ at hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | rw [hd01] | rw [hd02] | rw [hd13] | rw [hd23] |
          (rw [dist_comm, hd01]) | (rw [dist_comm, hd02]) | (rw [dist_comm, hd13]) |
          (rw [dist_comm, hd23]) | (rw [hd03]; exact h1le) | (rw [dist_comm, hd03]; exact h1le) |
          (rw [hd12]; exact h1le) | (rw [dist_comm, hd12]; exact h1le)
  have hle : minDiam 4 ≤ Real.sqrt 2 := by
    refine (minDiam_le_of_mem hmem).trans ?_
    apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro x hx y hy
    simp only [unitSquare, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    change x = q₀ ∨ x = q₁ ∨ x = q₂ ∨ x = q₃ at hx
    change y = q₀ ∨ y = q₁ ∨ y = q₂ ∨ y = q₃ at hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | simp [Real.sqrt_nonneg] | (rw [hd01]; exact h1le) | (rw [dist_comm, hd01]; exact h1le) |
        (rw [hd02]; exact h1le) | (rw [dist_comm, hd02]; exact h1le) |
        (rw [hd13]; exact h1le) | (rw [dist_comm, hd13]; exact h1le) |
        (rw [hd23]; exact h1le) | (rw [dist_comm, hd23]; exact h1le) |
        rw [hd03] | rw [dist_comm, hd03] | rw [hd12] | rw [dist_comm, hd12]
  have hge : Real.sqrt 2 ≤ minDiam 4 := by
    obtain ⟨A, hA⟩ := exists_isMinimiser 4
    let e : Fin 4 ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hA.1.1])).symm
    let p : Fin 4 → Plane := fun i => (e i).1
    have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
    have hsep : ∀ i j : Fin 4, i ≠ j → (1 : ℝ) ≤ dist (p i) (p j) := fun i j hij =>
      hsepA (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
    have hdiam : ∀ i j : Fin 4, dist (p i) (p j) ≤ minDiam 4 := fun i j => by
      rw [← hA.diam_eq]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (e i).2 (e j).2
    have hsq := (four_point_diam_sq_ge_two p (minDiam_nonneg 4) hsep hdiam).1
    exact Real.sqrt_le_iff.2 ⟨minDiam_nonneg 4, hsq⟩
  exact le_antisymm hle hge

theorem h_four : h 4 = 1 := by
  refine h_eq_one_of_forall_congruent unitSquare (fun A hA => ?_)
  let e : Fin 4 ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hA.1.1])).symm
  let p : Fin 4 → Plane := fun i => (e i).1
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hsep : ∀ i j : Fin 4, i ≠ j → (1 : ℝ) ≤ dist (p i) (p j) := fun i j hij =>
    hsepA (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  have hdiam : ∀ i j : Fin 4, dist (p i) (p j) ≤ Real.sqrt 2 := fun i j => by
    have h := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (e i).2 (e j).2
    rwa [hA.diam_eq, minDiam_four] at h
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨i₀, i₁, j₀, j₁, huniv, hpara, hd1, hd2, hdiag⟩ :=
    (four_point_diam_sq_ge_two p (Real.sqrt_nonneg _) hsep hdiam).2 hsq2
  set e₁ : Plane := p j₀ - p i₀
  set e₂ : Plane := p j₁ - p i₀
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd1]
  have he₂ : ‖e₂‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd2]
  have horth : inner ℝ e₁ e₂ = 0 := by
    have hsub : e₁ - e₂ = p j₀ - p j₁ := by simp [e₁, e₂]
    have hnorm : ‖e₁ - e₂‖ ^ 2 = 2 := by rw [hsub, ← dist_eq_norm, hdiag]
    have h := norm_sub_sq_real e₁ e₂
    rw [hnorm, he₁, he₂] at h
    linarith
  refine congruent_symm ⟨orthoFrameIsometry (p i₀) e₁ e₂ he₁ he₂ horth, ?_⟩
  have hf0 : orthoFrameIsometry (p i₀) e₁ e₂ he₁ he₂ horth !₂[0, 0] = p i₀ := by
    simp [orthoFrameIsometry_apply]
  have hf1 : orthoFrameIsometry (p i₀) e₁ e₂ he₁ he₂ horth !₂[1, 0] = p j₀ := by
    simp only [orthoFrameIsometry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      zero_smul, add_zero, e₁]; abel
  have hf2 : orthoFrameIsometry (p i₀) e₁ e₂ he₁ he₂ horth !₂[0, 1] = p j₁ := by
    simp only [orthoFrameIsometry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      zero_smul, add_zero, e₂]; abel
  have hf3 : orthoFrameIsometry (p i₀) e₁ e₂ he₁ he₂ horth !₂[1, 1] = p i₁ := by
    simp only [orthoFrameIsometry_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, e₁, e₂]
    have h1 : p i₀ + (p j₀ - p i₀) + (p j₁ - p i₀) = p j₀ + p j₁ - p i₀ := by abel
    rw [h1, ← hpara]; abel
  ext x
  simp only [unitSquare, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, hf0, hf1, hf2, hf3, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact (e _).2
  · intro hxA
    let k : Fin 4 := e.symm ⟨x, hxA⟩
    have hpk : p k = x := by simp [p, k]
    have hk : k ∈ ({i₀, i₁, j₀, j₁} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · left; exact hpk.symm
    · right; right; right; exact hpk.symm
    · right; left; exact hpk.symm
    · right; right; left; exact hpk.symm

/-! ### 4. Regular Unit-Side Heptagon + Free Central Rattler (`n = 8`) -/

/-- Exact circumradius `R₇ = 1 / (2 sin(π/7))` of the regular unit-side heptagon. -/
noncomputable def heptagonRadius : ℝ := 1 / (2 * Real.sin (Real.pi / 7))

/-- Exact diameter `D₈ = 1 / (2 sin(π/14))` of the regular unit-side heptagon
(proved optimal for `n = 8` by Bezdek–Fodor 1999). -/
noncomputable def heptagonDiam : ℝ := 1 / (2 * Real.sin (Real.pi / 14))

/-- Vertex `k` (`k : Fin 7`) of the regular unit-side heptagon centred at the origin. -/
noncomputable def heptagonVertex (k : Fin 7) : Plane :=
  !₂[heptagonRadius * Real.cos (2 * (k : ℝ) * Real.pi / 7),
     heptagonRadius * Real.sin (2 * (k : ℝ) * Real.pi / 7)]

/-- The 8-point Bezdek–Fodor configuration: regular unit-side heptagon + free central point `0`. -/
noncomputable def heptagonWithCenter : Finset Plane :=
  insert (0 : Plane) (Finset.univ.image heptagonVertex)

private lemma heptagonRadius_pos : 0 < heptagonRadius := by
  unfold heptagonRadius
  have hsin : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  positivity

private lemma one_lt_heptagonRadius : 1 < heptagonRadius := by
  unfold heptagonRadius
  have hsin_pos : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / 7) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [one_lt_div (by positivity)]
  linarith

private lemma heptagonRadius_lt_heptagonDiam : heptagonRadius < heptagonDiam := by
  unfold heptagonRadius heptagonDiam
  have h14_pos : 0 < Real.sin (Real.pi / 14) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hlt : Real.sin (Real.pi / 14) < Real.sin (Real.pi / 7) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma heptagon_chord_formula (j k : Fin 7) :
    dist (heptagonVertex j) (heptagonVertex k) =
      2 * heptagonRadius * |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / 7)| := by
  set α : ℝ := 2 * (j : ℝ) * Real.pi / 7
  set β : ℝ := 2 * (k : ℝ) * Real.pi / 7
  have hhalf : (α - β) / 2 = ((j : ℝ) - (k : ℝ)) * Real.pi / 7 := by simp only [α, β]; ring
  have hsq : dist (heptagonVertex j) (heptagonVertex k) ^ 2 =
      (2 * heptagonRadius * |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / 7)|) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [heptagonVertex, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcos_sub := Real.cos_sub α β
    have hsc_a := Real.sin_sq_add_cos_sq α
    have hsc_b := Real.sin_sq_add_cos_sq β
    have hhalf_cos : 1 - Real.cos (α - β) = 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((α - β) / 2)
      have hmul : 2 * ((α - β) / 2) = α - β := by ring
      rw [hmul] at h2
      have hsc := Real.sin_sq_add_cos_sq ((α - β) / 2)
      linarith
    rw [← hhalf]
    calc (heptagonRadius * Real.cos α - heptagonRadius * Real.cos β) ^ 2 +
          (heptagonRadius * Real.sin α - heptagonRadius * Real.sin β) ^ 2
        = heptagonRadius ^ 2 *
            ((Real.sin α ^ 2 + Real.cos α ^ 2) + (Real.sin β ^ 2 + Real.cos β ^ 2) -
              2 * (Real.cos α * Real.cos β + Real.sin α * Real.sin β)) := by ring
      _ = heptagonRadius ^ 2 * (2 * (1 - Real.cos (α - β))) := by rw [hsc_a, hsc_b, hcos_sub]; ring
      _ = heptagonRadius ^ 2 * (4 * Real.sin ((α - β) / 2) ^ 2) := by rw [hhalf_cos]; ring
      _ = (2 * heptagonRadius * |Real.sin ((α - β) / 2)|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  have hrhs0 : 0 ≤ 2 * heptagonRadius * |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / 7)| :=
    mul_nonneg (mul_nonneg zero_le_two heptagonRadius_pos.le) (abs_nonneg _)
  nlinarith [dist_nonneg (x := heptagonVertex j) (y := heptagonVertex k)]

private lemma heptagon_sin_identity :
    2 * heptagonRadius * Real.sin (3 * Real.pi / 7) = heptagonDiam := by
  unfold heptagonRadius heptagonDiam
  have h7 : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h14 : 0 < Real.sin (Real.pi / 14) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  -- `2 sin(π/14) sin(3π/7) = cos(5π/14) - cos(π/2) = sin(π/7)`
  have hprod : 2 * Real.sin (Real.pi / 14) * Real.sin (3 * Real.pi / 7) = Real.sin (Real.pi / 7) := by
    have h1 := Real.cos_sub (3 * Real.pi / 7) (Real.pi / 14)
    have h2 := Real.cos_add (3 * Real.pi / 7) (Real.pi / 14)
    have hdiff : 3 * Real.pi / 7 - Real.pi / 14 = Real.pi / 2 - Real.pi / 7 := by ring
    have hsum : 3 * Real.pi / 7 + Real.pi / 14 = Real.pi / 2 := by ring
    rw [hdiff, Real.cos_pi_div_two_sub] at h1
    rw [hsum, Real.cos_pi_div_two] at h2
    linarith
  field_simp [h7.ne', h14.ne']
  rw [show Real.pi * 3 / 7 = 3 * Real.pi / 7 by ring]
  linarith

private lemma heptagon_chord_bounds (j k : Fin 7) (hjk : j ≠ k) :
    (1 : ℝ) ≤ dist (heptagonVertex j) (heptagonVertex k) ∧
      dist (heptagonVertex j) (heptagonVertex k) ≤ heptagonDiam := by
  rw [heptagon_chord_formula]
  have h7_pos : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_bounds : Real.sin (Real.pi / 7) ≤ |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / 7)| ∧
      |Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / 7)| ≤ Real.sin (3 * Real.pi / 7) := by
    have h12 : Real.sin (Real.pi / 7) ≤ Real.sin (2 * Real.pi / 7) :=
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le
    have h23 : Real.sin (2 * Real.pi / 7) ≤ Real.sin (3 * Real.pi / 7) :=
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le
    have hpos1 : 0 ≤ Real.sin (Real.pi / 7) := h7_pos.le
    have hpos2 : 0 ≤ Real.sin (2 * Real.pi / 7) := hpos1.trans h12
    have hpos3 : 0 ≤ Real.sin (3 * Real.pi / 7) := hpos2.trans h23
    -- Reduce `|sin((j - k) π / 7)|` to `sin(m π / 7)` for `m ∈ {1, 2, 3}`
    have hsym : ∀ d : ℕ, 1 ≤ d → d ≤ 6 →
        Real.sin (Real.pi / 7) ≤ |Real.sin ((d : ℝ) * Real.pi / 7)| ∧
          |Real.sin ((d : ℝ) * Real.pi / 7)| ≤ Real.sin (3 * Real.pi / 7) := by
      intro d hd1 hd6
      have hd_or : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases hd_or with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [abs_of_nonneg hpos1, h12.trans h23]
      · simp [abs_of_nonneg hpos2, h12, h23]
      · simp [abs_of_nonneg hpos3, h12.trans h23]
      · push_cast
        have h4 : (4 : ℝ) * Real.pi / 7 = Real.pi - 3 * Real.pi / 7 := by ring
        rw [h4, Real.sin_pi_sub, abs_of_nonneg hpos3]
        exact ⟨h12.trans h23, le_rfl⟩
      · push_cast
        have h5 : (5 : ℝ) * Real.pi / 7 = Real.pi - 2 * Real.pi / 7 := by ring
        rw [h5, Real.sin_pi_sub, abs_of_nonneg hpos2]
        exact ⟨h12, h23⟩
      · push_cast
        have h6 : (6 : ℝ) * Real.pi / 7 = Real.pi - Real.pi / 7 := by ring
        rw [h6, Real.sin_pi_sub, abs_of_nonneg hpos1]
        exact ⟨le_rfl, h12.trans h23⟩
    rcases lt_or_gt_of_ne (show (j : ℕ) ≠ (k : ℕ) from fun h => hjk (Fin.ext h)) with hlt | hgt
    · have heq : ((j : ℝ) - (k : ℝ)) * Real.pi / 7 = -(((k : ℕ) - (j : ℕ) : ℕ) : ℝ) * Real.pi / 7 := by
        rw [Nat.cast_sub hlt.le]; ring
      rw [heq, show -(((k : ℕ) - (j : ℕ) : ℕ) : ℝ) * Real.pi / 7 =
          -((((k : ℕ) - (j : ℕ) : ℕ) : ℝ) * Real.pi / 7) by ring, Real.sin_neg, abs_neg]
      exact hsym ((k : ℕ) - (j : ℕ)) (by omega) (by omega)
    · have heq : ((j : ℝ) - (k : ℝ)) * Real.pi / 7 = (((j : ℕ) - (k : ℕ) : ℕ) : ℝ) * Real.pi / 7 := by
        rw [Nat.cast_sub hgt.le]
      rw [heq]
      exact hsym ((j : ℕ) - (k : ℕ)) (by omega) (by omega)
  constructor
  · have h1 : 2 * heptagonRadius * Real.sin (Real.pi / 7) = 1 := by
      unfold heptagonRadius; field_simp [h7_pos.ne']
    nlinarith [heptagonRadius_pos, hsin_bounds.1]
  · rw [← heptagon_sin_identity]
    nlinarith [heptagonRadius_pos, hsin_bounds.2]

private lemma dist_zero_heptagonVertex (k : Fin 7) :
    dist (0 : Plane) (heptagonVertex k) = heptagonRadius := by
  have hsq : dist (0 : Plane) (heptagonVertex k) ^ 2 = heptagonRadius ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [heptagonVertex, PiLp.zero_apply, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_sub, neg_sq]
    have hsc := Real.sin_sq_add_cos_sq (2 * (k : ℝ) * Real.pi / 7)
    calc (heptagonRadius * Real.cos (2 * (k : ℝ) * Real.pi / 7)) ^ 2 +
          (heptagonRadius * Real.sin (2 * (k : ℝ) * Real.pi / 7)) ^ 2
        = heptagonRadius ^ 2 *
            (Real.sin (2 * (k : ℝ) * Real.pi / 7) ^ 2 + Real.cos (2 * (k : ℝ) * Real.pi / 7) ^ 2) := by
          ring
      _ = heptagonRadius ^ 2 := by rw [hsc, mul_one]
  nlinarith [dist_nonneg (x := (0 : Plane)) (y := heptagonVertex k), heptagonRadius_pos]

private lemma heptagonWithCenter_mem_and_diam :
    heptagonWithCenter ∈ separatedSets 8 ∧
      Metric.diam (heptagonWithCenter : Set Plane) = heptagonDiam := by
  classical
  have hinj : Function.Injective heptagonVertex := by
    intro j k heq
    by_contra hjk
    have h1 := (heptagon_chord_bounds j k hjk).1
    rw [heq, dist_self] at h1
    linarith
  have h0_notMem : (0 : Plane) ∉ Finset.univ.image heptagonVertex := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hmem
    have h := dist_zero_heptagonVertex k
    rw [hk, dist_self] at h
    linarith [heptagonRadius_pos]
  have hcard : heptagonWithCenter.card = 8 := by
    unfold heptagonWithCenter
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injective _ hinj,
      Finset.card_fin]
  have hsep : IsSeparated' 1 (heptagonWithCenter : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    simp only [heptagonWithCenter, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨k, rfl⟩
    · exact (hxy rfl).elim
    · rw [dist_zero_heptagonVertex]; exact one_lt_heptagonRadius.le
    · rw [dist_comm, dist_zero_heptagonVertex]; exact one_lt_heptagonRadius.le
    · exact (heptagon_chord_bounds j k (fun h => hxy (by rw [h]))).1
  have hD8_pos : 0 < heptagonDiam := heptagonRadius_pos.trans heptagonRadius_lt_heptagonDiam
  have hdiam_le : Metric.diam (heptagonWithCenter : Set Plane) ≤ heptagonDiam := by
    apply Metric.diam_le_of_forall_dist_le hD8_pos.le
    intro x hx y hy
    simp only [heptagonWithCenter, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨k, rfl⟩
    · simp [hD8_pos.le]
    · rw [dist_zero_heptagonVertex]; exact heptagonRadius_lt_heptagonDiam.le
    · rw [dist_comm, dist_zero_heptagonVertex]; exact heptagonRadius_lt_heptagonDiam.le
    · by_cases hjk : j = k
      · subst hjk; simp [hD8_pos.le]
      · exact (heptagon_chord_bounds j k hjk).2
  have hdiam_ge : heptagonDiam ≤ Metric.diam (heptagonWithCenter : Set Plane) := by
    have h3 : dist (heptagonVertex 3) (heptagonVertex 0) = heptagonDiam := by
      rw [heptagon_chord_formula]
      have hpos : 0 ≤ Real.sin (3 * Real.pi / 7) :=
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
      have heq : (((3 : Fin 7) : ℝ) - ((0 : Fin 7) : ℝ)) * Real.pi / 7 = 3 * Real.pi / 7 := by
        norm_num
      rw [heq, abs_of_nonneg hpos, heptagon_sin_identity]
    rw [← h3]
    exact Metric.dist_le_diam_of_mem heptagonWithCenter.finite_toSet.isBounded
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 3)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
  exact ⟨⟨hcard, hsep⟩, le_antisymm hdiam_le hdiam_ge⟩

/-- **Unconditional `n = 8` Diameter Upper Bound:** `minDiam 8 ≤ 1 / (2 sin(π/14))`. -/
theorem minDiam_eight_le : minDiam 8 ≤ 1 / (2 * Real.sin (Real.pi / 14)) := by
  obtain ⟨hmem, hdiam⟩ := heptagonWithCenter_mem_and_diam
  calc minDiam 8 ≤ Metric.diam (heptagonWithCenter : Set Plane) := minDiam_le_of_mem hmem
    _ = heptagonDiam := hdiam
    _ = 1 / (2 * Real.sin (Real.pi / 14)) := rfl

/-- **Bezdek–Fodor (1999) Conditional Continuum Theorem (`n = 8`):**
Assuming `minDiam 8 = 1 / (2 sin(π/14))` (Bezdek–Fodor 1999), the central point `0` of
`heptagonWithCenter` is a strictly free rattler (`1 < R₇ < D₈`), whence `h 8 = ⊤`
immediately via `h_eq_top_of_free_point`. -/
theorem h_eight_eq_top_of_minDiam_eq
    (hBF : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14))) : h 8 = ⊤ := by
  obtain ⟨hmem, hdiam⟩ := heptagonWithCenter_mem_and_diam
  have hmin : IsMinimiser 8 heptagonWithCenter :=
    isMinimiser_iff_diam_eq.2 ⟨hmem, hdiam.trans hBF.symm⟩
  have h0mem : (0 : Plane) ∈ heptagonWithCenter := Finset.mem_insert_self _ _
  refine h_eq_top_of_free_point (by omega) hmin h0mem ?_
  intro q hq hq0
  simp only [heptagonWithCenter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hq
  rcases hq with rfl | ⟨k, rfl⟩
  · exact (hq0 rfl).elim
  · rw [dist_zero_heptagonVertex, hdiam]
    exact ⟨one_lt_heptagonRadius, heptagonRadius_lt_heptagonDiam⟩

end Erdos103
