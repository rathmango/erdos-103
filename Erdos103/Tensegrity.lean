module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Caging
public import Erdos103.UnifiedCaging
public import Erdos103.BezdekFodor8
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Erdős Problem 103 — Global Collective Tensegrity, $2 \times 2$ Virial Tensor, & Stiemke Pinned-Interior Maxwell Rigidity

Self-contained `sorry`-free formalization upgrading the single-vertex obstructions
(`Release`, `Caging`, `UnifiedCaging`) to full $n$-body collective mechanics valid for all `n ≥ 2` / `n ≥ 4`:

1. **Collective Linear-Flow Release (`collective_linear_release_h_eq_top`, `∀ n ≥ 2`):**
   Any non-constant simultaneous velocity field `v : Plane → Plane` on an `n`-minimiser `A` with
   `0 ≤ ⟪p - q, v p - v q⟫` on every unit strut and `⟪p - q, v p - v q⟫ < 0 ∨ v p = v q` on every
   diametral cable produces a continuum of pairwise incongruent `n`-minimisers `F(t) = {p + t • v p}`
   via strict quadratic convexity of `sqSum (F t)` (`C₂ = ∑ ‖v p - v q‖² > 0`), forcing `h n = ⊤`
   with zero ODEs and zero implicit function theorem.
2. **Unconditional Global Equilibrium Self-Stress & $2 \times 2$ Virial Tensor
   (`exists_equilibrium_stress_of_isMinimiser`, `∀ n ≥ 2`, NO `h n < ⊤` hypothesis):**
   Every `n`-point diameter minimiser `A` (even when `h n = ⊤`) admits symmetric non-negative strut
   compressions `s` and cable tensions `c` (`∑_{A×A} c = 2`) satisfying:
   - exact global force equilibrium `∑_{q ∈ A} s p q • (p - q) = ∑_{q ∈ A} c p q • (p - q)` at every `p ∈ A`,
   - the exact scalar virial identity `∑_{A×A} s = 2 * D²`, and
   - the exact $2 \times 2$ directional virial tensor identity
     `∑_{A×A} s p q * ⟪p - q, u⟫² = ∑_{A×A} c p q * ⟪p - q, u⟫²` for every `u : Plane`.
   *(Mathematically this formalizes the classical KKT / Roth–Whiteley (1981) / Connelly (1982)
   tensegrity equilibrium and stress–virial tensor law directly for Erdős #103 minimisers via
   compact-hull Hahn–Banach.)*
3. **Stiemke (1915) Strictly-Positive Pinned-Interior Self-Stress & Maxwell (1864) Edge Bound
   (`pinned_interior_no_nonneg_mode`, `pinned_interior_ker_eq_bot`,
    `exists_pos_pinned_interior_stress`, `pinned_interior_maxwell_bound`, `∀ n ≥ 4`):**
   Whenever `h n < ⊤`, for **every** nonempty subset `S ⊆ A \ extremePts A` of non-extreme points
   (note: `A \ extremePts A = ∅` for the unique square `n = 4` and regular pentagon `n = 5`
   minimisers, so `S.Nonempty` is nonvacuous starting at the minimal examples `n = 6` [centred
   pentagon] and `n = 7` [centred hexagon]):
   - no nonzero pinned velocity field `v` (`v = 0` outside `S`) has `⟪p - q, v p - v q⟫ ≥ 0` on all
     incident unit struts;
   - the pinned rigidity operator `Φ_S` is injective (`ker Φ_S = ⊥`);
   - by Stiemke's theorem (1915, proved cleanly via `0 ∈ interior (convexHull dipoles)`), there exists a
     **strictly positive** symmetric pinned self-stress `λ p q > 0` on every incident unit strut
     balancing every vertex `p ∈ S`;
   - the number of unordered unit struts incident to `S` satisfies `2 * S.card + 1 ≤ (incidentUnitEdges A S).card`
     (Maxwell 1864).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8

/-! ### 1. Quadratic Strict Monotonicity & Collective Linear-Flow Release (P1.1) -/

/-- Any strictly convex quadratic `f(t) = c₀ + c₁ t + c₂ t²` with `c₂ > 0` is injective on
`(0, δ')` for some `0 < δ' ≤ δ`. -/
private lemma exists_injOn_quadratic {c₀ c₁ c₂ δ : ℝ} (hc₂ : 0 < c₂) (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      Set.InjOn (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2) (Set.Ioo 0 δ') := by
  let f : ℝ → ℝ := fun t => c₀ + c₁ * t + c₂ * t ^ 2
  have hdiff : ∀ t₁ t₂ : ℝ, f t₂ - f t₁ = (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂)) := by
    intro t₁ t₂; dsimp [f]; ring
  by_cases hc₁ : 0 ≤ c₁
  · refine ⟨δ, hδ, le_rfl, fun t₁ ht₁ t₂ ht₂ hfeq => ?_⟩
    change f t₁ = f t₂ at hfeq
    by_contra hne
    have hfac : (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂)) = 0 := by rw [← hdiff, hfeq, sub_self]
    have hpos : 0 < c₁ + c₂ * (t₁ + t₂) := by nlinarith only [hc₁, hc₂, ht₁.1, ht₂.1]
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right (ne_of_gt hpos))).symm
  · push Not at hc₁
    set δ' : ℝ := min δ ((-c₁) / (2 * c₂))
    have hδ'_pos : 0 < δ' := lt_min hδ (div_pos (by linarith) (by positivity))
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hδ'_half : 2 * c₂ * δ' ≤ -c₁ := by
      have h1 : δ' ≤ (-c₁) / (2 * c₂) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c₂)).1 h1
      linarith
    refine ⟨δ', hδ'_pos, hδ'_le, fun t₁ ht₁ t₂ ht₂ hfeq => ?_⟩
    change f t₁ = f t₂ at hfeq
    by_contra hne
    have hfac : (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂)) = 0 := by rw [← hdiff, hfeq, sub_self]
    have hneg : c₁ + c₂ * (t₁ + t₂) < 0 := by
      nlinarith only [hc₂, ht₁.2, ht₂.2, hδ'_half]
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right (ne_of_lt hneg))).symm

/-- Squared distance along a simultaneous linear flow `p + t • v p`. -/
private lemma dist_sq_linear_flow (p q vp vq : Plane) (t : ℝ) :
    dist (p + t • vp) (q + t • vq) ^ 2 =
      dist p q ^ 2 + 2 * t * inner ℝ (p - q) (vp - vq) + t ^ 2 * ‖vp - vq‖ ^ 2 := by
  have hsub : (p + t • vp) - (q + t • vq) = (p - q) + t • (vp - vq) := by
    rw [smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- **Collective Linear-Flow Release Theorem (`∀ n`):**
If `A` is an `n`-minimiser and `v : Plane → Plane` is any non-constant velocity field on `A`
satisfying `0 ≤ ⟪p - q, v p - v q⟫` on every unit strut and
`⟪p - q, v p - v q⟫ < 0 ∨ v p = v q` on every diametral cable, then `Erdos103.h n = ⊤`. -/
theorem collective_linear_release_h_eq_top {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A) (v : Plane → Plane)
    (hnonconst : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q)
    (hstrut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hcable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨ v p = v q) :
    h n = ⊤ := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  set P : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2)
  have hP_ne : P.Nonempty := by
    obtain ⟨p, hp, q, hq, hvpq⟩ := hnonconst
    have hpq : p ≠ q := fun h => hvpq (congrArg v h)
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩⟩
  -- For each distinct ordered pair `(p, q)`, define an explicit positive step clearance.
  let pairBound : Plane × Plane → ℝ := fun e =>
    let d := dist e.1 e.2
    let dv := ‖v e.1 - v e.2‖
    let sepB := if d = 1 then 1 else (d - 1) / (dv + 1)
    let cabB :=
      if d = D then
        if v e.1 = v e.2 then 1
        else (-2 * inner ℝ (e.1 - e.2) (v e.1 - v e.2)) / (dv ^ 2 + 1)
      else (D - d) / (dv + 1)
    min sepB cabB
  have hpairBound_pos : ∀ e ∈ P, 0 < pairBound e := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    have hd_ge1 : 1 ≤ dist e.1 e.2 := hAsep hp hq hne
    have hd_leD : dist e.1 e.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hdv_nn : 0 ≤ ‖v e.1 - v e.2‖ := norm_nonneg _
    dsimp only [pairBound]
    apply lt_min
    · split_ifs with h1
      · norm_num
      · exact div_pos (sub_pos.2 (lt_of_le_of_ne hd_ge1 (Ne.symm h1))) (by linarith)
    · split_ifs with hD hv
      · norm_num
      · have hlt : inner ℝ (e.1 - e.2) (v e.1 - v e.2) < 0 :=
          (hcable e.1 hp e.2 hq hne hD).resolve_right hv
        exact div_pos (by linarith) (by positivity)
      · exact div_pos (sub_pos.2 (lt_of_le_of_ne hd_leD hD)) (by linarith)
  set δ : ℝ := (P.image pairBound).min' (hP_ne.image pairBound)
  have hδ_pos : 0 < δ := by
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image pairBound).min'_mem (hP_ne.image pairBound))
    dsimp only [δ]
    rw [← heq]
    exact hpairBound_pos e heP
  have hδ_le : ∀ e ∈ P, δ ≤ pairBound e := fun e he =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem pairBound he)
  -- For every `t ∈ (0, δ)` and every distinct pair `(p, q) ∈ P`, `1 ≤ dist_t ≤ D`.
  have hpair_ok : ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (1 : ℝ) ≤ dist (p + t • v p) (q + t • v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ D := by
    intro t ht p hp q hq hpq
    have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
    have ht_le : t < pairBound (p, q) := lt_of_lt_of_le ht.2 (hδ_le (p, q) heP)
    have ht_sep : t < (if dist p q = 1 then 1 else (dist p q - 1) / (‖v p - v q‖ + 1)) :=
      lt_of_lt_of_le ht_le (min_le_left _ _)
    have ht_cab : t < (if dist p q = D then
        if v p = v q then 1 else (-2 * inner ℝ (p - q) (v p - v q)) / (‖v p - v q‖ ^ 2 + 1)
      else (D - dist p q) / (‖v p - v q‖ + 1)) :=
      lt_of_lt_of_le ht_le (min_le_right _ _)
    have hdv_nn : 0 ≤ ‖v p - v q‖ := norm_nonneg _
    have hflow := dist_sq_linear_flow p q (v p) (v q) t
    constructor
    · by_cases h1 : dist p q = 1
      · have hinn := hstrut p hp q hq hpq h1
        have hsq : 1 ≤ dist (p + t • v p) (q + t • v q) ^ 2 := by
          rw [hflow, h1, one_pow]
          nlinarith only [ht.1, hinn, sq_nonneg (t * ‖v p - v q‖)]
        nlinarith only [hsq, dist_nonneg (x := p + t • v p) (y := q + t • v q)]
      · simp only [h1, ↓reduceIte] at ht_sep
        have hmul : t * (‖v p - v q‖ + 1) < dist p q - 1 :=
          (lt_div_iff₀ (by linarith)).1 ht_sep
        have htri : dist p q ≤ dist (p + t • v p) (q + t • v q) + t * ‖v p - v q‖ := by
          have h1' : (p - q) = ((p + t • v p) - (q + t • v q)) - t • (v p - v q) := by
            rw [smul_sub]; abel
          calc dist p q = ‖p - q‖ := dist_eq_norm p q
            _ = ‖((p + t • v p) - (q + t • v q)) + (-(t • (v p - v q)))‖ := by
                rw [← sub_eq_add_neg, ← h1']
            _ ≤ ‖(p + t • v p) - (q + t • v q)‖ + ‖-(t • (v p - v q))‖ := norm_add_le _ _
            _ = dist (p + t • v p) (q + t • v q) + t * ‖v p - v q‖ := by
                rw [dist_eq_norm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        nlinarith only [htri, hmul, ht.1]
    · by_cases hD : dist p q = D
      · simp only [hD, ↓reduceIte] at ht_cab
        by_cases hv : v p = v q
        · have hsub : (p + t • v p) - (q + t • v q) = p - q := by rw [hv]; abel
          rw [dist_eq_norm, hsub, ← dist_eq_norm, hD]
        · simp only [hv, ↓reduceIte] at ht_cab
          have hmul : t * (‖v p - v q‖ ^ 2 + 1) < -2 * inner ℝ (p - q) (v p - v q) :=
            (lt_div_iff₀ (by positivity)).1 ht_cab
          have hsq : dist (p + t • v p) (q + t • v q) ^ 2 ≤ D ^ 2 := by
            rw [hflow, hD]
            nlinarith only [ht.1, hmul, sq_nonneg ‖v p - v q‖]
          nlinarith only [hsq, hD_nn, dist_nonneg (x := p + t • v p) (y := q + t • v q)]
      · simp only [hD, ↓reduceIte] at ht_cab
        have hmul : t * (‖v p - v q‖ + 1) < D - dist p q :=
          (lt_div_iff₀ (by linarith)).1 ht_cab
        have htri : dist (p + t • v p) (q + t • v q) ≤ dist p q + t * ‖v p - v q‖ := by
          have h1' : (p + t • v p) - (q + t • v q) = (p - q) + t • (v p - v q) := by
            rw [smul_sub]; abel
          calc dist (p + t • v p) (q + t • v q)
              = ‖(p - q) + t • (v p - v q)‖ := by rw [dist_eq_norm, h1']
            _ ≤ ‖p - q‖ + ‖t • (v p - v q)‖ := norm_add_le _ _
            _ = dist p q + t * ‖v p - v q‖ := by
                rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        nlinarith only [htri, hmul, ht.1]
  let F : ℝ → Finset Plane := fun t => A.image (fun p => p + t • v p)
  have hF_inj : ∀ t ∈ Set.Ioo 0 δ, Set.InjOn (fun p => p + t • v p) (A : Set Plane) := by
    intro t ht p hp q hq heq
    dsimp only at heq
    by_contra hpq
    have h1 := (hpair_ok t ht p hp q hq hpq).1
    rw [heq, dist_self] at h1
    linarith
  have hF_min : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t) := by
    intro t ht
    have hcard : (F t).card = n := by
      rw [Finset.card_image_of_injOn (hF_inj t ht), hA.1.1]
    have hsep : IsSeparated' 1 ((F t) : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
      exact (hpair_ok t ht p hp q hq (fun h => hxy (by rw [h]))).1
    have hmem : F t ∈ separatedSets n := ⟨hcard, hsep⟩
    have hdiam : Metric.diam ((F t) : Set Plane) ≤ D := by
      refine Metric.diam_le_of_forall_dist_le hD_nn fun x hx y hy => ?_
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
      by_cases hpq : p = q
      · rw [hpq, dist_self]; exact hD_nn
      · exact (hpair_ok t ht p hp q hq hpq).2
    refine ⟨hmem, fun B hB => ?_⟩
    exact hdiam.trans (hD_eq ▸ minDiam_le_of_mem hB)
  -- Express `sqSum (F t)` as a strictly convex quadratic in `t`.
  set c₀ : ℝ := ∑ p ∈ A, ∑ q ∈ A, dist p q ^ 2
  set c₁ : ℝ := ∑ p ∈ A, ∑ q ∈ A, 2 * inner ℝ (p - q) (v p - v q)
  set c₂ : ℝ := ∑ p ∈ A, ∑ q ∈ A, ‖v p - v q‖ ^ 2
  have hc₂_pos : 0 < c₂ := by
    obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ := hnonconst
    have hterm_pos : 0 < ‖v p₀ - v q₀‖ ^ 2 := by
      have hpos : 0 < ‖v p₀ - v q₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      positivity
    have hinner_ge : ‖v p₀ - v q₀‖ ^ 2 ≤ ∑ q ∈ A, ‖v p₀ - v q‖ ^ 2 :=
      Finset.single_le_sum (f := fun q => ‖v p₀ - v q‖ ^ 2) (fun q _ => sq_nonneg _) hq₀
    have houter_ge : ∑ q ∈ A, ‖v p₀ - v q‖ ^ 2 ≤ c₂ :=
      Finset.single_le_sum (f := fun p => ∑ q ∈ A, ‖v p - v q‖ ^ 2)
        (fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _) hp₀
    linarith
  have hsqSum_eq : ∀ t ∈ Set.Ioo 0 δ, sqSum (F t) = c₀ + c₁ * t + c₂ * t ^ 2 := by
    intro t ht
    dsimp only [sqSum, F]
    rw [Finset.sum_image (hF_inj t ht)]
    have hinner : ∀ p ∈ A,
        ∑ y ∈ A.image (fun q => q + t • v q), dist (p + t • v p) y ^ 2 =
          (∑ q ∈ A, dist p q ^ 2) +
          (∑ q ∈ A, 2 * inner ℝ (p - q) (v p - v q)) * t +
          (∑ q ∈ A, ‖v p - v q‖ ^ 2) * t ^ 2 := by
      intro p _
      rw [Finset.sum_image (hF_inj t ht)]
      simp_rw [dist_sq_linear_flow]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun q _ => by ring
      · refine Finset.sum_congr rfl fun q _ => by ring
    calc ∑ p ∈ A, ∑ y ∈ A.image (fun q => q + t • v q), dist (p + t • v p) y ^ 2
        = ∑ p ∈ A, ((∑ q ∈ A, dist p q ^ 2) +
            (∑ q ∈ A, 2 * inner ℝ (p - q) (v p - v q)) * t +
            (∑ q ∈ A, ‖v p - v q‖ ^ 2) * t ^ 2) := Finset.sum_congr rfl hinner
      _ = c₀ + c₁ * t + c₂ * t ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  obtain ⟨δ', hδ'_pos, hδ'_le, hinj_q⟩ := exists_injOn_quadratic (c₀ := c₀) (c₁ := c₁) hc₂_pos hδ_pos
  have hF_incong : ∀ t₁ ∈ Set.Ioo 0 δ', ∀ t₂ ∈ Set.Ioo 0 δ', t₁ ≠ t₂ → ¬ Congruent (F t₁) (F t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne hcong
    have hsq := sqSum_congr hcong
    rw [hsqSum_eq t₁ ⟨ht₁.1, lt_of_lt_of_le ht₁.2 hδ'_le⟩,
        hsqSum_eq t₂ ⟨ht₂.1, lt_of_lt_of_le ht₂.2 hδ'_le⟩] at hsq
    exact hne (hinj_q ht₁ ht₂ hsq)
  -- Conclude `h n = ⊤` by realizing arbitrarily large finite pairwise-incongruent families.
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  lift c to ℕ using ne_top_of_lt hc
  set N : ℕ := c + 1
  let ts : Fin N → ℝ := fun k => ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) * δ'
  have hts_mem : ∀ k : Fin N, ts k ∈ Set.Ioo 0 δ' := by
    intro k
    have hk0 : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
    have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hklt : (k.1 : ℝ) + 1 < (N : ℝ) + 1 := by
      have : k.1 < N := k.2
      exact_mod_cast Nat.add_lt_add_right this 1
    refine ⟨mul_pos (div_pos hk0 hN0) hδ'_pos, ?_⟩
    have hdiv : ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hN0).2 hklt
    nlinarith only [hdiv, hδ'_pos]
  have hts_inj : Function.Injective ts := by
    intro i j hij
    dsimp only [ts] at hij
    have h1 : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) = ((j.1 : ℝ) + 1) / ((N : ℝ) + 1) :=
      mul_right_cancel₀ (ne_of_gt hδ'_pos) hij
    have hN0 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := by
      rwa [div_eq_div_iff hN0 hN0, mul_eq_mul_right_iff, or_iff_left hN0] at h1
    have h3 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  have hFT_inj : Function.Injective (fun k : Fin N => F (ts k)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    exact hF_incong (ts i) (hts_mem i) (ts j) (hts_mem j) (fun h => hne (hts_inj h))
      ⟨IsometryEquiv.refl Plane, by rw [hij]; exact Set.image_id _⟩
  let fam : Finset (Finset Plane) := Finset.univ.image (fun k : Fin N => F (ts k))
  have hfam_card : fam.card = N := by
    rw [Finset.card_image_of_injective _ hFT_inj, Finset.card_fin]
  have hfam_min : ∀ B ∈ fam, IsMinimiser n B := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨k, _, rfl⟩
    exact hF_min (ts k) ⟨(hts_mem k).1, lt_of_lt_of_le (hts_mem k).2 hδ'_le⟩
  have hfam_inc : ∀ B₁ ∈ fam, ∀ B₂ ∈ fam, B₁ ≠ B₂ → ¬ Congruent B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact hF_incong (ts i) (hts_mem i) (ts j) (hts_mem j) (fun h => hij (hts_inj h))
  have hle : (N : ℕ∞) ≤ h n := by
    rw [← hfam_card]
    exact le_iSup₂_of_le fam ⟨hfam_min, hfam_inc⟩ le_rfl
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self c) hle

/-! ### 2. Finite-Dimensional Coordinate Representation & Virial Identities -/

/-- Dot product on the configuration velocity space `ι → Plane`. -/
private noncomputable def dotConfig {ι : Type*} [Fintype ι] (f g : ι → Plane) : ℝ :=
  ∑ i : ι, inner ℝ (f i) (g i)

/-- Every continuous linear functional on `ι → Plane` (`ι` finite) is represented by `dotConfig · v`. -/
private lemma exists_repr_continuousLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → Plane) →L[ℝ] ℝ) :
    ∃ v : ι → Plane, ∀ f : ι → Plane, L f = dotConfig f v := by
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  let basisVec : ι → Plane → (ι → Plane) := fun i u j => if j = i then u else 0
  let v : ι → Plane := fun i => !₂[L (basisVec i e₀), L (basisVec i e₁)]
  refine ⟨v, fun f => ?_⟩
  have hf_decomp : f = ∑ i : ι, ((f i 0) • basisVec i e₀ + (f i 1) • basisVec i e₁) := by
    ext i k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, basisVec]
    rw [Finset.sum_eq_single i]
    · fin_cases k <;> simp [e₀, e₁]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hf_decomp]
  rw [map_sum]
  dsimp only [dotConfig]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
  ring

/-- Force dipole on `A` for a pair `(p, q)`: `+ (p - q)` at `p` and `+ (q - p)` at `q`. -/
private noncomputable def dipoleOn {A : Finset Plane} (p q : Plane) : A → Plane :=
  fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then q - p else 0)

private lemma dotConfig_dipoleOn {A : Finset Plane} {p q : Plane}
    (hp : p ∈ A) (hq : q ∈ A) (v : A → Plane) :
    dotConfig (dipoleOn (A := A) p q) v =
      inner ℝ (p - q) (v ⟨p, hp⟩ - v ⟨q, hq⟩) := by
  dsimp only [dotConfig, dipoleOn]
  simp_rw [inner_add_left]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x : A, inner ℝ (if x.1 = p then p - q else 0) (v x) =
      inner ℝ (p - q) (v ⟨p, hp⟩) := by
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ p := fun h => hx (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ x : A, inner ℝ (if x.1 = q then q - p else 0) (v x) =
      inner ℝ (q - p) (v ⟨q, hq⟩) := by
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ q := fun h => hx (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, inner_sub_right]
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_left]
  ring

/-- General bilinear virial identity for any symmetric equilibrium stress `(s, c)` on `A`. -/
private lemma stress_bilinear_virial_eq {A : Finset Plane} {s c : Plane → Plane → ℝ}
    (hs_sym : ∀ p q, s p q = s q p) (hc_sym : ∀ p q, c p q = c q p)
    (heq : ∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q))
    (T : Plane → Plane) :
    ∑ p ∈ A, ∑ q ∈ A, s p q * inner ℝ (p - q) (T p - T q) =
      ∑ p ∈ A, ∑ q ∈ A, c p q * inner ℝ (p - q) (T p - T q) := by
  have hhalf : ∀ w : Plane → Plane → ℝ, (∀ p q, w p q = w q p) →
      ∑ p ∈ A, ∑ q ∈ A, w p q * inner ℝ (p - q) (T p - T q) =
        2 * ∑ p ∈ A, ∑ q ∈ A, w p q * inner ℝ (p - q) (T p) := by
    intro w hsym
    have hsplit : ∀ p ∈ A, ∑ q ∈ A, w p q * inner ℝ (p - q) (T p - T q) =
        (∑ q ∈ A, w p q * inner ℝ (p - q) (T p)) -
        (∑ q ∈ A, w p q * inner ℝ (p - q) (T q)) := by
      intro p _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_sub_right, mul_sub]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hswap : ∑ p ∈ A, ∑ q ∈ A, w p q * inner ℝ (p - q) (T q) =
        -(∑ p ∈ A, ∑ q ∈ A, w p q * inner ℝ (p - q) (T p)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hsym p q]
      have hneg : p - q = -(q - p) := by abel
      rw [hneg, inner_neg_left, mul_neg]
    rw [hswap]
    ring
  rw [hhalf s hs_sym, hhalf c hc_sym]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdot := congrArg (fun z : Plane => inner ℝ z (T p)) (heq p hp)
  simpa only [sum_inner, real_inner_smul_left] using hdot

/-- **Scalar Virial Law:** For any symmetric equilibrium stress `(s, c)` supported on unit struts
and diametral cables of `A`, `∑_{A×A} s = D² * ∑_{A×A} c`. -/
theorem stress_virial_sq_eq {A : Finset Plane} {s c : Plane → Plane → ℝ}
    (hs_sym : ∀ p q, s p q = s q p) (hc_sym : ∀ p q, c p q = c q p)
    (hs_supp : ∀ p q, s p q ≠ 0 → dist p q = 1)
    (hc_supp : ∀ p q, c p q ≠ 0 → dist p q = Metric.diam (A : Set Plane))
    (heq : ∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) :
    ∑ p ∈ A, ∑ q ∈ A, s p q =
      Metric.diam (A : Set Plane) ^ 2 * ∑ p ∈ A, ∑ q ∈ A, c p q := by
  have h := stress_bilinear_virial_eq hs_sym hc_sym heq id
  have hL : ∑ p ∈ A, ∑ q ∈ A, s p q * inner ℝ (p - q) (p - q) = ∑ p ∈ A, ∑ q ∈ A, s p q := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : s p q = 0
    · simp [h0]
    · rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hs_supp p q h0]; ring
  have hR : ∑ p ∈ A, ∑ q ∈ A, c p q * inner ℝ (p - q) (p - q) =
      Metric.diam (A : Set Plane) ^ 2 * ∑ p ∈ A, ∑ q ∈ A, c p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : c p q = 0
    · simp [h0]
    · rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hc_supp p q h0]; ring
  simpa only [id_eq, hL, hR] using h

/-- **$2 \times 2$ Directional Virial Tensor Law:** For any symmetric equilibrium stress `(s, c)`
on `A` and any direction `u : Plane`, the projected strut stress balances the projected cable
stress: `∑ s p q * ⟪p - q, u⟫² = ∑ c p q * ⟪p - q, u⟫²`. -/
theorem stress_virial_tensor_eq {A : Finset Plane} {s c : Plane → Plane → ℝ}
    (hs_sym : ∀ p q, s p q = s q p) (hc_sym : ∀ p q, c p q = c q p)
    (heq : ∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q))
    (u : Plane) :
    ∑ p ∈ A, ∑ q ∈ A, s p q * inner ℝ (p - q) u ^ 2 =
      ∑ p ∈ A, ∑ q ∈ A, c p q * inner ℝ (p - q) u ^ 2 := by
  have h := stress_bilinear_virial_eq hs_sym hc_sym heq (fun p => inner ℝ p u • u)
  have hterm : ∀ p q : Plane,
      inner ℝ (p - q) (inner ℝ p u • u - inner ℝ q u • u) = inner ℝ (p - q) u ^ 2 := by
    intro p q
    rw [← sub_smul, ← inner_sub_left, real_inner_smul_right]
    ring
  simpa only [hterm] using h

/-! ### 3. Unconditional Global Equilibrium Self-Stress for Every Minimiser (P1.2) -/

/-- No velocity field `v` on an `n`-minimiser `A` (`n ≥ 2`) can simultaneously stretch every unit
strut strictly (`> 0`) and shrink every diametral cable strictly (`< 0`). -/
private lemma no_strict_contraction_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (v : Plane → Plane)
    (hstrut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q))
    (hcable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0) : False := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hD_pos : 0 < D := by
    have h2 : 1 < A.card := by rw [hA.1.1]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
    have h1 : 1 ≤ dist p q := hAsep hp hq hpq
    have hle : dist p q ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    linarith
  set P : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2)
  have hP_ne : P.Nonempty := by
    have h2 : 1 < A.card := by rw [hA.1.1]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩⟩
  let pairBound : Plane × Plane → ℝ := fun e =>
    let d := dist e.1 e.2
    let dv := ‖v e.1 - v e.2‖
    let sepB := if d = 1 then 1 else (d - 1) / (dv + 1)
    let cabB :=
      if d = D then (-2 * inner ℝ (e.1 - e.2) (v e.1 - v e.2)) / (dv ^ 2 + 1)
      else (D - d) / (dv + 1)
    min sepB cabB
  have hpb_pos : ∀ e ∈ P, 0 < pairBound e := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    have hd_ge1 : 1 ≤ dist e.1 e.2 := hAsep hp hq hne
    have hd_leD : dist e.1 e.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hdv_nn : 0 ≤ ‖v e.1 - v e.2‖ := norm_nonneg _
    dsimp only [pairBound]
    apply lt_min
    · split_ifs with h1
      · norm_num
      · exact div_pos (sub_pos.2 (lt_of_le_of_ne hd_ge1 (Ne.symm h1))) (by linarith)
    · split_ifs with hD
      · have hlt := hcable e.1 hp e.2 hq hne hD
        exact div_pos (by linarith) (by positivity)
      · exact div_pos (sub_pos.2 (lt_of_le_of_ne hd_leD hD)) (by linarith)
  set δ : ℝ := (P.image pairBound).min' (hP_ne.image pairBound)
  have hδ_pos : 0 < δ := by
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image pairBound).min'_mem (hP_ne.image pairBound))
    dsimp only [δ]
    rw [← heq]; exact hpb_pos e heP
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := div_pos hδ_pos (by norm_num)
  have ht_lt : ∀ e ∈ P, t < pairBound e := fun e he =>
    lt_of_lt_of_le (show t < δ by dsimp only [t]; linarith)
      (Finset.min'_le _ _ (Finset.mem_image_of_mem pairBound he))
  have hpair_strict : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (1 : ℝ) ≤ dist (p + t • v p) (q + t • v q) ∧
      dist (p + t • v p) (q + t • v q) < D := by
    intro p hp q hq hpq
    have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
    have ht_le := ht_lt (p, q) heP
    have ht_sep : t < (if dist p q = 1 then 1 else (dist p q - 1) / (‖v p - v q‖ + 1)) :=
      lt_of_lt_of_le ht_le (min_le_left _ _)
    have ht_cab : t < (if dist p q = D then
        (-2 * inner ℝ (p - q) (v p - v q)) / (‖v p - v q‖ ^ 2 + 1)
      else (D - dist p q) / (‖v p - v q‖ + 1)) :=
      lt_of_lt_of_le ht_le (min_le_right _ _)
    have hdv_nn : 0 ≤ ‖v p - v q‖ := norm_nonneg _
    have hflow := dist_sq_linear_flow p q (v p) (v q) t
    constructor
    · by_cases h1 : dist p q = 1
      · have hinn := hstrut p hp q hq hpq h1
        have hsq : 1 ≤ dist (p + t • v p) (q + t • v q) ^ 2 := by
          rw [hflow, h1, one_pow]
          nlinarith only [ht_pos, hinn, sq_nonneg (t * ‖v p - v q‖)]
        nlinarith only [hsq, dist_nonneg (x := p + t • v p) (y := q + t • v q)]
      · simp only [h1, ↓reduceIte] at ht_sep
        have hmul : t * (‖v p - v q‖ + 1) < dist p q - 1 :=
          (lt_div_iff₀ (by linarith)).1 ht_sep
        have htri : dist p q ≤ dist (p + t • v p) (q + t • v q) + t * ‖v p - v q‖ := by
          have h1' : (p - q) = ((p + t • v p) - (q + t • v q)) - t • (v p - v q) := by
            rw [smul_sub]; abel
          calc dist p q = ‖p - q‖ := dist_eq_norm p q
            _ = ‖((p + t • v p) - (q + t • v q)) + (-(t • (v p - v q)))‖ := by
                rw [← sub_eq_add_neg, ← h1']
            _ ≤ ‖(p + t • v p) - (q + t • v q)‖ + ‖-(t • (v p - v q))‖ := norm_add_le _ _
            _ = dist (p + t • v p) (q + t • v q) + t * ‖v p - v q‖ := by
                rw [dist_eq_norm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        nlinarith only [htri, hmul, ht_pos]
    · by_cases hD : dist p q = D
      · simp only [hD, ↓reduceIte] at ht_cab
        have hmul : t * (‖v p - v q‖ ^ 2 + 1) < -2 * inner ℝ (p - q) (v p - v q) :=
          (lt_div_iff₀ (by positivity)).1 ht_cab
        have hsq : dist (p + t • v p) (q + t • v q) ^ 2 < D ^ 2 := by
          rw [hflow, hD]
          nlinarith only [ht_pos, hmul, sq_nonneg ‖v p - v q‖]
        nlinarith only [hsq, hD_pos, dist_nonneg (x := p + t • v p) (y := q + t • v q)]
      · simp only [hD, ↓reduceIte] at ht_cab
        have hmul : t * (‖v p - v q‖ + 1) < D - dist p q :=
          (lt_div_iff₀ (by linarith)).1 ht_cab
        have htri : dist (p + t • v p) (q + t • v q) ≤ dist p q + t * ‖v p - v q‖ := by
          have h1' : (p + t • v p) - (q + t • v q) = (p - q) + t • (v p - v q) := by
            rw [smul_sub]; abel
          calc dist (p + t • v p) (q + t • v q)
              = ‖(p - q) + t • (v p - v q)‖ := by rw [dist_eq_norm, h1']
            _ ≤ ‖p - q‖ + ‖t • (v p - v q)‖ := norm_add_le _ _
            _ = dist p q + t * ‖v p - v q‖ := by
                rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        nlinarith only [htri, hmul, ht_pos]
  let B : Finset Plane := A.image (fun p => p + t • v p)
  have hinj : Set.InjOn (fun p => p + t • v p) (A : Set Plane) := by
    intro p hp q hq heq
    dsimp only at heq
    by_contra hpq
    have h1 := (hpair_strict p hp q hq hpq).1
    rw [heq, dist_self] at h1
    linarith
  have hB_mem : B ∈ separatedSets n := by
    refine ⟨by rw [Finset.card_image_of_injOn hinj, hA.1.1], ?_⟩
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
    exact (hpair_strict p hp q hq (fun h => hxy (by rw [h]))).1
  let d_t : Plane × Plane → ℝ := fun e => dist (e.1 + t • v e.1) (e.2 + t • v e.2)
  set D' : ℝ := (P.image d_t).max' (hP_ne.image d_t)
  have hD'_lt : D' < D := by
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image d_t).max'_mem (hP_ne.image d_t))
    rcases Finset.mem_filter.1 heP with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    dsimp only [D']
    rw [← heq]
    exact (hpair_strict e.1 hp e.2 hq hne).2
  have hD'_nn : 0 ≤ D' := by
    obtain ⟨e, heP⟩ := hP_ne
    have hle : d_t e ≤ D' := Finset.le_max' (P.image d_t) (d_t e) (Finset.mem_image_of_mem d_t heP)
    exact le_trans dist_nonneg hle
  have hdiam_le : Metric.diam (B : Set Plane) ≤ D' := by
    refine Metric.diam_le_of_forall_dist_le hD'_nn fun x hx y hy => ?_
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
    by_cases hpq : p = q
    · rw [hpq, dist_self]; exact hD'_nn
    · have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
      exact Finset.le_max' (P.image d_t) (d_t (p, q)) (Finset.mem_image_of_mem d_t heP)
  have hmin : D ≤ Metric.diam (B : Set Plane) := hD_eq ▸ minDiam_le_of_mem hB_mem
  linarith

/-- **Unconditional Global Equilibrium Self-Stress & $2 \times 2$ Virial Tensor (`∀ n ≥ 2`):**
Every `n`-point diameter minimiser `A` (with NO `h n < ⊤` assumption!) admits symmetric
non-negative strut compressions `s` and cable tensions `c` with `∑ c = 2`, exact force equilibrium
at every vertex `p ∈ A`, exact scalar virial balance `∑ s = 2 * D²`, and exact $2 \times 2$
directional virial balance `∑ s p q * ⟪p - q, u⟫² = ∑ c p q * ⟪p - q, u⟫²` for every `u : Plane`. -/
theorem exists_equilibrium_stress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane)) ∧
      (∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q = 2 * Metric.diam (A : Set Plane) ^ 2) ∧
      (∀ u : Plane,
        ∑ p ∈ A, ∑ q ∈ A, s p q * inner ℝ (p - q) u ^ 2 =
        ∑ p ∈ A, ∑ q ∈ A, c p q * inner ℝ (p - q) u ^ 2) := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hD_pos : 0 < D := by
    have h2 : 1 < A.card := by rw [hA.1.1]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
    have h1 : 1 ≤ dist p q := hAsep hp hq hpq
    have hle : dist p q ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    linarith
  set S₁ : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  set S_D : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = D)
  -- Index the combined dipole family via `Sum S₁ S_D` so struts and cables stay disjoint even when `D = 1`.
  let dip : S₁ ⊕ S_D → (A → Plane) := fun idx =>
    match idx with
    | Sum.inl e => dipoleOn (A := A) e.1.1 e.1.2
    | Sum.inr e => -dipoleOn (A := A) e.1.1 e.1.2
  set K : Set (A → Plane) := convexHull ℝ (Set.range dip)
  have h0_mem : (0 : A → Plane) ∈ K := by
    by_contra hnot
    have hfin : (Set.range dip).Finite := Set.finite_range dip
    have hclosed : IsClosed K := (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hL0, hLK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    rw [map_zero] at hL0
    obtain ⟨vA, hvA⟩ := exists_repr_continuousLinearMap L
    let v : Plane → Plane := fun p => if hp : p ∈ A then vA ⟨p, hp⟩ else 0
    have hstr : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
        (0 : ℝ) < inner ℝ (p - q) (v p - v q) := by
      intro p hp q hq hpq hd1
      have he : (p, q) ∈ S₁ := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hd1⟩
      let idx : S₁ ⊕ S_D := Sum.inl ⟨(p, q), he⟩
      have hmem : dip idx ∈ K := subset_convexHull ℝ _ (Set.mem_range_self (f := dip) idx)
      have hpos : 0 < L (dip idx) := hL0.trans (hLK _ hmem)
      rw [hvA] at hpos
      dsimp only [dip, idx] at hpos
      rw [dotConfig_dipoleOn hp hq] at hpos
      simpa only [v, hp, hq, ↓reduceDIte] using hpos
    have hcab : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = D →
        inner ℝ (p - q) (v p - v q) < 0 := by
      intro p hp q hq hpq hdD
      have he : (p, q) ∈ S_D := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hdD⟩
      let idx : S₁ ⊕ S_D := Sum.inr ⟨(p, q), he⟩
      have hmem : dip idx ∈ K := subset_convexHull ℝ _ (Set.mem_range_self (f := dip) idx)
      have hpos : 0 < L (dip idx) := hL0.trans (hLK _ hmem)
      rw [hvA] at hpos
      dsimp only [dip, idx] at hpos
      have hneg : dotConfig (-dipoleOn (A := A) p q) vA = -dotConfig (dipoleOn (A := A) p q) vA := by
        dsimp only [dotConfig]
        simp [inner_neg_left, Finset.sum_neg_distrib]
      rw [hneg, dotConfig_dipoleOn hp hq] at hpos
      have hlt : inner ℝ (p - q) (vA ⟨p, hp⟩ - vA ⟨q, hq⟩) < 0 := by linarith
      simpa only [v, hp, hq, ↓reduceDIte] using hlt
    exact no_strict_contraction_of_isMinimiser hn hA v hstr hcab
  -- Unpack `0 ∈ convexHull ℝ (Set.range dip)` into finite non-negative weights summing to 1.
  dsimp only [K] at h0_mem
  rw [convexHull_range_eq_exists_affineCombination] at h0_mem
  obtain ⟨ι_fin, w, hw_nn, hw_sum, hcomb⟩ := h0_mem
  -- Aggregate raw non-negative weights onto ordered pairs `(p, q)` for struts and cables separately.
  let s₀ : Plane → Plane → ℝ := fun p q =>
    if he : (p, q) ∈ S₁ then
      if Sum.inl ⟨(p, q), he⟩ ∈ ι_fin then w (Sum.inl ⟨(p, q), he⟩) else 0
    else 0
  let c₀ : Plane → Plane → ℝ := fun p q =>
    if he : (p, q) ∈ S_D then
      if Sum.inr ⟨(p, q), he⟩ ∈ ι_fin then w (Sum.inr ⟨(p, q), he⟩) else 0
    else 0
  have hs₀_nn : ∀ p q, 0 ≤ s₀ p q := by
    intro p q; dsimp only [s₀]
    split_ifs with h1 h2
    · exact hw_nn _ h2
    · exact le_rfl
    · exact le_rfl
  have hc₀_nn : ∀ p q, 0 ≤ c₀ p q := by
    intro p q; dsimp only [c₀]
    split_ifs with h1 h2
    · exact hw_nn _ h2
    · exact le_rfl
    · exact le_rfl
  have hs₀_supp : ∀ p q, s₀ p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 := by
    intro p q hne
    dsimp only [s₀] at hne
    split_ifs at hne with h1 h2
    · rcases Finset.mem_filter.1 h1 with ⟨hmem, hpq, hd1⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      exact ⟨hp, hq, hpq, hd1⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  have hc₀_supp : ∀ p q, c₀ p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = D := by
    intro p q hne
    dsimp only [c₀] at hne
    split_ifs at hne with h1 h2
    · rcases Finset.mem_filter.1 h1 with ⟨hmem, hpq, hdD⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      exact ⟨hp, hq, hpq, hdD⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  -- Total weight sum `∑ s₀ + ∑ c₀ = 1`.
  have hsum_split : (∑ p ∈ A, ∑ q ∈ A, s₀ p q) + (∑ p ∈ A, ∑ q ∈ A, c₀ p q) = 1 := by
    have hS1_sum : ∑ p ∈ A, ∑ q ∈ A, s₀ p q =
        ∑ e : S₁, if Sum.inl e ∈ ι_fin then w (Sum.inl e) else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S₁]
        refine Finset.sum_congr rfl fun e _ => by simp only [s₀, e.2, ↓reduceDIte]
      · intro e _ hnot
        simp only [s₀, hnot, ↓reduceDIte]
    have hSD_sum : ∑ p ∈ A, ∑ q ∈ A, c₀ p q =
        ∑ e : S_D, if Sum.inr e ∈ ι_fin then w (Sum.inr e) else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S_D]
        refine Finset.sum_congr rfl fun e _ => by simp only [c₀, e.2, ↓reduceDIte]
      · intro e _ hnot
        simp only [c₀, hnot, ↓reduceDIte]
    rw [hS1_sum, hSD_sum]
    have hsum := Fintype.sum_sum_type (fun x : S₁ ⊕ S_D => if x ∈ ι_fin then w x else 0)
    rw [← hsum, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x : S₁ ⊕ S_D => x ∈ ι_fin) = ι_fin := by
      ext x; simp
    rw [hfilt, hw_sum]
  -- Extract raw vector equilibrium from `hcomb : Finset.affineCombination ℝ ι_fin dip w = 0`.
  have hvec_zero : ∑ idx ∈ ι_fin, w idx • dip idx = (0 : A → Plane) := by
    have hlin := Finset.affineCombination_eq_linear_combination ι_fin dip w hw_sum
    rwa [hlin] at hcomb
  -- Raw symmetrized weights `s₁(p, q) = (s₀ p q + s₀ q p) / 2`, `c₁(p, q) = (c₀ p q + c₀ q p) / 2`.
  let s₁ : Plane → Plane → ℝ := fun p q => (s₀ p q + s₀ q p) / 2
  let c₁ : Plane → Plane → ℝ := fun p q => (c₀ p q + c₀ q p) / 2
  have hs₁_nn : ∀ p q, 0 ≤ s₁ p q := fun p q => by dsimp only [s₁]; linarith [hs₀_nn p q, hs₀_nn q p]
  have hc₁_nn : ∀ p q, 0 ≤ c₁ p q := fun p q => by dsimp only [c₁]; linarith [hc₀_nn p q, hc₀_nn q p]
  have hs₁_sym : ∀ p q, s₁ p q = s₁ q p := fun p q => by dsimp only [s₁]; ring
  have hc₁_sym : ∀ p q, c₁ p q = c₁ q p := fun p q => by dsimp only [c₁]; ring
  have hs₁_supp : ∀ p q, s₁ p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 := by
    intro p q hne
    by_cases h1 : s₀ p q = 0
    · have h2 : s₀ q p ≠ 0 := fun h => hne (by dsimp only [s₁]; linarith)
      obtain ⟨hq, hp, hqp, hd⟩ := hs₀_supp q p h2
      exact ⟨hp, hq, hqp.symm, by rwa [dist_comm]⟩
    · exact hs₀_supp p q h1
  have hc₁_supp : ∀ p q, c₁ p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = D := by
    intro p q hne
    by_cases h1 : c₀ p q = 0
    · have h2 : c₀ q p ≠ 0 := fun h => hne (by dsimp only [c₁]; linarith)
      obtain ⟨hq, hp, hqp, hd⟩ := hc₀_supp q p h2
      exact ⟨hp, hq, hqp.symm, by rwa [dist_comm]⟩
    · exact hc₀_supp p q h1
  -- Evaluate `hvec_zero` at each `x = ⟨p, hp⟩ : A` to get node equilibrium for `(s₁, c₁)`.
  have hnode_eq₁ : ∀ p ∈ A, ∑ q ∈ A, s₁ p q • (p - q) = ∑ q ∈ A, c₁ p q • (p - q) := by
    intro p hp
    have hx := congrFun hvec_zero ⟨p, hp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hx
    -- Split `∑ idx ∈ ι_fin` into `S₁` and `S_D` contributions at node `p`.
    have htot : ∑ idx : S₁ ⊕ S_D, (if idx ∈ ι_fin then w idx else 0) • dip idx ⟨p, hp⟩ = 0 := by
      calc ∑ idx : S₁ ⊕ S_D, (if idx ∈ ι_fin then w idx else 0) • dip idx ⟨p, hp⟩
          = ∑ idx ∈ Finset.univ.filter (fun idx => idx ∈ ι_fin), w idx • dip idx ⟨p, hp⟩ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
        _ = 0 := by
              have hfilt : Finset.univ.filter (fun idx : S₁ ⊕ S_D => idx ∈ ι_fin) = ι_fin := by
                ext z; simp
              rw [hfilt]; exact hx
    rw [Fintype.sum_sum_type] at htot
    -- Rewrite the `S₁` sum at `p` as `2 • ∑ q ∈ A, s₁ p q • (p - q)`.
    have hS1_node : ∑ e : S₁, (if Sum.inl e ∈ ι_fin then w (Sum.inl e) else 0) •
        dip (Sum.inl e) ⟨p, hp⟩ = ∑ q ∈ A, (2 * s₁ p q) • (p - q) := by
      have hstep : ∑ e : S₁, (if Sum.inl e ∈ ι_fin then w (Sum.inl e) else 0) •
          dipoleOn (A := A) e.1.1 e.1.2 ⟨p, hp⟩ =
          ∑ e ∈ A ×ˢ A, s₀ e.1 e.2 • dipoleOn (A := A) e.1 e.2 ⟨p, hp⟩ := by
        rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
        · rw [← Finset.sum_coe_sort S₁]
          refine Finset.sum_congr rfl fun e _ => by simp only [s₀, e.2, ↓reduceDIte]
        · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte, zero_smul]
      dsimp only [dip]
      rw [hstep, Finset.sum_product]
      simp_rw [dipoleOn, smul_add, Finset.sum_add_distrib]
      have hA1 : ∑ a ∈ A, ∑ b ∈ A, s₀ a b • (if p = a then a - b else 0) =
          ∑ q ∈ A, s₀ p q • (p - q) := by
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hap]
        · intro h; exact absurd hp h
      have hA2 : ∑ a ∈ A, ∑ b ∈ A, s₀ a b • (if p = b then b - a else 0) =
          ∑ q ∈ A, s₀ q p • (p - q) := by
        rw [Finset.sum_comm, Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro b _ hbp
          refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hbp]
        · intro h; exact absurd hp h
      rw [hA1, hA2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← add_smul]
      congr 1; dsimp only [s₁]; ring
    have hSD_node : ∑ e : S_D, (if Sum.inr e ∈ ι_fin then w (Sum.inr e) else 0) •
        dip (Sum.inr e) ⟨p, hp⟩ = -(∑ q ∈ A, (2 * c₁ p q) • (p - q)) := by
      have hstep : ∑ e : S_D, (if Sum.inr e ∈ ι_fin then w (Sum.inr e) else 0) •
          (-dipoleOn (A := A) e.1.1 e.1.2) ⟨p, hp⟩ =
          -(∑ e ∈ A ×ˢ A, c₀ e.1 e.2 • dipoleOn (A := A) e.1 e.2 ⟨p, hp⟩) := by
        rw [← Finset.sum_neg_distrib]
        rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
        · rw [← Finset.sum_coe_sort S_D]
          refine Finset.sum_congr rfl fun e _ => by
            simp only [c₀, e.2, ↓reduceDIte, Pi.neg_apply, smul_neg]
        · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte, zero_smul, neg_zero]
      dsimp only [dip]
      rw [hstep]
      congr 1
      rw [Finset.sum_product]
      simp_rw [dipoleOn, smul_add, Finset.sum_add_distrib]
      have hA1 : ∑ a ∈ A, ∑ b ∈ A, c₀ a b • (if p = a then a - b else 0) =
          ∑ q ∈ A, c₀ p q • (p - q) := by
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hap]
        · intro h; exact absurd hp h
      have hA2 : ∑ a ∈ A, ∑ b ∈ A, c₀ a b • (if p = b then b - a else 0) =
          ∑ q ∈ A, c₀ q p • (p - q) := by
        rw [Finset.sum_comm, Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro b _ hbp
          refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hbp]
        · intro h; exact absurd hp h
      rw [hA1, hA2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← add_smul]
      congr 1; dsimp only [c₁]; ring
    rw [hS1_node, hSD_node] at htot
    have h2eq : ∑ q ∈ A, (2 * s₁ p q) • (p - q) = ∑ q ∈ A, (2 * c₁ p q) • (p - q) :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    have hpull : ∀ f : Plane → Plane → ℝ,
        ∑ q ∈ A, (2 * f p q) • (p - q) = (2 : ℝ) • ∑ q ∈ A, f p q • (p - q) := by
      intro f; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
    rw [hpull s₁, hpull c₁] at h2eq
    exact smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0) h2eq
  -- Compute total cable weight `Ctot := ∑ c₁` and prove `Ctot > 0` via the virial law!
  have hsum_s₁ : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = ∑ p ∈ A, ∑ q ∈ A, s₀ p q := by
    dsimp only [s₁]
    simp_rw [add_div, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, s₀ q p / 2 = ∑ p ∈ A, ∑ q ∈ A, s₀ p q / 2 := by
      rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hsum_c₁ : ∑ p ∈ A, ∑ q ∈ A, c₁ p q = ∑ p ∈ A, ∑ q ∈ A, c₀ p q := by
    dsimp only [c₁]
    simp_rw [add_div, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, c₀ q p / 2 = ∑ p ∈ A, ∑ q ∈ A, c₀ p q / 2 := by
      rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hvir₁ : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = D ^ 2 * ∑ p ∈ A, ∑ q ∈ A, c₁ p q :=
    stress_virial_sq_eq hs₁_sym hc₁_sym
      (fun p q h => (hs₁_supp p q h).2.2.2)
      (fun p q h => (hc₁_supp p q h).2.2.2) hnode_eq₁
  set Ctot : ℝ := ∑ p ∈ A, ∑ q ∈ A, c₁ p q
  have hCtot_pos : 0 < Ctot := by
    have htot1 : (D ^ 2 + 1) * Ctot = 1 := by
      have : (∑ p ∈ A, ∑ q ∈ A, s₁ p q) + Ctot = 1 := by
        rw [hsum_s₁, show Ctot = ∑ p ∈ A, ∑ q ∈ A, c₀ p q from hsum_c₁]; exact hsum_split
      nlinarith only [hvir₁, this]
    nlinarith only [htot1, sq_nonneg D]
  -- Normalize by `α = 2 / Ctot > 0` so `∑ c = 2` and `∑ s = 2 * D²`.
  set α : ℝ := 2 / Ctot
  have hα_pos : 0 < α := div_pos (by norm_num) hCtot_pos
  let s : Plane → Plane → ℝ := fun p q => α * s₁ p q
  let c : Plane → Plane → ℝ := fun p q => α * c₁ p q
  have hs_sym : ∀ p q, s p q = s q p := fun p q => by dsimp only [s]; rw [hs₁_sym]
  have hc_sym : ∀ p q, c p q = c q p := fun p q => by dsimp only [c]; rw [hc₁_sym]
  have hs_supp : ∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 := fun p q h =>
    hs₁_supp p q (fun h0 => h (by simp [s, h0]))
  have hc_supp : ∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = D := fun p q h =>
    hc₁_supp p q (fun h0 => h (by simp [c, h0]))
  have hnode_eq : ∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q) := by
    intro p hp
    dsimp only [s, c]
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [hnode_eq₁ p hp]
  have hc_sum : ∑ p ∈ A, ∑ q ∈ A, c p q = 2 := by
    dsimp only [c]
    simp_rw [← Finset.mul_sum]
    change α * Ctot = 2
    dsimp only [α]
    field_simp [ne_of_gt hCtot_pos]
  have hs_sum : ∑ p ∈ A, ∑ q ∈ A, s p q = 2 * D ^ 2 := by
    have hv := stress_virial_sq_eq hs_sym hc_sym
      (fun p q h => (hs_supp p q h).2.2.2)
      (fun p q h => (hc_supp p q h).2.2.2) hnode_eq
    rw [hv, hc_sum]; ring
  refine ⟨s, c,
    fun p q => mul_nonneg hα_pos.le (hs₁_nn p q),
    fun p q => mul_nonneg hα_pos.le (hc₁_nn p q),
    hs_sym, hc_sym, hs_supp, hc_supp, hc_sum, hnode_eq, hs_sum,
    fun u => stress_virial_tensor_eq hs_sym hc_sym hnode_eq u⟩

/-! ### 4. Stiemke Pinned-Interior Self-Stress & Maxwell Bound (P1.3) -/

/-- Unordered unit-distance struts of `A` having at least one endpoint in `S`. -/
noncomputable def incidentUnitEdges (A S : Finset Plane) : Finset (Sym2 Plane) := by
  classical
  exact ((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1 ∧ (e.1 ∈ S ∨ e.2 ∈ S))).image
    (fun e => s(e.1, e.2))

lemma mem_incidentUnitEdges_iff {A S : Finset Plane} {p q : Plane} :
    s(p, q) ∈ incidentUnitEdges A S ↔
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 ∧ (p ∈ S ∨ q ∈ S) := by
  classical
  simp only [incidentUnitEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hd, hS⟩, heq⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab, hd, hS⟩
    · exact ⟨hb, ha, hab.symm, by rwa [dist_comm], hS.symm⟩
  · rintro ⟨hp, hq, hpq, hd, hS⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq, hd, hS⟩, rfl⟩

/-- **Pinned-Interior No Non-Negative Mode (`∀ n ≥ 4`):**
Under `h n < ⊤`, for any subset `S ⊆ A \ extremePts A` of non-extreme points, no velocity field
supported on `S` can be non-negative on every incident unit strut without vanishing identically. -/
theorem pinned_interior_no_nonneg_mode {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hS : S ⊆ A \ extremePts A) (v : Plane → Plane)
    (hzero : ∀ p, p ∉ S → v p = 0)
    (hnonneg : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q)) :
    ∀ p ∈ S, v p = 0 := by
  intro p₀ hp₀
  by_contra hvp₀
  have hAne : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
  have hEne : (extremePts A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hx⟩ := hAne
    have hmem : x ∈ convexHull ℝ (A : Set Plane) := subset_convexHull ℝ _ hx
    rw [convexHull_extremePts A, hemp] at hmem
    simp at hmem
  obtain ⟨e₀, he₀E⟩ := hEne
  have he₀A : e₀ ∈ A := extremePts_subset A he₀E
  have he₀_notS : e₀ ∉ S := fun h => (Finset.mem_sdiff.1 (hS h)).2 he₀E
  have hp₀A : p₀ ∈ A := (Finset.mem_sdiff.1 (hS hp₀)).1
  have hnonconst : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q :=
    ⟨p₀, hp₀A, e₀, he₀A, by rw [hzero e₀ he₀_notS]; exact hvp₀⟩
  have hstrut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q) := by
    intro p hp q hq hpq hd1
    by_cases hmemS : p ∈ S ∨ q ∈ S
    · exact hnonneg p hp q hq hpq hd1 hmemS
    · push Not at hmemS
      rw [hzero p hmemS.1, hzero q hmemS.2, sub_self, inner_zero_right]
  have hcable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨ v p = v q := by
    intro p hp q hq hpq hdD
    right
    have hpE : p ∈ extremePts A := mem_extremePts_of_diamPartner_nonempty hp hq hdD
    have hqE : q ∈ extremePts A :=
      mem_extremePts_of_diamPartner_nonempty hq hp (by rwa [dist_comm])
    have hp_notS : p ∉ S := fun h => (Finset.mem_sdiff.1 (hS h)).2 hpE
    have hq_notS : q ∉ S := fun h => (Finset.mem_sdiff.1 (hS h)).2 hqE
    rw [hzero p hp_notS, hzero q hq_notS]
  have htop := collective_linear_release_h_eq_top hA v hnonconst hstrut hcable
  exact absurd htop (ne_of_lt hh)

/-- **Pinned-Interior Infinitesimal Rigidity (`ker Φ_S = ⊥`, `∀ n ≥ 4`):**
Under `h n < ⊤`, any pinned infinitesimal flex of `S ⊆ A \ extremePts A` vanishes identically on `S`. -/
theorem pinned_interior_ker_eq_bot {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hS : S ⊆ A \ extremePts A) (v : Plane → Plane)
    (hzero : ∀ p, p ∉ S → v p = 0)
    (hflex : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) →
      inner ℝ (p - q) (v p - v q) = 0) :
    ∀ p ∈ S, v p = 0 :=
  pinned_interior_no_nonneg_mode hn hh hA hS v hzero fun p hp q hq hpq hd1 hmem =>
    (hflex p hp q hq hpq hd1 hmem).ge

/-- Pinned dipole of an ordered pair `(p, q)` restricted to `S`: keeps only endpoints lying in `S`. -/
private noncomputable def pinnedDipole (S : Finset Plane) (p q : Plane) : S → Plane :=
  fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then q - p else 0)

private lemma dotConfig_pinnedDipole {S : Finset Plane} {p q : Plane} (vS : S → Plane) :
    dotConfig (pinnedDipole S p q) vS =
      inner ℝ (p - q)
        ((if hp : p ∈ S then vS ⟨p, hp⟩ else 0) - (if hq : q ∈ S then vS ⟨q, hq⟩ else 0)) := by
  dsimp only [dotConfig, pinnedDipole]
  simp_rw [inner_add_left]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x : S, inner ℝ (if x.1 = p then p - q else 0) (vS x) =
      inner ℝ (p - q) (if hp : p ∈ S then vS ⟨p, hp⟩ else 0) := by
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ p := fun h => hx (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hp, ↓reduceDIte, inner_zero_right]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : x.1 ≠ p := fun h => hp (h ▸ x.2)
      simp [hne]
  have h2 : ∑ x : S, inner ℝ (if x.1 = q then q - p else 0) (vS x) =
      -inner ℝ (p - q) (if hq : q ∈ S then vS ⟨q, hq⟩ else 0) := by
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨q, hq⟩]
      · simp only [↓reduceIte]
        have hneg : q - p = -(p - q) := by abel
        rw [hneg, inner_neg_left]
      · intro x _ hx
        have hne : x.1 ≠ q := fun h => hx (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hq, ↓reduceDIte, inner_zero_right, neg_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : x.1 ≠ q := fun h => hq (h ▸ x.2)
      simp [hne]
  rw [h1, h2, inner_sub_right]
  ring

/-- **Pinned-Interior Maxwell Edge Lower Bound (`∀ n ≥ 4`, Maxwell 1864):**
Whenever `h n < ⊤`, every nonempty non-extreme subset `S ⊆ A \ extremePts A` is incident to at
least `2 * S.card + 1` unordered unit-distance struts in `A`.
*(Nonvacuity note: for `n = 4` [unit square] and `n = 5` [regular pentagon], `A \ extremePts A = ∅`;
`n = 6` [centred pentagon] and `n = 7` [centred hexagon] are the minimal nonvacuous examples.)* -/
theorem pinned_interior_maxwell_bound {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hSne : S.Nonempty) (hS : S ⊆ A \ extremePts A) :
    2 * S.card + 1 ≤ (incidentUnitEdges A S).card := by
  classical
  set E : Finset (Sym2 Plane) := incidentUnitEdges A S
  -- Choose one canonical ordered representative `(p_e, q_e)` for each unordered edge `e ∈ E`.
  have hrep : ∀ e : E, ∃ pq : Plane × Plane,
      pq.1 ∈ A ∧ pq.2 ∈ A ∧ pq.1 ≠ pq.2 ∧ dist pq.1 pq.2 = 1 ∧ (pq.1 ∈ S ∨ pq.2 ∈ S) ∧
      s(pq.1, pq.2) = e.1 := by
    intro e
    obtain ⟨pq, hmem, heq⟩ := Finset.mem_image.1 e.2
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd1, hinc⟩
    rcases Finset.mem_product.1 hprod with ⟨hp, hq⟩
    exact ⟨pq, hp, hq, hne, hd1, hinc, heq⟩
  choose rep hrep_p hrep_q hrep_ne hrep_d1 hrep_inc hrep_eq using hrep
  -- Define the pinned rigidity linear map `Φ : (S → Plane) →ₗ[ℝ] (E → ℝ)`.
  let Φ : (S → Plane) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun vS e => dotConfig (pinnedDipole S (rep e).1 (rep e).2) vS
      map_add' := fun u w => by
        ext e
        dsimp only [dotConfig, Pi.add_apply]
        simp_rw [inner_add_right]
        rw [Finset.sum_add_distrib]
      map_smul' := fun r u => by
        ext e
        dsimp only [dotConfig, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        simp_rw [real_inner_smul_right]
        rw [← Finset.mul_sum] }
  -- Helper: any `vS : S → Plane` with `∀ e : E, 0 ≤ Φ vS e` must be identically `0`.
  have hno_nonneg : ∀ vS : S → Plane, (∀ e : E, 0 ≤ Φ vS e) → vS = 0 := by
    intro vS hge
    let v : Plane → Plane := fun p => if hp : p ∈ S then vS ⟨p, hp⟩ else 0
    have hv_zero : ∀ p, p ∉ S → v p = 0 := fun p hp => by simp [v, hp]
    have hv_nonneg : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) →
        (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q) := by
      intro p hp q hq hpq hd1 hinc
      have heE : s(p, q) ∈ E := mem_incidentUnitEdges_iff.2 ⟨hp, hq, hpq, hd1, hinc⟩
      let e : E := ⟨s(p, q), heE⟩
      have hval := hge e
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
      rw [dotConfig_pinnedDipole] at hval
      have hsame : (rep e).1 = p ∧ (rep e).2 = q ∨ (rep e).1 = q ∧ (rep e).2 = p :=
        Sym2.eq_iff.1 (hrep_eq e)
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa only [v, h1, h2] using hval
      · rw [h1, h2] at hval
        have hneg1 : q - p = -(p - q) := by abel
        have hneg2 : (if hq' : q ∈ S then vS ⟨q, hq'⟩ else 0) -
            (if hp' : p ∈ S then vS ⟨p, hp'⟩ else 0) =
            -((if hp' : p ∈ S then vS ⟨p, hp'⟩ else 0) -
              (if hq' : q ∈ S then vS ⟨q, hq'⟩ else 0)) := by abel
        rw [hneg1, hneg2, inner_neg_left, inner_neg_right, neg_neg] at hval
        simpa only [v] using hval
    have hv0 := pinned_interior_no_nonneg_mode hn hh hA hS v hv_zero hv_nonneg
    ext x k
    have hx0 := hv0 x.1 x.2
    simp only [v, x.2, ↓reduceDIte] at hx0
    simp [hx0]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro vS hvS
    exact hno_nonneg vS fun e => by rw [hvS]; exact le_rfl
  have hrank_dom : Module.finrank ℝ (S → Plane) = 2 * S.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      finrank_euclideanSpace_fin, mul_comm]
  have hrank_cod : Module.finrank ℝ (E → ℝ) = E.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Module.finrank_self, mul_one]
  have hle : 2 * S.card ≤ E.card := by
    rw [← hrank_dom, ← hrank_cod]
    exact LinearMap.finrank_le_finrank_of_injective hΦ_inj
  have hne : 2 * S.card ≠ E.card := by
    intro heq
    have hfeq : Module.finrank ℝ (S → Plane) = Module.finrank ℝ (E → ℝ) := by
      rw [hrank_dom, hrank_cod, heq]
    have hsurj : Function.Surjective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfeq).1 hΦ_inj
    obtain ⟨vS, hvS⟩ := hsurj (fun _ => (1 : ℝ))
    have hvS0 : vS = 0 := hno_nonneg vS fun e => by rw [hvS]; norm_num
    have hEne : E.Nonempty := by
      apply Finset.card_pos.1
      have hSpos : 0 < S.card := Finset.card_pos.2 hSne
      omega
    obtain ⟨e₀, he₀⟩ := hEne
    have h01 := congrFun hvS ⟨e₀, he₀⟩
    rw [hvS0, map_zero, Pi.zero_apply] at h01
    norm_num at h01
  omega

/-- **Stiemke (1915) Strictly-Positive Pinned-Interior Self-Stress (`∀ n ≥ 4`):**
Whenever `h n < ⊤`, every nonempty non-extreme subset `S ⊆ A \ extremePts A` admits a symmetric
stress `λ : Plane → Plane → ℝ` that is **strictly positive** on every unit strut incident to `S`
and balances every vertex `p ∈ S`: `∑_{q ∈ unitNeighbors A p} λ p q • (p - q) = 0`.
*(Nonvacuity note: `A \ extremePts A = ∅` at `n = 4, 5`; minimal nonvacuous examples are `n = 6, 7`.)* -/
theorem exists_pos_pinned_interior_stress {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {S : Finset Plane}
    (hSne : S.Nonempty) (hS : S ⊆ A \ extremePts A) :
    ∃ lam : Plane → Plane → ℝ,
      (∀ p q, lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) → 0 < lam p q) ∧
      (∀ p ∈ S, ∑ q ∈ unitNeighbors A p, lam p q • (p - q) = 0) := by
  classical
  set Inc : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1 ∧ (e.1 ∈ S ∨ e.2 ∈ S))
  have hInc_ne : Inc.Nonempty := by
    have hEpos : 0 < (incidentUnitEdges A S).card := by
      have h1 := pinned_interior_maxwell_bound hn hh hA hSne hS
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 hEpos
    obtain ⟨pq, hpq, _⟩ := Finset.mem_image.1 he
    exact ⟨pq, hpq⟩
  let dip : Inc → (S → Plane) := fun e => pinnedDipole S e.1.1 e.1.2
  set K : Set (S → Plane) := convexHull ℝ (Set.range dip)
  -- Helper: any nonzero `vS : S → Plane` has strictly negative pairing with some `dip e`.
  have hstrict_neg : ∀ vS : S → Plane, vS ≠ 0 → ∃ e : Inc, dotConfig (dip e) vS < 0 := by
    intro vS hvS
    by_contra hall
    push Not at hall
    let v : Plane → Plane := fun p => if hp : p ∈ S then vS ⟨p, hp⟩ else 0
    have hv_zero : ∀ p, p ∉ S → v p = 0 := fun p hp => by simp [v, hp]
    have hv_nonneg : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) →
        (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q) := by
      intro p hp q hq hpq hd1 hinc
      have he : (p, q) ∈ Inc :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hd1, hinc⟩
      have hge := hall ⟨(p, q), he⟩
      dsimp only [dip] at hge
      rw [dotConfig_pinnedDipole] at hge
      simpa only [v] using hge
    have hv0 := pinned_interior_no_nonneg_mode hn hh hA hS v hv_zero hv_nonneg
    apply hvS
    ext x k
    have hx := hv0 x.1 x.2
    simp only [v, x.2, ↓reduceDIte] at hx
    simp [hx]
  -- Step 1: `0 ∈ K` (by `geometric_hahn_banach_point_closed`).
  have h0_mem_K : (0 : S → Plane) ∈ K := by
    by_contra hnot
    have hclosed : IsClosed K := ((Set.finite_range dip).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hL0, hLK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    rw [map_zero] at hL0
    obtain ⟨vS, hvS⟩ := exists_repr_continuousLinearMap L
    have hvS_ne : vS ≠ 0 := by
      intro h0
      obtain ⟨e₀, he₀⟩ := hInc_ne
      have hpos : 0 < L (dip ⟨e₀, he₀⟩) :=
        hL0.trans (hLK _ (subset_convexHull ℝ _ ⟨⟨e₀, he₀⟩, rfl⟩))
      rw [hvS, h0] at hpos
      simp [dotConfig] at hpos
    obtain ⟨e, he_neg⟩ := hstrict_neg vS hvS_ne
    have hpos : 0 < L (dip e) := hL0.trans (hLK _ (subset_convexHull ℝ _ ⟨e, rfl⟩))
    rw [hvS] at hpos
    linarith
  -- Step 2: `interior K` is nonempty (because `affineSpan ℝ (Set.range dip) = ⊤`).
  have haff_top : affineSpan ℝ (Set.range dip) = ⊤ := by
    by_contra hne
    have h0_aff : (0 : S → Plane) ∈ affineSpan ℝ (Set.range dip) :=
      convexHull_subset_affineSpan (Set.range dip) h0_mem_K
    have hdir_ne : (affineSpan ℝ (Set.range dip)).direction ≠ ⊤ := fun htop =>
      hne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, h0_aff⟩).1 htop)
    set W : Submodule ℝ (S → Plane) := (affineSpan ℝ (Set.range dip)).direction
    have hex_out : ∃ w₀ : S → Plane, w₀ ∉ W := by
      by_contra hall
      push Not at hall
      exact hdir_ne (Submodule.eq_top_iff'.2 hall)
    obtain ⟨w₀, hw₀⟩ := hex_out
    have hW_closed : IsClosed (W : Set (S → Plane)) := Submodule.isClosed_of_finiteDimensional W
    obtain ⟨L, u, hLw₀, hLW⟩ :=
      geometric_hahn_banach_point_closed W.convex hW_closed hw₀
    have hL_zero_W : ∀ z ∈ W, L z = 0 := by
      intro z hz
      by_contra hnz
      have hval : u < L (((u - 1) / L z) • z) := hLW _ (W.smul_mem ((u - 1) / L z) hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnz] at hval
      linarith
    obtain ⟨vS, hvS⟩ := exists_repr_continuousLinearMap L
    have hvS_ne : vS ≠ 0 := by
      intro h0
      have hu_lt : u < 0 := by simpa only [map_zero] using hLW 0 W.zero_mem
      have hLw₀_zero : L w₀ = 0 := by
        rw [hvS, h0]; simp [dotConfig]
      linarith
    obtain ⟨e, he_neg⟩ := hstrict_neg vS hvS_ne
    have hmem_dir : dip e ∈ W := by
      have hsub := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ (Set.range dip) (Set.mem_range_self (f := dip) e)) h0_aff
      simpa only [vsub_eq_sub, sub_zero] using hsub
    have hzero_val : L (dip e) = 0 := hL_zero_W (dip e) hmem_dir
    rw [hvS] at hzero_val
    linarith
  have hint_ne : (interior K).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 haff_top
  -- Step 3: `0 ∈ interior K` (by `geometric_hahn_banach_point_open` + `closure_interior`).
  have h0_int : (0 : S → Plane) ∈ interior K := by
    by_contra hnot
    obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ _).interior
      isOpen_interior hnot
    rw [map_zero] at hL
    obtain ⟨vS, hvS⟩ := exists_repr_continuousLinearMap L
    have hvS_ne : vS ≠ 0 := by
      intro h0
      obtain ⟨z, hz⟩ := hint_ne
      have hpos := hL z hz
      rw [hvS, h0] at hpos
      simp [dotConfig] at hpos
    have hK_nonneg : ∀ z ∈ K, 0 ≤ L z := by
      have hsub : K ⊆ closure (interior K) := by
        rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint_ne]
        exact subset_closure
      intro z hz
      have hclosed_half : IsClosed {w : S → Plane | 0 ≤ L w} :=
        isClosed_le continuous_const L.continuous
      have hinc_half : interior K ⊆ {w : S → Plane | 0 ≤ L w} := fun w hw => (hL w hw).le
      exact (closure_minimal hinc_half hclosed_half) (hsub hz)
    obtain ⟨e, he_neg⟩ := hstrict_neg vS hvS_ne
    have hge := hK_nonneg (dip e) (subset_convexHull ℝ _ ⟨e, rfl⟩)
    rw [hvS] at hge
    linarith
  -- Step 4: Since `0 ∈ interior K`, for every `e₀ : Inc` there exists `ε > 0` with `-ε • dip e₀ ∈ K`,
  -- giving non-negative equilibrium weights strictly positive on `e₀`. Summing over `e₀` gives Stiemke!
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0_int
  have hper_edge : ∀ e₀ : Inc, ∃ w : Inc → ℝ,
      (∀ e : Inc, 0 ≤ w e) ∧ 0 < w e₀ ∧ ∑ e : Inc, w e • dip e = 0 := by
    intro e₀
    set ε : ℝ := r / (2 * (‖dip e₀‖ + 1))
    have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
    have hmem_ball : -(ε • dip e₀) ∈ Metric.ball (0 : S → Plane) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hmul : ε * (‖dip e₀‖ + 1) = r / 2 := by
        dsimp only [ε]; field_simp [show (‖dip e₀‖ + 1) ≠ 0 by positivity]
      nlinarith only [hmul, hε_pos, hr_pos, norm_nonneg (dip e₀)]
    have hmem_K : -(ε • dip e₀) ∈ K := interior_subset (hr_ball hmem_ball)
    dsimp only [K] at hmem_K
    rw [convexHull_range_eq_exists_affineCombination] at hmem_K
    obtain ⟨ι_fin, c, hc_nn, hc_sum, hcomb⟩ := hmem_K
    have hlin : ∑ e ∈ ι_fin, c e • dip e = -(ε • dip e₀) := by
      rwa [Finset.affineCombination_eq_linear_combination ι_fin dip c hc_sum] at hcomb
    let w : Inc → ℝ := fun e => (if e ∈ ι_fin then c e else 0) + (if e = e₀ then ε else 0)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro e
      dsimp only [w]
      split_ifs with h1 h2 h3
      · linarith [hc_nn e h1]
      · linarith [hc_nn e h1]
      · linarith
      · norm_num
    · dsimp only [w]
      simp only [↓reduceIte]
      split_ifs with h1
      · linarith [hc_nn e₀ h1]
      · linarith
    · dsimp only [w]
      simp_rw [add_smul]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ e : Inc, (if e ∈ ι_fin then c e else 0) • dip e = -(ε • dip e₀) := by
        calc ∑ e : Inc, (if e ∈ ι_fin then c e else 0) • dip e
            = ∑ e ∈ Finset.univ.filter (fun e : Inc => e ∈ ι_fin), c e • dip e := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
          _ = ∑ e ∈ ι_fin, c e • dip e := by
                congr 1; ext e; simp
          _ = -(ε • dip e₀) := hlin
      have h2 : ∑ e : Inc, (if e = e₀ then ε else 0) • dip e = ε • dip e₀ := by
        rw [Finset.sum_eq_single e₀]
        · simp
        · intro e _ he; simp [he]
        · intro h; exact absurd (Finset.mem_univ e₀) h
      rw [h1, h2, neg_add_cancel]
  choose wF hwF_nn hwF_pos hwF_zero using hper_edge
  let W : Inc → ℝ := fun e => ∑ e₀ : Inc, wF e₀ e
  have hW_pos : ∀ e : Inc, 0 < W e := fun e =>
    lt_of_lt_of_le (hwF_pos e) (Finset.single_le_sum (fun e₀ _ => hwF_nn e₀ e) (Finset.mem_univ e))
  have hW_zero : ∑ e : Inc, W e • dip e = 0 := by
    dsimp only [W]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e₀ _ => hwF_zero e₀
  -- Extend and symmetrize `W` to a symmetric function `lam : Plane → Plane → ℝ`.
  let lam₀ : Plane → Plane → ℝ := fun p q => if h : (p, q) ∈ Inc then W ⟨(p, q), h⟩ else 0
  let lam : Plane → Plane → ℝ := fun p q => (lam₀ p q + lam₀ q p) / 2
  have hlam_sym : ∀ p q, lam p q = lam q p := fun p q => by dsimp only [lam]; ring
  have hlam_pos : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 → (p ∈ S ∨ q ∈ S) → 0 < lam p q := by
    intro p hp q hq hpq hd1 hinc
    have h1 : (p, q) ∈ Inc := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hd1, hinc⟩
    have h2 : (q, p) ∈ Inc :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, hp⟩, hpq.symm, by rwa [dist_comm], hinc.symm⟩
    dsimp only [lam, lam₀]
    simp only [h1, h2, ↓reduceDIte]
    linarith [hW_pos ⟨(p, q), h1⟩, hW_pos ⟨(q, p), h2⟩]
  refine ⟨lam, hlam_sym, hlam_pos, ?_⟩
  intro p hpS
  have hpA : p ∈ A := (Finset.mem_sdiff.1 (hS hpS)).1
  have hxp := congrFun hW_zero ⟨p, hpS⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hxp
  have hrewrite : ∑ e : Inc, W e • dip e ⟨p, hpS⟩ =
      ∑ q ∈ unitNeighbors A p, (2 * lam p q) • (p - q) := by
    have hstep : ∑ e : Inc, W e • pinnedDipole S e.1.1 e.1.2 ⟨p, hpS⟩ =
        ∑ e ∈ A ×ˢ A, lam₀ e.1 e.2 • pinnedDipole S e.1 e.2 ⟨p, hpS⟩ := by
      have hsub : Inc ⊆ A ×ˢ A := Finset.filter_subset _ (A ×ˢ A)
      rw [← Finset.sum_subset hsub]
      · rw [← Finset.sum_coe_sort Inc]
        refine Finset.sum_congr rfl fun e _ => by simp only [lam₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [lam₀, hnot, ↓reduceDIte, zero_smul]
    dsimp only [dip]
    rw [hstep, Finset.sum_product]
    simp_rw [pinnedDipole, smul_add, Finset.sum_add_distrib]
    have hA1 : ∑ a ∈ A, ∑ b ∈ A, lam₀ a b • (if p = a then a - b else 0) =
        ∑ q ∈ A, lam₀ p q • (p - q) := by
      rw [Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun q _ => by simp
      · intro a _ hap
        refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hap]
      · intro h; exact absurd hpA h
    have hA2 : ∑ a ∈ A, ∑ b ∈ A, lam₀ a b • (if p = b then b - a else 0) =
        ∑ q ∈ A, lam₀ q p • (p - q) := by
      rw [Finset.sum_comm, Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun q _ => by simp
      · intro b _ hbp
        refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hbp]
      · intro h; exact absurd hpA h
    rw [hA1, hA2, ← Finset.sum_add_distrib]
    rw [← Finset.sum_subset (Finset.filter_subset _ A : unitNeighbors A p ⊆ A)]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [← add_smul]; congr 1; dsimp only [lam]; ring
    · intro q hqA hqN
      have hnot1 : (p, q) ∉ Inc := by
        intro hmem
        rcases Finset.mem_filter.1 hmem with ⟨_, hpq, hd1, _⟩
        exact hqN (mem_unitNeighbors.2 ⟨hqA, hpq.symm, hd1⟩)
      have hnot2 : (q, p) ∉ Inc := by
        intro hmem
        rcases Finset.mem_filter.1 hmem with ⟨_, hqp, hd1, _⟩
        exact hqN (mem_unitNeighbors.2 ⟨hqA, hqp, by rwa [dist_comm]⟩)
      simp only [lam₀, hnot1, hnot2, ↓reduceDIte, zero_smul, add_zero]
  rw [hrewrite] at hxp
  have hpull : ∑ q ∈ unitNeighbors A p, (2 * lam p q) • (p - q) =
      (2 : ℝ) • ∑ q ∈ unitNeighbors A p, lam p q • (p - q) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
  rw [hpull] at hxp
  exact (smul_eq_zero.1 hxp).resolve_left (by norm_num)

end Erdos103

