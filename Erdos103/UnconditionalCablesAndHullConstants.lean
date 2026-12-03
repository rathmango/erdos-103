module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BatemanErdos
public import Erdos103.BezdekFodor8
public import Erdos103.UnifiedCaging
public import Erdos103.HullDefectScaling
public import Erdos103.Tensegrity2
public import Erdos103.CurvedHex
public import Erdos103.CircularityAndWidthStability
public import Erdos103.GlobalRigidityAndHullSharp
public import Erdos103.VoronoiPacking
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Unconditional 2D Diametral-Cable Spanning, Sharp Sagitta Hull Constants, and `k = 1` CurvedHex Minimality (`UnconditionalCablesAndHullConstants`)

Self-contained `sorry`-free formalization building strictly on already-compiled public modules
(zero edits to any frozen module):

1. **Non-Parallelism of Distinct Diametral Chords (`not_parallel_of_ne_diamEdges`; classical,
   Hopf–Pannwitz 1934, Sutherland 1935, Erdős 1946):**
   Any two distinct diametral pairs of any finite planar point set `A` are non-parallel
   (`det2 (q₁ - p₁) (q₂ - p₂) ≠ 0`).
2. **Unconditional 2D Diametral-Cable Spanning (`∀ n ≥ 3`, ZERO `h n < ⊤` hypothesis):**
   - `diamEdges_span_plane_of_isMinimiser`: For every `n ≥ 3` and every `n`-minimiser `A`, no
     nonzero direction `u_perp` is orthogonal to all diametral chords of `A`. Proved directly for
     `n = 3` (`minDiam 3 = 1`) and for `n ≥ 4` (`minDiam n ≥ √2 > 1`) via transverse stretch
     `f_ε(x) = x + (ε Y(x)) u_⊥` plus unconditional second-order blocking-stress duality
     (`Tensegrity2.exists_second_order_blocking_stress_of_isMinimiser`).
   - `two_le_card_diamEdges_of_isMinimiser`: Every `n`-minimiser (`n ≥ 3`) has at least `2`
     unordered diametral cables (sharp at `n = 4`).
3. **Sharp Circle-Sagitta Extreme-Point & Diametral-Cable Constants (`h n < ⊤`):**
   - `card_extremePts_gt_of_h_lt_top` (`n ≥ 3`):
     `(π D - 2π(√3/2 - c_n) - 2√3/D) / (2 √(2D - 1)) < |(extremePts A)|`.
   - `card_diamEdges_gt_of_h_lt_top` (`n ≥ 4`):
     `(π D - 2π(√3/2 - c_n) - 2√3/D) / (4 √(2D - 1)) < |(diamEdges A)|`.
4. **Sharp Lower Threshold of the `CurvedHex` Family (`isMinimiser_curvedHex_one`):**
   Complements Cycle 20's `∀ k ≥ 6` refutation (`CurvedHexComplete`) by certifying `k = 1`
   (`n = 7`, diameter `2 = minDiam 7`) is an exact `7`-minimiser.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8
open Erdos103.VoronoiPacking

/-! ### 1. Non-Parallelism of Distinct Diametral Chords -/

/-- Exact 2D Euclidean inner product expanded in coordinates. -/
private lemma inner_plane_coords' (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Exact 2D Euclidean squared norm expanded in coordinates. -/
private lemma norm_sq_plane_coords' (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Exact 2D Euclidean squared distance expanded in coordinates. -/
private lemma dist_sq_plane_coords' (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_coords']
  simp [PiLp.sub_apply]

private lemma mem_diamEdges_iff' {A : Finset Plane} {p q : Plane} :
    s(p, q) ∈ diamEdges A ↔
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane) := by
  classical
  simp only [diamEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hd⟩, heq⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab, hd⟩
    · exact ⟨hb, ha, hab.symm, by rwa [dist_comm]⟩
  · rintro ⟨hp, hq, hpq, hd⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq, hd⟩, rfl⟩

/-- Orthonormal frame Parseval identity in `ℝ²`: if `‖u‖ = 1` and `e = !₂[u 1, -u 0]`,
then `‖w‖² = ⟪w, e⟫² + ⟪w, u⟫²`. -/
private lemma norm_sq_eq_frame_sq {u : Plane} (hu : ‖u‖ = 1) (w : Plane) :
    ‖w‖ ^ 2 = inner ℝ w (!₂[u 1, -u 0] : Plane) ^ 2 + inner ℝ w u ^ 2 := by
  have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_coords', hu]; norm_num
  rw [norm_sq_plane_coords', inner_plane_coords', inner_plane_coords']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- Any two distinct diametral pairs of a finite planar point set `A` are non-parallel. -/
theorem not_parallel_of_ne_diamEdges {A : Finset Plane} {p₁ q₁ p₂ q₂ : Plane}
    (h₁ : s(p₁, q₁) ∈ diamEdges A) (h₂ : s(p₂, q₂) ∈ diamEdges A)
    (hne : s(p₁, q₁) ≠ s(p₂, q₂)) :
    det2 (q₁ - p₁) (q₂ - p₂) ≠ 0 := by
  rcases mem_diamEdges_iff'.1 h₁ with ⟨hp₁, hq₁, hpq₁, hd₁⟩
  rcases mem_diamEdges_iff'.1 h₂ with ⟨hp₂, hq₂, hpq₂, hd₂⟩
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_pos : 0 < D := by rw [← hd₁]; exact dist_pos.2 hpq₁
  intro hdet
  set u : Plane := q₁ - p₁
  set v : Plane := q₂ - p₂
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = D ^ 2 := by
    rw [← norm_sq_plane_coords', ← dist_eq_norm, dist_comm, hd₁]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = D ^ 2 := by
    rw [← norm_sq_plane_coords', ← dist_eq_norm, dist_comm, hd₂]
  have hdet' : u 0 * v 1 - u 1 * v 0 = 0 := hdet
  have hdot_sq : (u 0 * v 0 + u 1 * v 1) ^ 2 = (D ^ 2) ^ 2 := by
    nlinarith [hu_sq, hv_sq, hdet']
  have hcase : u = v ∨ u = -v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdot_sq with hpos | hneg
    · left
      have hdiff0 : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 := by linarith [hu_sq, hv_sq, hpos]
      have h0 : u 0 = v 0 := by nlinarith
      have h1 : u 1 = v 1 := by nlinarith
      ext i; fin_cases i <;> assumption
    · right
      have hsum0 : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = 0 := by linarith [hu_sq, hv_sq, hneg]
      have h0 : u 0 = -v 0 := by nlinarith
      have h1 : u 1 = -v 1 := by nlinarith
      ext i; fin_cases i <;> simp [h0, h1]
  -- Orient `(p₂', q₂')` so `q₂' - p₂' = q₁ - p₁` while preserving `s(p₂', q₂') = s(p₂, q₂)`.
  have hpar : ∃ p₂' q₂' : Plane, p₂' ∈ A ∧ q₂' ∈ A ∧
      s(p₁, q₁) ≠ s(p₂', q₂') ∧ q₂' - p₂' = q₁ - p₁ := by
    rcases hcase with huv | huv
    · exact ⟨p₂, q₂, hp₂, hq₂, hne, huv.symm⟩
    · refine ⟨q₂, p₂, hq₂, hp₂, ?_, ?_⟩
      · intro hs
        exact hne (hs.trans Sym2.eq_swap)
      · change p₂ - q₂ = u
        rw [huv]; dsimp only [v]; abel
  rcases hpar with ⟨p₂', q₂', hp₂', hq₂', hne', hvec⟩
  have hp_ne : p₁ ≠ p₂' := by
    intro heq
    have hq_eq : q₁ = q₂' := by
      subst heq
      exact (sub_left_inj.1 hvec).symm
    exact hne' (by rw [heq, hq_eq])
  have h1 : dist p₁ q₂' ≤ D :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp₁ hq₂'
  have h2 : dist q₁ p₂' ≤ D :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hq₁ hp₂'
  have hident : dist p₁ q₂' ^ 2 + dist q₁ p₂' ^ 2 =
      2 * D ^ 2 + 2 * dist p₁ p₂' ^ 2 := by
    have hq₂'_eq : q₂' = (q₁ - p₁) + p₂' := by
      have := congrArg (· + p₂') hvec
      simpa [sub_add_cancel] using this
    rw [hq₂'_eq, dist_sq_plane_coords', dist_sq_plane_coords', dist_sq_plane_coords']
    have hD_sq : (q₁ 0 - p₁ 0) ^ 2 + (q₁ 1 - p₁ 1) ^ 2 = D ^ 2 := hu_sq
    simp only [PiLp.add_apply, PiLp.sub_apply]
    nlinarith [hD_sq]
  have hd_pos : 0 < dist p₁ p₂' := dist_pos.2 hp_ne
  nlinarith [dist_nonneg (x := p₁) (y := q₂'), dist_nonneg (x := q₁) (y := p₂')]

/-! ### 2. Unconditional 2D Diametral-Cable Spanning (`∀ n ≥ 3`, Zero `h n < ⊤`) -/

/-- Helper for `n ≥ 4`: a minimiser `A` with `D = diam A > 1` cannot have a unique diametral
chord `{p₀, q₀}` while all unit struts have constant transverse coordinate `Y`. -/
private lemma false_of_unique_diam_and_equalY {n : ℕ} (hn : 2 ≤ n)
    {Aε : Finset Plane} (hAε_min : IsMinimiser n Aε)
    {u e p₀ q₀ : Plane} (hu_norm : ‖u‖ = 1)
    (he_eq : e = !₂[u 1, -u 0])
    (hp₀_ε : p₀ ∈ Aε) (hq₀_ε : q₀ ∈ Aε)
    (hD_gt1 : 1 < Metric.diam (Aε : Set Plane))
    (hq₀_e : inner ℝ (q₀ - p₀) e = Metric.diam (Aε : Set Plane))
    (hAε_uniq_cable : ∀ a ∈ Aε, ∀ b ∈ Aε, dist a b = Metric.diam (Aε : Set Plane) → s(a, b) = s(p₀, q₀))
    (hAε_strut_Y : ∀ a ∈ Aε, ∀ b ∈ Aε, a ≠ b → dist a b = 1 →
      inner ℝ (a - p₀) u = inner ℝ (b - p₀) u) : False := by
  classical
  set D : ℝ := Metric.diam (Aε : Set Plane)
  have hD_pos : 0 < D := by linarith
  have hpq₀ : p₀ ≠ q₀ := by
    intro h; subst h; rw [sub_self, inner_zero_left] at hq₀_e; linarith
  let X : Plane → ℝ := fun a => inner ℝ (a - p₀) e
  let Y : Plane → ℝ := fun a => inner ℝ (a - p₀) u
  let v : Plane → Plane := fun a => if Y a = 0 then (X a * (D - X a)) • u else 0
  have hv_p₀ : v p₀ = 0 := by
    have hXp0 : X p₀ = 0 := by dsimp only [X]; rw [sub_self, inner_zero_left]
    dsimp only [v]; split_ifs <;> simp [hXp0]
  have hv_q₀ : v q₀ = 0 := by
    have hXq0 : X q₀ = D := hq₀_e
    dsimp only [v]; split_ifs <;> simp [hXq0]
  have hv_strut : ∀ a ∈ Aε, ∀ b ∈ Aε, a ≠ b → dist a b = 1 →
      (0 : ℝ) ≤ inner ℝ (a - b) (v a - v b) := by
    intro a ha b hb hab hd1
    have hYeq := hAε_strut_Y a ha b hb hab hd1
    have h_ab_u : inner ℝ (a - b) u = 0 := by
      have : a - b = (a - p₀) - (b - p₀) := by abel
      rw [this, inner_sub_left]; exact sub_eq_zero.2 hYeq
    have h_inner_zero : inner ℝ (a - b) (v a - v b) = 0 := by
      dsimp only [v]
      split_ifs
      · rw [← sub_smul, real_inner_smul_right, h_ab_u, mul_zero]
      · rw [sub_zero, real_inner_smul_right, h_ab_u, mul_zero]
      · rw [zero_sub, inner_neg_right, real_inner_smul_right, h_ab_u, mul_zero, neg_zero]
      · rw [sub_self, inner_zero_right]
    linarith
  have hv_cable : ∀ a ∈ Aε, ∀ b ∈ Aε, a ≠ b → dist a b = D →
      inner ℝ (a - b) (v a - v b) ≤ 0 := by
    intro a ha b hb _ hd
    have hs := hAε_uniq_cable a ha b hb hd
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hv_p₀, hv_q₀, sub_self, inner_zero_right]
    · rw [hv_p₀, hv_q₀, sub_self, inner_zero_right]
  obtain ⟨s, c, hs_nn, hc_nn, hs_sym, hc_sym, hs_supp, hc_supp, hc_sum, heq_bal, _, hsec⟩ :=
    exists_second_order_blocking_stress_of_isMinimiser hn hAε_min v hv_strut hv_cable
  have hc_zero_of_ne : ∀ a ∈ Aε, ∀ b ∈ Aε, s(a, b) ≠ s(p₀, q₀) → c a b = 0 := by
    intro a _ b _ hne_s
    by_contra hc_ne
    rcases hc_supp a b hc_ne with ⟨ha, hb, _, hd, _⟩
    exact hne_s (hAε_uniq_cable a ha b hb hd)
  have hc_p0_q0 : c p₀ q₀ = 1 := by
    have hrow_p0 : ∑ b ∈ Aε, c p₀ b = c p₀ q₀ := by
      rw [Finset.sum_eq_single q₀]
      · intro b hb hbq
        apply hc_zero_of_ne p₀ hp₀_ε b hb
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hbq h2
        · exact hpq₀ h1
      · intro h; exact absurd hq₀_ε h
    have hrow_q0 : ∑ b ∈ Aε, c q₀ b = c q₀ p₀ := by
      rw [Finset.sum_eq_single p₀]
      · intro b hb hbp
        apply hc_zero_of_ne q₀ hq₀_ε b hb
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hpq₀ h1.symm
        · exact hbp h2
      · intro h; exact absurd hp₀_ε h
    have htot : ∑ a ∈ Aε, ∑ b ∈ Aε, c a b = c p₀ q₀ + c q₀ p₀ := by
      have houter : ∑ a ∈ Aε, ∑ b ∈ Aε, c a b =
          (∑ b ∈ Aε, c p₀ b) + (∑ b ∈ Aε, c q₀ b) := by
        rw [← Finset.sum_pair (f := fun a => ∑ b ∈ Aε, c a b) hpq₀]
        refine (Finset.sum_subset (by intro x hx; simp only [Finset.mem_insert,
          Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) ?_).symm
        intro a ha hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        refine Finset.sum_eq_zero fun b hb => hc_zero_of_ne a ha b hb ?_
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hnot.1 h1
        · exact hnot.2 h1
      rw [houter, hrow_p0, hrow_q0]
    linarith [hc_sum, hc_sym p₀ q₀]
  have hsec_rhs : ∑ a ∈ Aε, ∑ b ∈ Aε, c a b * ‖v a - v b‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    by_cases hs : s(a, b) = s(p₀, q₀)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hv_p₀, hv_q₀]
      · simp [hv_p₀, hv_q₀]
    · rw [hc_zero_of_ne a ha b hb hs, zero_mul]
  rw [hsec_rhs] at hsec
  have hsec_p0_zero : ∀ b ∈ Aε, s p₀ b * ‖v p₀ - v b‖ ^ 2 = 0 := by
    have hrow_le : ∑ b ∈ Aε, s p₀ b * ‖v p₀ - v b‖ ^ 2 ≤ 0 := by
      have h1 : ∑ b ∈ Aε, s p₀ b * ‖v p₀ - v b‖ ^ 2 ≤
          ∑ a ∈ Aε, ∑ b ∈ Aε, s a b * ‖v a - v b‖ ^ 2 :=
        Finset.single_le_sum (f := fun a => ∑ b ∈ Aε, s a b * ‖v a - v b‖ ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hs_nn a b) (sq_nonneg _)) hp₀_ε
      linarith
    intro b hb
    have hsingle : s p₀ b * ‖v p₀ - v b‖ ^ 2 ≤ ∑ b' ∈ Aε, s p₀ b' * ‖v p₀ - v b'‖ ^ 2 :=
      Finset.single_le_sum (f := fun b' => s p₀ b' * ‖v p₀ - v b'‖ ^ 2)
        (fun b' _ => mul_nonneg (hs_nn p₀ b') (sq_nonneg _)) hb
    have hnn : 0 ≤ s p₀ b * ‖v p₀ - v b‖ ^ 2 := mul_nonneg (hs_nn p₀ b) (sq_nonneg _)
    linarith
  have hbal_e : ∑ b ∈ Aε, s p₀ b * inner ℝ (p₀ - b) e = -D := by
    have h1 := congrArg (fun w : Plane => inner ℝ w e) (heq_bal p₀ hp₀_ε)
    simp only [sum_inner, real_inner_smul_left] at h1
    have hrhs : ∑ b ∈ Aε, c p₀ b * inner ℝ (p₀ - b) e = c p₀ q₀ * inner ℝ (p₀ - q₀) e := by
      rw [Finset.sum_eq_single q₀]
      · intro b hb hbq
        have h0 : c p₀ b = 0 := hc_zero_of_ne p₀ hp₀_ε b hb (fun hs => by
          rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hbq h2
          · exact hpq₀ h1)
        rw [h0, zero_mul]
      · intro h; exact absurd hq₀_ε h
    rw [hrhs, hc_p0_q0, one_mul, ← neg_sub q₀ p₀, inner_neg_left, hq₀_e] at h1
    exact h1
  have hex_neg : ∃ b ∈ Aε, s p₀ b * inner ℝ (p₀ - b) e < 0 := by
    by_contra hall
    push Not at hall
    have hsum_nn : 0 ≤ ∑ b ∈ Aε, s p₀ b * inner ℝ (p₀ - b) e := Finset.sum_nonneg hall
    linarith
  obtain ⟨b, hb_ε, hb_neg⟩ := hex_neg
  have hs_pos : 0 < s p₀ b := by
    rcases lt_or_eq_of_le (hs_nn p₀ b) with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hb_neg; exact absurd hb_neg (lt_irrefl _)
  rcases hs_supp p₀ b hs_pos.ne' with ⟨_, _, hne_p0b, hd_p0b, _⟩
  have hYb : Y b = 0 := by
    have hYeq := hAε_strut_Y p₀ hp₀_ε b hb_ε hne_p0b hd_p0b
    have hYp0 : Y p₀ = 0 := by dsimp only [Y]; rw [sub_self, inner_zero_left]
    linarith
  have hXb_sq : X b ^ 2 = 1 := by
    have h1 := norm_sq_eq_frame_sq hu_norm (b - p₀)
    rw [← dist_eq_norm, dist_comm, hd_p0b, ← he_eq] at h1
    change 1 ^ 2 = X b ^ 2 + Y b ^ 2 at h1
    rw [hYb] at h1; linarith
  have hXb_pos : 0 < X b := by
    have hinner_neg : inner ℝ (p₀ - b) e < 0 := by nlinarith
    have hneg : inner ℝ (p₀ - b) e = -X b := by
      dsimp only [X]; rw [← neg_sub b p₀, inner_neg_left]
    linarith
  have hXb1 : X b = 1 := by nlinarith
  have hvb_norm : ‖v p₀ - v b‖ ^ 2 = (D - 1) ^ 2 := by
    rw [hv_p₀, zero_sub, norm_neg]
    dsimp only [v]
    rw [ite_eq_left hYb, hXb1, one_mul, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs]
  have hcontra_pos : 0 < s p₀ b * ‖v p₀ - v b‖ ^ 2 := by
    rw [hvb_norm]
    have hDsub : 0 < (D - 1) ^ 2 := sq_pos_of_pos (by linarith)
    exact mul_pos hs_pos hDsub
  linarith [hsec_p0_zero b hb_ε]

/-- Helper for `n ≥ 4`: given a minimiser `A` whose unique diametral chord is `{p₀, q₀}`
along `e` (orthogonal to unit vector `u`), stretching along `u` by small `ε > 0` preserves
minimality and uniqueness of `{p₀, q₀}` while forcing every unit strut to have constant `Y`. -/
private lemma stretch_preserves_minimiser {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A)
    {u e p₀ q₀ : Plane} (hu_norm : ‖u‖ = 1) (he_eq : e = !₂[u 1, -u 0])
    (hp₀ : p₀ ∈ A) (hq₀ : q₀ ∈ A) (hd₀ : dist p₀ q₀ = Metric.diam (A : Set Plane))
    (hq₀_u : inner ℝ (q₀ - p₀) u = 0)
    (hD_pos : 0 < Metric.diam (A : Set Plane))
    (huniq_diam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set Plane) → s(x, y) = s(p₀, q₀)) :
    ∃ Aε : Finset Plane, IsMinimiser n Aε ∧
      p₀ ∈ Aε ∧ q₀ ∈ Aε ∧ Metric.diam (Aε : Set Plane) = Metric.diam (A : Set Plane) ∧
      (∀ a ∈ Aε, ∀ b ∈ Aε, dist a b = Metric.diam (Aε : Set Plane) → s(a, b) = s(p₀, q₀)) ∧
      (∀ a ∈ Aε, ∀ b ∈ Aε, a ≠ b → dist a b = 1 → inner ℝ (a - p₀) u = inner ℝ (b - p₀) u) := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hAcard : A.card = n := hA.1.1
  have hAsep : IsSeparated' 1 (A : Set Plane) := hA.1.2
  have hpq₀ : p₀ ≠ q₀ := fun h => by subst h; rw [dist_self] at hd₀; linarith
  have heu_orth : inner ℝ e u = 0 := by
    rw [he_eq, inner_plane_coords']; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hue_orth : inner ℝ u e = 0 := by rw [real_inner_comm]; exact heu_orth
  set P_other : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun xy => s(xy.1, xy.2) ≠ s(p₀, q₀))
  have hP_ne : P_other.Nonempty := by
    refine ⟨(p₀, p₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp₀, hp₀⟩, ?_⟩⟩
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hpq₀ h2
    · exact hpq₀ h1
  set η : ℝ := P_other.inf' hP_ne (fun xy => D ^ 2 - dist xy.1 xy.2 ^ 2)
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro xy hxy
    rcases Finset.mem_filter.1 hxy with ⟨hprod, hne_s⟩
    rcases Finset.mem_product.1 hprod with ⟨hx, hy⟩
    have hle : dist xy.1 xy.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    have hlt : dist xy.1 xy.2 < D := lt_of_le_of_ne hle (fun heq => hne_s (huniq_diam xy.1 hx xy.2 hy heq))
    nlinarith only [hle, hlt, dist_nonneg (x := xy.1) (y := xy.2)]
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ η / (6 * D ^ 2) :=
    ⟨min 1 (η / (6 * D ^ 2)), lt_min zero_lt_one (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε_pos, hε_le1, hε_le_eta⟩ := hex_eps
  let X : Plane → ℝ := fun x => inner ℝ (x - p₀) e
  let Y : Plane → ℝ := fun x => inner ℝ (x - p₀) u
  let f : Plane → Plane := fun x => x + (ε * Y x) • u
  have hXf : ∀ x : Plane, X (f x) = X x := by
    intro x; dsimp only [X, f]
    have hsub : x + (ε * Y x) • u - p₀ = (x - p₀) + (ε * Y x) • u := by abel
    rw [hsub, inner_add_left, real_inner_smul_left, hue_orth, mul_zero, add_zero]
  have hYf : ∀ x : Plane, Y (f x) = (1 + ε) * Y x := by
    intro x; dsimp only [Y, f]
    have hsub : x + (ε * Y x) • u - p₀ = (x - p₀) + (ε * Y x) • u := by abel
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
    ring
  have hdist_f_sq : ∀ x y : Plane,
      dist (f x) (f y) ^ 2 = dist x y ^ 2 + (2 * ε + ε ^ 2) * (Y x - Y y) ^ 2 := by
    intro x y
    have h1 := norm_sq_eq_frame_sq hu_norm (f x - f y)
    have h2 := norm_sq_eq_frame_sq hu_norm (x - y)
    have he_eq' : inner ℝ (f x - f y) e = X x - X y := by
      have : f x - f y = (f x - p₀) - (f y - p₀) := by abel
      rw [this, inner_sub_left]; exact congrArg₂ (· - ·) (hXf x) (hXf y)
    have he_eq0 : inner ℝ (x - y) e = X x - X y := by
      have : x - y = (x - p₀) - (y - p₀) := by abel
      rw [this, inner_sub_left]
    have hu_eq : inner ℝ (f x - f y) u = (1 + ε) * (Y x - Y y) := by
      have : f x - f y = (f x - p₀) - (f y - p₀) := by abel
      rw [this, inner_sub_left, show inner ℝ (f x - p₀) u = Y (f x) from rfl,
        show inner ℝ (f y - p₀) u = Y (f y) from rfl, hYf x, hYf y]; ring
    have hu_eq0 : inner ℝ (x - y) u = Y x - Y y := by
      have : x - y = (x - p₀) - (y - p₀) := by abel
      rw [this, inner_sub_left]
    rw [← dist_eq_norm, ← he_eq, he_eq', hu_eq] at h1
    rw [← dist_eq_norm, ← he_eq, he_eq0, hu_eq0] at h2
    nlinarith only [h1, h2]
  have hfp₀ : f p₀ = p₀ := by
    dsimp only [f, Y]; rw [sub_self, inner_zero_left, mul_zero, zero_smul, add_zero]
  have hfq₀ : f q₀ = q₀ := by
    dsimp only [f, Y]; rw [hq₀_u, mul_zero, zero_smul, add_zero]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsq := hdist_f_sq x y
    rw [hxy, dist_self] at hsq
    have hε2 : 0 < 2 * ε + ε ^ 2 := by positivity
    have hd0 : dist x y ^ 2 = 0 := by nlinarith only [hsq, hε2, sq_nonneg (dist x y), sq_nonneg (Y x - Y y)]
    exact dist_eq_zero.1 (sq_eq_zero_iff.1 hd0)
  have hpair_lt : ∀ x ∈ A, ∀ y ∈ A, s(x, y) ≠ s(p₀, q₀) → dist (f x) (f y) < D := by
    intro x hx y hy hne_s
    have hmemP : (x, y) ∈ P_other :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hne_s⟩
    have hη_le : η ≤ D ^ 2 - dist x y ^ 2 := Finset.inf'_le _ hmemP
    have hY_le : (Y x - Y y) ^ 2 ≤ D ^ 2 := by
      have h2 := norm_sq_eq_frame_sq hu_norm (x - y)
      have hu_eq0 : inner ℝ (x - y) u = Y x - Y y := by
        have : x - y = (x - p₀) - (y - p₀) := by abel
        rw [this, inner_sub_left]
      rw [← dist_eq_norm, hu_eq0] at h2
      have hd_le : dist x y ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
      nlinarith only [h2, hd_le, sq_nonneg (inner ℝ (x - y) (!₂[u 1, -u 0] : Plane)),
        dist_nonneg (x := x) (y := y)]
    have h3ε : (2 * ε + ε ^ 2) * (Y x - Y y) ^ 2 ≤ η / 2 := by
      have h23 : 2 * ε + ε ^ 2 ≤ 3 * ε := by nlinarith only [hε_pos, hε_le1]
      have h3D : 3 * ε * D ^ 2 ≤ η / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hε_le_eta (by positivity : (0 : ℝ) ≤ 3 * D ^ 2)
        have hr : η / (6 * D ^ 2) * (3 * D ^ 2) = η / 2 := by
          field_simp [hD_pos.ne']; ring
        linarith
      nlinarith only [h23, h3D, hY_le, hε_pos, sq_nonneg (Y x - Y y)]
    have hsq : dist (f x) (f y) ^ 2 < D ^ 2 := by linarith only [hdist_f_sq x y, hη_le, h3ε, hη_pos]
    nlinarith only [hsq, hD_pos, dist_nonneg (x := f x) (y := f y)]
  have hp₀_ε : p₀ ∈ A.image f := Finset.mem_image.2 ⟨p₀, hp₀, hfp₀⟩
  have hq₀_ε : q₀ ∈ A.image f := Finset.mem_image.2 ⟨q₀, hq₀, hfq₀⟩
  have hAε_diam : Metric.diam ((A.image f : Finset Plane) : Set Plane) = D := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le hD_pos.le fun a ha b hb => ?_
      rcases Finset.mem_image.1 (Finset.mem_coe.1 ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hb) with ⟨y, hy, rfl⟩
      by_cases hs : s(x, y) = s(p₀, q₀)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfp₀, hfq₀, hd₀]
        · rw [hfp₀, hfq₀, dist_comm, hd₀]
      · exact (hpair_lt x hx y hy hs).le
    · rw [← hd₀]
      exact Metric.dist_le_diam_of_mem (A.image f).finite_toSet.isBounded hp₀_ε hq₀_ε
  refine ⟨A.image f, ?_, hp₀_ε, hq₀_ε, hAε_diam, ?_, ?_⟩
  · refine isMinimiser_iff_diam_eq.2 ⟨⟨by rw [Finset.card_image_of_injective A hf_inj, hAcard], ?_⟩,
      by rw [hAε_diam, hD_eq]⟩
    rw [isSeparated'_one_iff_dist]
    intro a ha b hb hab
    rcases Finset.mem_image.1 (Finset.mem_coe.1 ha) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hb) with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg f h)
    have h1 : 1 ≤ dist x y := (isSeparated'_one_iff_dist (A : Set Plane)).1 hAsep hx hy hxy
    have hsq := hdist_f_sq x y
    have hε2 : 0 ≤ (2 * ε + ε ^ 2) * (Y x - Y y) ^ 2 := by positivity
    nlinarith only [h1, hsq, hε2, dist_nonneg (x := f x) (y := f y)]
  · intro a ha b hb hab
    rw [hAε_diam] at hab
    rcases Finset.mem_image.1 ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨y, hy, rfl⟩
    by_cases hs : s(x, y) = s(p₀, q₀)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hfp₀, hfq₀]
      · rw [hfp₀, hfq₀, Sym2.eq_swap]
    · exact absurd hab (ne_of_lt (hpair_lt x hx y hy hs))
  · intro a ha b hb hab hd1
    rcases Finset.mem_image.1 ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg f h)
    have h1 : 1 ≤ dist x y := (isSeparated'_one_iff_dist (A : Set Plane)).1 hAsep hx hy hxy
    have hsq := hdist_f_sq x y
    rw [hd1] at hsq
    have hε2 : 0 < 2 * ε + ε ^ 2 := by positivity
    have hYxy : Y x = Y y := by
      have hYsq : (Y x - Y y) ^ 2 = 0 := by nlinarith only [h1, hsq, hε2, sq_nonneg (Y x - Y y)]
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hYsq)
    change Y (f x) = Y (f y)
    rw [hYf x, hYf y, hYxy]

/-- **Unconditional 2D Diametral-Cable Spanning (`∀ n ≥ 3`, ZERO `h n < ⊤` hypothesis):**
For every `n ≥ 3` and every `n`-point diameter minimiser `A`, no nonzero vector `u_perp`
is orthogonal to all diametral chords of `A`. -/
theorem diamEdges_span_plane_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∀ u_perp : Plane, u_perp ≠ 0 →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = Metric.diam (A : Set Plane) ∧
        inner ℝ (p - q) u_perp ≠ 0 := by
  classical
  intro u_perp hu_ne
  set u : Plane := (‖u_perp‖⁻¹) • u_perp
  have hu_pos : 0 < ‖u_perp‖ := norm_pos_iff.2 hu_ne
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
  set e : Plane := !₂[u 1, -u 0]
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [norm_sq_plane_coords']
      have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_coords', hu_norm]; norm_num
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    nlinarith [norm_nonneg e]
  have heu_orth : inner ℝ e u = 0 := by
    rw [inner_plane_coords']
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  by_contra hcontra
  push Not at hcontra
  have horth_u : ∀ p ∈ A, ∀ q ∈ A, dist p q = D → inner ℝ (p - q) u = 0 := by
    intro p hp q hq hd
    dsimp only [u]
    rw [real_inner_smul_right, hcontra p hp q hq hd, mul_zero]
  have hAcard : A.card = n := hA.1.1
  have hAsep : IsSeparated' 1 (A : Set Plane) := hA.1.2
  -- Case 1: `n = 3` (`D = minDiam 3 = 1`)
  by_cases hn3 : n = 3
  · subst hn3
    have hD1 : D = 1 := by rw [hD_eq, minDiam_three]
    have hcard3 : 2 < A.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hcard3
    have hd_all : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1 := fun x hx y hy hxy =>
      le_antisymm (by rw [← hD1]; exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
        ((isSeparated'_one_iff_dist (A : Set Plane)).1 hAsep hx hy hxy)
    have hba_d : dist b a = 1 := hd_all b hb a ha hab.symm
    have hca_d : dist c a = 1 := hd_all c hc a ha hac.symm
    have hbc_d : dist b c = 1 := hd_all b hb c hc hbc
    have hba_u : inner ℝ (b - a) u = 0 := horth_u b hb a ha (by rw [hba_d, hD1])
    have hca_u : inner ℝ (c - a) u = 0 := horth_u c hc a ha (by rw [hca_d, hD1])
    have hba_e : inner ℝ (b - a) e ^ 2 = 1 := by
      have := norm_sq_eq_frame_sq hu_norm (b - a)
      rw [← dist_eq_norm, hba_d, hba_u] at this; linarith
    have hca_e : inner ℝ (c - a) e ^ 2 = 1 := by
      have := norm_sq_eq_frame_sq hu_norm (c - a)
      rw [← dist_eq_norm, hca_d, hca_u] at this; linarith
    have hbc_e : (inner ℝ (b - a) e - inner ℝ (c - a) e) ^ 2 = 1 := by
      have h1 := norm_sq_eq_frame_sq hu_norm (b - c)
      have hsub : b - c = (b - a) - (c - a) := by abel
      have h1e : inner ℝ (b - c) e = inner ℝ (b - a) e - inner ℝ (c - a) e := by
        rw [hsub, inner_sub_left]
      have h1u : inner ℝ (b - c) u = 0 := by
        rw [hsub, inner_sub_left, hba_u, hca_u, sub_self]
      rw [← dist_eq_norm, hbc_d, show (!₂[u 1, -u 0] : Plane) = e from rfl, h1e, h1u] at h1
      linarith
    rcases sq_eq_one_iff.1 hba_e with hb1 | hb1 <;> rcases sq_eq_one_iff.1 hca_e with hc1 | hc1 <;>
      rw [hb1, hc1] at hbc_e <;> norm_num at hbc_e
  -- Case 2: `4 ≤ n` (`D = minDiam n ≥ minDiam 4 = √2 > 1`)
  · have hn4 : 4 ≤ n := by omega
    have hD_ge_rt2 : Real.sqrt 2 ≤ D := by
      rw [hD_eq, ← minDiam_four]
      exact minDiam_mono hn4
    have hD_gt1 : 1 < D := by
      have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    have hD_pos : 0 < D := by linarith
    -- Pick a diametral pair `(p₀, q₀)` in `A`, oriented so `inner ℝ (q₀ - p₀) e = D`.
    have hex_diam : ∃ p ∈ A, ∃ q ∈ A, dist p q = D := by
      have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
      have hPne : (A ×ˢ A).Nonempty := hAne.product hAne
      obtain ⟨pq, hpq_mem, hpq_max⟩ :=
        Finset.exists_max_image (A ×ˢ A) (fun xy => dist xy.1 xy.2) hPne
      rcases Finset.mem_product.1 hpq_mem with ⟨hp, hq⟩
      refine ⟨pq.1, hp, pq.2, hq, le_antisymm ?_ ?_⟩
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      · exact Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
          hpq_max (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
    obtain ⟨p₀', hp₀', q₀', hq₀', hd₀'⟩ := hex_diam
    have hne₀' : p₀' ≠ q₀' := fun h => by subst h; rw [dist_self] at hd₀'; linarith
    have he₀'_sq : inner ℝ (q₀' - p₀') e ^ 2 = D ^ 2 := by
      have h1 := norm_sq_eq_frame_sq hu_norm (q₀' - p₀')
      rw [← dist_eq_norm, dist_comm, hd₀', horth_u q₀' hq₀' p₀' hp₀' (by rwa [dist_comm])] at h1
      linarith
    have hex_oriented : ∃ p₀ ∈ A, ∃ q₀ ∈ A, dist p₀ q₀ = D ∧ inner ℝ (q₀ - p₀) e = D := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 he₀'_sq with hpos | hneg
      · exact ⟨p₀', hp₀', q₀', hq₀', hd₀', hpos⟩
      · refine ⟨q₀', hq₀', p₀', hp₀', by rwa [dist_comm], ?_⟩
        rw [← neg_sub q₀' p₀', inner_neg_left, hneg, neg_neg]
    obtain ⟨p₀, hp₀, q₀, hq₀, hd₀, hq₀_e⟩ := hex_oriented
    have hpq₀ : p₀ ≠ q₀ := fun h => by subst h; rw [dist_self] at hd₀; linarith
    have hq₀_u : inner ℝ (q₀ - p₀) u = 0 := horth_u q₀ hq₀ p₀ hp₀ (by rwa [dist_comm])
    -- Uniqueness of diametral chord in `A`: every diametral pair equals `s(p₀, q₀)`.
    have huniq_diam : ∀ x ∈ A, ∀ y ∈ A, dist x y = D → s(x, y) = s(p₀, q₀) := by
      intro x hx y hy hxy
      by_contra hne_s
      have hxy_ne : x ≠ y := fun h => by subst h; rw [dist_self] at hxy; linarith
      have he1 : s(p₀, q₀) ∈ diamEdges A := mem_diamEdges_iff'.2 ⟨hp₀, hq₀, hpq₀, hd₀⟩
      have he2 : s(x, y) ∈ diamEdges A := mem_diamEdges_iff'.2 ⟨hx, hy, hxy_ne, hxy⟩
      have hdet_ne := not_parallel_of_ne_diamEdges he1 he2 (Ne.symm hne_s)
      -- Both `q₀ - p₀` and `y - x` are orthogonal to unit vector `u`, so `det2 = 0`.
      have hux : inner ℝ (y - x) u = 0 := horth_u y hy x hx (by rwa [dist_comm])
      have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_coords', hu_norm]; norm_num
      have hq0_c : (q₀ - p₀) 0 * u 0 + (q₀ - p₀) 1 * u 1 = 0 := by rwa [inner_plane_coords'] at hq₀_u
      have hyx_c : (y - x) 0 * u 0 + (y - x) 1 * u 1 = 0 := by rwa [inner_plane_coords'] at hux
      have hdet0 : det2 (q₀ - p₀) (y - x) = 0 := by
        dsimp only [det2]
        have hmul0 : u 0 * ((q₀ - p₀) 0 * (y - x) 1 - (q₀ - p₀) 1 * (y - x) 0) = 0 := by
          linear_combination (y - x) 1 * hq0_c - (q₀ - p₀) 1 * hyx_c
        have hmul1 : u 1 * ((q₀ - p₀) 0 * (y - x) 1 - (q₀ - p₀) 1 * (y - x) 0) = 0 := by
          linear_combination -(y - x) 0 * hq0_c + (q₀ - p₀) 0 * hyx_c
        have hsum : (u 0 ^ 2 + u 1 ^ 2) *
            ((q₀ - p₀) 0 * (y - x) 1 - (q₀ - p₀) 1 * (y - x) 0) = 0 := by
          linear_combination u 0 * hmul0 + u 1 * hmul1
        rw [hu1, one_mul] at hsum
        exact hsum
      exact hdet_ne hdet0
    obtain ⟨Aε, hAε_min, hp₀_ε, hq₀_ε, hAε_diam, hAε_uniq_cable, hAε_strut_Y⟩ :=
      stretch_preserves_minimiser hA hu_norm rfl hp₀ hq₀ hd₀ hq₀_u hD_pos huniq_diam
    exact false_of_unique_diam_and_equalY (by omega) hAε_min hu_norm rfl hp₀_ε hq₀_ε
      (by rwa [hAε_diam]) (by rwa [hAε_diam]) hAε_uniq_cable hAε_strut_Y

/-- **Unconditional Lower Bound `2 ≤ |(diamEdges A)|` (`∀ n ≥ 3`, ZERO `h n < ⊤` hypothesis):**
Sharp at `n = 4` (the unit square has exactly `2` diametral chords). -/
theorem two_le_card_diamEdges_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 ≤ (diamEdges A).card := by
  classical
  have hu1 : (!₂[(1 : ℝ), 0] : Plane) ≠ 0 := by
    intro h0
    have := congrArg (fun x : Plane => x 0) h0
    simp at this
  obtain ⟨p₁, hp₁, q₁, hq₁, hd₁, hne₁⟩ := diamEdges_span_plane_of_isMinimiser hn hA _ hu1
  have hpq₁ : p₁ ≠ q₁ := fun h => by subst h; rw [sub_self, inner_zero_left] at hne₁; exact hne₁ rfl
  set u₂ : Plane := !₂[(p₁ - q₁) 1, -((p₁ - q₁) 0)]
  have hu₂ : u₂ ≠ 0 := by
    intro h0
    have h00 : (p₁ - q₁) 1 = 0 := by simpa [u₂] using congrArg (fun x : Plane => x 0) h0
    have h01 : (p₁ - q₁) 0 = 0 := by
      have h1 := congrArg (fun x : Plane => x 1) h0
      simp only [u₂, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply] at h1
      linarith
    apply hpq₁
    apply sub_eq_zero.1
    ext i; fin_cases i <;> assumption
  obtain ⟨p₂, hp₂, q₂, hq₂, hd₂, hne₂⟩ := diamEdges_span_plane_of_isMinimiser hn hA u₂ hu₂
  have hpq₂ : p₂ ≠ q₂ := fun h => by subst h; rw [sub_self, inner_zero_left] at hne₂; exact hne₂ rfl
  have he1 : s(p₁, q₁) ∈ diamEdges A := mem_diamEdges_iff'.2 ⟨hp₁, hq₁, hpq₁, hd₁⟩
  have he2 : s(p₂, q₂) ∈ diamEdges A := mem_diamEdges_iff'.2 ⟨hp₂, hq₂, hpq₂, hd₂⟩
  have h12 : s(p₁, q₁) ≠ s(p₂, q₂) := by
    intro hs
    have horth1 : inner ℝ (p₁ - q₁) u₂ = 0 := by
      rw [inner_plane_coords']; simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne₂ horth1
    · rw [← neg_sub p₁ q₁, inner_neg_left, horth1, neg_zero] at hne₂
      exact hne₂ rfl
  exact Finset.one_lt_card.2 ⟨s(p₁, q₁), he1, s(p₂, q₂), he2, h12⟩

/-! ### 3. Sharp Circle-Sagitta Extreme-Point & Diametral-Cable Constants (`h n < ⊤`) -/

/-- **Sagitta-Derived `Ω(D^{1/2})` Extreme-Point Count Lower Bound (`∀ n ≥ 3`, `h n < ⊤`):**
Combines Cycle 20's `O(1)` Barbier perimeter deficit (`barbier_perim_deficit_le_const`) with
the sharp `2 √(2D - 1)` sagitta edge bound (`hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top`). -/
theorem card_extremePts_gt_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (Real.pi * minDiam n - 2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) -
        2 * Real.sqrt 3 / minDiam n) / (2 * Real.sqrt (2 * minDiam n - 1)) <
      ((extremePts A).card : ℝ) := by
  classical
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  set m : ℕ := (extremePts A).card
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hden_pos : 0 < 2 * Real.sqrt (2 * minDiam n - 1) := by
    have : 0 < 2 * minDiam n - 1 := by linarith
    positivity
  have hperim_lt : polyPerim P < (m : ℝ) * (2 * Real.sqrt (2 * minDiam n - 1)) := by
    unfold polyPerim
    have hsum_lt :
        ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext hm0 i)) <
          ∑ _i : Fin m, (2 * Real.sqrt (2 * minDiam n - 1)) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      exact hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top hn hh hA P i
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_lt
  have hbarb := (barbier_perim_deficit_le_const hn hA P).2
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- **Sagitta-Derived `Ω(D^{1/2})` Diametral-Cable Count Lower Bound (`∀ n ≥ 4`, `h n < ⊤`):**
Combines `card_extremePts_gt_of_h_lt_top` with `HullDefectScaling.card_diamEdges_ge_half_extremePts`. -/
theorem card_diamEdges_gt_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (Real.pi * minDiam n - 2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) -
        2 * Real.sqrt 3 / minDiam n) / (4 * Real.sqrt (2 * minDiam n - 1)) <
      ((diamEdges A).card : ℝ) := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hden2 : 0 < 2 * Real.sqrt (2 * minDiam n - 1) := by
    have : 0 < 2 * minDiam n - 1 := by linarith
    positivity
  have hden4 : 0 < 4 * Real.sqrt (2 * minDiam n - 1) := by linarith
  have hext := card_extremePts_gt_of_h_lt_top (by omega) hh hA
  have hhalf : ((extremePts A).card : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
    exact_mod_cast card_diamEdges_ge_half_extremePts hn hh hA
  rw [div_lt_iff₀ hden2] at hext
  rw [div_lt_iff₀ hden4]
  nlinarith [hden2]

/-! ### 4. Sharp Lower Threshold of `CurvedHex`: `k = 1` (`n = 7`) Is an Exact Minimiser -/

/-- **Exact Minimality of `CurvedHex` at `k = 1` (`n = 7`):**
For every permutation `π : Fin 1 ≃ ZMod 1`, `CurvedHex.curvedHex π` is a `7`-point diameter
minimiser (`diam = 1 / sin(π / 6) = 2 = minDiam 7`, Bateman–Erdős 1951). Together with
`CurvedHexComplete` (`∀ k ≥ 6`, not a minimiser), this brackets the Erdős #103 point-set
diameter candidate window to `k ∈ {1, ..., 5}` (exact at `k = 1`, refuted for all `k ≥ 6`;
optimality for `k ∈ {2, 3, 4, 5}` remains open). -/
theorem isMinimiser_curvedHex_one (π : Fin 1 ≃ ZMod 1) :
    IsMinimiser 7 (CurvedHex.curvedHex π) := by
  rw [isMinimiser_iff_diam_eq]
  refine ⟨?_, ?_⟩
  · simpa using CurvedHex.curvedHex_mem_separatedSets (k := 1) (by omega) π
  · rw [CurvedHex.curvedHex_diam (k := 1) (by omega) π, CurvedHex.diamK, minDiam_seven]
    norm_num [Real.sin_pi_div_six]

end Erdos103
