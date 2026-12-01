module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Plateau
public import Erdos103.PlateauElimination
public import Erdos103.Tensegrity
import Mathlib.Tactic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# Erdős Problem 103 — Second-Order Collective Tensegrity (`Tensegrity2`)

Self-contained `sorry`-free formalization upgrading the first-order collective tensegrity
framework (`Erdos103.Tensegrity`) to second-order quadratic arcs and `v`-dependent
Connelly–Whiteley (1996) second-order non-improvability duality:

1. **Collective Quadratic-Arc Release (`collective_quadratic_release_h_eq_top`, `∀ n`):**
   Along any quadratic curve `γ_p(t) = p + t • v p + (1 / 2 * t ^ 2) • a p` on an `n`-minimiser `A`
   that is non-constant (`∃ p ∈ A, ∃ q ∈ A, v p ≠ v q ∨ a p ≠ a q`), preserves all unit struts
   to second/third order, and does not lengthen any diametral cable to second order (either
   shrinking strictly at first or second order, or translating the cable endpoints identically),
   the total squared distance `sqSum (F t)` is a non-constant quartic polynomial in `t`
   (`c₄ > 0` if `a` is non-constant on `A`, else `c₂ > 0`), forcing `h n = ⊤` with zero calculus
   and zero ODEs.
2. **Unconditional `v`-Dependent Second-Order Blocking-Stress Duality
   (`exists_second_order_blocking_stress_of_isMinimiser`, `∀ n ≥ 2`, NO `h n < ⊤` hypothesis):**
   For every `n`-minimiser `A` (`n ≥ 2`) and every unilateral first-order flex `v : Plane → Plane`
   (`0 ≤ ⟪p - q, v p - v q⟫` on unit struts and `⟪p - q, v p - v q⟫ ≤ 0` on diametral cables),
   there exists a symmetric non-negative equilibrium self-stress `(s, c)` supported strictly on
   the *tight* active edges (`⟪p - q, v p - v q⟫ = 0`) with `∑ c = 2`, scalar virial
   `∑ s = 2 * D²`, and the `v`-dependent second-order blocking inequality
   `∑_{A×A} s p q * ‖v p - v q‖² ≤ ∑_{A×A} c p q * ‖v p - v q‖²`.
   *(Mathematically, this formalizes a `v`-dependent analogue of the second-order duality theorem
   of Connelly & Whiteley (1996, "Second-order rigidity and prestress stability for tensegrity
   frameworks", SIAM J. Discrete Math. 9) directly for Erdős #103 diameter minimisers via
   homogenized compact-hull Hahn–Banach in `(A → Plane) × ℝ`; note that the stress `(s, c)`
   depends on `v` — this is second-order duality, NOT universal prestress stability.)*
3. **Unit-Saturation Corollary (`isUnitSaturated_of_isMinimiser_of_h_lt_top`, `∀ n ≥ 3`):**
   Immediate 2-line corollary combining `Plateau.minDiam_lt_succ_iff` and
   `PlateauElimination.minDiam_lt_succ_of_h_lt_top`: whenever `n ≥ 3` and `h n < ⊤`, every
   `n`-minimiser is unit-saturated (`IsUnitSaturated A`).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Zero-Calculus Quartic Local Injectivity & Quadratic-Arc Distance Expansion -/

/-- Any non-constant quartic polynomial `P(t) = c₀ + c₁ t + c₂ t² + c₃ t³ + c₄ t⁴`
(`c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0`) is injective on `(0, δ')` for some `0 < δ' ≤ δ`.
Proved purely algebraically by factoring `P(t₂) - P(t₁) = (t₂ - t₁) Q(t₁, t₂)` and splitting
on the lowest nonzero coefficient (zero calculus). -/
private lemma exists_injOn_quartic {c₀ c₁ c₂ c₃ c₄ δ : ℝ}
    (hnc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0) (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      Set.InjOn (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
        (Set.Ioo 0 δ') := by
  let P : ℝ → ℝ := fun t => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4
  let Q : ℝ → ℝ → ℝ := fun t₁ t₂ =>
    c₁ + c₂ * (t₁ + t₂) + c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
      c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)
  have hdiff : ∀ t₁ t₂ : ℝ, P t₂ - P t₁ = (t₂ - t₁) * Q t₁ t₂ := by
    intro t₁ t₂; dsimp only [P, Q]; ring
  by_cases hc₁ : c₁ ≠ 0
  · set M : ℝ := 2 * |c₂| + 3 * |c₃| + 4 * |c₄| + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ |c₂| := abs_nonneg _
      have : 0 ≤ |c₃| := abs_nonneg _
      have : 0 ≤ |c₄| := abs_nonneg _
      dsimp only [M]; linarith
    have hc₁_pos : 0 < |c₁| := abs_pos.2 hc₁
    set δ' : ℝ := min δ (min 1 (|c₁| / (2 * M)))
    have hδ'_pos : 0 < δ' := lt_min hδ (lt_min one_pos (div_pos hc₁_pos (by positivity)))
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    have hδ'_le1 : δ' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ'_bound : δ' * M < |c₁| := by
      have h1 : δ' ≤ |c₁| / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : δ' * (2 * M) ≤ |c₁| := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 h1
      nlinarith only [h2, hδ'_pos, hM_pos]
    refine ⟨δ', hδ'_pos, hδ'_le, fun t₁ ht₁ t₂ ht₂ hPeq => ?_⟩
    change P t₁ = P t₂ at hPeq
    by_contra hne
    have hfac : (t₂ - t₁) * Q t₁ t₂ = 0 := by rw [← hdiff, hPeq, sub_self]
    have hQ0 : Q t₁ t₂ = 0 := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 (Ne.symm hne))
    have ht1_le1 : t₁ ≤ 1 := le_trans ht₁.2.le hδ'_le1
    have ht2_le1 : t₂ ≤ 1 := le_trans ht₂.2.le hδ'_le1
    have hs1 : 0 ≤ t₁ + t₂ ∧ t₁ + t₂ ≤ 2 * δ' := ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
    have hs2 : 0 ≤ t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 ∧ t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 ≤ 3 * δ' := by
      constructor
      · nlinarith only [ht₁.1, ht₂.1]
      · nlinarith only [ht₁.1, ht₁.2, ht₂.1, ht₂.2, ht1_le1, ht2_le1]
    have hs3 : 0 ≤ t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 ∧
        t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 ≤ 4 * δ' := by
      constructor
      · have hpos1 : 0 ≤ t₁ ^ 2 := sq_nonneg t₁
        have hpos2 : 0 ≤ t₂ ^ 2 := sq_nonneg t₂
        nlinarith only [ht₁.1, ht₂.1, hpos1, hpos2]
      · have ht1_sq : t₁ ^ 2 ≤ 1 := by nlinarith only [ht₁.1, ht1_le1]
        have ht2_sq : t₂ ^ 2 ≤ 1 := by nlinarith only [ht₂.1, ht2_le1]
        have h1 : t₁ ^ 3 ≤ δ' := by nlinarith only [ht₁.1, ht₁.2, ht1_sq]
        have h2 : t₁ ^ 2 * t₂ ≤ δ' := by nlinarith only [ht₁.1, ht₁.2, ht₂.1, ht₂.2, ht1_le1, ht2_le1]
        have h3 : t₁ * t₂ ^ 2 ≤ δ' := by nlinarith only [ht₁.1, ht₁.2, ht₂.1, ht₂.2, ht1_le1, ht2_le1]
        have h4 : t₂ ^ 3 ≤ δ' := by nlinarith only [ht₂.1, ht₂.2, ht2_sq]
        linarith
    have hrem : |Q t₁ t₂ - c₁| ≤ δ' * M := by
      have hsub : Q t₁ t₂ - c₁ =
          c₂ * (t₁ + t₂) + c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
            c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3) := by dsimp only [Q]; ring
      rw [hsub]
      calc |c₂ * (t₁ + t₂) + c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
              c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)|
          ≤ |c₂ * (t₁ + t₂) + c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)| +
            |c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)| := abs_add_le _ _
        _ ≤ |c₂ * (t₁ + t₂)| + |c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)| +
            |c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)| := by
              linarith [abs_add_le (c₂ * (t₁ + t₂)) (c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2))]
        _ = |c₂| * (t₁ + t₂) + |c₃| * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
            |c₄| * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs1.1, abs_of_nonneg hs2.1,
                abs_of_nonneg hs3.1]
        _ ≤ |c₂| * (2 * δ') + |c₃| * (3 * δ') + |c₄| * (4 * δ') := by
              gcongr
              · exact hs1.2
              · exact hs2.2
              · exact hs3.2
        _ ≤ δ' * M := by dsimp only [M]; nlinarith only [hδ'_pos]
    rw [hQ0, zero_sub, abs_neg] at hrem
    linarith
  · push Not at hc₁
    by_cases hc₂ : c₂ ≠ 0
    · set M : ℝ := 2 * |c₃| + 2 * |c₄| + 1
      have hM_pos : 0 < M := by
        have : 0 ≤ |c₃| := abs_nonneg _
        have : 0 ≤ |c₄| := abs_nonneg _
        dsimp only [M]; linarith
      have hc₂_pos : 0 < |c₂| := abs_pos.2 hc₂
      set δ' : ℝ := min δ (min 1 (|c₂| / (2 * M)))
      have hδ'_pos : 0 < δ' := lt_min hδ (lt_min one_pos (div_pos hc₂_pos (by positivity)))
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      have hδ'_le1 : δ' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ'_bound : δ' * M < |c₂| := by
        have h1 : δ' ≤ |c₂| / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 : δ' * (2 * M) ≤ |c₂| := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 h1
        nlinarith only [h2, hδ'_pos, hM_pos]
      refine ⟨δ', hδ'_pos, hδ'_le, fun t₁ ht₁ t₂ ht₂ hPeq => ?_⟩
      change P t₁ = P t₂ at hPeq
      by_contra hne
      have hfac : (t₂ - t₁) * Q t₁ t₂ = 0 := by rw [← hdiff, hPeq, sub_self]
      have hQ0 : Q t₁ t₂ = 0 := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 (Ne.symm hne))
      have hsum_pos : 0 < t₁ + t₂ := by linarith [ht₁.1, ht₂.1]
      have hs2_le : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 ≤ (t₁ + t₂) * (2 * δ') := by
        nlinarith only [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
      have hs3_eq : t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 = (t₁ + t₂) * (t₁ ^ 2 + t₂ ^ 2) := by
        ring
      have hs3_le : t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 ≤ (t₁ + t₂) * (2 * δ') := by
        rw [hs3_eq]
        have hsq : t₁ ^ 2 + t₂ ^ 2 ≤ 2 * δ' := by
          have ht1_le1 : t₁ ≤ 1 := le_trans ht₁.2.le hδ'_le1
          have ht2_le1 : t₂ ≤ 1 := le_trans ht₂.2.le hδ'_le1
          nlinarith only [ht₁.1, ht₁.2, ht₂.1, ht₂.2, ht1_le1, ht2_le1]
        exact mul_le_mul_of_nonneg_left hsq hsum_pos.le
      have hs2_nn : 0 ≤ t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 := by nlinarith only [ht₁.1, ht₂.1]
      have hs3_nn : 0 ≤ t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 := by
        rw [hs3_eq]; nlinarith only [hsum_pos, sq_nonneg t₁, sq_nonneg t₂]
      have hrem : |Q t₁ t₂ - c₂ * (t₁ + t₂)| ≤ (t₁ + t₂) * (δ' * M) := by
        have hsub : Q t₁ t₂ - c₂ * (t₁ + t₂) =
            c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
              c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3) := by
          dsimp only [Q]; rw [hc₁]; ring
        rw [hsub]
        calc |c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
                c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)|
            ≤ |c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)| +
              |c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)| := abs_add_le _ _
          _ = |c₃| * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) +
              |c₄| * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3) := by
                rw [abs_mul, abs_mul, abs_of_nonneg hs2_nn, abs_of_nonneg hs3_nn]
          _ ≤ |c₃| * ((t₁ + t₂) * (2 * δ')) + |c₄| * ((t₁ + t₂) * (2 * δ')) := by
                gcongr
          _ ≤ (t₁ + t₂) * (δ' * M) := by
                dsimp only [M]; nlinarith only [hsum_pos, hδ'_pos]
      rw [hQ0, zero_sub, abs_neg, abs_mul, abs_of_pos hsum_pos] at hrem
      have hlt : (t₁ + t₂) * (δ' * M) < |c₂| * (t₁ + t₂) := by
        nlinarith only [hsum_pos, hδ'_bound]
      linarith
    · push Not at hc₂
      by_cases hc₃ : c₃ ≠ 0
      · set M : ℝ := 2 * |c₄| + 1
        have hM_pos : 0 < M := by
          have : 0 ≤ |c₄| := abs_nonneg _
          dsimp only [M]; linarith
        have hc₃_pos : 0 < |c₃| := abs_pos.2 hc₃
        set δ' : ℝ := min δ (|c₃| / (2 * M))
        have hδ'_pos : 0 < δ' := lt_min hδ (div_pos hc₃_pos (by positivity))
        have hδ'_le : δ' ≤ δ := min_le_left _ _
        have hδ'_bound : δ' * M < |c₃| := by
          have h1 : δ' ≤ |c₃| / (2 * M) := min_le_right _ _
          have h2 : δ' * (2 * M) ≤ |c₃| := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 h1
          nlinarith only [h2, hδ'_pos, hM_pos]
        refine ⟨δ', hδ'_pos, hδ'_le, fun t₁ ht₁ t₂ ht₂ hPeq => ?_⟩
        change P t₁ = P t₂ at hPeq
        by_contra hne
        have hfac : (t₂ - t₁) * Q t₁ t₂ = 0 := by rw [← hdiff, hPeq, sub_self]
        have hQ0 : Q t₁ t₂ = 0 := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 (Ne.symm hne))
        have hs2_pos : 0 < t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 := by nlinarith only [ht₁.1, ht₂.1]
        have hs3_nn : 0 ≤ t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 := by
          have h1 : t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 = (t₁ + t₂) * (t₁ ^ 2 + t₂ ^ 2) := by ring
          rw [h1]; nlinarith only [ht₁.1, ht₂.1, sq_nonneg t₁, sq_nonneg t₂]
        have hs3_le : t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 ≤
            (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (2 * δ') := by
          have h1 : t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3 ≤
              (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (t₁ + t₂) := by
            have hd : (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (t₁ + t₂) -
                (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3) = t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 := by ring
            have hnn : 0 ≤ t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 := by nlinarith only [ht₁.1, ht₂.1]
            linarith
          have h2 : t₁ + t₂ ≤ 2 * δ' := by linarith [ht₁.2, ht₂.2]
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hs2_pos.le)
        have hrem : |Q t₁ t₂ - c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)| ≤
            (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (δ' * M) := by
          have hsub : Q t₁ t₂ - c₃ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) =
              c₄ * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3) := by
            dsimp only [Q]; rw [hc₁, hc₂]; ring
          rw [hsub, abs_mul, abs_of_nonneg hs3_nn]
          calc |c₄| * (t₁ ^ 3 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 + t₂ ^ 3)
              ≤ |c₄| * ((t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (2 * δ')) := by gcongr
            _ ≤ (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (δ' * M) := by
                  dsimp only [M]; nlinarith only [hs2_pos, hδ'_pos]
        rw [hQ0, zero_sub, abs_neg, abs_mul, abs_of_pos hs2_pos] at hrem
        have hlt : (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) * (δ' * M) <
            |c₃| * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) := by
          nlinarith only [hs2_pos, hδ'_bound]
        linarith
      · push Not at hc₃
        have hc₄ : c₄ ≠ 0 := by tauto
        refine ⟨δ, hδ, le_rfl, fun t₁ ht₁ t₂ ht₂ hPeq => ?_⟩
        change P t₁ = P t₂ at hPeq
        by_contra hne
        have hfac : (t₂ - t₁) * Q t₁ t₂ = 0 := by rw [← hdiff, hPeq, sub_self]
        have hQ0 : Q t₁ t₂ = 0 := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 (Ne.symm hne))
        have hQ_eq : Q t₁ t₂ = c₄ * ((t₁ + t₂) * (t₁ ^ 2 + t₂ ^ 2)) := by
          dsimp only [Q]; rw [hc₁, hc₂, hc₃]; ring
        rw [hQ_eq] at hQ0
        have hpos : 0 < (t₁ + t₂) * (t₁ ^ 2 + t₂ ^ 2) := by
          have h1 : 0 < t₁ + t₂ := by linarith [ht₁.1, ht₂.1]
          have h2 : 0 < t₁ ^ 2 + t₂ ^ 2 := by nlinarith only [ht₁.1, ht₂.1]
          exact mul_pos h1 h2
        exact hc₄ ((mul_eq_zero.1 hQ0).resolve_right (ne_of_gt hpos))

/-- Exact quartic expansion of squared distance along a simultaneous quadratic arc
`γ_p(t) = p + t • v p + (1 / 2 * t ^ 2) • a p`. -/
private lemma dist_sq_quadratic_arc (p q vp vq ap aq : Plane) (t : ℝ) :
    dist (p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap)
         (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq) ^ 2 =
      dist p q ^ 2
        + 2 * t * inner ℝ (p - q) (vp - vq)
        + t ^ 2 * (‖vp - vq‖ ^ 2 + inner ℝ (p - q) (ap - aq))
        + t ^ 3 * inner ℝ (vp - vq) (ap - aq)
        + (1 / 4 : ℝ) * t ^ 4 * ‖ap - aq‖ ^ 2 := by
  have hsub :
      (p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap) -
      (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq) =
      ((p - q) + t • (vp - vq)) + ((1 / 2 : ℝ) * t ^ 2) • (ap - aq) := by
    rw [smul_sub, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, norm_add_sq_real]
  rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Distance displacement bound for `γ_p(t) = p + t • v p + (1 / 2 * t ^ 2) • a p` with `0 < t ≤ 1`. -/
private lemma dist_quadratic_arc_displacement (p q vp vq ap aq : Plane) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖((p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap) -
      (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq)) - (p - q)‖ ≤
      t * (‖vp - vq‖ + ‖ap - aq‖) := by
  have hsub :
      ((p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap) -
       (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq)) - (p - q) =
      t • (vp - vq) + ((1 / 2 : ℝ) * t ^ 2) • (ap - aq) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  calc ‖t • (vp - vq) + ((1 / 2 : ℝ) * t ^ 2) • (ap - aq)‖
      ≤ ‖t • (vp - vq)‖ + ‖((1 / 2 : ℝ) * t ^ 2) • (ap - aq)‖ := norm_add_le _ _
    _ = t * ‖vp - vq‖ + ((1 / 2 : ℝ) * t ^ 2) * ‖ap - aq‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos ht0, abs_of_nonneg (by positivity)]
    _ ≤ t * (‖vp - vq‖ + ‖ap - aq‖) := by
          have ht2 : (1 / 2 : ℝ) * t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
          nlinarith only [ht2, norm_nonneg (ap - aq)]

/-! ### 2. Collective Quadratic-Arc Release Theorem (`∀ n`) -/

/-- **Collective Quadratic-Arc Release Theorem (`∀ n`):**
Let `A` be an `n`-minimiser and let `(v, a)` be a nontrivial velocity/acceleration pair on `A`
(`∃ p ∈ A, ∃ q ∈ A, v p ≠ v q ∨ a p ≠ a q`). If along the quadratic arc
`γ_p(t) = p + t • v p + (1/2 * t²) • a p`:
- every unit strut `(p, q)` opens at first order (`0 < ⟪p - q, v p - v q⟫`), OR stays tight at
  first order and opens at second order (`0 < ‖v p - v q‖² + ⟪p - q, a p - a q⟫`), OR stays
  tight to second order with non-negative third-order term (`0 ≤ ⟪v p - v q, a p - a q⟫`); and
- every diametral cable `(p, q)` shrinks strictly at first order (`⟪p - q, v p - v q⟫ < 0`), OR
  stays tight at first order and shrinks strictly at second order
  (`‖v p - v q‖² + ⟪p - q, a p - a q⟫ < 0`), OR translates rigidly (`v p = v q ∧ a p = a q`),
then `Erdos103.h n = ⊤`. -/
theorem collective_quadratic_release_h_eq_top {n : ℕ}
    {A : Finset Plane} (hA : IsMinimiser n A) (v a : Plane → Plane)
    (hnontriv : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q ∨ a p ≠ a q)
    (hstrut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0) ∨
      (v p = v q ∧ a p = a q)) :
    h n = ⊤ := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  set P : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2)
  have hP_ne : P.Nonempty := by
    obtain ⟨p, hp, q, hq, hne⟩ := hnontriv
    have hpq : p ≠ q := by
      intro h; rcases hne with hv | ha
      · exact hv (congrArg v h)
      · exact ha (congrArg a h)
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩⟩
  let γ : ℝ → Plane → Plane := fun t p => p + t • v p + ((1 / 2 : ℝ) * t ^ 2) • a p
  -- Construct an explicit positive step clearance `pairBound e ≤ 1` for each distinct pair `e ∈ P`.
  let pairBound : Plane × Plane → ℝ := fun e =>
    let d := dist e.1 e.2
    let b1 := inner ℝ (e.1 - e.2) (v e.1 - v e.2)
    let b2 := ‖v e.1 - v e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a e.1 - a e.2)
    let b3 := inner ℝ (v e.1 - v e.2) (a e.1 - a e.2)
    let b4 := (1 / 4 : ℝ) * ‖a e.1 - a e.2‖ ^ 2
    let Mlin := ‖v e.1 - v e.2‖ + ‖a e.1 - a e.2‖ + 1
    let sepB :=
      if d = 1 then
        if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
        else if 0 < b2 then min 1 (b2 / (|b3| + 1))
        else 1
      else min 1 ((d - 1) / Mlin)
    let cabB :=
      if d = D then
        if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
        else if b2 < 0 then min 1 ((-b2) / (|b3| + b4 + 1))
        else 1
      else min 1 ((D - d) / Mlin)
    min sepB cabB
  have hpairBound_pos : ∀ e ∈ P, 0 < pairBound e := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    have hd_ge1 : 1 ≤ dist e.1 e.2 := hAsep hp hq hne
    have hd_leD : dist e.1 e.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hMlin : 0 < ‖v e.1 - v e.2‖ + ‖a e.1 - a e.2‖ + 1 := by
      linarith [norm_nonneg (v e.1 - v e.2), norm_nonneg (a e.1 - a e.2)]
    dsimp only [pairBound]
    apply lt_min
    · split_ifs with h1 hb1 hb2
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · exact lt_min one_pos (div_pos hb2 (by positivity))
      · exact one_pos
      · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_ge1 (Ne.symm h1))) hMlin)
    · split_ifs with hD hb1 hb2
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · exact one_pos
      · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_leD hD)) hMlin)
  set δ : ℝ := min 1 ((P.image pairBound).min' (hP_ne.image pairBound))
  have hδ_pos : 0 < δ := by
    apply lt_min one_pos
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image pairBound).min'_mem (hP_ne.image pairBound))
    rw [← heq]; exact hpairBound_pos e heP
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : ∀ e ∈ P, δ ≤ pairBound e := fun e he =>
    le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem pairBound he))
  have hpair_ok : ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (1 : ℝ) ≤ dist (γ t p) (γ t q) ∧ dist (γ t p) (γ t q) ≤ D := by
    intro t ht p hp q hq hpq
    have ht1 : t ≤ 1 := le_trans ht.2.le hδ_le1
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht1]
    have ht3_le2 : t ^ 3 ≤ t ^ 2 := by nlinarith only [ht.1, ht1, sq_nonneg t]
    have ht4_le2 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2_le1, sq_nonneg t]
    have ht4_le3 : t ^ 4 ≤ t ^ 3 := by nlinarith only [ht.1, ht1, pow_nonneg ht.1.le 3]
    have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
    have ht_lt : t < pairBound (p, q) := lt_of_lt_of_le ht.2 (hδ_le (p, q) heP)
    set b1 : ℝ := inner ℝ (p - q) (v p - v q)
    set b2 : ℝ := ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q)
    set b3 : ℝ := inner ℝ (v p - v q) (a p - a q)
    set b4 : ℝ := (1 / 4 : ℝ) * ‖a p - a q‖ ^ 2
    have hb4_nn : 0 ≤ b4 := by dsimp only [b4]; positivity
    have hflow : dist (γ t p) (γ t q) ^ 2 =
        dist p q ^ 2 + 2 * t * b1 + t ^ 2 * b2 + t ^ 3 * b3 + t ^ 4 * b4 := by
      have h := dist_sq_quadratic_arc p q (v p) (v q) (a p) (a q) t
      dsimp only [γ, b1, b2, b3, b4] at h ⊢
      linarith
    have hdisp := dist_quadratic_arc_displacement p q (v p) (v q) (a p) (a q) ht.1 ht1
    have hMlin : 0 < ‖v p - v q‖ + ‖a p - a q‖ + 1 := by
      linarith [norm_nonneg (v p - v q), norm_nonneg (a p - a q)]
    constructor
    · have ht_sep := lt_of_lt_of_le ht_lt (min_le_left _ _)
      dsimp only [pairBound] at ht_sep
      by_cases h1 : dist p q = 1
      · simp only [h1, ↓reduceIte] at ht_sep
        have hsq : 1 ≤ dist (γ t p) (γ t q) ^ 2 := by
          rw [hflow, h1, one_pow]
          rcases hstrut p hp q hq hpq h1 with hb1_pos | ⟨hb1_eq, hb2_pos | ⟨hb2_eq, hb3_nn⟩⟩
          · change 0 < b1 at hb1_pos
            have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
                else if 0 < b2 then min 1 (b2 / (|b3| + 1)) else 1 := ht_sep
            simp only [hb1_pos, ↓reduceIte] at ht_sep'
            have hdiv : t < 2 * b1 / (|b2| + |b3| + 1) := lt_of_lt_of_le ht_sep' (min_le_right _ _)
            have hmul : t * (|b2| + |b3| + 1) < 2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h2b : -(|b2| * t ^ 2) ≤ t ^ 2 * b2 := by
              have := neg_abs_le b2; nlinarith only [this, sq_nonneg t]
            have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
              have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht.1.le 3]
            have h3b' : |b3| * t ^ 3 ≤ |b3| * t ^ 2 :=
              mul_le_mul_of_nonneg_left ht3_le2 (abs_nonneg b3)
            have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
            nlinarith only [ht.1, hmul, h2b, h3b, h3b', h4nn]
          · change b1 = 0 at hb1_eq
            change 0 < b2 at hb2_pos
            have hnot1 : ¬ (0 < b1) := by linarith
            have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
                else if 0 < b2 then min 1 (b2 / (|b3| + 1)) else 1 := ht_sep
            simp only [hnot1, hb2_pos, ↓reduceIte] at ht_sep'
            have hdiv : t < b2 / (|b3| + 1) := lt_of_lt_of_le ht_sep' (min_le_right _ _)
            have hmul : t * (|b3| + 1) < b2 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
              have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht.1.le 3]
            have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
            rw [hb1_eq]
            nlinarith only [ht.1, hmul, h3b, h4nn, sq_nonneg t]
          · change b1 = 0 at hb1_eq
            change b2 = 0 at hb2_eq
            change 0 ≤ b3 at hb3_nn
            rw [hb1_eq, hb2_eq]
            have h3nn : 0 ≤ t ^ 3 * b3 := mul_nonneg (pow_nonneg ht.1.le 3) hb3_nn
            have h4nn : 0 ≤ t ^ 4 * b4 := mul_nonneg (pow_nonneg ht.1.le 4) hb4_nn
            linarith
        nlinarith only [hsq, dist_nonneg (x := γ t p) (y := γ t q)]
      · simp only [h1, ↓reduceIte] at ht_sep
        have hdiv : t < (dist p q - 1) / (‖v p - v q‖ + ‖a p - a q‖ + 1) :=
          lt_of_lt_of_le ht_sep (min_le_right _ _)
        have hmul : t * (‖v p - v q‖ + ‖a p - a q‖ + 1) < dist p q - 1 :=
          (lt_div_iff₀ hMlin).1 hdiv
        have htri : dist p q ≤ dist (γ t p) (γ t q) + t * (‖v p - v q‖ + ‖a p - a q‖) := by
          have hrev : p - q = (γ t p - γ t q) + -((γ t p - γ t q) - (p - q)) := by abel
          calc dist p q = ‖p - q‖ := dist_eq_norm p q
            _ = ‖(γ t p - γ t q) + -((γ t p - γ t q) - (p - q))‖ := by rw [← hrev]
            _ ≤ ‖γ t p - γ t q‖ + ‖-((γ t p - γ t q) - (p - q))‖ := norm_add_le _ _
            _ = dist (γ t p) (γ t q) + ‖(γ t p - γ t q) - (p - q)‖ := by
                  rw [dist_eq_norm, norm_neg]
            _ ≤ dist (γ t p) (γ t q) + t * (‖v p - v q‖ + ‖a p - a q‖) := by
                  linarith [hdisp]
        nlinarith only [htri, hmul, ht.1]
    · have ht_cab := lt_of_lt_of_le ht_lt (min_le_right _ _)
      dsimp only [pairBound] at ht_cab
      by_cases hD : dist p q = D
      · simp only [hD, ↓reduceIte] at ht_cab
        rcases hcable p hp q hq hpq hD with hb1_neg | ⟨hb1_eq, hb2_neg⟩ | ⟨hv_eq, ha_eq⟩
        · change b1 < 0 at hb1_neg
          have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
              else if b2 < 0 then min 1 ((-b2) / (|b3| + b4 + 1)) else 1 := ht_cab
          simp only [hb1_neg, ↓reduceIte] at ht_cab'
          have hdiv : t < (-2 * b1) / (|b2| + |b3| + b4 + 1) :=
            lt_of_lt_of_le ht_cab' (min_le_right _ _)
          have hmul : t * (|b2| + |b3| + b4 + 1) < -2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
          have h2b : t ^ 2 * b2 ≤ t ^ 2 * |b2| :=
            mul_le_mul_of_nonneg_left (le_abs_self b2) (sq_nonneg t)
          have h3b : t ^ 3 * b3 ≤ t ^ 2 * |b3| := by
            have h3a : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
              mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht.1.le 3)
            exact le_trans h3a (mul_le_mul_of_nonneg_right ht3_le2 (abs_nonneg b3))
          have h4b : t ^ 4 * b4 ≤ t ^ 2 * b4 := mul_le_mul_of_nonneg_right ht4_le2 hb4_nn
          have hsq : dist (γ t p) (γ t q) ^ 2 ≤ D ^ 2 := by
            rw [hflow, hD]
            nlinarith only [ht.1, hmul, h2b, h3b, h4b]
          nlinarith only [hsq, hD_nn, dist_nonneg (x := γ t p) (y := γ t q)]
        · change b1 = 0 at hb1_eq
          change b2 < 0 at hb2_neg
          have hnot1 : ¬ (b1 < 0) := by linarith
          have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
              else if b2 < 0 then min 1 ((-b2) / (|b3| + b4 + 1)) else 1 := ht_cab
          simp only [hnot1, hb2_neg, ↓reduceIte] at ht_cab'
          have hdiv : t < (-b2) / (|b3| + b4 + 1) := lt_of_lt_of_le ht_cab' (min_le_right _ _)
          have hmul : t * (|b3| + b4 + 1) < -b2 := (lt_div_iff₀ (by positivity)).1 hdiv
          have h3b : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
            mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht.1.le 3)
          have h4b : t ^ 4 * b4 ≤ t ^ 3 * b4 := mul_le_mul_of_nonneg_right ht4_le3 hb4_nn
          have hsq : dist (γ t p) (γ t q) ^ 2 ≤ D ^ 2 := by
            rw [hflow, hD, hb1_eq]
            nlinarith only [ht.1, hmul, h3b, h4b, sq_nonneg t]
          nlinarith only [hsq, hD_nn, dist_nonneg (x := γ t p) (y := γ t q)]
        · have hsub : γ t p - γ t q = p - q := by
            dsimp only [γ]; rw [hv_eq, ha_eq]; abel
          rw [dist_eq_norm, hsub, ← dist_eq_norm, hD]
      · simp only [hD, ↓reduceIte] at ht_cab
        have hdiv : t < (D - dist p q) / (‖v p - v q‖ + ‖a p - a q‖ + 1) :=
          lt_of_lt_of_le ht_cab (min_le_right _ _)
        have hmul : t * (‖v p - v q‖ + ‖a p - a q‖ + 1) < D - dist p q :=
          (lt_div_iff₀ hMlin).1 hdiv
        have htri : dist (γ t p) (γ t q) ≤ dist p q + t * (‖v p - v q‖ + ‖a p - a q‖) := by
          have hrev : γ t p - γ t q = (p - q) + ((γ t p - γ t q) - (p - q)) := by abel
          calc dist (γ t p) (γ t q) = ‖(p - q) + ((γ t p - γ t q) - (p - q))‖ := by
                rw [dist_eq_norm, ← hrev]
            _ ≤ ‖p - q‖ + ‖(γ t p - γ t q) - (p - q)‖ := norm_add_le _ _
            _ = dist p q + ‖(γ t p - γ t q) - (p - q)‖ := by rw [dist_eq_norm]
            _ ≤ dist p q + t * (‖v p - v q‖ + ‖a p - a q‖) := by linarith [hdisp]
        nlinarith only [htri, hmul, ht.1]
  let F : ℝ → Finset Plane := fun t => A.image (γ t)
  have hF_inj : ∀ t ∈ Set.Ioo 0 δ, Set.InjOn (γ t) (A : Set Plane) := by
    intro t ht p hp q hq heq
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
  -- Express `sqSum (F t)` as a quartic polynomial in `t` and prove `c₂ ≠ 0 ∨ c₄ ≠ 0`.
  set c₀ : ℝ := ∑ p ∈ A, ∑ q ∈ A, dist p q ^ 2
  set c₁ : ℝ := ∑ p ∈ A, ∑ q ∈ A, 2 * inner ℝ (p - q) (v p - v q)
  set c₂ : ℝ := ∑ p ∈ A, ∑ q ∈ A, (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q))
  set c₃ : ℝ := ∑ p ∈ A, ∑ q ∈ A, inner ℝ (v p - v q) (a p - a q)
  set c₄ : ℝ := ∑ p ∈ A, ∑ q ∈ A, (1 / 4 : ℝ) * ‖a p - a q‖ ^ 2
  have hnc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0 := by
    by_cases ha_nc : ∃ p ∈ A, ∃ q ∈ A, a p ≠ a q
    · right; right; right
      obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ := ha_nc
      have hterm_pos : 0 < (1 / 4 : ℝ) * ‖a p₀ - a q₀‖ ^ 2 := by
        have hpos : 0 < ‖a p₀ - a q₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        positivity
      have hinner_ge : (1 / 4 : ℝ) * ‖a p₀ - a q₀‖ ^ 2 ≤
          ∑ q ∈ A, (1 / 4 : ℝ) * ‖a p₀ - a q‖ ^ 2 :=
        Finset.single_le_sum (f := fun q => (1 / 4 : ℝ) * ‖a p₀ - a q‖ ^ 2)
          (fun q _ => by positivity) hq₀
      have houter_ge : ∑ q ∈ A, (1 / 4 : ℝ) * ‖a p₀ - a q‖ ^ 2 ≤ c₄ :=
        Finset.single_le_sum (f := fun p => ∑ q ∈ A, (1 / 4 : ℝ) * ‖a p - a q‖ ^ 2)
          (fun p _ => Finset.sum_nonneg fun q _ => by positivity) hp₀
      linarith
    · push Not at ha_nc
      right; left
      obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ := hnontriv
      have hv_ne : v p₀ ≠ v q₀ := hne.resolve_right (not_not.2 (ha_nc p₀ hp₀ q₀ hq₀))
      have hc₂_eq : c₂ = ∑ p ∈ A, ∑ q ∈ A, ‖v p - v q‖ ^ 2 := by
        dsimp only [c₂]
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
        rw [ha_nc p hp q hq, sub_self, inner_zero_right, add_zero]
      have hterm_pos : 0 < ‖v p₀ - v q₀‖ ^ 2 := by
        have hpos : 0 < ‖v p₀ - v q₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hv_ne)
        positivity
      have hinner_ge : ‖v p₀ - v q₀‖ ^ 2 ≤ ∑ q ∈ A, ‖v p₀ - v q‖ ^ 2 :=
        Finset.single_le_sum (f := fun q => ‖v p₀ - v q‖ ^ 2) (fun q _ => sq_nonneg _) hq₀
      have houter_ge : ∑ q ∈ A, ‖v p₀ - v q‖ ^ 2 ≤ c₂ := by
        rw [hc₂_eq]
        exact Finset.single_le_sum (f := fun p => ∑ q ∈ A, ‖v p - v q‖ ^ 2)
          (fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _) hp₀
      linarith
  have hsqSum_eq : ∀ t ∈ Set.Ioo 0 δ,
      sqSum (F t) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
    intro t ht
    dsimp only [sqSum, F]
    rw [Finset.sum_image (hF_inj t ht)]
    have hinner : ∀ p ∈ A,
        ∑ y ∈ A.image (γ t), dist (γ t p) y ^ 2 =
          (∑ q ∈ A, dist p q ^ 2)
            + (∑ q ∈ A, 2 * inner ℝ (p - q) (v p - v q)) * t
            + (∑ q ∈ A, (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q))) * t ^ 2
            + (∑ q ∈ A, inner ℝ (v p - v q) (a p - a q)) * t ^ 3
            + (∑ q ∈ A, (1 / 4 : ℝ) * ‖a p - a q‖ ^ 2) * t ^ 4 := by
      intro p _
      rw [Finset.sum_image (hF_inj t ht)]
      simp_rw [γ, dist_sq_quadratic_arc]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            refine Finset.sum_congr rfl fun q _ => by ring
          · refine Finset.sum_congr rfl fun q _ => by ring
        · refine Finset.sum_congr rfl fun q _ => by ring
      · refine Finset.sum_congr rfl fun q _ => by ring
    calc ∑ p ∈ A, ∑ y ∈ A.image (γ t), dist (γ t p) y ^ 2
        = ∑ p ∈ A, ((∑ q ∈ A, dist p q ^ 2)
            + (∑ q ∈ A, 2 * inner ℝ (p - q) (v p - v q)) * t
            + (∑ q ∈ A, (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q))) * t ^ 2
            + (∑ q ∈ A, inner ℝ (v p - v q) (a p - a q)) * t ^ 3
            + (∑ q ∈ A, (1 / 4 : ℝ) * ‖a p - a q‖ ^ 2) * t ^ 4) := Finset.sum_congr rfl hinner
      _ = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_mul, ← Finset.sum_mul]
  obtain ⟨δ', hδ'_pos, hδ'_le, hinj_q⟩ := exists_injOn_quartic (c₀ := c₀) hnc hδ_pos
  have hF_incong : ∀ t₁ ∈ Set.Ioo 0 δ', ∀ t₂ ∈ Set.Ioo 0 δ', t₁ ≠ t₂ → ¬ Congruent (F t₁) (F t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne hcong
    have hsq := sqSum_congr hcong
    rw [hsqSum_eq t₁ ⟨ht₁.1, lt_of_lt_of_le ht₁.2 hδ'_le⟩,
        hsqSum_eq t₂ ⟨ht₂.1, lt_of_lt_of_le ht₂.2 hδ'_le⟩] at hsq
    exact hne (hinj_q ht₁ ht₂ hsq)
  -- Realize arbitrarily large finite pairwise-incongruent families of minimisers.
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

/-! ### 3. Unconditional `v`-Dependent Second-Order Blocking-Stress Duality (`∀ n ≥ 2`) -/

/-- Dot product on configuration velocity space `ι → Plane`. -/
private noncomputable def dotConfig₂ {ι : Type*} [Fintype ι] (f g : ι → Plane) : ℝ :=
  ∑ i : ι, inner ℝ (f i) (g i)

/-- Every continuous linear functional on `(ι → Plane) × ℝ` (`ι` finite) is represented by
`fun z => dotConfig₂ z.1 a + lam * z.2`. -/
private lemma exists_repr_prod_continuousLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ((ι → Plane) × ℝ) →L[ℝ] ℝ) :
    ∃ (a : ι → Plane) (lam : ℝ),
      ∀ z : (ι → Plane) × ℝ, L z = dotConfig₂ z.1 a + lam * z.2 := by
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  let basisVec : ι → Plane → (ι → Plane) := fun i u j => if j = i then u else 0
  let a : ι → Plane := fun i => !₂[L (basisVec i e₀, 0), L (basisVec i e₁, 0)]
  let lam : ℝ := L (0, 1)
  refine ⟨a, lam, fun z => ?_⟩
  have hz_split : z = (z.1, (0 : ℝ)) + ((0 : ι → Plane), z.2 • (1 : ℝ)) := by
    ext <;> simp
  have hf_decomp : (z.1, (0 : ℝ)) =
      ∑ i : ι, ((z.1 i 0) • (basisVec i e₀, (0 : ℝ)) + (z.1 i 1) • (basisVec i e₁, (0 : ℝ))) := by
    apply Prod.ext
    · ext i k
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, basisVec]
      rw [Finset.sum_eq_single i]
      · fin_cases k <;> simp [e₀, e₁]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [Prod.snd_sum]
  conv_lhs => rw [hz_split]
  rw [map_add, hf_decomp, map_sum]
  have h2 : L ((0 : ι → Plane), z.2 • (1 : ℝ)) = lam * z.2 := by
    have hsm : ((0 : ι → Plane), z.2 • (1 : ℝ)) = z.2 • ((0 : ι → Plane), (1 : ℝ)) := by
      ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]; dsimp only [lam]; ring
  rw [h2]
  congr 1
  dsimp only [dotConfig₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
  ring

/-- Force dipole on `A` for a pair `(p, q)`: `+(p - q)` at `p` and `+(q - p)` at `q`. -/
private noncomputable def dipoleOn₂ {A : Finset Plane} (p q : Plane) : A → Plane :=
  fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then q - p else 0)

private lemma dotConfig₂_dipoleOn₂ {A : Finset Plane} {p q : Plane}
    (hp : p ∈ A) (hq : q ∈ A) (a : A → Plane) :
    dotConfig₂ (dipoleOn₂ (A := A) p q) a =
      inner ℝ (p - q) (a ⟨p, hp⟩ - a ⟨q, hq⟩) := by
  dsimp only [dotConfig₂, dipoleOn₂]
  simp_rw [inner_add_left]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x : A, inner ℝ (if x.1 = p then p - q else 0) (a x) =
      inner ℝ (p - q) (a ⟨p, hp⟩) := by
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ p := fun h => hx (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ x : A, inner ℝ (if x.1 = q then q - p else 0) (a x) =
      inner ℝ (q - p) (a ⟨q, hq⟩) := by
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

/-- No unilateral first-order flex `v` on an `n`-minimiser `A` (`n ≥ 2`) admits an acceleration `a`
that strictly opens every tight unit strut and strictly shrinks every tight diametral cable at
second order (`‖Δv‖² + ⟪Δp, Δa⟫ > 0` on tight struts, `< 0` on tight cables). -/
private lemma no_strict_quadratic_contraction_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (v a : Plane → Plane)
    (hv_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hv_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) ≤ 0)
    (ha_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      inner ℝ (p - q) (v p - v q) = 0 →
      (0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q))
    (ha_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) = 0 →
      ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0) : False := by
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
  let γ : ℝ → Plane → Plane := fun t p => p + t • v p + ((1 / 2 : ℝ) * t ^ 2) • a p
  let pairBound : Plane × Plane → ℝ := fun e =>
    let d := dist e.1 e.2
    let b1 := inner ℝ (e.1 - e.2) (v e.1 - v e.2)
    let b2 := ‖v e.1 - v e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a e.1 - a e.2)
    let b3 := inner ℝ (v e.1 - v e.2) (a e.1 - a e.2)
    let b4 := (1 / 4 : ℝ) * ‖a e.1 - a e.2‖ ^ 2
    let Mlin := ‖v e.1 - v e.2‖ + ‖a e.1 - a e.2‖ + 1
    let sepB :=
      if d = 1 then
        if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
        else min 1 (b2 / (|b3| + 1))
      else min 1 ((d - 1) / Mlin)
    let cabB :=
      if d = D then
        if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
        else min 1 ((-b2) / (|b3| + b4 + 1))
      else min 1 ((D - d) / Mlin)
    min sepB cabB
  have hpb_pos : ∀ e ∈ P, 0 < pairBound e := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    have hd_ge1 : 1 ≤ dist e.1 e.2 := hAsep hp hq hne
    have hd_leD : dist e.1 e.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hMlin : 0 < ‖v e.1 - v e.2‖ + ‖a e.1 - a e.2‖ + 1 := by
      linarith [norm_nonneg (v e.1 - v e.2), norm_nonneg (a e.1 - a e.2)]
    dsimp only [pairBound]
    apply lt_min
    · split_ifs with h1 hb1
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · have hb1_eq : inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0 :=
          le_antisymm (not_lt.1 hb1) (hv_strut e.1 hp e.2 hq hne h1)
        have hb2_pos := ha_strut e.1 hp e.2 hq hne h1 hb1_eq
        exact lt_min one_pos (div_pos hb2_pos (by positivity))
      · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_ge1 (Ne.symm h1))) hMlin)
    · split_ifs with hD hb1
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · have hb1_eq : inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0 :=
          le_antisymm (hv_cable e.1 hp e.2 hq hne hD) (not_lt.1 hb1)
        have hb2_neg := ha_cable e.1 hp e.2 hq hne hD hb1_eq
        exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_leD hD)) hMlin)
  set δ : ℝ := min 1 ((P.image pairBound).min' (hP_ne.image pairBound))
  have hδ_pos : 0 < δ := by
    apply lt_min one_pos
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image pairBound).min'_mem (hP_ne.image pairBound))
    rw [← heq]; exact hpb_pos e heP
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := div_pos hδ_pos (by norm_num)
  have ht1 : t ≤ 1 := by
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    dsimp only [t]; linarith
  have ht_lt : ∀ e ∈ P, t < pairBound e := fun e he =>
    lt_of_lt_of_le (show t < δ by dsimp only [t]; linarith)
      (le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem pairBound he)))
  have hpair_strict : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (1 : ℝ) ≤ dist (γ t p) (γ t q) ∧ dist (γ t p) (γ t q) < D := by
    intro p hp q hq hpq
    have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
    have ht_le := ht_lt (p, q) heP
    set b1 : ℝ := inner ℝ (p - q) (v p - v q)
    set b2 : ℝ := ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q)
    set b3 : ℝ := inner ℝ (v p - v q) (a p - a q)
    set b4 : ℝ := (1 / 4 : ℝ) * ‖a p - a q‖ ^ 2
    have hb4_nn : 0 ≤ b4 := by dsimp only [b4]; positivity
    have hflow : dist (γ t p) (γ t q) ^ 2 =
        dist p q ^ 2 + 2 * t * b1 + t ^ 2 * b2 + t ^ 3 * b3 + t ^ 4 * b4 := by
      have h := dist_sq_quadratic_arc p q (v p) (v q) (a p) (a q) t
      dsimp only [γ, b1, b2, b3, b4] at h ⊢
      linarith
    have hdisp := dist_quadratic_arc_displacement p q (v p) (v q) (a p) (a q) ht_pos ht1
    have hMlin : 0 < ‖v p - v q‖ + ‖a p - a q‖ + 1 := by
      linarith [norm_nonneg (v p - v q), norm_nonneg (a p - a q)]
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht_pos, ht1]
    have ht3_le2 : t ^ 3 ≤ t ^ 2 := by nlinarith only [ht_pos, ht1, sq_nonneg t]
    have ht4_le2 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2_le1, sq_nonneg t]
    have ht4_le3 : t ^ 4 ≤ t ^ 3 := by nlinarith only [ht_pos, ht1, pow_nonneg ht_pos.le 3]
    constructor
    · have ht_sep := lt_of_lt_of_le ht_le (min_le_left _ _)
      dsimp only [pairBound] at ht_sep
      by_cases h1 : dist p q = 1
      · simp only [h1, ↓reduceIte] at ht_sep
        have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
            else min 1 (b2 / (|b3| + 1)) := ht_sep
        have hsq : 1 ≤ dist (γ t p) (γ t q) ^ 2 := by
          rw [hflow, h1, one_pow]
          by_cases hb1 : 0 < b1
          · simp only [hb1, ↓reduceIte] at ht_sep'
            have hdiv : t < 2 * b1 / (|b2| + |b3| + 1) := lt_of_lt_of_le ht_sep' (min_le_right _ _)
            have hmul : t * (|b2| + |b3| + 1) < 2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h2b : -(|b2| * t ^ 2) ≤ t ^ 2 * b2 := by
              have := neg_abs_le b2; nlinarith only [this, sq_nonneg t]
            have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
              have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht_pos.le 3]
            have h3b' : |b3| * t ^ 3 ≤ |b3| * t ^ 2 :=
              mul_le_mul_of_nonneg_left ht3_le2 (abs_nonneg b3)
            have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
            nlinarith only [ht_pos, hmul, h2b, h3b, h3b', h4nn]
          · simp only [hb1, ↓reduceIte] at ht_sep'
            have hb1_eq : b1 = 0 := le_antisymm (not_lt.1 hb1) (hv_strut p hp q hq hpq h1)
            have hdiv : t < b2 / (|b3| + 1) := lt_of_lt_of_le ht_sep' (min_le_right _ _)
            have hmul : t * (|b3| + 1) < b2 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
              have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht_pos.le 3]
            have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
            rw [hb1_eq]
            nlinarith only [ht_pos, hmul, h3b, h4nn, sq_nonneg t]
        nlinarith only [hsq, dist_nonneg (x := γ t p) (y := γ t q)]
      · simp only [h1, ↓reduceIte] at ht_sep
        have hdiv : t < (dist p q - 1) / (‖v p - v q‖ + ‖a p - a q‖ + 1) :=
          lt_of_lt_of_le ht_sep (min_le_right _ _)
        have hmul : t * (‖v p - v q‖ + ‖a p - a q‖ + 1) < dist p q - 1 :=
          (lt_div_iff₀ hMlin).1 hdiv
        have htri : dist p q ≤ dist (γ t p) (γ t q) + t * (‖v p - v q‖ + ‖a p - a q‖) := by
          have hrev : p - q = (γ t p - γ t q) + -((γ t p - γ t q) - (p - q)) := by abel
          calc dist p q = ‖p - q‖ := dist_eq_norm p q
            _ = ‖(γ t p - γ t q) + -((γ t p - γ t q) - (p - q))‖ := by rw [← hrev]
            _ ≤ ‖γ t p - γ t q‖ + ‖-((γ t p - γ t q) - (p - q))‖ := norm_add_le _ _
            _ = dist (γ t p) (γ t q) + ‖(γ t p - γ t q) - (p - q)‖ := by
                  rw [dist_eq_norm, norm_neg]
            _ ≤ dist (γ t p) (γ t q) + t * (‖v p - v q‖ + ‖a p - a q‖) := by linarith [hdisp]
        nlinarith only [htri, hmul, ht_pos]
    · have ht_cab := lt_of_lt_of_le ht_le (min_le_right _ _)
      dsimp only [pairBound] at ht_cab
      by_cases hD : dist p q = D
      · simp only [hD, ↓reduceIte] at ht_cab
        have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
            else min 1 ((-b2) / (|b3| + b4 + 1)) := ht_cab
        have hsq : dist (γ t p) (γ t q) ^ 2 < D ^ 2 := by
          rw [hflow, hD]
          by_cases hb1 : b1 < 0
          · simp only [hb1, ↓reduceIte] at ht_cab'
            have hdiv : t < (-2 * b1) / (|b2| + |b3| + b4 + 1) :=
              lt_of_lt_of_le ht_cab' (min_le_right _ _)
            have hmul : t * (|b2| + |b3| + b4 + 1) < -2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h2b : t ^ 2 * b2 ≤ t ^ 2 * |b2| :=
              mul_le_mul_of_nonneg_left (le_abs_self b2) (sq_nonneg t)
            have h3b : t ^ 3 * b3 ≤ t ^ 2 * |b3| := by
              have h3a : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
                mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht_pos.le 3)
              exact le_trans h3a (mul_le_mul_of_nonneg_right ht3_le2 (abs_nonneg b3))
            have h4b : t ^ 4 * b4 ≤ t ^ 2 * b4 := mul_le_mul_of_nonneg_right ht4_le2 hb4_nn
            nlinarith only [ht_pos, hmul, h2b, h3b, h4b]
          · simp only [hb1, ↓reduceIte] at ht_cab'
            have hb1_eq : b1 = 0 := le_antisymm (hv_cable p hp q hq hpq hD) (not_lt.1 hb1)
            have hdiv : t < (-b2) / (|b3| + b4 + 1) := lt_of_lt_of_le ht_cab' (min_le_right _ _)
            have hmul : t * (|b3| + b4 + 1) < -b2 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h3b : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
              mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht_pos.le 3)
            have h4b : t ^ 4 * b4 ≤ t ^ 3 * b4 := mul_le_mul_of_nonneg_right ht4_le3 hb4_nn
            rw [hb1_eq]
            have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
            nlinarith only [ht_pos, ht2_pos, hmul, h3b, h4b]
        nlinarith only [hsq, hD_pos, dist_nonneg (x := γ t p) (y := γ t q)]
      · simp only [hD, ↓reduceIte] at ht_cab
        have hdiv : t < (D - dist p q) / (‖v p - v q‖ + ‖a p - a q‖ + 1) :=
          lt_of_lt_of_le ht_cab (min_le_right _ _)
        have hmul : t * (‖v p - v q‖ + ‖a p - a q‖ + 1) < D - dist p q :=
          (lt_div_iff₀ hMlin).1 hdiv
        have htri : dist (γ t p) (γ t q) ≤ dist p q + t * (‖v p - v q‖ + ‖a p - a q‖) := by
          have hrev : γ t p - γ t q = (p - q) + ((γ t p - γ t q) - (p - q)) := by abel
          calc dist (γ t p) (γ t q) = ‖(p - q) + ((γ t p - γ t q) - (p - q))‖ := by
                rw [dist_eq_norm, ← hrev]
            _ ≤ ‖p - q‖ + ‖(γ t p - γ t q) - (p - q)‖ := norm_add_le _ _
            _ = dist p q + ‖(γ t p - γ t q) - (p - q)‖ := by rw [dist_eq_norm]
            _ ≤ dist p q + t * (‖v p - v q‖ + ‖a p - a q‖) := by linarith [hdisp]
        nlinarith only [htri, hmul, ht_pos]
  let B : Finset Plane := A.image (γ t)
  have hinj : Set.InjOn (γ t) (A : Set Plane) := by
    intro p hp q hq heq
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
  let d_t : Plane × Plane → ℝ := fun e => dist (γ t e.1) (γ t e.2)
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
    exact le_trans dist_nonneg (Finset.le_max' (P.image d_t) (d_t e) (Finset.mem_image_of_mem d_t heP))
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

/-- **Unconditional `v`-Dependent Second-Order Blocking-Stress Duality (`∀ n ≥ 2`):**
For every `n`-point diameter minimiser `A` (`n ≥ 2`, with NO `h n < ⊤` hypothesis) and every
unilateral first-order flex `v : Plane → Plane` (`0 ≤ ⟪p - q, v p - v q⟫` on every unit strut
and `⟪p - q, v p - v q⟫ ≤ 0` on every diametral cable), there exists a symmetric non-negative
equilibrium self-stress `(s, c)` supported strictly on the tight active edges
(`⟪p - q, v p - v q⟫ = 0`) with `∑ c = 2`, exact force equilibrium, scalar virial
`∑ s = 2 * D²`, and the `v`-dependent second-order blocking inequality
`∑_{A×A} s p q * ‖v p - v q‖² ≤ ∑_{A×A} c p q * ‖v p - v q‖²`.

*(Formalizes a `v`-dependent analogue of Connelly & Whiteley (1996, "Second-order rigidity and
prestress stability for tensegrity frameworks", SIAM J. Discrete Math. 9) second-order duality
directly for Erdős #103 diameter minimisers. Because `(s, c)` depends on `v`, this is
second-order duality rather than universal prestress stability.)* -/
theorem exists_second_order_blocking_stress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (v : Plane → Plane)
    (hv_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hv_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 ∧
        inner ℝ (p - q) (v p - v q) = 0) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane) ∧
        inner ℝ (p - q) (v p - v q) = 0) ∧
      (∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q = 2 * Metric.diam (A : Set Plane) ^ 2) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q * ‖v p - v q‖ ^ 2 ≤
        ∑ p ∈ A, ∑ q ∈ A, c p q * ‖v p - v q‖ ^ 2) := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  set S₁ : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1 ∧
      inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0)
  set S_D : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = D ∧
      inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0)
  -- Disjoint 3-way index `(S₁ ⊕ S_D) ⊕ Unit` keeps tight struts, tight cables, and the positivity
  -- slack vector `(0, 1)` separate even when `D = 1`.
  let gen : (S₁ ⊕ S_D) ⊕ Unit → (A → Plane) × ℝ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl e) => (dipoleOn₂ (A := A) e.1.1 e.1.2, ‖v e.1.1 - v e.1.2‖ ^ 2)
    | Sum.inl (Sum.inr e) => (-dipoleOn₂ (A := A) e.1.1 e.1.2, -(‖v e.1.1 - v e.1.2‖ ^ 2))
    | Sum.inr () => ((0 : A → Plane), (1 : ℝ))
  set K : Set ((A → Plane) × ℝ) := convexHull ℝ (Set.range gen)
  have h0_mem : ((0 : A → Plane), (0 : ℝ)) ∈ K := by
    by_contra hnot
    have hfin : (Set.range gen).Finite := Set.finite_range gen
    have hclosed : IsClosed K := (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hL0, hLK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    rw [show ((0 : A → Plane), (0 : ℝ)) = (0 : (A → Plane) × ℝ) from rfl, map_zero] at hL0
    obtain ⟨aA, lam, hL_eq⟩ := exists_repr_prod_continuousLinearMap L
    have hlam_pos : 0 < lam := by
      have hmem : gen (Sum.inr ()) ∈ K :=
        subset_convexHull ℝ _ (Set.mem_range_self (f := gen) (Sum.inr ()))
      have hpos : 0 < L (gen (Sum.inr ())) := hL0.trans (hLK _ hmem)
      rw [hL_eq] at hpos
      dsimp only [gen, dotConfig₂] at hpos
      simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, zero_add, mul_one] at hpos
      exact hpos
    let a : Plane → Plane := fun p => if hp : p ∈ A then (1 / lam) • aA ⟨p, hp⟩ else 0
    have ha_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
        inner ℝ (p - q) (v p - v q) = 0 →
        (0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) := by
      intro p hp q hq hpq hd1 htight
      have he : (p, q) ∈ S₁ :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hd1, htight⟩
      let idx : (S₁ ⊕ S_D) ⊕ Unit := Sum.inl (Sum.inl ⟨(p, q), he⟩)
      have hmem : gen idx ∈ K := subset_convexHull ℝ _ (Set.mem_range_self (f := gen) idx)
      have hpos : 0 < L (gen idx) := hL0.trans (hLK _ hmem)
      rw [hL_eq] at hpos
      dsimp only [gen, idx] at hpos
      rw [dotConfig₂_dipoleOn₂ hp hq] at hpos
      have ha_sub : a p - a q = (1 / lam) • (aA ⟨p, hp⟩ - aA ⟨q, hq⟩) := by
        simp only [a, hp, hq, ↓reduceDIte, smul_sub]
      rw [ha_sub, real_inner_smul_right]
      have hmul : lam * (‖v p - v q‖ ^ 2 + (1 / lam) * inner ℝ (p - q) (aA ⟨p, hp⟩ - aA ⟨q, hq⟩)) =
          inner ℝ (p - q) (aA ⟨p, hp⟩ - aA ⟨q, hq⟩) + lam * ‖v p - v q‖ ^ 2 := by
        field_simp [ne_of_gt hlam_pos]; ring
      nlinarith only [hpos, hlam_pos, hmul]
    have ha_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = D →
        inner ℝ (p - q) (v p - v q) = 0 →
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0 := by
      intro p hp q hq hpq hdD htight
      have he : (p, q) ∈ S_D :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hdD, htight⟩
      let idx : (S₁ ⊕ S_D) ⊕ Unit := Sum.inl (Sum.inr ⟨(p, q), he⟩)
      have hmem : gen idx ∈ K := subset_convexHull ℝ _ (Set.mem_range_self (f := gen) idx)
      have hpos : 0 < L (gen idx) := hL0.trans (hLK _ hmem)
      rw [hL_eq] at hpos
      dsimp only [gen, idx] at hpos
      have hneg : dotConfig₂ (-dipoleOn₂ (A := A) p q) aA =
          -dotConfig₂ (dipoleOn₂ (A := A) p q) aA := by
        dsimp only [dotConfig₂]; simp [inner_neg_left, Finset.sum_neg_distrib]
      rw [hneg, dotConfig₂_dipoleOn₂ hp hq] at hpos
      have ha_sub : a p - a q = (1 / lam) • (aA ⟨p, hp⟩ - aA ⟨q, hq⟩) := by
        simp only [a, hp, hq, ↓reduceDIte, smul_sub]
      rw [ha_sub, real_inner_smul_right]
      have hmul : lam * (‖v p - v q‖ ^ 2 + (1 / lam) * inner ℝ (p - q) (aA ⟨p, hp⟩ - aA ⟨q, hq⟩)) =
          inner ℝ (p - q) (aA ⟨p, hp⟩ - aA ⟨q, hq⟩) + lam * ‖v p - v q‖ ^ 2 := by
        field_simp [ne_of_gt hlam_pos]; ring
      nlinarith only [hpos, hlam_pos, hmul]
    exact no_strict_quadratic_contraction_of_isMinimiser hn hA v a hv_strut hv_cable ha_strut ha_cable
  -- Unpack `(0, 0) ∈ convexHull ℝ (Set.range gen)` into non-negative weights summing to 1.
  dsimp only [K] at h0_mem
  rw [convexHull_range_eq_exists_affineCombination] at h0_mem
  obtain ⟨ι_fin, w, hw_nn, hw_sum, hcomb⟩ := h0_mem
  have hvec_zero : ∑ idx ∈ ι_fin, w idx • gen idx = ((0 : A → Plane), (0 : ℝ)) := by
    have hlin := Finset.affineCombination_eq_linear_combination ι_fin gen w hw_sum
    rwa [hlin] at hcomb
  -- Extract raw non-negative weights on `S₁`, `S_D`, and the scalar slack `r₀ ≥ 0`.
  let s₀ : Plane → Plane → ℝ := fun p q =>
    if he : (p, q) ∈ S₁ then
      if Sum.inl (Sum.inl ⟨(p, q), he⟩) ∈ ι_fin then w (Sum.inl (Sum.inl ⟨(p, q), he⟩)) else 0
    else 0
  let c₀ : Plane → Plane → ℝ := fun p q =>
    if he : (p, q) ∈ S_D then
      if Sum.inl (Sum.inr ⟨(p, q), he⟩) ∈ ι_fin then w (Sum.inl (Sum.inr ⟨(p, q), he⟩)) else 0
    else 0
  set r₀ : ℝ := if Sum.inr () ∈ ι_fin then w (Sum.inr ()) else 0
  have hr₀_nn : 0 ≤ r₀ := by
    dsimp only [r₀]; split_ifs with h
    · exact hw_nn _ h
    · exact le_rfl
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
  have hs₀_supp : ∀ p q, s₀ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 ∧ inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne; dsimp only [s₀] at hne
    split_ifs at hne with h1 h2
    · rcases Finset.mem_filter.1 h1 with ⟨hmem, hpq, hd1, htight⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      exact ⟨hp, hq, hpq, hd1, htight⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  have hc₀_supp : ∀ p q, c₀ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = D ∧ inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne; dsimp only [c₀] at hne
    split_ifs at hne with h1 h2
    · rcases Finset.mem_filter.1 h1 with ⟨hmem, hpq, hdD, htight⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      exact ⟨hp, hq, hpq, hdD, htight⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  -- Total weight sum `∑ s₀ + ∑ c₀ + r₀ = 1`.
  have hsum_split : (∑ p ∈ A, ∑ q ∈ A, s₀ p q) + (∑ p ∈ A, ∑ q ∈ A, c₀ p q) + r₀ = 1 := by
    have hS1_sum : ∑ p ∈ A, ∑ q ∈ A, s₀ p q =
        ∑ e : S₁, if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S₁]
        refine Finset.sum_congr rfl fun e _ => by simp only [s₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte]
    have hSD_sum : ∑ p ∈ A, ∑ q ∈ A, c₀ p q =
        ∑ e : S_D, if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S_D]
        refine Finset.sum_congr rfl fun e _ => by simp only [c₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte]
    have hr_sum : r₀ = ∑ u : Unit, if Sum.inr u ∈ ι_fin then w (Sum.inr u) else 0 := by
      simp [r₀]
    rw [hS1_sum, hSD_sum, hr_sum]
    have h1 := Fintype.sum_sum_type
      (fun x : S₁ ⊕ S_D => if Sum.inl x ∈ ι_fin then w (Sum.inl x) else 0)
    have h2 := Fintype.sum_sum_type
      (fun x : (S₁ ⊕ S_D) ⊕ Unit => if x ∈ ι_fin then w x else 0)
    rw [← h1, ← h2, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x : (S₁ ⊕ S_D) ⊕ Unit => x ∈ ι_fin) = ι_fin := by
      ext x; simp
    rw [hfilt, hw_sum]
  -- Symmetrized weights `s₁`, `c₁`.
  let s₁ : Plane → Plane → ℝ := fun p q => (s₀ p q + s₀ q p) / 2
  let c₁ : Plane → Plane → ℝ := fun p q => (c₀ p q + c₀ q p) / 2
  have hs₁_nn : ∀ p q, 0 ≤ s₁ p q := fun p q => by dsimp only [s₁]; linarith [hs₀_nn p q, hs₀_nn q p]
  have hc₁_nn : ∀ p q, 0 ≤ c₁ p q := fun p q => by dsimp only [c₁]; linarith [hc₀_nn p q, hc₀_nn q p]
  have hs₁_sym : ∀ p q, s₁ p q = s₁ q p := fun p q => by dsimp only [s₁]; ring
  have hc₁_sym : ∀ p q, c₁ p q = c₁ q p := fun p q => by dsimp only [c₁]; ring
  have hinner_sym : ∀ p q : Plane,
      inner ℝ (q - p) (v q - v p) = inner ℝ (p - q) (v p - v q) := by
    intro p q
    have h1 : q - p = -(p - q) := by abel
    have h2 : v q - v p = -(v p - v q) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  have hs₁_supp : ∀ p q, s₁ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = 1 ∧ inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne
    by_cases h1 : s₀ p q = 0
    · have h2 : s₀ q p ≠ 0 := fun h => hne (by dsimp only [s₁]; linarith)
      obtain ⟨hq, hp, hqp, hd, ht⟩ := hs₀_supp q p h2
      exact ⟨hp, hq, hqp.symm, by rwa [dist_comm], by rwa [← hinner_sym]⟩
    · exact hs₀_supp p q h1
  have hc₁_supp : ∀ p q, c₁ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = D ∧ inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne
    by_cases h1 : c₀ p q = 0
    · have h2 : c₀ q p ≠ 0 := fun h => hne (by dsimp only [c₁]; linarith)
      obtain ⟨hq, hp, hqp, hd, ht⟩ := hc₀_supp q p h2
      exact ⟨hp, hq, hqp.symm, by rwa [dist_comm], by rwa [← hinner_sym]⟩
    · exact hc₀_supp p q h1
  -- Extract node force equilibrium from the first coordinate of `hvec_zero`.
  have hvec_fst : ∑ idx ∈ ι_fin, w idx • (gen idx).1 = (0 : A → Plane) := by
    have h := congrArg Prod.fst hvec_zero
    simpa only [Prod.fst_sum, Prod.smul_fst] using h
  have hnode_eq₁ : ∀ p ∈ A, ∑ q ∈ A, s₁ p q • (p - q) = ∑ q ∈ A, c₁ p q • (p - q) := by
    intro p hp
    have hx := congrFun hvec_fst ⟨p, hp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hx
    have htot : ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
        (if idx ∈ ι_fin then w idx else 0) • (gen idx).1 ⟨p, hp⟩ = 0 := by
      calc ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
              (if idx ∈ ι_fin then w idx else 0) • (gen idx).1 ⟨p, hp⟩
          = ∑ idx ∈ Finset.univ.filter (fun idx => idx ∈ ι_fin),
              w idx • (gen idx).1 ⟨p, hp⟩ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
        _ = 0 := by
              have hfilt : Finset.univ.filter (fun idx : (S₁ ⊕ S_D) ⊕ Unit => idx ∈ ι_fin) = ι_fin := by
                ext z; simp
              rw [hfilt]; exact hx
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at htot
    have hU_zero : ∑ u : Unit,
        (if Sum.inr u ∈ ι_fin then w (Sum.inr u) else 0) • (gen (Sum.inr u)).1 ⟨p, hp⟩ = 0 := by
      simp [gen]
    rw [hU_zero, add_zero] at htot
    have hS1_node : ∑ e : S₁,
        (if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0) •
          (gen (Sum.inl (Sum.inl e))).1 ⟨p, hp⟩ = ∑ q ∈ A, (2 * s₁ p q) • (p - q) := by
      have hstep : ∑ e : S₁,
          (if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0) •
            dipoleOn₂ (A := A) e.1.1 e.1.2 ⟨p, hp⟩ =
          ∑ e ∈ A ×ˢ A, s₀ e.1 e.2 • dipoleOn₂ (A := A) e.1 e.2 ⟨p, hp⟩ := by
        rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
        · rw [← Finset.sum_coe_sort S₁]
          refine Finset.sum_congr rfl fun e _ => by simp only [s₀, e.2, ↓reduceDIte]
        · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte, zero_smul]
      dsimp only [gen]
      rw [hstep, Finset.sum_product]
      simp_rw [dipoleOn₂, smul_add, Finset.sum_add_distrib]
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
      rw [← add_smul]; congr 1; dsimp only [s₁]; ring
    have hSD_node : ∑ e : S_D,
        (if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0) •
          (gen (Sum.inl (Sum.inr e))).1 ⟨p, hp⟩ = -(∑ q ∈ A, (2 * c₁ p q) • (p - q)) := by
      have hstep : ∑ e : S_D,
          (if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0) •
            (-dipoleOn₂ (A := A) e.1.1 e.1.2) ⟨p, hp⟩ =
          -(∑ e ∈ A ×ˢ A, c₀ e.1 e.2 • dipoleOn₂ (A := A) e.1 e.2 ⟨p, hp⟩) := by
        rw [← Finset.sum_neg_distrib]
        rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
        · rw [← Finset.sum_coe_sort S_D]
          refine Finset.sum_congr rfl fun e _ => by
            simp only [c₀, e.2, ↓reduceDIte, Pi.neg_apply, smul_neg]
        · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte, zero_smul, neg_zero]
      dsimp only [gen]
      rw [hstep]
      congr 1
      rw [Finset.sum_product]
      simp_rw [dipoleOn₂, smul_add, Finset.sum_add_distrib]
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
      rw [← add_smul]; congr 1; dsimp only [c₁]; ring
    rw [hS1_node, hSD_node] at htot
    have h2eq : ∑ q ∈ A, (2 * s₁ p q) • (p - q) = ∑ q ∈ A, (2 * c₁ p q) • (p - q) :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    have hpull : ∀ f : Plane → Plane → ℝ,
        ∑ q ∈ A, (2 * f p q) • (p - q) = (2 : ℝ) • ∑ q ∈ A, f p q • (p - q) := by
      intro f; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
    rw [hpull s₁, hpull c₁] at h2eq
    exact smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0) h2eq
  -- Extract the second-order blocking identity from the `ℝ` coordinate of `hvec_zero`.
  have hvec_snd : ∑ idx ∈ ι_fin, w idx * (gen idx).2 = 0 := by
    have h := congrArg Prod.snd hvec_zero
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using h
  have hblock_raw :
      (∑ p ∈ A, ∑ q ∈ A, s₀ p q * ‖v p - v q‖ ^ 2) -
      (∑ p ∈ A, ∑ q ∈ A, c₀ p q * ‖v p - v q‖ ^ 2) + r₀ = 0 := by
    have htot : ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
        (if idx ∈ ι_fin then w idx else 0) * (gen idx).2 = 0 := by
      calc ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
              (if idx ∈ ι_fin then w idx else 0) * (gen idx).2
          = ∑ idx ∈ Finset.univ.filter (fun idx => idx ∈ ι_fin), w idx * (gen idx).2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
        _ = 0 := by
              have hfilt : Finset.univ.filter (fun idx : (S₁ ⊕ S_D) ⊕ Unit => idx ∈ ι_fin) = ι_fin := by
                ext z; simp
              rw [hfilt]; exact hvec_snd
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at htot
    have hS1_v : ∑ e : S₁,
        (if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0) *
          (gen (Sum.inl (Sum.inl e))).2 =
        ∑ p ∈ A, ∑ q ∈ A, s₀ p q * ‖v p - v q‖ ^ 2 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S₁]
        refine Finset.sum_congr rfl fun e _ => by simp only [gen, s₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte, zero_mul]
    have hSD_v : ∑ e : S_D,
        (if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0) *
          (gen (Sum.inl (Sum.inr e))).2 =
        -(∑ p ∈ A, ∑ q ∈ A, c₀ p q * ‖v p - v q‖ ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
      rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S_D]
        refine Finset.sum_congr rfl fun e _ => by
          simp only [gen, c₀, e.2, ↓reduceDIte, mul_neg]
      · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte, zero_mul, neg_zero]
    have hU_v : ∑ u : Unit,
        (if Sum.inr u ∈ ι_fin then w (Sum.inr u) else 0) * (gen (Sum.inr u)).2 = r₀ := by
      simp [gen, r₀]
    rw [hS1_v, hSD_v, hU_v] at htot
    linarith
  have hsym_quad : ∀ f : Plane → Plane → ℝ,
      ∑ p ∈ A, ∑ q ∈ A, ((f p q + f q p) / 2) * ‖v p - v q‖ ^ 2 =
        ∑ p ∈ A, ∑ q ∈ A, f p q * ‖v p - v q‖ ^ 2 := by
    intro f
    have hsplit : ∀ p q : Plane,
        ((f p q + f q p) / 2) * ‖v p - v q‖ ^ 2 =
          (f p q * ‖v p - v q‖ ^ 2) / 2 + (f q p * ‖v q - v p‖ ^ 2) / 2 := by
      intro p q; rw [norm_sub_rev (v q) (v p)]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, (f q p * ‖v q - v p‖ ^ 2) / 2 =
        ∑ p ∈ A, ∑ q ∈ A, (f p q * ‖v p - v q‖ ^ 2) / 2 := by
      rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hblock₁ :
      (∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2) + r₀ =
        ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 := by
    have hs := hsym_quad s₀
    have hc := hsym_quad c₀
    change ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 = _ at hs
    change ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 = _ at hc
    linarith
  -- Sum totals and prove `Ctot := ∑ c₁ > 0` via the scalar virial law (excluding `c₁ ≡ 0, r₀ = 1`).
  have hsum_s₁ : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = ∑ p ∈ A, ∑ q ∈ A, s₀ p q := by
    dsimp only [s₁]; simp_rw [add_div, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, s₀ q p / 2 = ∑ p ∈ A, ∑ q ∈ A, s₀ p q / 2 := by rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hsum_c₁ : ∑ p ∈ A, ∑ q ∈ A, c₁ p q = ∑ p ∈ A, ∑ q ∈ A, c₀ p q := by
    dsimp only [c₁]; simp_rw [add_div, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, c₀ q p / 2 = ∑ p ∈ A, ∑ q ∈ A, c₀ p q / 2 := by rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hvir₁ : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = D ^ 2 * ∑ p ∈ A, ∑ q ∈ A, c₁ p q :=
    stress_virial_sq_eq hs₁_sym hc₁_sym
      (fun p q h => (hs₁_supp p q h).2.2.2.1)
      (fun p q h => (hc₁_supp p q h).2.2.2.1) hnode_eq₁
  set Ctot : ℝ := ∑ p ∈ A, ∑ q ∈ A, c₁ p q
  have hCtot_nn : 0 ≤ Ctot :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hc₁_nn p q
  have hCtot_pos : 0 < Ctot := by
    rcases lt_or_eq_of_le hCtot_nn with hpos | hzero
    · exact hpos
    · exfalso
      have hC0 : ∑ p ∈ A, ∑ q ∈ A, c₁ p q = 0 := hzero.symm
      have hS0 : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = 0 := by rw [hvir₁, ← hzero, mul_zero]
      have hr1 : r₀ = 1 := by linarith [hsum_split, hsum_s₁, hsum_c₁, hS0, hC0]
      have hc1_eq0 : ∀ p ∈ A, ∀ q ∈ A, c₁ p q = 0 := by
        intro p hp q hq
        have hp0 : ∑ q' ∈ A, c₁ p q' = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
            Finset.sum_nonneg fun q' _ => hc₁_nn p' q').1 hC0 p hp
        exact (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => hc₁_nn p q').1 hp0 q hq
      have hcq0 : ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
        rw [hc1_eq0 p hp q hq, zero_mul]
      have hsq_nn : 0 ≤ ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 :=
        Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (hs₁_nn p q) (sq_nonneg _)
      linarith [hblock₁, hcq0, hr1, hsq_nn]
  -- Normalize by `α = 2 / Ctot > 0` so `∑ c = 2`, `∑ s = 2 * D²`, and second-order blocking holds.
  set α : ℝ := 2 / Ctot
  have hα_pos : 0 < α := div_pos (by norm_num) hCtot_pos
  let s : Plane → Plane → ℝ := fun p q => α * s₁ p q
  let c : Plane → Plane → ℝ := fun p q => α * c₁ p q
  refine ⟨s, c,
    fun p q => mul_nonneg hα_pos.le (hs₁_nn p q),
    fun p q => mul_nonneg hα_pos.le (hc₁_nn p q),
    fun p q => by dsimp only [s]; rw [hs₁_sym],
    fun p q => by dsimp only [c]; rw [hc₁_sym],
    fun p q h => hs₁_supp p q (fun h0 => h (by simp [s, h0])),
    fun p q h => hc₁_supp p q (fun h0 => h (by simp [c, h0])),
    ?_, ?_, ?_, ?_⟩
  · dsimp only [c]
    simp_rw [← Finset.mul_sum]
    change α * Ctot = 2
    dsimp only [α]
    field_simp [ne_of_gt hCtot_pos]
  · intro p hp
    dsimp only [s, c]
    have hpull : ∀ f : Plane → Plane → ℝ,
        ∑ q ∈ A, (α * f p q) • (p - q) = α • ∑ q ∈ A, f p q • (p - q) := by
      intro f; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
    rw [hpull s₁, hpull c₁, hnode_eq₁ p hp]
  · dsimp only [s]
    simp_rw [← Finset.mul_sum]
    rw [hvir₁]
    dsimp only [α]
    field_simp [ne_of_gt hCtot_pos]
  · dsimp only [s, c]
    have hL : ∑ p ∈ A, ∑ q ∈ A, α * s₁ p q * ‖v p - v q‖ ^ 2 =
        α * ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hR : ∑ p ∈ A, ∑ q ∈ A, α * c₁ p q * ‖v p - v q‖ ^ 2 =
        α * ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (by linarith [hblock₁, hr₀_nn]) hα_pos.le

/-! ### 4. Unit-Saturation Corollary (`∀ n ≥ 3`) -/

/-- **Unit-Saturation Corollary (`∀ n ≥ 3`):**
Whenever `3 ≤ n` and `h n < ⊤`, every `n`-point diameter minimiser `A` is unit-saturated
(`IsUnitSaturated A`, i.e. no additional point in the closed diametral hull lies at distance
`≥ 1` from all of `A`). Immediate 2-line corollary of `minDiam_lt_succ_iff` and
`minDiam_lt_succ_of_h_lt_top`. -/
theorem isUnitSaturated_of_isMinimiser_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    IsUnitSaturated A :=
  (minDiam_lt_succ_iff (by omega)).1 (minDiam_lt_succ_of_h_lt_top hn hh) A hA

end Erdos103
