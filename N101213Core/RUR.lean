module

public import N101213Core.Basic
public import N101213Core.LPoly
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# `n = 10, 12, 13` core (M4a): points of a rational univariate representation

The exact candidates of `n = 10` and `n = 13` are given by a Kronecker rational univariate
representation (RUR) at a real root `z` of an integer polynomial `P`: with integer polynomials
`nx_i`, `ny_i`, a positive integer `M`, `A = P'(z)` and a radicand `s ≥ 0`,

`x_i = nx_i(z) / (M · A)`,  `y_i = ny_i(z) / (M · A) · (√s / |M · A|)`.

* `rurPoint m A s X Y` — the point with these coordinates (`X = nx_i(z)`, `Y = ny_i(z)`);
* `distSq_rurPoint` — if `(mA)² (X_i − X_j)² + s (Y_i − Y_j)² = t (mA)⁴`, the squared distance
  of the two points is `t`;
* `rurEdgeCheck` — the coefficient test of the integer polynomial identity
  `A2 · dx² + SM · dy² = z^[diam] · A4 + Q · P` for a quotient witness `Q`;
* `rurEdgeCheck_sound` — a passed test, evaluated at a root of `P`, gives the hypothesis of
  `distSq_rurPoint` (with `A2 = (mA)²`, `A4 = (mA)⁴`, `SM = s` as polynomials in `z`).
-/

@[expose] public section

namespace N101213Core

open LPoly

/-- The point `(X / (mA), Y / (mA) · (√s / |mA|))` of a rational univariate representation. -/
noncomputable def rurPoint (m A s X Y : ℝ) : ℝ × ℝ :=
  (X / (m * A), Y / (m * A) * (Real.sqrt s / |m * A|))

/-- Squared distance of two RUR points from the polynomial edge identity at the root. -/
theorem distSq_rurPoint {m A s Xi Yi Xj Yj t : ℝ} (hmA : m * A ≠ 0) (hs : 0 ≤ s)
    (hid : (m * A) ^ 2 * (Xi - Xj) ^ 2 + s * (Yi - Yj) ^ 2 = t * (m * A) ^ 4) :
    distSq (rurPoint m A s Xi Yi) (rurPoint m A s Xj Yj) = t := by
  have hq : (Real.sqrt s / |m * A|) ^ 2 = s / (m * A) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hs, sq_abs]
  have h2 : (m * A) ^ 2 ≠ 0 := pow_ne_zero 2 hmA
  have e : distSq (rurPoint m A s Xi Yi) (rurPoint m A s Xj Yj) =
      ((Xi - Xj) ^ 2 + (Yi - Yj) ^ 2 * (Real.sqrt s / |m * A|) ^ 2) / (m * A) ^ 2 := by
    unfold distSq rurPoint
    simp only
    field_simp
  have h3 : (Yi - Yj) ^ 2 * (s / (m * A) ^ 2) * (m * A) ^ 2 = (Yi - Yj) ^ 2 * s := by
    rw [mul_assoc, div_mul_cancel₀ _ h2]
  rw [e, hq, div_eq_iff h2]
  apply mul_right_cancel₀ h2
  linear_combination hid + h3

/-- Coefficient test of `A2 · dx² + SM · dy² = z^[diam] · A4 + Q · P` in `ℤ[z]`. -/
def rurEdgeCheck (P A2 SM A4 dx dy Q : List ℤ) (diam : Bool) : Bool :=
  eqCheck (add (mul A2 (mul dx dx)) (mul SM (mul dy dy)))
    (add (if diam then 0 :: A4 else A4) (mul Q P))

theorem rurEdgeCheck_sound {P A2 SM A4 dx dy Q : List ℤ} {diam : Bool}
    (h : rurEdgeCheck P A2 SM A4 dx dy Q diam = true) {z : ℝ}
    (hz : eval₂ (Int.castRingHom ℝ) P z = 0) :
    eval₂ (Int.castRingHom ℝ) A2 z * eval₂ (Int.castRingHom ℝ) dx z ^ 2 +
      eval₂ (Int.castRingHom ℝ) SM z * eval₂ (Int.castRingHom ℝ) dy z ^ 2 =
    (if diam then z else 1) * eval₂ (Int.castRingHom ℝ) A4 z := by
  have h1 := eval₂_eq_of_eqCheck (Int.castRingHom ℝ) h z
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_add, eval₂_mul, hz] at h1
  have h2 : eval₂ (Int.castRingHom ℝ) (if diam then 0 :: A4 else A4) z =
      (if diam then z else 1) * eval₂ (Int.castRingHom ℝ) A4 z := by
    cases diam
    · simp
    · simp
  rw [h2] at h1
  linear_combination h1

end N101213Core
