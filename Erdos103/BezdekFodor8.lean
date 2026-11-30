module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Unconditional Bezdek–Fodor Theorem (`n = 8`, `h 8 = ⊤`)

Self-contained, strictly `sorry`-free Lean 4 formalization of the theorem of
András Bezdek and Ferenc Fodor (*"Minimal diameter of certain sets in the plane"*,
*J. Combin. Theory Ser. A* **85** (1999), 105–111):

* `minDiam_eight : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14))`
* `h_eight : h 8 = ⊤` (unconditional continuum of incongruent diameter minimisers at `n = 8`,
  via `SmallN.h_eight_eq_top_of_minDiam_eq`).
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103

namespace BezdekFodor8

/-! ### 1. Basic Planar Geometry, Concavity of `sin`, and Taylor Bounds on `D₈` -/

private lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- 2D determinant (signed cross product) `u₀ v₁ - u₁ v₀`. -/
private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Unit radial vector `u(θ) = (cos θ, sin θ)`. -/
private noncomputable def uVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- Unit tangent vector `t(θ) = (-sin θ, cos θ)` (`+90°` rotation of `uVec θ`). -/
private noncomputable def tVec (θ : ℝ) : Plane := !₂[-Real.sin θ, Real.cos θ]

private lemma det2_self (u : Plane) : det2 u u = 0 := by
  simp only [det2]; ring

private lemma det2_anticomm (u v : Plane) : det2 u v = -det2 v u := by
  simp only [det2]; ring

private lemma det2_add_right (u v w : Plane) : det2 u (v + w) = det2 u v + det2 u w := by
  simp only [det2, PiLp.add_apply]; ring

private lemma det2_sub_right (u v w : Plane) : det2 u (v - w) = det2 u v - det2 u w := by
  simp only [det2, PiLp.sub_apply]; ring

private lemma det2_add_left (u v w : Plane) : det2 (u + v) w = det2 u w + det2 v w := by
  simp only [det2, PiLp.add_apply]; ring

private lemma det2_sub_left (u v w : Plane) : det2 (u - v) w = det2 u w - det2 v w := by
  simp only [det2, PiLp.sub_apply]; ring

private lemma det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  simp only [det2, PiLp.neg_apply]; ring

private lemma det2_zero_right (u : Plane) : det2 u 0 = 0 := by
  simp [det2]

private lemma det2_sum_right {ι : Type*} (s : Finset ι) (u : Plane) (f : ι → Plane) :
    det2 u (∑ i ∈ s, f i) = ∑ i ∈ s, det2 u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, det2_add_right, ih]

private lemma norm_uVec (θ : ℝ) : ‖uVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_tVec (θ : ℝ) : ‖tVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]

private lemma tVec_add_pi (θ : ℝ) : tVec (θ + Real.pi) = -tVec θ := by
  apply plane_ext <;> simp [tVec, Real.sin_add_pi, Real.cos_add_pi]

private lemma tVec_add_two_pi (θ : ℝ) : tVec (θ + 2 * Real.pi) = tVec θ := by
  apply plane_ext <;> simp [tVec, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma tVec_sub_pi (θ : ℝ) : tVec (θ - Real.pi) = -tVec θ := by
  apply plane_ext <;> simp [tVec, Real.sin_sub_pi, Real.cos_sub_pi]

private lemma uVec_add_two_pi (θ : ℝ) : uVec (θ + 2 * Real.pi) = uVec θ := by
  apply plane_ext <;> simp [uVec, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma tVec_sub_eq (a b : ℝ) :
    tVec a - tVec b = (2 * Real.sin ((b - a) / 2)) • uVec ((a + b) / 2) := by
  apply plane_ext
  · simp only [tVec, uVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    have h1 := Real.sin_add ((a + b) / 2) ((b - a) / 2)
    have h2 := Real.sin_sub ((a + b) / 2) ((b - a) / 2)
    have ha : (a + b) / 2 - (b - a) / 2 = a := by ring
    have hb : (a + b) / 2 + (b - a) / 2 = b := by ring
    rw [hb] at h1; rw [ha] at h2
    linarith
  · simp only [tVec, uVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 := Real.cos_add ((a + b) / 2) ((b - a) / 2)
    have h2 := Real.cos_sub ((a + b) / 2) ((b - a) / 2)
    have ha : (a + b) / 2 - (b - a) / 2 = a := by ring
    have hb : (a + b) / 2 + (b - a) / 2 = b := by ring
    rw [hb] at h1; rw [ha] at h2
    linarith

private lemma norm_tVec_sub {a b : ℝ} (hab : a ≤ b) (hpi : b - a ≤ 2 * Real.pi) :
    ‖tVec a - tVec b‖ = 2 * Real.sin ((b - a) / 2) := by
  rw [tVec_sub_eq, norm_smul, norm_uVec, mul_one, Real.norm_eq_abs]
  have hnn : 0 ≤ 2 * Real.sin ((b - a) / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  exact abs_of_nonneg hnn

private lemma det2_uVec (α β : ℝ) : det2 (uVec α) (uVec β) = Real.sin (β - α) := by
  simp only [det2, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sin_sub]; ring

private lemma det2_tVec (α β : ℝ) : det2 (tVec α) (tVec β) = Real.sin (β - α) := by
  simp only [det2, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sin_sub]; ring

private lemma tVec_sub_pi_div_two (θ : ℝ) : tVec (θ - Real.pi / 2) = uVec θ := by
  apply plane_ext
  · simp only [tVec, uVec, Matrix.cons_val_zero]
    rw [Real.sin_sub_pi_div_two]; ring
  · simp only [tVec, uVec, Matrix.cons_val_one]
    rw [Real.cos_sub_pi_div_two]

private lemma inner_plane_eq (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; simp

private lemma inner_sq_add_det2_sq (u v : Plane) :
    inner ℝ u v ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_plane_eq, det2, norm_sq_plane, norm_sq_plane]; ring

private lemma uVec_add_eq (φ ψ : ℝ) :
    uVec (φ + ψ) = Real.cos ψ • uVec φ + Real.sin ψ • tVec φ := by
  apply plane_ext
  · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    rw [Real.cos_add]; ring
  · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.sin_add]; ring

private lemma plane_decomp_uVec_tVec (φ : ℝ) (w : Plane) :
    w = inner ℝ (uVec φ) w • uVec φ + det2 (uVec φ) w • tVec φ := by
  have hsc := Real.sin_sq_add_cos_sq φ
  apply plane_ext
  · simp only [uVec, tVec, inner_plane_eq, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -w 0 * hsc
  · simp only [uVec, tVec, inner_plane_eq, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -w 1 * hsc

/-- Polar angle `angle2 w ∈ (-π, π]` via `Complex.arg`. -/
private noncomputable def angle2 (w : Plane) : ℝ := Complex.arg ⟨w 0, w 1⟩

private lemma complex_norm_eq (w : Plane) : ‖(⟨w 0, w 1⟩ : ℂ)‖ = ‖w‖ := by
  have h1 : ‖(⟨w 0, w 1⟩ : ℂ)‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← norm_sq_plane] at h1
  nlinarith [norm_nonneg (⟨w 0, w 1⟩ : ℂ), norm_nonneg w]

private lemma eq_norm_smul_uVec_angle2 (w : Plane) : w = ‖w‖ • uVec (angle2 w) := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hzc : (⟨w 0, w 1⟩ : ℂ) ≠ 0 := by
      intro h
      apply hw
      apply plane_ext
      · exact congrArg Complex.re h
      · exact congrArg Complex.im h
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hcn := complex_norm_eq w
    apply plane_ext
    · simp only [uVec, angle2, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [Complex.cos_arg hzc, hcn]
      change w 0 = ‖w‖ * (w 0 / ‖w‖)
      field_simp [hnorm_pos.ne']
    · simp only [uVec, angle2, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
      rw [Complex.sin_arg, hcn]
      change w 1 = ‖w‖ * (w 1 / ‖w‖)
      field_simp [hnorm_pos.ne']

private lemma angle2_mem_Ioc (w : Plane) : -Real.pi < angle2 w ∧ angle2 w ≤ Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- Concavity of `Real.sin` on `[0, π]`. -/
private lemma concaveOn_sin_Icc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi)
    Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn
    (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn)
    (fun x hx => ?_)
  rw [interior_Icc] at hx
  have h1 : deriv^[2] Real.sin x = -Real.sin x := by
    change deriv (deriv Real.sin) x = -Real.sin x
    rw [Real.deriv_sin, Real.deriv_cos]
  rw [h1]
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le]

/-- 5th-order Taylor upper bound `sin x ≤ x - x³/6 + x⁵/120` for `0 ≤ x`. -/
private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hsin_le1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s := fun s hs => by
    have hm : MonotoneOn (fun y => y - Real.sin y) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop) (fun y _ => by
          have hd : HasDerivAt (fun z => z - Real.sin z) (1 - Real.cos y) y :=
            (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)
          rw [hd.deriv]; linarith [Real.cos_le_one y])
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hs hs
    simpa using this
  have hcos_ge2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2) := fun s hs => by
    have hm : MonotoneOn (fun y => Real.cos y - (1 - y ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop) (fun y hy => by
          have hd : HasDerivAt (fun z : ℝ => Real.cos z - (1 - z ^ 2 / 2)) (-Real.sin y + y) y := by
            have hsq : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-y) y := by
              have h1 := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
              convert h1 using 1; ring
            have h2 := (Real.hasDerivAt_cos y).sub hsq
            convert h2 using 1; ring
          rw [hd.deriv]; rw [interior_Ici] at hy; linarith [hsin_le1 y hy.le])
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hs hs
    simpa using this
  have hsin_ge3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) := fun s hs => by
    have hm : MonotoneOn (fun y => Real.sin y - (y - y ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop) (fun y hy => by
          have hd : HasDerivAt (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6))
              (Real.cos y - (1 - y ^ 2 / 2)) y := by
            have h3 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - y ^ 2 / 2) y := by
              have h1 := (hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)
              convert h1 using 1; norm_num; ring
            exact (Real.hasDerivAt_sin y).sub h3
          rw [hd.deriv]; rw [interior_Ici] at hy; exact hcos_ge2 y hy.le)
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hs hs
    simpa using this
  have hcos_le4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s := fun s hs => by
    have hm : MonotoneOn (fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop) (fun y hy => by
          have hd : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
              (Real.sin y - (y - y ^ 3 / 6)) y := by
            have h4 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24)
                (-y + y ^ 3 / 6) y := by
              have h1 := (((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
                ((hasDerivAt_pow 4 y).div_const 24)
              convert h1 using 1; norm_num; ring
            have h2 := h4.sub (Real.hasDerivAt_cos y)
            convert h2 using 1; ring
          rw [hd.deriv]; rw [interior_Ici] at hy; exact hsin_ge3 y hy.le)
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hs hs
    simpa using this
  have hm5 : MonotoneOn (fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) (fun y hy => by
        have hd : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120 - Real.sin z)
            (1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) y := by
          have h5 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120)
              (1 - y ^ 2 / 2 + y ^ 4 / 24) y := by
            have h1 := ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
              ((hasDerivAt_pow 5 y).div_const 120)
            convert h1 using 1; norm_num; ring
          exact h5.sub (Real.hasDerivAt_sin y)
        rw [hd.deriv]; rw [interior_Ici] at hy; exact hcos_le4 y hy.le)
  have h5 := hm5 (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0), zero_div, sub_zero,
    add_zero, Real.sin_zero] at h5
  linarith

/-- 7th-order Taylor lower bound `x - x³/6 + x⁵/120 - x⁷/5040 ≤ sin x` for `0 ≤ x`. -/
private lemma taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    intro t ht
    have hm : MonotoneOn (fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
        (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop) (by fun_prop) (fun y hy => by
          have hd : HasDerivAt (fun z : ℝ => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
              ((y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y) y := by
            have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720)
                (-y + y ^ 3 / 6 - y ^ 5 / 120) y := by
              have h1 := ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
                ((hasDerivAt_pow 4 y).div_const 24)).sub
                ((hasDerivAt_pow 6 y).div_const 720)
              convert h1 using 1; norm_num; ring
            have h2 := (Real.hasDerivAt_cos y).sub hp
            convert h2 using 1; ring
          rw [hd.deriv]; rw [interior_Ici] at hy; linarith [sin_le_taylor5 hy.le])
    have := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simpa using this
  have hm7 : MonotoneOn (fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
      (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) (fun y hy => by
        have hd : HasDerivAt (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040))
            (Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) y := by
          have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040)
              (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) y := by
            have h1 := (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
              ((hasDerivAt_pow 5 y).div_const 120)).sub
              ((hasDerivAt_pow 7 y).div_const 5040)
            convert h1 using 1; norm_num; ring
          exact (Real.hasDerivAt_sin y).sub hp
        rw [hd.deriv]; rw [interior_Ici] at hy; exact h6 y hy.le)
  have h7 := hm7 (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    zero_pow (by decide : 7 ≠ 0), zero_div, sub_zero, add_zero, Real.sin_zero] at h7
  linarith

private lemma sin_pi_div_14_pos : 0 < Real.sin (Real.pi / 14) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sin_pi_div_14_gt : (2225208 : ℝ) / 10000000 < Real.sin (Real.pi / 14) := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have ht := taylor7_le_sin (by positivity : (0 : ℝ) ≤ Real.pi / 14)
  set t : ℝ := Real.pi / 14 with ht_def
  have ht_pos : 0 < t := by positivity
  have ht_hi : t < 2243996 / 10000000 := by rw [ht_def]; linarith
  have ht_lo : 2243994 / 10000000 < t := by rw [ht_def]; linarith
  have h3 : t ^ 3 < (2243996 / 10000000 : ℝ) ^ 3 := by
    have h2 : t ^ 2 < (2243996 / 10000000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h5 : (2243994 / 10000000 : ℝ) ^ 5 < t ^ 5 := by
    have h2 : (2243994 / 10000000 : ℝ) ^ 2 < t ^ 2 := by nlinarith
    have h4 : (2243994 / 10000000 : ℝ) ^ 4 < t ^ 4 := by nlinarith
    nlinarith
  have h7 : t ^ 7 < (2243996 / 10000000 : ℝ) ^ 7 := by
    have h2 : t ^ 2 < (2243996 / 10000000 : ℝ) ^ 2 := by nlinarith
    have h4 : t ^ 4 < (2243996 / 10000000 : ℝ) ^ 4 := by nlinarith
    have h6 : t ^ 6 < (2243996 / 10000000 : ℝ) ^ 6 := by nlinarith
    nlinarith
  linarith

private lemma heptagonDiam_lt_tight :
    (1 : ℝ) / (2 * Real.sin (Real.pi / 14)) < 224699 / 100000 := by
  have hs := sin_pi_div_14_pos
  have hgt := sin_pi_div_14_gt
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma heptagonDiam_lt : (1 : ℝ) / (2 * Real.sin (Real.pi / 14)) < 2247 / 1000 :=
  lt_trans heptagonDiam_lt_tight (by norm_num)

private lemma heptagonDiam_sq_lt :
    ((1 : ℝ) / (2 * Real.sin (Real.pi / 14))) ^ 2 < 5049 / 1000 := by
  have h1 := heptagonDiam_lt_tight
  have hs := sin_pi_div_14_pos
  have hpos : (0 : ℝ) < 1 / (2 * Real.sin (Real.pi / 14)) := by positivity
  nlinarith

private lemma reinhardt_m6_cap_lt :
    12 * ((1 : ℝ) / (2 * Real.sin (Real.pi / 14))) * Real.sin (Real.pi / 12) < 6979 / 1000 := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have ht := sin_le_taylor5 (by positivity : (0 : ℝ) ≤ Real.pi / 12)
  set t : ℝ := Real.pi / 12 with ht_def
  have ht_pos : 0 < t := by positivity
  have ht_lo : (261799 / 1000000 : ℝ) < t := by rw [ht_def]; linarith
  have ht_hi : t < (2618 / 10000 : ℝ) := by rw [ht_def]; linarith
  have h3 : (261799 / 1000000 : ℝ) ^ 3 < t ^ 3 := by
    have h2 : (261799 / 1000000 : ℝ) ^ 2 < t ^ 2 := by nlinarith
    nlinarith
  have h5 : t ^ 5 < (2618 / 10000 : ℝ) ^ 5 := by
    have h2 : t ^ 2 < (2618 / 10000 : ℝ) ^ 2 := by nlinarith
    have h4 : t ^ 4 < (2618 / 10000 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hsin12 : Real.sin (Real.pi / 12) < 25882 / 100000 := by linarith
  have hD8 := heptagonDiam_lt
  have hsin12_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hD8_pos : 0 < (1 : ℝ) / (2 * Real.sin (Real.pi / 14)) := by
    have := sin_pi_div_14_pos; positivity
  nlinarith

private lemma reinhardt_m5_cap_lt :
    10 * ((1 : ℝ) / (2 * Real.sin (Real.pi / 14))) * Real.sin (Real.pi / 10) < 6944 / 1000 := by
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have ht := sin_le_taylor5 (by positivity : (0 : ℝ) ≤ Real.pi / 10)
  set t : ℝ := Real.pi / 10 with ht_def
  have ht_pos : 0 < t := by positivity
  have ht_lo : (314159 / 1000000 : ℝ) < t := by rw [ht_def]; linarith
  have ht_hi : t < (31416 / 100000 : ℝ) := by rw [ht_def]; linarith
  have h3 : (314159 / 1000000 : ℝ) ^ 3 < t ^ 3 := by
    have h2 : (314159 / 1000000 : ℝ) ^ 2 < t ^ 2 := by nlinarith
    nlinarith
  have h5 : t ^ 5 < (31416 / 100000 : ℝ) ^ 5 := by
    have h2 : t ^ 2 < (31416 / 100000 : ℝ) ^ 2 := by nlinarith
    have h4 : t ^ 4 < (31416 / 100000 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hsin10 : Real.sin (Real.pi / 10) < 30902 / 100000 := by linarith
  have hD8 := heptagonDiam_lt
  have hsin10_pos : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hD8_pos : 0 < (1 : ℝ) / (2 * Real.sin (Real.pi / 14)) := by
    have := sin_pi_div_14_pos; positivity
  nlinarith

/-! ### 2. Extreme Points `extremePts A` and Finite Convex-Hull Helpers -/

/-- Membership in `convexHull ℝ (S : Set Plane)` as an explicit weighted sum. -/
private lemma mem_convexHull_finset_iff {S : Finset Plane} {p : Plane} :
    p ∈ convexHull ℝ (S : Set Plane) ↔
      ∃ w : Plane → ℝ, (∀ x ∈ S, 0 ≤ w x) ∧ ∑ x ∈ S, w x = 1 ∧ ∑ x ∈ S, w x • x = p := by
  rw [Finset.convexHull_eq]
  simp only [Set.mem_ofPred_eq, Finset.centerMass, id_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hcm⟩
    refine ⟨w, hw0, hw1, ?_⟩
    simpa [hw1] using hcm
  · rintro ⟨w, hw0, hw1, hsum⟩
    refine ⟨w, hw0, hw1, ?_⟩
    simpa [hw1] using hsum

/-- The strictly extreme points of a finite planar set `A`. -/
private noncomputable def extremePts (A : Finset Plane) : Finset Plane := by
  classical
  exact A.filter (fun v => v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane))

private lemma extremePts_subset (A : Finset Plane) : extremePts A ⊆ A := by
  classical
  exact Finset.filter_subset _ _

private lemma notMem_convexHull_erase_of_mem_extremePts {A : Finset Plane} {v : Plane}
    (hv : v ∈ extremePts A) :
    v ∉ convexHull ℝ (((extremePts A).erase v : Finset Plane) : Set Plane) := by
  classical
  have hv' : v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane) :=
    (Finset.mem_filter.1 hv).2
  intro hmem
  apply hv'
  refine convexHull_mono ?_ hmem
  exact Finset.coe_subset.2 (Finset.erase_subset_erase v (extremePts_subset A))

private lemma convexHull_erase_eq {S : Finset Plane} {v : Plane}
    (hv : v ∈ convexHull ℝ ((S.erase v : Finset Plane) : Set Plane)) :
    convexHull ℝ ((S.erase v : Finset Plane) : Set Plane) = convexHull ℝ (S : Set Plane) := by
  classical
  apply Set.Subset.antisymm
  · exact convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset v S))
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    rw [Finset.mem_coe] at hx
    by_cases hxv : x = v
    · subst hxv; exact hv
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxv, hx⟩))

/-- If `conv A = conv S`, `v ∈ S`, and `v ∈ conv (A.erase v)`, then `v ∈ conv (S.erase v)`. -/
private lemma mem_convexHull_erase_of_eq {A S : Finset Plane} {v : Plane}
    (heq : convexHull ℝ (A : Set Plane) = convexHull ℝ (S : Set Plane))
    (hvS : v ∈ S)
    (hvA : v ∈ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane)) :
    v ∈ convexHull ℝ ((S.erase v : Finset Plane) : Set Plane) := by
  classical
  obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_finset_iff.1 hvA
  have hmemS : ∀ a ∈ A.erase v, ∃ u : Plane → ℝ,
      (∀ s ∈ S, 0 ≤ u s) ∧ ∑ s ∈ S, u s = 1 ∧ ∑ s ∈ S, u s • s = a := by
    intro a ha
    have haA : a ∈ (A : Set Plane) := Finset.mem_coe.2 (Finset.mem_of_mem_erase ha)
    have haS : a ∈ convexHull ℝ (S : Set Plane) := heq ▸ subset_convexHull ℝ _ haA
    exact mem_convexHull_finset_iff.1 haS
  choose u hu0 hu1 husum using hmemS
  let u' : Plane → Plane → ℝ := fun a s => if ha : a ∈ A.erase v then u a ha s else 0
  have hu'0 : ∀ a ∈ A.erase v, ∀ s ∈ S, 0 ≤ u' a s := fun a ha s hs => by
    simp only [u', ha, ↓reduceDIte]; exact hu0 a ha s hs
  have hu'1 : ∀ a ∈ A.erase v, ∑ s ∈ S, u' a s = 1 := fun a ha => by
    simp only [u', ha, ↓reduceDIte]; exact hu1 a ha
  have hu'sum : ∀ a ∈ A.erase v, ∑ s ∈ S, u' a s • s = a := fun a ha => by
    simp only [u', ha, ↓reduceDIte]; exact husum a ha
  have hu'v_lt : ∀ a ∈ A.erase v, u' a v < 1 := by
    intro a ha
    have hle : u' a v ≤ 1 := by
      have := Finset.single_le_sum (fun s hs => hu'0 a ha s hs) hvS
      linarith [hu'1 a ha]
    refine lt_of_le_of_ne hle ?_
    intro h1
    have hzero : ∀ s ∈ S.erase v, u' a s = 0 := by
      have htot : ∑ s ∈ S.erase v, u' a s = 0 := by
        have := Finset.add_sum_erase S (fun s => u' a s) hvS
        linarith [hu'1 a ha]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun s hs =>
        hu'0 a ha s (Finset.mem_of_mem_erase hs))).1 htot
    have hav : a = v := by
      rw [← hu'sum a ha, ← Finset.add_sum_erase S (fun s => u' a s • s) hvS]
      have hrest : ∑ s ∈ S.erase v, u' a s • s = 0 :=
        Finset.sum_eq_zero (fun s hs => by rw [hzero s hs, zero_smul])
      rw [hrest, add_zero, h1, one_smul]
    exact (Finset.ne_of_mem_erase ha) hav
  let c : Plane → ℝ := fun s => ∑ a ∈ A.erase v, w a * u' a s
  have hc0 : ∀ s ∈ S, 0 ≤ c s := fun s hs =>
    Finset.sum_nonneg (fun a ha => mul_nonneg (hw0 a ha) (hu'0 a ha s hs))
  have hc1 : ∑ s ∈ S, c s = 1 := by
    simp only [c]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A.erase v, ∑ s ∈ S, w a * u' a s
        = ∑ a ∈ A.erase v, w a * ∑ s ∈ S, u' a s :=
          Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ a ∈ A.erase v, w a :=
          Finset.sum_congr rfl (fun a ha => by rw [hu'1 a ha, mul_one])
      _ = 1 := hw1
  have hcsum : ∑ s ∈ S, c s • s = v := by
    simp only [c, Finset.sum_smul]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A.erase v, ∑ s ∈ S, (w a * u' a s) • s
        = ∑ a ∈ A.erase v, w a • ∑ s ∈ S, u' a s • s := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun s _ => mul_smul _ _ _)
      _ = ∑ a ∈ A.erase v, w a • a :=
          Finset.sum_congr rfl (fun a ha => by rw [hu'sum a ha])
      _ = v := hwp
  have hcv_lt : c v < 1 := by
    have hne : ∃ a ∈ A.erase v, 0 < w a := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a ∈ A.erase v, w a = 0 :=
        Finset.sum_eq_zero (fun a ha => le_antisymm (hall a ha) (hw0 a ha))
      linarith
    obtain ⟨a₀, ha₀, hwa₀⟩ := hne
    have hstrict : ∑ a ∈ A.erase v, w a * u' a v < ∑ a ∈ A.erase v, w a := by
      refine Finset.sum_lt_sum (fun a ha => ?_) ⟨a₀, ha₀, ?_⟩
      · nlinarith [hw0 a ha, hu'v_lt a ha]
      · nlinarith [hu'v_lt a₀ ha₀]
    linarith
  have hden_pos : 0 < 1 - c v := sub_pos.2 hcv_lt
  rw [mem_convexHull_finset_iff]
  refine ⟨fun s => c s / (1 - c v), ?_, ?_, ?_⟩
  · intro s hs
    exact div_nonneg (hc0 s (Finset.mem_of_mem_erase hs)) hden_pos.le
  · rw [← Finset.sum_div]
    have hsub : ∑ s ∈ S.erase v, c s = 1 - c v := by
      have := Finset.add_sum_erase S c hvS
      linarith
    rw [hsub, div_self hden_pos.ne']
  · have hrest : ∑ s ∈ S.erase v, c s • s = (1 - c v) • v := by
      have hsplit := Finset.add_sum_erase S (fun s => c s • s) hvS
      rw [hcsum] at hsplit
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' hsplit
    calc ∑ s ∈ S.erase v, (c s / (1 - c v)) • s
        = (1 - c v)⁻¹ • ∑ s ∈ S.erase v, c s • s := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun s _ => by rw [div_eq_inv_mul, mul_smul])
      _ = (1 - c v)⁻¹ • ((1 - c v) • v) := by rw [hrest]
      _ = v := inv_smul_smul₀ hden_pos.ne' v

/-- Finite Krein–Milman theorem: `convexHull ℝ A = convexHull ℝ (extremePts A)`. -/
private lemma convexHull_extremePts (A : Finset Plane) :
    convexHull ℝ (A : Set Plane) = convexHull ℝ ((extremePts A : Finset Plane) : Set Plane) := by
  classical
  suffices h : ∀ (k : ℕ) (S : Finset Plane),
      extremePts A ⊆ S → S ⊆ A → convexHull ℝ (A : Set Plane) = convexHull ℝ (S : Set Plane) →
      (S \ extremePts A).card = k →
      convexHull ℝ (A : Set Plane) = convexHull ℝ ((extremePts A : Finset Plane) : Set Plane) by
    exact h (A \ extremePts A).card A (extremePts_subset A) (Finset.Subset.refl _) rfl rfl
  intro k
  induction k with
  | zero =>
    intro S hES _ heq h0
    have hSE : S ⊆ extremePts A := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0)
    rwa [Finset.Subset.antisymm hSE hES] at heq
  | succ k ih =>
    intro S hES hSA heq hcard
    have hne : (S \ extremePts A).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := hne
    have hvS : v ∈ S := (Finset.mem_sdiff.1 hv).1
    have hvE : v ∉ extremePts A := (Finset.mem_sdiff.1 hv).2
    have hvA : v ∈ A := hSA hvS
    have hv_inA : v ∈ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane) := by
      by_contra hnot
      exact hvE (Finset.mem_filter.2 ⟨hvA, hnot⟩)
    have hv_inS : v ∈ convexHull ℝ ((S.erase v : Finset Plane) : Set Plane) :=
      mem_convexHull_erase_of_eq heq hvS hv_inA
    have heq' : convexHull ℝ (A : Set Plane) = convexHull ℝ ((S.erase v : Finset Plane) : Set Plane) :=
      heq.trans (convexHull_erase_eq hv_inS).symm
    have hES' : extremePts A ⊆ S.erase v := by
      intro x hx
      refine Finset.mem_erase.2 ⟨fun hxv => hvE (hxv ▸ hx), hES hx⟩
    have hSA' : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
    have hsdiff : (S.erase v) \ extremePts A = (S \ extremePts A).erase v := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hcard' : ((S.erase v) \ extremePts A).card = k := by
      rw [hsdiff, Finset.card_erase_of_mem hv, hcard]; omega
    exact ih (S.erase v) hES' hSA' heq' hcard'

/-- Supporting linear-functional extraction from `p ∈ convexHull ℝ S`. -/
private lemma exists_mem_le_linear {S : Finset Plane} {p : Plane}
    (hp : p ∈ convexHull ℝ (S : Set Plane)) (f : Plane →ₗ[ℝ] ℝ) :
    ∃ v ∈ S, f p ≤ f v := by
  classical
  obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_finset_iff.1 hp
  have hSne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty] at hw1
    linarith
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S f hSne
  refine ⟨v, hvS, ?_⟩
  rw [← hwp, map_sum]
  calc ∑ x ∈ S, f (w x • x)
      = ∑ x ∈ S, w x * f x := Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul])
    _ ≤ ∑ x ∈ S, w x * f v := Finset.sum_le_sum (fun x hx =>
        mul_le_mul_of_nonneg_left (hvmax x hx) (hw0 x hx))
    _ = (∑ x ∈ S, w x) * f v := (Finset.sum_mul _ _ _).symm
    _ = f v := by rw [hw1, one_mul]

/-- Lower bound on a linear functional at `p ∈ convexHull ℝ S`. -/
private lemma sum_nonneg_of_mem_convexHull {S : Finset Plane} {p : Plane}
    (hp : p ∈ convexHull ℝ (S : Set Plane)) (f : Plane →ₗ[ℝ] ℝ) {c : ℝ}
    (h : ∀ v ∈ S, c ≤ f v) : c ≤ f p := by
  obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_finset_iff.1 hp
  rw [← hwp, map_sum]
  calc c = (∑ x ∈ S, w x) * c := by rw [hw1, one_mul]
    _ = ∑ x ∈ S, w x * c := Finset.sum_mul _ _ _
    _ ≤ ∑ x ∈ S, w x * f x := Finset.sum_le_sum (fun x hx =>
        mul_le_mul_of_nonneg_left (h x hx) (hw0 x hx))
    _ = ∑ x ∈ S, f (w x • x) := Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul])

/-! ### 3. Integral-Free `2m`-Arc Reinhardt Perimeter Bound & `CyclicPoly` -/

private def cyclicNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

private def cyclicPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma cyclicNext_cyclicPrev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cyclicNext hm (cyclicPrev hm i) = i := by
  apply Fin.ext
  simp only [cyclicNext, cyclicPrev]
  by_cases hi : i.1 = 0
  · have h1 : (0 + m - 1) % m = m - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hi, h1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
      have : i.1 + m - 1 = (i.1 - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

private lemma cyclicPrev_cyclicNext {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cyclicPrev hm (cyclicNext hm i) = i := by
  apply Fin.ext
  simp only [cyclicNext, cyclicPrev]
  by_cases hi : i.1 + 1 = m
  · rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.1 + 1 + m - 1 = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma cyclicNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cyclicNext (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cyclicNext] at hv
  by_cases hi : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have h2 : i.1 + 1 = m := by omega
    rw [h2, Nat.mod_self] at hv; omega

private lemma cyclicNext_bijective {m : ℕ} (hm : 0 < m) : Function.Bijective (cyclicNext hm) :=
  Function.bijective_iff_has_inverse.2
    ⟨cyclicPrev hm, cyclicPrev_cyclicNext hm, cyclicNext_cyclicPrev hm⟩

/-- A strictly extreme planar finite set `E` of cardinality `m ≥ 3`, ordered cyclically
counterclockwise around its centroid, together with its supporting half-plane property and
integral-free `2m`-arc Reinhardt perimeter bound. -/
private structure CyclicPoly (E : Finset Plane) (m : ℕ) where
  hm : 3 ≤ m
  v : Fin m → Plane
  v_mem : ∀ i, v i ∈ E
  v_inj : Function.Injective v
  v_surj : ∀ x ∈ E, ∃ i, v i = x
  det_edge_pos : ∀ i : Fin m,
    0 < det2 (v (cyclicNext (by omega) i) - v i)
             (v (cyclicNext (by omega) (cyclicNext (by omega) i)) - v (cyclicNext (by omega) i))
  support_nonneg : ∀ i : Fin m, ∀ p ∈ convexHull ℝ (E : Set Plane),
    0 ≤ det2 (v (cyclicNext (by omega) i) - v i) (p - v i)
  perim_le : ∀ D : ℝ, 0 ≤ D → (∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) →
    ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) ≤
      2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ)))

/-- **Integral-Free Subdivision Telescoping Lemma.** -/
private lemma sum_subdivision_eq_perim {m N : ℕ} (hm : 3 ≤ m)
    (v : Fin m → Plane) (α : Fin (m + 1) → ℝ)
    (hα_strict : StrictMono α)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      v (cyclicNext (by omega) i) - v i =
        dist (v i) (v (cyclicNext (by omega) i)) • tVec (α i.castSucc))
    (γ : Fin (N + 1) → ℝ) (hγ_mono : Monotone γ)
    (hγ_contains : ∀ i : Fin (m + 1), ∃ k : Fin (N + 1), γ k = α i)
    (idx : Fin N → Fin m)
    (hidx : ∀ r : Fin N, γ r.castSucc < γ r.succ →
      α (idx r).castSucc ≤ γ r.castSucc ∧ γ r.succ ≤ α (idx r).succ) :
    ∑ r : Fin N, inner ℝ (v (cyclicNext (by omega) (idx r))) (tVec (γ r.castSucc) - tVec (γ r.succ)) =
      ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  choose k_of hk_of using hγ_contains
  have hfib : ∑ r : Fin N,
        inner ℝ (v (cyclicNext (by omega) (idx r))) (tVec (γ r.castSucc) - tVec (γ r.succ)) =
      ∑ i : Fin m, ∑ r ∈ Finset.univ.filter (fun r : Fin N => idx r = i),
        inner ℝ (v (cyclicNext (by omega) i)) (tVec (γ r.castSucc) - tVec (γ r.succ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r hr => ?_))
    rw [(Finset.mem_filter.1 hr).2]
  have hpiece : ∀ i : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin N => idx r = i),
        inner ℝ (v (cyclicNext (by omega) i)) (tVec (γ r.castSucc) - tVec (γ r.succ)) =
      inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.castSucc) - tVec (α i.succ)) := by
    intro i
    let a : Fin (N + 1) := k_of i.castSucc
    let b : Fin (N + 1) := k_of i.succ
    have ha : γ a = α i.castSucc := hk_of i.castSucc
    have hb : γ b = α i.succ := hk_of i.succ
    have hab : a.1 ≤ b.1 := by
      by_contra hlt
      push Not at hlt
      have hge := hγ_mono (show b ≤ a from le_of_lt hlt)
      have hαlt : α i.castSucc < α i.succ := hα_strict Fin.castSucc_lt_succ
      linarith
    have hiff : ∀ r : Fin N, γ r.castSucc < γ r.succ →
        (idx r = i ↔ a.1 ≤ r.1 ∧ r.1 < b.1) := by
      intro r hr
      constructor
      · intro hri
        have hbd := hidx r hr
        rw [hri] at hbd
        constructor
        · by_contra hlt; push Not at hlt
          have := hγ_mono (show r.succ ≤ a from Fin.mk_le_mk.2 (by omega))
          linarith
        · by_contra hge; push Not at hge
          have := hγ_mono (show b ≤ r.castSucc from Fin.mk_le_mk.2 (by omega))
          linarith
      · rintro ⟨h1, h2⟩
        have hbd := hidx r hr
        have hlo : α i.castSucc ≤ γ r.castSucc := by
          rw [← ha]; exact hγ_mono (Fin.mk_le_mk.2 h1)
        have hhi : γ r.succ ≤ α i.succ := by
          rw [← hb]; exact hγ_mono (Fin.mk_le_mk.2 (by omega))
        by_contra hne
        rcases lt_or_gt_of_ne (show (idx r).1 ≠ i.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · have := hα_strict.monotone (show (idx r).succ ≤ i.castSucc from Fin.mk_le_mk.2 (by omega))
          linarith
        · have := hα_strict.monotone (show i.succ ≤ (idx r).castSucc from Fin.mk_le_mk.2 (by omega))
          linarith
    have hswap : ∑ r ∈ Finset.univ.filter (fun r : Fin N => idx r = i),
          inner ℝ (v (cyclicNext (by omega) i)) (tVec (γ r.castSucc) - tVec (γ r.succ)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < b.1),
          inner ℝ (v (cyclicNext (by omega) i)) (tVec (γ r.castSucc) - tVec (γ r.succ)) := by
      refine Finset.sum_bij_ne_zero (fun r _ _ => r) ?_ ?_ ?_ ?_
      · intro r hr hnz
        have hlt : γ r.castSucc < γ r.succ := by
          rcases lt_or_eq_of_le (hγ_mono (Fin.castSucc_lt_succ (i := r)).le) with h | heq
          · exact h
          · exfalso; apply hnz; simp [heq]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff r hlt).1 (Finset.mem_filter.1 hr).2⟩
      · intro r₁ _ _ r₂ _ _ h; exact h
      · intro r hr hnz
        have hlt : γ r.castSucc < γ r.succ := by
          rcases lt_or_eq_of_le (hγ_mono (Fin.castSucc_lt_succ (i := r)).le) with h | heq
          · exact h
          · exfalso; apply hnz; simp [heq]
        exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff r hlt).2 (Finset.mem_filter.1 hr).2⟩,
          hnz, rfl⟩
      · intro _ _ _; rfl
    rw [hswap, ← inner_sum]
    congr 1
    have htele : ∀ d : ℕ, ∀ hbd : a.1 + d ≤ N,
        ∑ r ∈ Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < a.1 + d),
          (tVec (γ r.castSucc) - tVec (γ r.succ)) =
        tVec (γ a) - tVec (γ ⟨a.1 + d, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro hbd
        have hemp : Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < a.1 + 0) = ∅ := by
          ext r; simp
        rw [hemp, Finset.sum_empty]
        have heq : (⟨a.1 + 0, by omega⟩ : Fin (N + 1)) = a := Fin.ext (by simp)
        rw [heq, sub_self]
      | succ d ih =>
        intro hbd
        let rlast : Fin N := ⟨a.1 + d, by omega⟩
        have hsplit : Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < a.1 + (d + 1)) =
            insert rlast (Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < a.1 + d)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rlast]
          omega
        have hnot : rlast ∉ Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < a.1 + d) := by
          simp [rlast]
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        have h1 : rlast.castSucc = ⟨a.1 + d, by omega⟩ := Fin.ext rfl
        have h2 : rlast.succ = ⟨a.1 + (d + 1), by omega⟩ := Fin.ext rfl
        rw [h1, h2]
        abel
    have hba : a.1 + (b.1 - a.1) = b.1 := by omega
    have hres := htele (b.1 - a.1) (by omega)
    have hbfin : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (N + 1)) = b := Fin.ext hba
    have hfil : Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < b.1) =
        Finset.univ.filter (fun r : Fin N => a.1 ≤ r.1 ∧ r.1 < a.1 + (b.1 - a.1)) := by
      ext r; simp [hba]
    rw [hfil, hres, hbfin, ha, hb]
  rw [hfib]
  have hshift : ∑ i : Fin m, inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.succ)) =
      ∑ i : Fin m, inner ℝ (v i) (tVec (α i.castSucc)) := by
    refine Fintype.sum_equiv (Equiv.ofBijective (cyclicNext (by omega))
      (cyclicNext_bijective (by omega))) _ _ (fun i => ?_)
    simp only [Equiv.ofBijective_apply]
    congr 1
    by_cases hi : i.1 + 1 < m
    · have h1 : (cyclicNext (by omega) i).castSucc = i.succ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [h1]
    · have h1 : i.1 + 1 = m := by omega
      have h2 : cyclicNext (by omega) i = 0 := Fin.ext (by simp [cyclicNext, h1])
      have h3 : i.succ = Fin.last m := Fin.ext (by simp [h1])
      rw [h2, h3, hα_wrap, tVec_add_two_pi]; rfl
  calc ∑ i : Fin m, ∑ r ∈ Finset.univ.filter (fun r : Fin N => idx r = i),
          inner ℝ (v (cyclicNext (by omega) i)) (tVec (γ r.castSucc) - tVec (γ r.succ))
      = ∑ i : Fin m, inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.castSucc) - tVec (α i.succ)) :=
        Finset.sum_congr rfl (fun i _ => hpiece i)
    _ = ∑ i : Fin m, (inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.castSucc)) -
          inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.succ))) :=
        Finset.sum_congr rfl (fun i _ => inner_sub_right _ _ _)
    _ = (∑ i : Fin m, inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.castSucc))) -
          (∑ i : Fin m, inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.succ))) :=
        Finset.sum_sub_distrib _ _
    _ = (∑ i : Fin m, inner ℝ (v (cyclicNext (by omega) i)) (tVec (α i.castSucc))) -
          (∑ i : Fin m, inner ℝ (v i) (tVec (α i.castSucc))) := by rw [hshift]
    _ = ∑ i : Fin m, inner ℝ (v (cyclicNext (by omega) i) - v i) (tVec (α i.castSucc)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => (inner_sub_left _ _ _).symm)
    _ = ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [ht_edge i, inner_smul_left, real_inner_self_eq_norm_sq, norm_tVec]
        simp

/-- **Integral-Free `2m`-Arc Reinhardt Bound from Angle Sequence `α`.** -/
private lemma reinhardt_of_edge_angles {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → Plane) (α : Fin (m + 1) → ℝ)
    (hα_strict : StrictMono α)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      v (cyclicNext (by omega) i) - v i =
        dist (v i) (v (cyclicNext (by omega) i)) • tVec (α i.castSucc))
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ i j : Fin m, dist (v i) (v j) ≤ D) :
    ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) ≤
      2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ))) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have h2m_pos : 0 < 2 * m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  let wrap : ℝ → ℝ := fun x => if x < α 0 + Real.pi then x + Real.pi else x - Real.pi
  let raw : Fin (2 * m) → ℝ := fun j =>
    if h : j.1 < m then α ⟨j.1, by omega⟩ else wrap (α ⟨j.1 - m, by omega⟩)
  have hraw_ge : ∀ j : Fin (2 * m), α 0 ≤ raw j := by
    intro j
    simp only [raw]
    split_ifs with h
    · exact hα_strict.monotone (Fin.zero_le _)
    · simp only [wrap]
      split_ifs with hlt
      · linarith [hα_strict.monotone (Fin.zero_le ⟨j.1 - m, by omega⟩), Real.pi_pos]
      · linarith
  have hraw_lt : ∀ j : Fin (2 * m), raw j < α (Fin.last m) := by
    intro j
    simp only [raw]
    split_ifs with h
    · exact hα_strict (Fin.mk_lt_mk.2 (by omega))
    · simp only [wrap]
      split_ifs with hlt
      · linarith [hα_wrap]
      · have hlt2 : α ⟨j.1 - m, by omega⟩ < α (Fin.last m) :=
          hα_strict (Fin.mk_lt_mk.2 (by omega))
        linarith [Real.pi_pos]
  let σ := Tuple.sort raw
  let β : Fin (2 * m + 1) → ℝ := fun r =>
    if h : r.1 < 2 * m then raw (σ ⟨r.1, h⟩) else α (Fin.last m)
  have hβ_mono : Monotone β := by
    intro r₁ r₂ hr
    simp only [β]
    split_ifs with h1 h2
    · exact Tuple.monotone_sort raw (Fin.mk_le_mk.2 hr)
    · exact (hraw_lt _).le
    · omega
    · exact le_rfl
  have hβ_0 : β 0 = α 0 := by
    have hge : α 0 ≤ β 0 := by
      simp only [β, Fin.val_zero, h2m_pos, ↓reduceDIte]
      exact hraw_ge _
    have hle : β 0 ≤ α 0 := by
      let j0 : Fin (2 * m) := σ.symm 0
      have hj0 : β j0.castSucc = α 0 := by
        simp only [β, Fin.val_castSucc, j0.2, ↓reduceDIte]
        have hσ : σ j0 = 0 := σ.apply_symm_apply 0
        rw [hσ]
        simp only [raw, Fin.val_zero, show 0 < m by omega, ↓reduceDIte]
        rfl
      rw [← hj0]
      exact hβ_mono (Fin.zero_le _)
    exact le_antisymm hle hge
  have hβ_last : β (Fin.last (2 * m)) = α (Fin.last m) := by
    simp [β]
  have hβ_has_raw : ∀ j : Fin (2 * m), ∃ k : Fin (2 * m), β k.castSucc = raw j := by
    intro j
    refine ⟨σ.symm j, ?_⟩
    simp only [β, Fin.val_castSucc, (σ.symm j).2, ↓reduceDIte, σ.apply_symm_apply]
  have hβ_contains : ∀ i : Fin (m + 1), ∃ k : Fin (2 * m + 1), β k = α i := by
    intro i
    by_cases hi : i.1 < m
    · obtain ⟨k, hk⟩ := hβ_has_raw ⟨i.1, by omega⟩
      refine ⟨k.castSucc, ?_⟩
      rw [hk]; simp only [raw, hi, ↓reduceDIte]
    · have hil : i = Fin.last m := Fin.ext (by have := i.2; simp; omega)
      subst hil
      exact ⟨Fin.last (2 * m), hβ_last⟩
  obtain ⟨rπ, hrπ⟩ := hβ_has_raw ⟨m, by omega⟩
  have hrπ_eq : β rπ.castSucc = α 0 + Real.pi := by
    rw [hrπ]
    simp only [raw, show ¬ (m < m) by omega, ↓reduceDIte, Nat.sub_self, wrap]
    have hlt : α ⟨0, by omega⟩ < α 0 + Real.pi := by
      change α 0 < α 0 + Real.pi; linarith [Real.pi_pos]
    simp only [hlt, ↓reduceIte]; rfl
  have hrπ_pos : 0 < rπ.1 := by
    by_contra h0
    have hr0 : rπ.1 = 0 := by omega
    have h0eq : rπ.castSucc = 0 := Fin.ext (by simp [hr0])
    rw [h0eq, hβ_0] at hrπ_eq
    linarith [Real.pi_pos]
  have hgap_le_pi : ∀ r : Fin (2 * m), β r.succ - β r.castSucc ≤ Real.pi := by
    intro r
    by_contra hgt
    push Not at hgt
    have hlt1 : β r.castSucc < α 0 + Real.pi := by
      have hhi : β r.succ ≤ α 0 + 2 * Real.pi := by
        rw [← hα_wrap, ← hβ_last]; exact hβ_mono (Fin.le_last _)
      linarith
    have hlt2 : α 0 + Real.pi < β r.succ := by
      have hlo : α 0 ≤ β r.castSucc := by rw [← hβ_0]; exact hβ_mono (Fin.zero_le _)
      linarith
    rw [← hrπ_eq] at hlt1 hlt2
    have h1 : r.1 < rπ.1 := by
      by_contra hge; push Not at hge
      have := hβ_mono (show rπ.castSucc ≤ r.castSucc from Fin.mk_le_mk.2 hge); linarith
    have h2 : rπ.1 < r.1 + 1 := by
      by_contra hge; push Not at hge
      have := hβ_mono (show r.succ ≤ rπ.castSucc from Fin.mk_le_mk.2 hge); linarith
    omega
  -- Cyclic shift `β' : Fin (2 * m + 1) → ℝ` starting at `rπ` (angle `α 0 + π`).
  let β' : Fin (2 * m + 1) → ℝ := fun k =>
    if h : k.1 ≤ 2 * m - rπ.1 then β ⟨rπ.1 + k.1, by omega⟩ - Real.pi
    else β ⟨k.1 - (2 * m - rπ.1), by omega⟩ + Real.pi
  have hβ'_0 : β' 0 = α 0 := by
    simp only [β', Fin.val_zero, Nat.zero_le, ↓reduceDIte, add_zero]
    change β rπ.castSucc - Real.pi = α 0
    rw [hrπ_eq]; ring
  have hβ'_last : β' (Fin.last (2 * m)) = α (Fin.last m) := by
    have hnot : ¬ (2 * m ≤ 2 * m - rπ.1) := by have := rπ.2; omega
    simp only [β', Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨2 * m - (2 * m - rπ.1), by have := rπ.2; omega⟩ : Fin (2 * m + 1)) = rπ.castSucc :=
      Fin.ext (by have := rπ.2; simp; omega)
    rw [hidx, hrπ_eq, hα_wrap]; ring
  have hβ'_seam : β' ⟨2 * m - rπ.1, by omega⟩ = α 0 + Real.pi := by
    simp only [β', le_refl, ↓reduceDIte]
    have hlast : (⟨rπ.1 + (2 * m - rπ.1), by have := rπ.2; omega⟩ : Fin (2 * m + 1)) =
        Fin.last (2 * m) := Fin.ext (by have := rπ.2; simp only [Fin.val_last]; omega)
    rw [hlast, hβ_last, hα_wrap]; ring
  have hβ'_mono : Monotone β' := by
    intro k₁ k₂ hk
    have hk_val : k₁.1 ≤ k₂.1 := hk
    simp only [β']
    split_ifs with h1 h2
    · exact sub_le_sub_right (hβ_mono (Fin.mk_le_mk.2 (by omega))) _
    · have hleft : β ⟨rπ.1 + k₁.1, by omega⟩ - Real.pi ≤ α 0 + Real.pi := by
        have hle : β ⟨rπ.1 + k₁.1, by omega⟩ ≤ α (Fin.last m) := by
          rw [← hβ_last]; exact hβ_mono (Fin.le_last _)
        linarith [hα_wrap]
      have hright : α 0 + Real.pi ≤ β ⟨k₂.1 - (2 * m - rπ.1), by omega⟩ + Real.pi := by
        have hge : α 0 ≤ β ⟨k₂.1 - (2 * m - rπ.1), by omega⟩ := by
          rw [← hβ_0]; exact hβ_mono (Fin.zero_le _)
        linarith
      linarith
    · omega
    · have hmono := hβ_mono (show (⟨k₁.1 - (2 * m - rπ.1), by omega⟩ : Fin (2 * m + 1)) ≤
          ⟨k₂.1 - (2 * m - rπ.1), by omega⟩ from Fin.mk_le_mk.2 (by omega))
      linarith
  have hβ'_contains : ∀ i : Fin (m + 1), ∃ k : Fin (2 * m + 1), β' k = α i := by
    intro i
    by_cases hi : i.1 < m
    · obtain ⟨k0, hk0⟩ := hβ_has_raw ⟨i.1 + m, by omega⟩
      have hraw_eq : raw ⟨i.1 + m, by omega⟩ = wrap (α i) := by
        simp only [raw, show ¬ (i.1 + m < m) by omega, ↓reduceDIte]
        have hsub : (⟨i.1 + m - m, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
        rw [hsub]
      rw [hraw_eq] at hk0
      by_cases hlt : α i < α 0 + Real.pi
      · have hk0_eq : β k0.castSucc = α i + Real.pi := by simpa [wrap, hlt] using hk0
        by_cases hkr : rπ.1 ≤ k0.1
        · refine ⟨⟨k0.1 - rπ.1, by have := k0.2; omega⟩, ?_⟩
          simp only [β', show k0.1 - rπ.1 ≤ 2 * m - rπ.1 by have := k0.2; omega, ↓reduceDIte]
          have hfin : (⟨rπ.1 + (k0.1 - rπ.1), by have := k0.2; omega⟩ : Fin (2 * m + 1)) =
              k0.castSucc := Fin.ext (by simp; omega)
          rw [hfin, hk0_eq]; ring
        · have hge := hβ_mono (show k0.castSucc ≤ rπ.castSucc from Fin.mk_le_mk.2 (by omega))
          have hle : α 0 ≤ α i := hα_strict.monotone (Fin.zero_le i)
          have hai0 : α i = α 0 := by linarith [hk0_eq, hrπ_eq]
          exact ⟨0, hβ'_0.trans hai0.symm⟩
      · have hk0_eq : β k0.castSucc = α i - Real.pi := by simpa [wrap, hlt] using hk0
        have hlt_pi : α i - Real.pi < α 0 + Real.pi := by
          have := hα_strict (show i < Fin.last m from Fin.mk_lt_mk.2 hi)
          linarith [hα_wrap]
        have hkr : k0.1 < rπ.1 := by
          by_contra hge; push Not at hge
          have := hβ_mono (show rπ.castSucc ≤ k0.castSucc from Fin.mk_le_mk.2 hge)
          linarith [hk0_eq, hrπ_eq]
        by_cases hk0_zero : k0.1 = 0
        · have h0eq : k0.castSucc = 0 := Fin.ext (by simp [hk0_zero])
          rw [h0eq, hβ_0] at hk0_eq
          exact ⟨⟨2 * m - rπ.1, by omega⟩, by rw [hβ'_seam]; linarith⟩
        · refine ⟨⟨2 * m - rπ.1 + k0.1, by have := rπ.2; omega⟩, ?_⟩
          simp only [β', show ¬ (2 * m - rπ.1 + k0.1 ≤ 2 * m - rπ.1) by omega, ↓reduceDIte]
          have hfin : (⟨2 * m - rπ.1 + k0.1 - (2 * m - rπ.1), by have := k0.2; omega⟩ :
              Fin (2 * m + 1)) = k0.castSucc := Fin.ext (by simp)
          rw [hfin, hk0_eq]; ring
    · have hil : i = Fin.last m := Fin.ext (by have := i.2; simp; omega)
      subst hil
      exact ⟨Fin.last (2 * m), hβ'_last⟩
  have mk_idx : ∀ (γ : Fin (2 * m + 1) → ℝ), Monotone γ → γ 0 = α 0 →
      γ (Fin.last (2 * m)) = α (Fin.last m) →
      (∀ i : Fin (m + 1), ∃ k : Fin (2 * m + 1), γ k = α i) →
      ∃ idx : Fin (2 * m) → Fin m, ∀ r : Fin (2 * m), γ r.castSucc < γ r.succ →
        α (idx r).castSucc ≤ γ r.castSucc ∧ γ r.succ ≤ α (idx r).succ := by
    intro γ hγm hγ0 hγL hγc
    have hex : ∀ r : Fin (2 * m), ∃ i : Fin m, γ r.castSucc < γ r.succ →
        α i.castSucc ≤ γ r.castSucc ∧ γ r.succ ≤ α i.succ := by
      intro r
      by_cases hlt : γ r.castSucc < γ r.succ
      · let S := Finset.univ.filter (fun i : Fin m => α i.castSucc ≤ γ r.castSucc)
        have hSne : S.Nonempty := by
          refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          change α 0 ≤ γ r.castSucc
          rw [← hγ0]; exact hγm (Fin.zero_le _)
        obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun j : Fin m => j.1) hSne
        have hlo : α i.castSucc ≤ γ r.castSucc := (Finset.mem_filter.1 hiS).2
        have hhi : γ r.succ ≤ α i.succ := by
          have hstrict : γ r.castSucc < α i.succ := by
            by_cases hil : i.1 + 1 < m
            · by_contra hge; push Not at hge
              let j : Fin m := ⟨i.1 + 1, hil⟩
              have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
              have := himax j hjS
              simp [j] at this
            · have hlast : i.succ = Fin.last m := Fin.ext (by have := i.2; simp; omega)
              rw [hlast, ← hγL]
              exact lt_of_lt_of_le hlt (hγm (Fin.le_last _))
          obtain ⟨k, hk⟩ := hγc i.succ
          have hrk : r.1 < k.1 := by
            by_contra hge; push Not at hge
            have := hγm (show k ≤ r.castSucc from Fin.mk_le_mk.2 hge)
            linarith
          rw [← hk]
          exact hγm (show r.succ ≤ k from Fin.mk_le_mk.2 (by omega))
        exact ⟨i, fun _ => ⟨hlo, hhi⟩⟩
      · exact ⟨0, fun h => (hlt h).elim⟩
    choose idx hidx using hex
    exact ⟨idx, hidx⟩
  obtain ⟨idx, hidx⟩ := mk_idx β hβ_mono hβ_0 hβ_last hβ_contains
  obtain ⟨idx', hidx'⟩ := mk_idx β' hβ'_mono hβ'_0 hβ'_last hβ'_contains
  have hS1 := sum_subdivision_eq_perim hm v α hα_strict hα_wrap ht_edge β hβ_mono
    hβ_contains idx hidx
  have hS2 := sum_subdivision_eq_perim hm v α hα_strict hα_wrap ht_edge β' hβ'_mono
    hβ'_contains idx' hidx'
  let rotFn : Fin (2 * m) → Fin (2 * m) := fun k => ⟨(rπ.1 + k.1) % (2 * m), Nat.mod_lt _ h2m_pos⟩
  let rotInv : Fin (2 * m) → Fin (2 * m) :=
    fun r => ⟨(r.1 + 2 * m - rπ.1) % (2 * m), Nat.mod_lt _ h2m_pos⟩
  have hrot_bij : Function.Bijective rotFn := by
    refine Function.bijective_iff_has_inverse.2 ⟨rotInv, ?_, ?_⟩
    · intro k; apply Fin.ext; simp only [rotFn, rotInv]
      have hk := k.2; have hr := rπ.2
      by_cases h : rπ.1 + k.1 < 2 * m
      · rw [Nat.mod_eq_of_lt h, show rπ.1 + k.1 + 2 * m - rπ.1 = k.1 + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have h1 : (rπ.1 + k.1) % (2 * m) = rπ.1 + k.1 - 2 * m := by
          have hsub : rπ.1 + k.1 = (rπ.1 + k.1 - 2 * m) + 2 * m := by omega
          have hlt : rπ.1 + k.1 - 2 * m < 2 * m := by omega
          calc (rπ.1 + k.1) % (2 * m)
              = ((rπ.1 + k.1 - 2 * m) + 2 * m) % (2 * m) := congrArg (· % (2 * m)) hsub
            _ = (rπ.1 + k.1 - 2 * m) % (2 * m) := Nat.add_mod_right _ _
            _ = rπ.1 + k.1 - 2 * m := Nat.mod_eq_of_lt hlt
        rw [h1, show rπ.1 + k.1 - 2 * m + 2 * m - rπ.1 = k.1 by omega, Nat.mod_eq_of_lt hk]
    · intro r; apply Fin.ext; simp only [rotFn, rotInv]
      have hrr := r.2; have hr := rπ.2
      by_cases h : rπ.1 ≤ r.1
      · have h1 : (r.1 + 2 * m - rπ.1) % (2 * m) = r.1 - rπ.1 := by
          have : r.1 + 2 * m - rπ.1 = (r.1 - rπ.1) + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show rπ.1 + (r.1 - rπ.1) = r.1 by omega, Nat.mod_eq_of_lt hrr]
      · have h1 : (r.1 + 2 * m - rπ.1) % (2 * m) = r.1 + 2 * m - rπ.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show rπ.1 + (r.1 + 2 * m - rπ.1) = r.1 + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hrr]
  let rot : Fin (2 * m) ≃ Fin (2 * m) := Equiv.ofBijective rotFn hrot_bij
  have hrot_val : ∀ k : Fin (2 * m), (rot k).1 = (rπ.1 + k.1) % (2 * m) := fun _ => rfl
  have ht_shift : ∀ k : Fin (2 * m),
      tVec (β' k.castSucc) - tVec (β' k.succ) =
        -(tVec (β (rot k).castSucc) - tVec (β (rot k).succ)) := by
    intro k
    have hk := k.2; have hr := rπ.2
    by_cases h1 : k.1 + 1 ≤ 2 * m - rπ.1
    · have h0 : k.1 ≤ 2 * m - rπ.1 := by omega
      have hrot_eq : (rot k).1 = rπ.1 + k.1 := by
        rw [hrot_val, Nat.mod_eq_of_lt (by omega)]
      have hβ1 : β' k.castSucc = β (rot k).castSucc - Real.pi := by
        simp only [β', Fin.val_castSucc, h0, ↓reduceDIte]
        congr 2; apply Fin.ext; simp [hrot_eq]
      have hβ2 : β' k.succ = β (rot k).succ - Real.pi := by
        simp only [β', Fin.val_succ, h1, ↓reduceDIte]
        congr 2; apply Fin.ext; simp [hrot_eq]; omega
      rw [hβ1, hβ2, tVec_sub_pi, tVec_sub_pi]; abel
    · by_cases h0 : k.1 = 2 * m - rπ.1
      · have hrot0 : rot k = 0 := Fin.ext (by
          rw [hrot_val, show rπ.1 + k.1 = 2 * m by omega, Nat.mod_self]; rfl)
        have hβ1 : β' k.castSucc = β (rot k).castSucc + Real.pi := by
          have hk' : k.castSucc = ⟨2 * m - rπ.1, by omega⟩ := Fin.ext (by simp [h0])
          have h0c : (rot k).castSucc = 0 := by rw [hrot0]; rfl
          rw [hk', hβ'_seam, h0c, hβ_0]
        have hβ2 : β' k.succ = β (rot k).succ + Real.pi := by
          simp only [β', Fin.val_succ, h1, ↓reduceDIte]
          congr 2; apply Fin.ext
          have hr0v : (rot k).1 = 0 := by rw [hrot0]; rfl
          change k.1 + 1 - (2 * m - rπ.1) = (rot k).1 + 1
          omega
        rw [hβ1, hβ2, tVec_add_pi, tVec_add_pi]; abel
      · have h0' : ¬ (k.1 ≤ 2 * m - rπ.1) := by omega
        have hrot_eq : (rot k).1 = k.1 - (2 * m - rπ.1) := by
          rw [hrot_val]
          have : rπ.1 + k.1 = (k.1 - (2 * m - rπ.1)) + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hβ1 : β' k.castSucc = β (rot k).castSucc + Real.pi := by
          simp only [β', Fin.val_castSucc, h0', ↓reduceDIte]
          congr 2; apply Fin.ext; simp [hrot_eq]
        have hβ2 : β' k.succ = β (rot k).succ + Real.pi := by
          simp only [β', Fin.val_succ, h1, ↓reduceDIte]
          congr 2; apply Fin.ext; simp [hrot_eq]; omega
        rw [hβ1, hβ2, tVec_add_pi, tVec_add_pi]; abel
  have hS2' : ∑ r : Fin (2 * m),
        inner ℝ (-v (cyclicNext (by omega) (idx' (rot.symm r))))
          (tVec (β r.castSucc) - tVec (β r.succ)) =
      ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) := by
    rw [← hS2]
    symm
    refine Fintype.sum_equiv rot _ _ (fun k => ?_)
    rw [rot.symm_apply_apply, ht_shift k, inner_neg_right, inner_neg_left]
  have h2P : 2 * ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) =
      ∑ r : Fin (2 * m),
        inner ℝ (v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r))))
          (tVec (β r.castSucc) - tVec (β r.succ)) := by
    calc 2 * ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i))
        = (∑ r : Fin (2 * m), inner ℝ (v (cyclicNext (by omega) (idx r)))
            (tVec (β r.castSucc) - tVec (β r.succ))) +
          (∑ r : Fin (2 * m), inner ℝ (-v (cyclicNext (by omega) (idx' (rot.symm r))))
            (tVec (β r.castSucc) - tVec (β r.succ))) := by
          rw [hS1, hS2']; ring
      _ = ∑ r : Fin (2 * m),
            inner ℝ (v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r))))
              (tVec (β r.castSucc) - tVec (β r.succ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← inner_add_left, ← sub_eq_add_neg]
  have hCS : ∑ r : Fin (2 * m),
        inner ℝ (v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r))))
          (tVec (β r.castSucc) - tVec (β r.succ)) ≤
      2 * D * ∑ r : Fin (2 * m), Real.sin ((β r.succ - β r.castSucc) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have h1 := real_inner_le_norm
      (v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r))))
      (tVec (β r.castSucc) - tVec (β r.succ))
    have h2 : ‖v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r)))‖ ≤ D := by
      rw [← dist_eq_norm]; exact hdiam _ _
    have hgap0 : β r.castSucc ≤ β r.succ := hβ_mono (Fin.castSucc_lt_succ (i := r)).le
    have hgap_pi : β r.succ - β r.castSucc ≤ Real.pi := hgap_le_pi r
    have h3 : ‖tVec (β r.castSucc) - tVec (β r.succ)‖ = 2 * Real.sin ((β r.succ - β r.castSucc) / 2) :=
      norm_tVec_sub hgap0 (by linarith [Real.pi_pos])
    have hsin0 : 0 ≤ Real.sin ((β r.succ - β r.castSucc) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    calc inner ℝ (v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r))))
            (tVec (β r.castSucc) - tVec (β r.succ))
        ≤ ‖v (cyclicNext (by omega) (idx r)) - v (cyclicNext (by omega) (idx' (rot.symm r)))‖ *
            ‖tVec (β r.castSucc) - tVec (β r.succ)‖ := h1
      _ ≤ D * (2 * Real.sin ((β r.succ - β r.castSucc) / 2)) := by
          rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * D * Real.sin ((β r.succ - β r.castSucc) / 2) := by ring
  have hsum_gaps : ∑ r : Fin (2 * m), (β r.succ - β r.castSucc) = 2 * Real.pi := by
    have hraw_tele : ∀ k : ℕ, ∀ hk : k ≤ 2 * m,
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => r.1 < k), (β r.succ - β r.castSucc) =
          β ⟨k, by omega⟩ - β 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let rl : Fin (2 * m) := ⟨k, by omega⟩
        have hsp : Finset.univ.filter (fun r : Fin (2 * m) => r.1 < k + 1) =
            insert rl (Finset.univ.filter (fun r : Fin (2 * m) => r.1 < k)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rl]; omega
        have hnot : rl ∉ Finset.univ.filter (fun r : Fin (2 * m) => r.1 < k) := by simp [rl]
        rw [hsp, Finset.sum_insert hnot, ih (by omega)]
        have h1 : rl.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
        have h2 : rl.succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
        rw [h1, h2]; ring
    have hall : Finset.univ.filter (fun r : Fin (2 * m) => r.1 < 2 * m) = Finset.univ := by
      ext r; simp
    rw [← hall, hraw_tele (2 * m) le_rfl]
    change β (Fin.last (2 * m)) - β 0 = 2 * Real.pi
    rw [hβ_last, hβ_0, hα_wrap]; ring
  have h2mR_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast h2m_pos
  have hjensen := concaveOn_sin_Icc.le_map_sum
    (t := (Finset.univ : Finset (Fin (2 * m))))
    (w := fun _ => (1 : ℝ) / ((2 * m : ℕ) : ℝ))
    (p := fun r => (β r.succ - β r.castSucc) / 2)
    (fun _ _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel h2mR_pos.ne')
    (fun r _ => ⟨by linarith [hβ_mono (Fin.castSucc_lt_succ (i := r)).le],
      by linarith [hgap_le_pi r, Real.pi_pos]⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have havg : (1 : ℝ) / ((2 * m : ℕ) : ℝ) * ∑ r : Fin (2 * m), (β r.succ - β r.castSucc) / 2 =
      Real.pi / (2 * (m : ℝ)) := by
    rw [← Finset.sum_div, hsum_gaps]
    push_cast
    have hmne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hmne]
  rw [havg] at hjensen
  have hsum_sin : ∑ r : Fin (2 * m), Real.sin ((β r.succ - β r.castSucc) / 2) ≤
      2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen h2mR_pos.le
    rw [← mul_assoc, mul_one_div_cancel h2mR_pos.ne', one_mul] at h1
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
  have hcomb : 2 * ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i)) ≤
      4 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ))) := by
    calc 2 * ∑ i : Fin m, dist (v i) (v (cyclicNext (by omega) i))
        ≤ 2 * D * ∑ r : Fin (2 * m), Real.sin ((β r.succ - β r.castSucc) / 2) := by linarith
      _ ≤ 2 * D * (2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_sin (by positivity)
      _ = 4 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ))) := by ring
  linarith

/-- Helper Step A of `exists_cyclicPoly`: cyclic angular ordering of an extreme set `E`
around its centroid `c`, with strictly positive ray-to-ray angles `Δφ ∈ (0, π)` and strictly
positive edge left turns `det2 (e_i) (e_{i+1}) > 0`. -/
private structure CyclicOrder (E : Finset Plane) (m : ℕ) where
  hm : 3 ≤ m
  c : Plane
  v : Fin m → Plane
  φ : Fin (m + 1) → ℝ
  v_mem : ∀ i, v i ∈ E
  v_inj : Function.Injective v
  v_surj : ∀ x ∈ E, ∃ i, v i = x
  ne_c : ∀ i, v i - c ≠ 0
  rel_vec : ∀ i : Fin m, v i - c = ‖v i - c‖ • uVec (φ i.castSucc)
  rel_next : ∀ i : Fin m, v (cyclicNext (by omega) i) - c =
    ‖v (cyclicNext (by omega) i) - c‖ • uVec (φ i.succ)
  φ_wrap : φ (Fin.last m) = φ 0 + 2 * Real.pi
  Δφ_pos : ∀ i : Fin m, 0 < φ i.succ - φ i.castSucc
  Δφ_lt_pi : ∀ i : Fin m, φ i.succ - φ i.castSucc < Real.pi
  det_ray_pos : ∀ i : Fin m, 0 < det2 (v i - c) (v (cyclicNext (by omega) i) - c)
  det_edge_pos : ∀ i : Fin m,
    0 < det2 (v (cyclicNext (by omega) i) - v i)
             (v (cyclicNext (by omega) (cyclicNext (by omega) i)) - v (cyclicNext (by omega) i))

private lemma exists_cyclicOrder {E : Finset Plane} {m : ℕ} (hm : 3 ≤ m) (hcard : E.card = m)
    (hext : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane)) :
    Nonempty (CyclicOrder E m) := by
  classical
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let c : Plane := ((m : ℝ)⁻¹) • ∑ x ∈ E, x
  have hsum_rel : ∑ x ∈ E, (x - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [c, smul_smul, mul_inv_cancel₀ hmR_pos.ne', one_smul, sub_self]
  have hno_comb_with_c : ∀ x ∈ E, ∀ (a : ℝ) (w : Plane → ℝ),
      0 ≤ a → (∀ y ∈ E.erase x, 0 ≤ w y) → a + ∑ y ∈ E.erase x, w y = 1 →
      a • c + ∑ y ∈ E.erase x, w y • y ≠ x := by
    intro x hx a w ha hw htot heq
    have hcoeff_lt : a / (m : ℝ) < 1 := by
      have ha1 : a ≤ 1 := by linarith [Finset.sum_nonneg hw]
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      rw [div_lt_one hmR_pos]; linarith
    have hden_pos : 0 < 1 - a / (m : ℝ) := sub_pos.2 hcoeff_lt
    have hac : a • c = (a / (m : ℝ)) • x + ∑ y ∈ E.erase x, (a / (m : ℝ)) • y := by
      simp only [c, smul_smul, Finset.smul_sum, div_eq_mul_inv]
      exact (Finset.add_sum_erase E (fun y => (a * (m : ℝ)⁻¹) • y) hx).symm
    rw [hac, add_assoc, ← Finset.sum_add_distrib] at heq
    have hsub : ∑ y ∈ E.erase x, (a / (m : ℝ) + w y) • y = (1 - a / (m : ℝ)) • x := by
      have h1 : (a / (m : ℝ)) • x + ∑ y ∈ E.erase x, (a / (m : ℝ) + w y) • y = x := by
        convert heq using 2
        refine Finset.sum_congr rfl (fun y _ => add_smul _ _ _)
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' h1
    apply hext x hx
    rw [mem_convexHull_finset_iff]
    refine ⟨fun y => (a / (m : ℝ) + w y) / (1 - a / (m : ℝ)), ?_, ?_, ?_⟩
    · intro y hy
      exact div_nonneg (add_nonneg (div_nonneg ha hmR_pos.le) (hw y hy)) hden_pos.le
    · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem hx, hcard, nsmul_eq_mul]
      have hnum : ((m - 1 : ℕ) : ℝ) * (a / (m : ℝ)) + ∑ y ∈ E.erase x, w y = 1 - a / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have : ((m : ℝ) - 1) * (a / (m : ℝ)) = a - a / (m : ℝ) := by
          field_simp [hmR_pos.ne']
        linarith
      rw [hnum, div_self hden_pos.ne']
    · calc ∑ y ∈ E.erase x, ((a / (m : ℝ) + w y) / (1 - a / (m : ℝ))) • y
          = (1 - a / (m : ℝ))⁻¹ • ∑ y ∈ E.erase x, (a / (m : ℝ) + w y) • y := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl (fun y _ => by rw [div_eq_inv_mul, mul_smul])
        _ = (1 - a / (m : ℝ))⁻¹ • ((1 - a / (m : ℝ)) • x) := by rw [hsub]
        _ = x := inv_smul_smul₀ hden_pos.ne' x
  have hne_c : ∀ x ∈ E, x - c ≠ 0 := by
    intro x hx h0
    have hxc : x = c := sub_eq_zero.1 h0
    exact hno_comb_with_c x hx 1 (fun _ => 0) zero_le_one (fun _ _ => le_rfl)
      (by simp) (by simp [hxc])
  have hnot_collinear : ∀ n : Plane, n ≠ 0 → ∃ x ∈ E, det2 n (x - c) ≠ 0 := by
    intro n hn
    by_contra hall
    push Not at hall
    have hpar : ∀ x ∈ E, x - c = (inner ℝ n (x - c) / ‖n‖ ^ 2) • n := by
      intro x hx
      have hd0 : det2 n (x - c) = 0 := hall x hx
      have hn2 : ‖n‖ ^ 2 ≠ 0 := by positivity
      apply plane_ext
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq, norm_sq_plane]
        simp only [det2, PiLp.sub_apply] at hd0
        rw [div_mul_eq_mul_div, eq_div_iff (by rw [← norm_sq_plane]; exact hn2)]
        linear_combination -n 1 * hd0
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_plane_eq, norm_sq_plane]
        simp only [det2, PiLp.sub_apply] at hd0
        rw [div_mul_eq_mul_div, eq_div_iff (by rw [← norm_sq_plane]; exact hn2)]
        linear_combination n 0 * hd0
    let f : Plane → ℝ := fun x => inner ℝ n (x - c) / ‖n‖ ^ 2
    have hSne : E.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x_min, hminE, hmin⟩ := Finset.exists_min_image E f hSne
    obtain ⟨x_max, hmaxE, hmax⟩ := Finset.exists_max_image E f hSne
    have hmid_ex : ∃ x ∈ E, x ≠ x_min ∧ x ≠ x_max := by
      have hsub : (E \ {x_min, x_max}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h1 : E ⊆ {x_min, x_max} := Finset.sdiff_eq_empty_iff_subset.1 hemp
        have h2 : E.card ≤ ({x_min, x_max} : Finset Plane).card := Finset.card_le_card h1
        have h3 : ({x_min, x_max} : Finset Plane).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨x, hx⟩ := hsub
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ⟨x, hx.1, hx.2.1, hx.2.2⟩
    obtain ⟨x_mid, hmidE, hne1, hne2⟩ := hmid_ex
    have hlt_mm : f x_min < f x_max := by
      refine lt_of_le_of_ne (hmin x_max hmaxE) (fun heq => ?_)
      have hxm : f x_mid = f x_min := le_antisymm (heq ▸ hmax x_mid hmidE) (hmin x_mid hmidE)
      have : x_mid - c = x_min - c := by
        rw [hpar x_mid hmidE, hpar x_min hminE]; exact congrArg (· • n) hxm
      exact hne1 (sub_left_inj.1 this)
    let t : ℝ := (f x_mid - f x_min) / (f x_max - f x_min)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hmin x_mid hmidE)) (sub_pos.2 hlt_mm).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.2 hlt_mm)).2 (sub_le_sub_right (hmax x_mid hmidE) _)
    have hmid_eq : (1 - t) • x_min + t • x_max = x_mid := by
      have hcomb : (1 - t) * f x_min + t * f x_max = f x_mid := by
        simp only [t]; field_simp [(sub_pos.2 hlt_mm).ne']; ring
      have hv : (1 - t) • (x_min - c) + t • (x_max - c) = x_mid - c := by
        rw [hpar x_min hminE, hpar x_max hmaxE, hpar x_mid hmidE, smul_smul, smul_smul,
          ← add_smul, hcomb]
      have hsimp : (1 - t) • (x_min - c) + t • (x_max - c) = ((1 - t) • x_min + t • x_max) - c := by
        rw [smul_sub, smul_sub]
        have : (1 - t) • c + t • c = c := by rw [← add_smul]; simp
        calc (1 - t) • x_min - (1 - t) • c + (t • x_max - t • c)
            = (1 - t) • x_min + t • x_max - ((1 - t) • c + t • c) := by abel
          _ = (1 - t) • x_min + t • x_max - c := by rw [this]
      rw [hsimp] at hv
      exact sub_left_inj.1 hv
    apply hext x_mid hmidE
    have hmin_er : x_min ∈ E.erase x_mid := Finset.mem_erase.2 ⟨hne1.symm, hminE⟩
    have hmax_er : x_max ∈ E.erase x_mid := Finset.mem_erase.2 ⟨hne2.symm, hmaxE⟩
    have hseg : x_mid ∈ segment ℝ x_min x_max := ⟨1 - t, t, sub_nonneg.2 ht1, ht0, by ring, hmid_eq⟩
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hmin_er))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hmax_er)) hseg
  have hangle_inj : Set.InjOn (fun x => angle2 (x - c)) (E : Set Plane) := by
    intro x hx y hy heq
    rw [Finset.mem_coe] at hx hy
    by_contra hxy
    have hkill : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → angle2 (a - c) = angle2 (b - c) →
        ‖a - c‖ ≤ ‖b - c‖ → False := by
      intro a ha b hb hab hang hle
      have hra : 0 < ‖a - c‖ := norm_pos_iff.2 (hne_c a ha)
      have hrb : 0 < ‖b - c‖ := norm_pos_iff.2 (hne_c b hb)
      let lam : ℝ := ‖a - c‖ / ‖b - c‖
      have hlam0 : 0 ≤ lam := div_nonneg hra.le hrb.le
      have hlam1 : lam ≤ 1 := (div_le_one hrb).2 hle
      have ha_eq : (1 - lam) • c + lam • b = a := by
        have hrel : a - c = lam • (b - c) := by
          rw [eq_norm_smul_uVec_angle2 (a - c), eq_norm_smul_uVec_angle2 (b - c), hang, smul_smul]
          congr 1; simp only [lam]; field_simp [hrb.ne']
        have : (1 - lam) • c + lam • b - c = lam • (b - c) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        exact sub_left_inj.1 (this.trans hrel.symm)
      have hber : b ∈ E.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
      refine hno_comb_with_c a ha (1 - lam) (fun z => if z = b then lam else 0)
        (sub_nonneg.2 hlam1) (fun z _ => by split_ifs <;> linarith) ?_ ?_
      · simp only [Finset.sum_ite_eq', hber, ↓reduceIte]; ring
      · rw [show ∑ y ∈ E.erase a, (if y = b then lam else (0 : ℝ)) • y = lam • b by
            rw [Finset.sum_eq_single b]
            · simp
            · intro z _ hzb; simp [hzb]
            · intro h; exact (h hber).elim]
        exact ha_eq
    rcases le_total ‖x - c‖ ‖y - c‖ with hle | hle
    · exact hkill x hx y hy hxy heq hle
    · exact hkill y hy x hx (Ne.symm hxy) heq.symm hle
  let e0 : Fin m ≃ {x // x ∈ E} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let rawV : Fin m → Plane := fun i => (e0 i).1
  let rawAng : Fin m → ℝ := fun i => angle2 (rawV i - c)
  let perm := Tuple.sort rawAng
  let v : Fin m → Plane := fun i => rawV (perm i)
  have hv_mem : ∀ i : Fin m, v i ∈ E := fun i => (e0 (perm i)).2
  have hv_inj : Function.Injective v := fun i j h =>
    perm.injective (e0.injective (Subtype.ext h))
  have hv_surj : ∀ x ∈ E, ∃ i : Fin m, v i = x := fun x hx =>
    ⟨perm.symm (e0.symm ⟨x, hx⟩), by simp [v, rawV]⟩
  let φ : Fin (m + 1) → ℝ := fun k =>
    if h : k.1 < m then angle2 (v ⟨k.1, h⟩ - c) else angle2 (v 0 - c) + 2 * Real.pi
  have hφ_lt_m : ∀ {i j : Fin m}, i < j → φ i.castSucc < φ j.castSucc := by
    intro i j hij
    have hle : φ i.castSucc ≤ φ j.castSucc := by
      simp only [φ, Fin.val_castSucc, i.2, j.2, ↓reduceDIte]
      exact Tuple.monotone_sort rawAng hij.le
    refine lt_of_le_of_ne hle (fun heq => ?_)
    simp only [φ, Fin.val_castSucc, i.2, j.2, ↓reduceDIte] at heq
    have hveq := hangle_inj (Finset.mem_coe.2 (hv_mem i)) (Finset.mem_coe.2 (hv_mem j)) heq
    exact hij.ne (hv_inj hveq)
  have hφ_strict : StrictMono φ := by
    intro a b hab
    by_cases hb : b.1 < m
    · have ha : a.1 < m := by omega
      exact hφ_lt_m (show (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ from hab)
    · have hbl : b = Fin.last m := Fin.ext (by have := b.2; simp; omega)
      subst hbl
      have ha : a.1 < m := by simpa [Fin.lt_def] using hab
      have hφa : φ a = angle2 (v ⟨a.1, ha⟩ - c) := by simp [φ, ha]
      have hφm : φ (Fin.last m) = angle2 (v 0 - c) + 2 * Real.pi := by simp [φ, Fin.val_last]
      rw [hφa, hφm]
      have h1 := angle2_mem_Ioc (v ⟨a.1, ha⟩ - c)
      have h2 := angle2_mem_Ioc (v 0 - c)
      linarith
  have hφ_wrap : φ (Fin.last m) = φ 0 + 2 * Real.pi := by
    simp [φ, hm_pos]
  have hΔφ_pos : ∀ i : Fin m, 0 < φ i.succ - φ i.castSucc := fun i =>
    sub_pos.2 (hφ_strict Fin.castSucc_lt_succ)
  have hΔφ_lt_pi : ∀ i : Fin m, φ i.succ - φ i.castSucc < Real.pi := by
    intro i
    by_contra hge
    push Not at hge
    let n : Plane := uVec (φ i.castSucc)
    have hdet_nonpos : ∀ k : Fin m, det2 n (v k - c) ≤ 0 := by
      intro k
      have hk_eq : v k - c = ‖v k - c‖ • uVec (φ k.castSucc) := by
        simpa [φ, k.2] using eq_norm_smul_uVec_angle2 (v k - c)
      rw [hk_eq, det2_smul_right, det2_uVec]
      have hsin_nonpos : Real.sin (φ k.castSucc - φ i.castSucc) ≤ 0 := by
        by_cases hki : k.1 ≤ i.1
        · by_cases hkeq : k = i
          · subst hkeq; simp
          · have hlt : k < i := Fin.mk_lt_mk.2 (by
              have : k.1 ≠ i.1 := fun h => hkeq (Fin.ext h); omega)
            have h1 : φ i.succ ≤ φ (Fin.last m) := hφ_strict.monotone (Fin.le_last _)
            have h2 : φ 0 ≤ φ k.castSucc := hφ_strict.monotone (Fin.zero_le _)
            have hdiff_pos : 0 < φ i.castSucc - φ k.castSucc := sub_pos.2 (hφ_lt_m hlt)
            have hdiff_le : φ i.castSucc - φ k.castSucc ≤ Real.pi := by linarith [hφ_wrap]
            rw [show φ k.castSucc - φ i.castSucc = -(φ i.castSucc - φ k.castSucc) by ring,
              Real.sin_neg]
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi hdiff_pos.le hdiff_le]
        · have h1 : φ i.succ ≤ φ k.castSucc := hφ_strict.monotone (Fin.mk_le_mk.2 (by omega))
          have h2 : φ k.castSucc < φ (Fin.last m) := hφ_strict (Fin.mk_lt_mk.2 k.2)
          have h3 : φ 0 ≤ φ i.castSucc := hφ_strict.monotone (Fin.zero_le _)
          rw [show φ k.castSucc - φ i.castSucc = (φ k.castSucc - φ i.castSucc - Real.pi) + Real.pi by ring,
            Real.sin_add_pi]
          have hsin_nn : 0 ≤ Real.sin (φ k.castSucc - φ i.castSucc - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ_wrap])
          linarith
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin_nonpos
    have hsum0 : ∑ k : Fin m, det2 n (v k - c) = 0 := by
      have himg : Finset.univ.image v = E := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ => hk ▸ hv_mem k, hv_surj x⟩
      calc ∑ k : Fin m, det2 n (v k - c)
          = ∑ x ∈ Finset.univ.image v, det2 n (x - c) :=
            (Finset.sum_image (f := fun x => det2 n (x - c)) (fun a _ b _ h => hv_inj h)).symm
        _ = ∑ x ∈ E, det2 n (x - c) := by rw [himg]
        _ = det2 n (∑ x ∈ E, (x - c)) := (det2_sum_right E n _).symm
        _ = 0 := by rw [hsum_rel, det2_zero_right]
    have hall0 : ∀ k : Fin m, det2 n (v k - c) = 0 := fun k => by
      have hneg : ∑ j : Fin m, (-det2 n (v j - c)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.2 (hdet_nonpos j))).1 hneg k
        (Finset.mem_univ k)
      linarith
    have hn_ne : n ≠ 0 := by
      intro h0
      have := norm_uVec (φ i.castSucc)
      change ‖n‖ = 1 at this
      rw [h0, norm_zero] at this; norm_num at this
    obtain ⟨x, hxE, hxn⟩ := hnot_collinear n hn_ne
    obtain ⟨k, rfl⟩ := hv_surj x hxE
    exact hxn (hall0 k)
  have hrel_vec : ∀ i : Fin m, v i - c = ‖v i - c‖ • uVec (φ i.castSucc) := fun i => by
    simpa [φ, i.2] using eq_norm_smul_uVec_angle2 (v i - c)
  have hrel_next : ∀ i : Fin m, v (cyclicNext hm_pos i) - c =
      ‖v (cyclicNext hm_pos i) - c‖ • uVec (φ i.succ) := by
    intro i
    by_cases hi : i.1 + 1 < m
    · have h1 : cyclicNext hm_pos i = ⟨i.1 + 1, hi⟩ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [h1]
      simpa [φ, hi] using eq_norm_smul_uVec_angle2 (v ⟨i.1 + 1, hi⟩ - c)
    · have h1 : i.1 + 1 = m := by have := i.2; omega
      have h2 : cyclicNext hm_pos i = 0 := Fin.ext (by simp [cyclicNext, h1])
      have h3 : i.succ = Fin.last m := Fin.ext (by simp [h1])
      rw [h2, h3, hφ_wrap, uVec_add_two_pi]
      simpa [φ, hm_pos] using eq_norm_smul_uVec_angle2 (v 0 - c)
  have hdet_ray_pos : ∀ i : Fin m, 0 < det2 (v i - c) (v (cyclicNext hm_pos i) - c) := by
    intro i
    rw [hrel_vec i, hrel_next i, det2_smul_left, det2_smul_right, det2_uVec]
    have hr1 : 0 < ‖v i - c‖ := norm_pos_iff.2 (hne_c (v i) (hv_mem i))
    have hr2 : 0 < ‖v (cyclicNext hm_pos i) - c‖ :=
      norm_pos_iff.2 (hne_c (v (cyclicNext hm_pos i)) (hv_mem _))
    have hsin : 0 < Real.sin (φ i.succ - φ i.castSucc) :=
      Real.sin_pos_of_pos_of_lt_pi (hΔφ_pos i) (hΔφ_lt_pi i)
    positivity
  have hdet_edge_pos : ∀ i : Fin m,
      0 < det2 (v (cyclicNext hm_pos i) - v i)
               (v (cyclicNext hm_pos (cyclicNext hm_pos i)) - v (cyclicNext hm_pos i)) := by
    intro i
    let i1 := cyclicNext hm_pos i
    let i2 := cyclicNext hm_pos i1
    let a := v i - c
    let b := v i1 - c
    let d := v i2 - c
    have hid : det2 (v i1 - v i) (v i2 - v i1) = det2 a b + det2 b d + det2 d a := by
      simp only [det2, PiLp.sub_apply, a, b, d]; ring
    rw [hid]
    have hab : 0 < det2 a b := hdet_ray_pos i
    have hbd : 0 < det2 b d := hdet_ray_pos i1
    set Δ : ℝ := (φ i.succ - φ i.castSucc) + (φ i1.succ - φ i1.castSucc) with hΔ_def
    have hΔ_pos : 0 < Δ := add_pos (hΔφ_pos i) (hΔφ_pos i1)
    have hΔ_lt : Δ < 2 * Real.pi := by linarith [hΔφ_lt_pi i, hΔφ_lt_pi i1]
    have hda_sin : det2 a d = ‖a‖ * ‖d‖ * Real.sin Δ := by
      have ha_eq : a = ‖a‖ • uVec (φ i.castSucc) := hrel_vec i
      have hd_eq : d = ‖d‖ • uVec (φ i.castSucc + Δ) := by
        have h1 : d = ‖d‖ • uVec (φ i1.succ) := hrel_next i1
        have hmod : uVec (φ i1.succ) = uVec (φ i.castSucc + Δ) := by
          by_cases hi : i.1 + 1 < m
          · have hi1 : i1.castSucc = i.succ := Fin.ext (by simp [i1, cyclicNext, Nat.mod_eq_of_lt hi])
            have heq : φ i.castSucc + Δ = φ i1.succ := by rw [hΔ_def, hi1]; ring
            rw [heq]
          · have h1m : i.1 + 1 = m := by have := i.2; omega
            have hi1 : i1 = 0 := Fin.ext (by simp [i1, cyclicNext, h1m])
            have his : i.succ = Fin.last m := Fin.ext (by simp [h1m])
            have heq : φ i.castSucc + Δ = φ i1.succ + 2 * Real.pi := by
              rw [hΔ_def, his, hφ_wrap, hi1]
              change φ i.castSucc + (φ 0 + 2 * Real.pi - φ i.castSucc + (φ (0 : Fin m).succ - φ 0)) =
                φ (0 : Fin m).succ + 2 * Real.pi
              ring
            rw [heq, uVec_add_two_pi]
        rw [← hmod]; exact h1
      calc det2 a d
          = det2 (‖a‖ • uVec (φ i.castSucc)) (‖d‖ • uVec (φ i.castSucc + Δ)) :=
            congrArg₂ det2 ha_eq hd_eq
        _ = ‖a‖ * (‖d‖ * Real.sin (φ i.castSucc + Δ - φ i.castSucc)) := by
            rw [det2_smul_left, det2_smul_right, det2_uVec]
        _ = ‖a‖ * ‖d‖ * Real.sin Δ := by rw [add_sub_cancel_left]; ring
    by_cases hΔpi : Real.pi ≤ Δ
    · have hda_nonneg : 0 ≤ det2 d a := by
        rw [det2_anticomm, hda_sin]
        have hsin : Real.sin Δ ≤ 0 := by
          rw [show Δ = (Δ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          have hsin_nn : 0 ≤ Real.sin (Δ - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          linarith
        nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg d)]
      linarith
    · push Not at hΔpi
      have had_pos : 0 < det2 a d := by
        rw [hda_sin]
        have hra : 0 < ‖a‖ := norm_pos_iff.2 (hne_c (v i) (hv_mem i))
        have hrd : 0 < ‖d‖ := norm_pos_iff.2 (hne_c (v i2) (hv_mem i2))
        have hsin : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔpi
        positivity
      by_contra hle
      push Not at hle
      have hcramer : det2 a d • b = det2 b d • a + det2 a b • d := by
        apply plane_ext
        · simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      let l_a := det2 b d / det2 a d
      let l_d := det2 a b / det2 a d
      let l_c := -(det2 a b + det2 b d + det2 d a) / det2 a d
      have hlc0 : 0 ≤ l_c := div_nonneg (by linarith) had_pos.le
      have hla0 : 0 ≤ l_a := div_nonneg hbd.le had_pos.le
      have hld0 : 0 ≤ l_d := div_nonneg hab.le had_pos.le
      have hsum1 : l_c + l_a + l_d = 1 := by
        simp only [l_c, l_a, l_d]
        have hanti : det2 d a = -det2 a d := det2_anticomm d a
        rw [hanti]; field_simp [had_pos.ne']; ring
      have hv_comb : l_c • c + l_a • v i + l_d • v i2 = v i1 := by
        have h1 : l_a • a + l_d • d = b := by
          have := congrArg ((det2 a d)⁻¹ • ·) hcramer
          simp only [smul_smul, inv_mul_cancel₀ had_pos.ne', one_smul, smul_add] at this
          simpa only [l_a, l_d, div_eq_inv_mul] using this.symm
        have h2 : l_c • c + l_a • v i + l_d • v i2 - c = l_a • a + l_d • d := by
          simp only [a, d, smul_sub]
          have hc_eq : (l_c + l_a + l_d) • c = c := by rw [hsum1, one_smul]
          calc l_c • c + l_a • v i + l_d • v i2 - c
              = l_c • c + l_a • v i + l_d • v i2 - (l_c + l_a + l_d) • c := by rw [hc_eq]
            _ = l_a • v i - l_a • c + (l_d • v i2 - l_d • c) := by
                rw [add_smul, add_smul]; abel
        exact sub_left_inj.1 (h2.trans h1)
      have hne_i_i1 : i ≠ i1 := (cyclicNext_ne_self (by omega) i).symm
      have hne_i2_i1 : i2 ≠ i1 := cyclicNext_ne_self (by omega) i1
      have hvi_er : v i ∈ E.erase (v i1) :=
        Finset.mem_erase.2 ⟨fun h => hne_i_i1 (hv_inj h), hv_mem i⟩
      have hvi2_er : v i2 ∈ E.erase (v i1) :=
        Finset.mem_erase.2 ⟨fun h => hne_i2_i1 (hv_inj h), hv_mem i2⟩
      let w : Plane → ℝ := fun z => (if z = v i then l_a else 0) + (if z = v i2 then l_d else 0)
      refine hno_comb_with_c (v i1) (hv_mem i1) l_c w hlc0
        (fun z _ => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)) ?_ ?_
      · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', hvi_er, hvi2_er, ↓reduceIte]
        linarith
      · have hws : ∑ y ∈ E.erase (v i1), w y • y = l_a • v i + l_d • v i2 := by
          simp only [w, add_smul, Finset.sum_add_distrib]
          have hs1 : ∑ y ∈ E.erase (v i1), (if y = v i then l_a else (0 : ℝ)) • y = l_a • v i := by
            rw [Finset.sum_eq_single (v i)]
            · simp
            · intro z _ hz; simp [hz]
            · intro h; exact (h hvi_er).elim
          have hs2 : ∑ y ∈ E.erase (v i1), (if y = v i2 then l_d else (0 : ℝ)) • y = l_d • v i2 := by
            rw [Finset.sum_eq_single (v i2)]
            · simp
            · intro z _ hz; simp [hz]
            · intro h; exact (h hvi2_er).elim
          rw [hs1, hs2]
        rw [hws, ← add_assoc]; exact hv_comb
  exact ⟨⟨hm, c, v, φ, hv_mem, hv_inj, hv_surj, fun i => hne_c (v i) (hv_mem i),
    hrel_vec, hrel_next, hφ_wrap, hΔφ_pos, hΔφ_lt_pi, hdet_ray_pos, hdet_edge_pos⟩⟩

/-- Helper Step B of `exists_cyclicPoly`: construct strictly increasing edge direction angles
`α : Fin (m + 1) → ℝ` with `α_m = α_0 + 2π` and `e_i = dist(v_i, v_{i+1}) • tVec (α_i)`. -/
private lemma exists_edge_angles {E : Finset Plane} {m : ℕ} (O : CyclicOrder E m) :
    ∃ α : Fin (m + 1) → ℝ,
      StrictMono α ∧
      α (Fin.last m) = α 0 + 2 * Real.pi ∧
      (∀ i : Fin m,
        O.v (cyclicNext (by have := O.hm; omega : 0 < m) i) - O.v i =
          dist (O.v i) (O.v (cyclicNext (by have := O.hm; omega : 0 < m) i)) • tVec (α i.castSucc)) := by
  have hm := O.hm
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let edge : Fin m → Plane := fun i => O.v (cyclicNext hm_pos i) - O.v i
  have hedge_pos : ∀ i : Fin m, 0 < ‖edge i‖ := fun i =>
    norm_pos_iff.2 (sub_ne_zero.2 (fun h => cyclicNext_ne_self (by omega) i (O.v_inj h)))
  have hdet_u_edge : ∀ i : Fin m, 0 < det2 (uVec (O.φ i.castSucc)) (edge i) := by
    intro i
    have hr : 0 < ‖O.v i - O.c‖ := norm_pos_iff.2 (O.ne_c i)
    have h2 : det2 (O.v i - O.c) (edge i) = det2 (O.v i - O.c) (O.v (cyclicNext hm_pos i) - O.c) := by
      have : edge i = (O.v (cyclicNext hm_pos i) - O.c) - (O.v i - O.c) := by simp [edge]
      rw [this, det2_sub_right, det2_self, sub_zero]
    have hpos : 0 < det2 (O.v i - O.c) (edge i) := h2.symm ▸ O.det_ray_pos i
    rw [O.rel_vec i, det2_smul_left] at hpos
    exact (mul_pos_iff_of_pos_left hr).1 hpos
  let ψ : Fin m → ℝ := fun i => Real.arccos (inner ℝ (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖)
  have hcos_bnd : ∀ i : Fin m,
      -1 < inner ℝ (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖ ∧
        inner ℝ (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖ < 1 := by
    intro i
    have hid := inner_sq_add_det2_sq (uVec (O.φ i.castSucc)) (edge i)
    rw [norm_uVec, one_pow, one_mul] at hid
    have hd_pos := hdet_u_edge i
    have he_pos := hedge_pos i
    have hsq_lt : (inner ℝ (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos he_pos)]
      nlinarith [sq_pos_of_pos hd_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  have hψ_mem : ∀ i : Fin m, 0 < ψ i ∧ ψ i < Real.pi := fun i =>
    ⟨Real.arccos_pos.2 (hcos_bnd i).2, Real.arccos_lt_pi.2 (hcos_bnd i).1⟩
  have hcos_ψ : ∀ i : Fin m, Real.cos (ψ i) = inner ℝ (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖ :=
    fun i => Real.cos_arccos (hcos_bnd i).1.le (hcos_bnd i).2.le
  have hsin_ψ : ∀ i : Fin m, Real.sin (ψ i) = det2 (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖ := by
    intro i
    have h1 := Real.sin_sq_add_cos_sq (ψ i)
    have h2 := inner_sq_add_det2_sq (uVec (O.φ i.castSucc)) (edge i)
    rw [norm_uVec, one_pow, one_mul] at h2
    rw [hcos_ψ i] at h1
    have he_pos := hedge_pos i
    have hd_pos := hdet_u_edge i
    have hsin_pos : 0 < Real.sin (ψ i) :=
      Real.sin_pos_of_pos_of_lt_pi (hψ_mem i).1 (hψ_mem i).2
    have hsq : Real.sin (ψ i) ^ 2 = (det2 (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖) ^ 2 := by
      have : (inner ℝ (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖) ^ 2 +
          (det2 (uVec (O.φ i.castSucc)) (edge i) / ‖edge i‖) ^ 2 = 1 := by
        field_simp [he_pos.ne']; linarith
      linarith
    nlinarith [div_pos hd_pos he_pos]
  let ψ_ext : Fin (m + 1) → ℝ := fun k => if h : k.1 < m then ψ ⟨k.1, h⟩ else ψ 0
  let α : Fin (m + 1) → ℝ := fun k => O.φ k + ψ_ext k - Real.pi / 2
  have hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi := by
    simp only [α, ψ_ext, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_zero, hm_pos,
      O.φ_wrap]
    have h0 : (⟨0, hm_pos⟩ : Fin m) = 0 := rfl
    rw [h0]; ring
  have ht_edge : ∀ i : Fin m,
      O.v (cyclicNext hm_pos i) - O.v i =
        dist (O.v i) (O.v (cyclicNext hm_pos i)) • tVec (α i.castSucc) := by
    intro i
    have he_pos := hedge_pos i
    have hdist : dist (O.v i) (O.v (cyclicNext hm_pos i)) = ‖edge i‖ := by
      rw [dist_comm, dist_eq_norm]
    rw [hdist]
    have hαi : α i.castSucc = O.φ i.castSucc + ψ i - Real.pi / 2 := by
      simp [α, ψ_ext, i.2]
    rw [hαi, tVec_sub_pi_div_two, uVec_add_eq, smul_add, smul_smul, smul_smul, hcos_ψ, hsin_ψ,
      mul_div_cancel₀ _ he_pos.ne', mul_div_cancel₀ _ he_pos.ne']
    exact plane_decomp_uVec_tVec (O.φ i.castSucc) (edge i)
  have hα_step : ∀ i : Fin m, 0 < α i.succ - α i.castSucc := by
    intro i
    have hdet_next : 0 < det2 (uVec (O.φ i.succ)) (edge i) := by
      have hr : 0 < ‖O.v (cyclicNext hm_pos i) - O.c‖ := norm_pos_iff.2 (O.ne_c _)
      have h2 : det2 (O.v (cyclicNext hm_pos i) - O.c) (edge i) =
          det2 (O.v i - O.c) (O.v (cyclicNext hm_pos i) - O.c) := by
        have : edge i = (O.v (cyclicNext hm_pos i) - O.c) - (O.v i - O.c) := by simp [edge]
        rw [this, det2_sub_right, det2_self, zero_sub, det2_anticomm, neg_neg]
      have hpos : 0 < det2 (O.v (cyclicNext hm_pos i) - O.c) (edge i) := h2.symm ▸ O.det_ray_pos i
      rw [O.rel_next i, det2_smul_left] at hpos
      exact (mul_pos_iff_of_pos_left hr).1 hpos
    have hsin_sub_pos : 0 < Real.sin (ψ i - (O.φ i.succ - O.φ i.castSucc)) := by
      have he_eq : edge i = ‖edge i‖ • uVec (O.φ i.castSucc + ψ i) := by
        have h1 := ht_edge i
        have hαi : α i.castSucc = O.φ i.castSucc + ψ i - Real.pi / 2 := by simp [α, ψ_ext, i.2]
        rw [hαi, tVec_sub_pi_div_two, dist_comm, dist_eq_norm] at h1
        exact h1
      have h2 := hdet_next
      rw [he_eq, det2_smul_right, det2_uVec] at h2
      have heq : O.φ i.castSucc + ψ i - O.φ i.succ = ψ i - (O.φ i.succ - O.φ i.castSucc) := by ring
      rw [heq] at h2
      exact (mul_pos_iff_of_pos_left (hedge_pos i)).1 h2
    have hsub_pos : 0 < ψ i - (O.φ i.succ - O.φ i.castSucc) := by
      by_contra hle; push Not at hle
      have hgt_neg : -Real.pi < ψ i - (O.φ i.succ - O.φ i.castSucc) := by
        linarith [(hψ_mem i).1, O.Δφ_lt_pi i]
      have hsin_nonpos : Real.sin (ψ i - (O.φ i.succ - O.φ i.castSucc)) ≤ 0 := by
        rw [show ψ i - (O.φ i.succ - O.φ i.castSucc) = -((O.φ i.succ - O.φ i.castSucc) - ψ i) by ring,
          Real.sin_neg]
        have hsin_nn : 0 ≤ Real.sin ((O.φ i.succ - O.φ i.castSucc) - ψ i) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      linarith
    have hsub_lt : ψ i - (O.φ i.succ - O.φ i.castSucc) < Real.pi := by
      linarith [(hψ_mem i).2, O.Δφ_pos i]
    have hψ_next : 0 < ψ_ext i.succ ∧ ψ_ext i.succ < Real.pi := by
      simp only [ψ_ext]
      split_ifs with h
      · exact hψ_mem ⟨i.1 + 1, h⟩
      · exact hψ_mem 0
    have hdiff_eq : α i.succ - α i.castSucc =
        ψ_ext i.succ - (ψ i - (O.φ i.succ - O.φ i.castSucc)) := by
      simp only [α, ψ_ext, Fin.val_castSucc, i.2, ↓reduceDIte]; ring
    have hdiff_gt_neg : -Real.pi < α i.succ - α i.castSucc := by linarith
    have hsin_pos : 0 < Real.sin (α i.succ - α i.castSucc) := by
      have h1 := O.det_edge_pos i
      have he1 := ht_edge i
      have he2 := ht_edge (cyclicNext hm_pos i)
      have ht_next : tVec (α (cyclicNext hm_pos i).castSucc) = tVec (α i.succ) := by
        by_cases hi : i.1 + 1 < m
        · have hidx : (cyclicNext hm_pos i).castSucc = i.succ := Fin.ext (by
            simp [cyclicNext, Nat.mod_eq_of_lt hi])
          rw [hidx]
        · have h1m : i.1 + 1 = m := by have := i.2; omega
          have hidx1 : cyclicNext hm_pos i = 0 := Fin.ext (by simp [cyclicNext, h1m])
          have hidx2 : i.succ = Fin.last m := Fin.ext (by simp [h1m])
          rw [hidx1, hidx2, hα_wrap, tVec_add_two_pi]; rfl
      rw [he1, he2, ht_next, det2_smul_left, det2_smul_right, det2_tVec] at h1
      have hd1 : 0 < dist (O.v i) (O.v (cyclicNext hm_pos i)) := by
        rw [dist_comm, dist_eq_norm]; exact hedge_pos i
      have hd2 : 0 < dist (O.v (cyclicNext hm_pos i))
          (O.v (cyclicNext hm_pos (cyclicNext hm_pos i))) := by
        rw [dist_comm, dist_eq_norm]; exact hedge_pos (cyclicNext hm_pos i)
      have hprod : 0 < dist (O.v i) (O.v (cyclicNext hm_pos i)) *
          dist (O.v (cyclicNext hm_pos i)) (O.v (cyclicNext hm_pos (cyclicNext hm_pos i))) :=
        mul_pos hd1 hd2
      nlinarith
    by_contra hle; push Not at hle
    have hsin_nonpos : Real.sin (α i.succ - α i.castSucc) ≤ 0 := by
      rw [show α i.succ - α i.castSucc = -(α i.castSucc - α i.succ) by ring, Real.sin_neg]
      have hsin_nn : 0 ≤ Real.sin (α i.castSucc - α i.succ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    linarith
  have hα_strict : StrictMono α := by
    let f : ℕ → ℝ := fun k => if h : k ≤ m then α ⟨k, by omega⟩ else α (Fin.last m) + (k : ℝ)
    have hf : StrictMono f := strictMono_nat_of_lt_succ (fun k => by
      by_cases hk : k < m
      · have h1 : k ≤ m := by omega
        have h2 : k + 1 ≤ m := by omega
        simp only [f, h1, h2, ↓reduceDIte]
        have hst := hα_step ⟨k, hk⟩
        exact sub_pos.1 hst
      · by_cases hk2 : k = m
        · rw [hk2]
          simp only [f, le_refl, ↓reduceDIte, show ¬ (m + 1 ≤ m) by omega]
          have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
          rw [this]
          have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          linarith
        · simp only [f, show ¬ (k ≤ m) by omega, show ¬ (k + 1 ≤ m) by omega, ↓reduceDIte]
          push_cast; linarith)
    intro a b hab
    have h1 := hf (show a.1 < b.1 from hab)
    have ha : a.1 ≤ m := by have := a.2; omega
    have hb : b.1 ≤ m := by have := b.2; omega
    simpa [f, ha, hb] using h1
  exact ⟨α, hα_strict, hα_wrap, ht_edge⟩

/-- Helper Step C of `exists_cyclicPoly`: prove `support_nonneg` from edge angles `α`. -/
private lemma support_nonneg_of_edge_angles {E : Finset Plane} {m : ℕ} (O : CyclicOrder E m)
    (α : Fin (m + 1) → ℝ) (hα_strict : StrictMono α)
    (hα_wrap : α (Fin.last m) = α 0 + 2 * Real.pi)
    (ht_edge : ∀ i : Fin m,
      O.v (cyclicNext (by have := O.hm; omega : 0 < m) i) - O.v i =
        dist (O.v i) (O.v (cyclicNext (by have := O.hm; omega : 0 < m) i)) • tVec (α i.castSucc)) :
    ∀ i : Fin m, ∀ p ∈ convexHull ℝ (E : Set Plane),
      0 ≤ det2 (O.v (cyclicNext (by have := O.hm; omega : 0 < m) i) - O.v i) (p - O.v i) := by
  have hm := O.hm
  have hm_pos : 0 < m := by omega
  let edge : Fin m → Plane := fun i => O.v (cyclicNext hm_pos i) - O.v i
  intro i p hp
  have hverts : ∀ k : Fin m, 0 ≤ det2 (edge i) (O.v k - O.v i) := by
    intro k
    let walk : ℕ → Fin m := fun s => ⟨(i.1 + s) % m, Nat.mod_lt _ hm_pos⟩
    have hwalk0 : walk 0 = i := Fin.ext (by simp [walk, Nat.mod_eq_of_lt i.2])
    have hwalk_step : ∀ s : ℕ, walk (s + 1) = cyclicNext hm_pos (walk s) := fun s => by
      apply Fin.ext; simp only [walk, cyclicNext]
      rw [← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
    have hwalk_m : walk m = i := Fin.ext (by
      simp [walk, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
    let r : ℕ := (k.1 + m - i.1) % m
    have hr_lt : r < m := Nat.mod_lt _ hm_pos
    have hwalk_r : walk r = k := by
      apply Fin.ext; simp only [walk, r]
      have hik_b := k.2; have hii_b := i.2
      by_cases hik : i.1 ≤ k.1
      · have h1 : (k.1 + m - i.1) % m = k.1 - i.1 := by
          have : k.1 + m - i.1 = (k.1 - i.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.1 + (k.1 - i.1) = k.1 by omega, Nat.mod_eq_of_lt hik_b]
      · have h1 : (k.1 + m - i.1) % m = k.1 + m - i.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show i.1 + (k.1 + m - i.1) = k.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hik_b]
    let αs : ℕ → ℝ := fun s =>
      if h : i.1 + s < m then α ⟨i.1 + s, by omega⟩
      else if h2 : i.1 + s - m ≤ m then α ⟨i.1 + s - m, by omega⟩ + 2 * Real.pi
      else 0
    have hαs_edge : ∀ s < m, det2 (edge i) (edge (walk s)) =
        ‖edge i‖ * ‖edge (walk s)‖ * Real.sin (αs s - α i.castSucc) := by
      intro s hs
      have hi_b := i.2
      have hdet : det2 (edge i) (edge (walk s)) =
          ‖edge i‖ * ‖edge (walk s)‖ * Real.sin (α (walk s).castSucc - α i.castSucc) := by
        calc det2 (edge i) (edge (walk s))
            = det2 (dist (O.v i) (O.v (cyclicNext hm_pos i)) • tVec (α i.castSucc))
                (dist (O.v (walk s)) (O.v (cyclicNext hm_pos (walk s))) • tVec (α (walk s).castSucc)) :=
              congrArg₂ det2 (ht_edge i) (ht_edge (walk s))
          _ = dist (O.v i) (O.v (cyclicNext hm_pos i)) *
                (dist (O.v (walk s)) (O.v (cyclicNext hm_pos (walk s))) *
                  Real.sin (α (walk s).castSucc - α i.castSucc)) := by
              rw [det2_smul_left, det2_smul_right, det2_tVec]
          _ = ‖edge i‖ * ‖edge (walk s)‖ * Real.sin (α (walk s).castSucc - α i.castSucc) := by
              simp only [edge, dist_eq_norm]
              rw [norm_sub_rev (O.v i), norm_sub_rev (O.v (walk s))]; ring
      rw [hdet]
      congr 1
      by_cases h1 : i.1 + s < m
      · have hw : (walk s).castSucc = ⟨i.1 + s, by omega⟩ := Fin.ext (by
          simp [walk, Nat.mod_eq_of_lt h1])
        simp only [αs, h1, ↓reduceDIte, hw]
      · have h2 : i.1 + s - m ≤ m := by omega
        have hw : (walk s).castSucc = ⟨i.1 + s - m, by omega⟩ := Fin.ext (by
          simp only [walk, Fin.val_castSucc]
          have hsub : i.1 + s = (i.1 + s - m) + m := by omega
          have hlt : i.1 + s - m < m := by omega
          calc (i.1 + s) % m
              = ((i.1 + s - m) + m) % m := congrArg (· % m) hsub
            _ = (i.1 + s - m) % m := Nat.add_mod_right _ _
            _ = i.1 + s - m := Nat.mod_eq_of_lt hlt)
        simp only [αs, h1, h2, ↓reduceDIte, hw]
        rw [show α ⟨i.1 + s - m, by omega⟩ + 2 * Real.pi - α i.castSucc =
          (α ⟨i.1 + s - m, by omega⟩ - α i.castSucc) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
    have hαs_mono : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ ≤ m → αs s₁ ≤ αs s₂ := by
      intro s₁ s₂ h12 hm2
      have hi_b := i.2
      have hb1 : i.1 + s₁ - m ≤ m := by omega
      have hb2 : i.1 + s₂ - m ≤ m := by omega
      simp only [αs, hb1, hb2, ↓reduceDIte]
      split_ifs with h1 h2
      · exact hα_strict.monotone (Fin.mk_le_mk.2 (by omega))
      · have ha : α ⟨i.1 + s₁, by omega⟩ ≤ α (Fin.last m) := hα_strict.monotone (Fin.le_last _)
        have hb : α 0 ≤ α ⟨i.1 + s₂ - m, by omega⟩ := hα_strict.monotone (Fin.zero_le _)
        linarith [hα_wrap]
      · omega
      · have hle := hα_strict.monotone (show (⟨i.1 + s₁ - m, by omega⟩ : Fin (m + 1)) ≤
            ⟨i.1 + s₂ - m, by omega⟩ from Fin.mk_le_mk.2 (by omega))
        linarith
    have hαs_0 : αs 0 = α i.castSucc := by
      simp only [αs, add_zero, i.2, ↓reduceDIte]; rfl
    have hαs_m : αs m = α i.castSucc + 2 * Real.pi := by
      have hi_b := i.2
      have h2 : i.1 + m - m ≤ m := by omega
      simp only [αs, show ¬ (i.1 + m < m) by omega, h2, ↓reduceDIte]
      have : (⟨i.1 + m - m, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp)
      rw [this]
    have hwalk_sum : ∀ n : ℕ, O.v (walk n) - O.v i = ∑ s ∈ Finset.range n, edge (walk s) := by
      intro n
      induction n with
      | zero => simp [hwalk0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, hwalk_step n]
        simp only [edge]; abel
    by_cases hle_pi : αs r - α i.castSucc ≤ Real.pi
    · rw [← hwalk_r, hwalk_sum r, det2_sum_right]
      refine Finset.sum_nonneg (fun s hs => ?_)
      have hs_lt : s < r := Finset.mem_range.1 hs
      rw [hαs_edge s (by omega)]
      have hlo : 0 ≤ αs s - α i.castSucc := by
        rw [← hαs_0]; exact sub_nonneg.2 (hαs_mono 0 s (Nat.zero_le _) (by omega))
      have hhi : αs s - α i.castSucc ≤ Real.pi := by
        have := hαs_mono s r hs_lt.le (by omega); linarith
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi
      positivity
    · push Not at hle_pi
      have hfull : ∑ s ∈ Finset.range m, edge (walk s) = 0 := by
        rw [← hwalk_sum m, hwalk_m, sub_self]
      have hrange : ∀ n : ℕ, Finset.range n = Finset.Ico 0 n := fun n => by
        ext x; simp
      have hsplit : ∑ s ∈ Finset.range m, edge (walk s) =
          (∑ s ∈ Finset.range r, edge (walk s)) + ∑ s ∈ Finset.Ico r m, edge (walk s) := by
        rw [hrange m, hrange r, Finset.sum_Ico_consecutive _ (Nat.zero_le r) hr_lt.le]
      have hneg : O.v (walk r) - O.v i = -∑ s ∈ Finset.Ico r m, edge (walk s) := by
        rw [hwalk_sum r]
        exact eq_neg_of_add_eq_zero_left (hsplit.symm.trans hfull)
      rw [← hwalk_r, hneg, det2_neg_right, det2_sum_right, ← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg (fun s hs => ?_)
      have hsr : r ≤ s := (Finset.mem_Ico.1 hs).1
      have hsm : s < m := (Finset.mem_Ico.1 hs).2
      rw [hαs_edge s hsm]
      have hlo : Real.pi ≤ αs s - α i.castSucc := by
        have := hαs_mono r s hsr (by omega); linarith
      have hhi : αs s - α i.castSucc ≤ 2 * Real.pi := by
        have := hαs_mono s m hsm.le le_rfl; linarith [hαs_m]
      have hsin : Real.sin (αs s - α i.castSucc) ≤ 0 := by
        rw [show αs s - α i.castSucc = (αs s - α i.castSucc - Real.pi) + Real.pi by ring,
          Real.sin_add_pi]
        have hsin_nn : 0 ≤ Real.sin (αs s - α i.castSucc - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      nlinarith [mul_nonneg (norm_nonneg (edge i)) (norm_nonneg (edge (walk s)))]
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun q => det2 (edge i) q
      map_add' := fun x y => det2_add_right _ _ _
      map_smul' := fun r x => by simp [det2_smul_right] }
  have hge : L (O.v i) ≤ L p := by
    refine sum_nonneg_of_mem_convexHull hp L (fun x hx => ?_)
    obtain ⟨k, rfl⟩ := O.v_surj x hx
    have := hverts k
    change 0 ≤ det2 (edge i) (O.v k - O.v i) at this
    rw [det2_sub_right] at this
    change det2 (edge i) (O.v i) ≤ det2 (edge i) (O.v k)
    linarith
  change 0 ≤ det2 (edge i) (p - O.v i)
  rw [det2_sub_right]
  exact sub_nonneg.2 hge

/-- Every strictly extreme finite set `E` of cardinality `m ≥ 3` admits a counterclockwise
`CyclicPoly E m` structure. -/
private lemma exists_cyclicPoly {E : Finset Plane} {m : ℕ} (hm : 3 ≤ m) (hcard : E.card = m)
    (hext : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane)) :
    Nonempty (CyclicPoly E m) := by
  obtain ⟨O⟩ := exists_cyclicOrder hm hcard hext
  obtain ⟨α, hα_strict, hα_wrap, ht_edge⟩ := exists_edge_angles O
  have hsupport := support_nonneg_of_edge_angles O α hα_strict hα_wrap ht_edge
  refine ⟨⟨hm, O.v, O.v_mem, O.v_inj, O.v_surj, O.det_edge_pos, hsupport, ?_⟩⟩
  intro D hD hdiam
  exact reinhardt_of_edge_angles hm O.v α hα_strict hα_wrap ht_edge hD
    (fun i j => hdiam (O.v i) (O.v_mem i) (O.v j) (O.v_mem j))

/-- Immediate corollary: if `A ∈ separatedSets 8` and `(extremePts A).card ∈ {7, 8}`, then
`1 / (2 * sin(π / 14)) ≤ Metric.diam (A : Set Plane)`. -/
private lemma diam_ge_of_card_extreme_seven_or_eight {A : Finset Plane}
    (hA : A ∈ separatedSets 8)
    (hm : (extremePts A).card = 7 ∨ (extremePts A).card = 8) :
    1 / (2 * Real.sin (Real.pi / 14)) ≤ Metric.diam (A : Set Plane) := by
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hD0 : 0 ≤ Metric.diam (A : Set Plane) := Metric.diam_nonneg
  have hdiam_le : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A,
      dist x y ≤ Metric.diam (A : Set Plane) := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  rcases hm with h7 | h8
  · obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 7) h7
      (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hperim_ge : (7 : ℝ) ≤ ∑ i : Fin 7, dist (P.v i) (P.v (cyclicNext (by omega) i)) := by
      calc (7 : ℝ) = ∑ _i : Fin 7, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 7, dist (P.v i) (P.v (cyclicNext (by omega) i)) :=
          Finset.sum_le_sum (fun i _ =>
            hsep (extremePts_subset A (P.v_mem i))
              (extremePts_subset A (P.v_mem _))
              (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h)))
    have hperim_le := P.perim_le (Metric.diam (A : Set Plane)) hD0 hdiam_le
    have hsin_pos := sin_pi_div_14_pos
    rw [div_le_iff₀ (by positivity)]
    have h14 : (2 : ℝ) * (7 : ℕ) = 14 := by norm_num
    rw [h14] at hperim_le
    linarith
  · obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 8) h8
      (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hperim_ge : (8 : ℝ) ≤ ∑ i : Fin 8, dist (P.v i) (P.v (cyclicNext (by omega) i)) := by
      calc (8 : ℝ) = ∑ _i : Fin 8, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 8, dist (P.v i) (P.v (cyclicNext (by omega) i)) :=
          Finset.sum_le_sum (fun i _ =>
            hsep (extremePts_subset A (P.v_mem i))
              (extremePts_subset A (P.v_mem _))
              (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h)))
    have hperim_le := P.perim_le (Metric.diam (A : Set Plane)) hD0 hdiam_le
    have h16 : (2 : ℝ) * (8 : ℕ) = 16 := by norm_num
    rw [h16] at hperim_le
    have hsin16_pos : 0 < Real.sin (Real.pi / 16) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin_lt : Real.sin (Real.pi / 16) < Real.sin (Real.pi / 14) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hD_ge16 : 1 / (2 * Real.sin (Real.pi / 16)) ≤ Metric.diam (A : Set Plane) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h14_lt_16 : 1 / (2 * Real.sin (Real.pi / 14)) ≤ 1 / (2 * Real.sin (Real.pi / 16)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h14_lt_16.trans hD_ge16

/-! ### 4. Universal Inner-Hull Shrinking & Elimination of `|E| ≤ 4` -/

private lemma sum_plane_apply {ι : Type*} (s : Finset ι) (f : ι → Plane) (k : Fin 2) :
    (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sqrt_gt_of_lt_sq {c x : ℝ} (hc : 0 ≤ c) (h : c ^ 2 < 1 - x ^ 2) :
    c < Real.sqrt (1 - x ^ 2) := by
  have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith only [hc, h]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hnn
  nlinarith only [hc, h, hsq, Real.sqrt_nonneg (1 - x ^ 2)]

private lemma sqrt_le_of_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    Real.sqrt x ≤ y := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith only [hx, hy, h, hsq, Real.sqrt_nonneg x]

/-- **Polarization Shell Bound:** Every interior point `p ∈ conv E` that is unit-separated from all
vertices of `E` satisfies `dist w p ^ 2 ≤ D ^ 2 - 1` for every vertex `w ∈ E`. -/
private lemma dist_sq_le_diam_sq_sub_one {E : Finset Plane} {p w : Plane} {D : ℝ}
    (hp : p ∈ convexHull ℝ (E : Set Plane))
    (hw : w ∈ E)
    (hsep : ∀ v ∈ E, 1 ≤ dist p v)
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D) :
    dist w p ^ 2 ≤ D ^ 2 - 1 := by
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp
  have hD0 : 0 ≤ D := le_trans dist_nonneg (hdiam w hw w hw)
  have hterm : ∀ x ∈ E, 1 + dist w p ^ 2 - D ^ 2 ≤ 2 * inner ℝ (x - p) (w - p) := by
    intro x hx
    have hpol : 2 * inner ℝ (x - p) (w - p) = dist p x ^ 2 + dist w p ^ 2 - dist x w ^ 2 := by
      rw [inner_plane_eq, dist_sq_plane, dist_sq_plane, dist_sq_plane]
      simp only [PiLp.sub_apply]
      ring
    have hpx : 1 ≤ dist p x ^ 2 := by
      have := hsep x hx
      nlinarith
    have hxw : dist x w ^ 2 ≤ D ^ 2 := by
      have := hdiam x hx w hw
      nlinarith [dist_nonneg (x := x) (y := w)]
    linarith
  have hsum0 : ∑ x ∈ E, lam x • (x - p) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hlamp, ← Finset.sum_smul, hlam1, one_smul, sub_self]
  have hinner0 : (0 : ℝ) = ∑ x ∈ E, lam x * (2 * inner ℝ (x - p) (w - p)) := by
    have h1 : (2 : ℝ) * inner ℝ (∑ x ∈ E, lam x • (x - p)) (w - p) = 0 := by
      rw [hsum0, inner_zero_left, mul_zero]
    rw [sum_inner, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left]; ring
  have hge : 1 + dist w p ^ 2 - D ^ 2 ≤ ∑ x ∈ E, lam x * (2 * inner ℝ (x - p) (w - p)) := by
    calc 1 + dist w p ^ 2 - D ^ 2
        = (∑ x ∈ E, lam x) * (1 + dist w p ^ 2 - D ^ 2) := by rw [hlam1, one_mul]
      _ = ∑ x ∈ E, lam x * (1 + dist w p ^ 2 - D ^ 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ E, lam x * (2 * inner ℝ (x - p) (w - p)) :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hterm x hx) (hlam0 x hx))
  linarith

/-- Sign-flip reflection `(x, y) ↦ (sx * x, sy * y)` with `sx² = sy² = 1`. -/
private def axisFlip (sx sy : ℝ) (v : Plane) : Plane := !₂[sx * v 0, sy * v 1]

private lemma axisFlip_dist {sx sy : ℝ} (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (u v : Plane) :
    dist (axisFlip sx sy u) (axisFlip sx sy v) = dist u v := by
  have hsq : dist (axisFlip sx sy u) (axisFlip sx sy v) ^ 2 = dist u v ^ 2 := by
    rw [dist_sq_plane, dist_sq_plane]
    simp only [axisFlip, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 - v 0) ^ 2 * hsx + (u 1 - v 1) ^ 2 * hsy
  nlinarith [dist_nonneg (x := axisFlip sx sy u) (y := axisFlip sx sy v), dist_nonneg (x := u) (y := v)]

private lemma axisFlip_invol {sx sy : ℝ} (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) (v : Plane) :
    axisFlip sx sy (axisFlip sx sy v) = v := by
  apply plane_ext
  · simp only [axisFlip, Matrix.cons_val_zero]; linear_combination v 0 * hsx
  · simp only [axisFlip, Matrix.cons_val_one, Matrix.cons_val_zero]; linear_combination v 1 * hsy

private lemma mem_convexHull_image_axisFlip {E : Finset Plane} {p : Plane} {sx sy : ℝ}
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hp : p ∈ convexHull ℝ (E : Set Plane)) :
    axisFlip sx sy p ∈ convexHull ℝ ((E.image (axisFlip sx sy) : Finset Plane) : Set Plane) := by
  classical
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp
  have hinj : Function.Injective (axisFlip sx sy) :=
    Function.LeftInverse.injective (axisFlip_invol hsx hsy)
  rw [mem_convexHull_finset_iff]
  refine ⟨fun y => lam (axisFlip sx sy y), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hy
    dsimp only
    rw [axisFlip_invol hsx hsy]
    exact hlam0 x hxE
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simpa [axisFlip_invol hsx hsy] using hlam1
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    apply plane_ext
    · rw [sum_plane_apply]
      simp only [axisFlip_invol hsx hsy]
      simp only [axisFlip, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [← hlamp, sum_plane_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    · rw [sum_plane_apply]
      simp only [axisFlip_invol hsx hsy]
      simp only [axisFlip, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hlamp, sum_plane_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Normalized core contradiction for `dist_le_diam_sub_two_div`: `p₁ = (-d/2, 0)`, `p₂ = (d/2, 0)`,
both horizontal extremes `uR, wL ∈ E'` lie in the lower half-plane `y < 0`, and `t₁ ≤ t₂`. -/
private lemma dist_le_diam_sub_two_div_core {E' : Finset Plane} {d D : ℝ}
    (hd0 : 0 < d) (hd2 : d < 2) (hdD : d ≤ D) (hD2 : 2 < D ^ 2)
    (hgt : D - 2 / D < d)
    (hp₁ : (!₂[-d / 2, 0] : Plane) ∈ convexHull ℝ (E' : Set Plane))
    (hp₂ : (!₂[d / 2, 0] : Plane) ∈ convexHull ℝ (E' : Set Plane))
    (hsep₁ : ∀ v ∈ E', 1 ≤ dist (!₂[-d / 2, 0] : Plane) v)
    (hsep₂ : ∀ v ∈ E', 1 ≤ dist (!₂[d / 2, 0] : Plane) v)
    (hdiam : ∀ u ∈ E', ∀ v ∈ E', dist u v ≤ D)
    {uR wL : Plane}
    (huR_max : ∀ v ∈ E', v 0 ≤ uR 0)
    (hwL : wL ∈ E')
    (hwL_neg : wL 1 < 0)
    (ht_le : uR 0 - d / 2 ≤ -wL 0 - d / 2) : False := by
  have hD_pos : 0 < D := by linarith only [hd0, hdD]
  have hD_gt1 : 1 < D := by nlinarith only [hD2, hD_pos]
  set s : ℝ := (D ^ 2 - d ^ 2 - 2) / (2 * d) with hs_def
  have hboundR : ∀ v ∈ E', v 0 - d / 2 ≤ s := by
    intro v hv
    have h1 := dist_sq_le_diam_sq_sub_one hp₁ hv hsep₁ hdiam
    have h2 : 1 ≤ dist (!₂[d / 2, 0] : Plane) v ^ 2 := by
      have := hsep₂ v hv; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h2d : 2 * d * v 0 ≤ D ^ 2 - 2 := by nlinarith only [h1, h2]
    rw [hs_def, le_div_iff₀ (by positivity)]
    nlinarith only [h2d]
  have hboundL : ∀ v ∈ E', -v 0 - d / 2 ≤ s := by
    intro v hv
    have h1 := dist_sq_le_diam_sq_sub_one hp₂ hv hsep₂ hdiam
    have h2 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) v ^ 2 := by
      have := hsep₁ v hv; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h2d : -2 * d * v 0 ≤ D ^ 2 - 2 := by nlinarith only [h1, h2]
    rw [hs_def, le_div_iff₀ (by positivity)]
    nlinarith only [h2d]
  have hs_lt_invD : s < 1 / D := by
    rw [hs_def, div_lt_div_iff₀ (by positivity) hD_pos]
    have hDd : D ^ 2 - 2 < D * d := by
      have h1 : D - 2 / D < d := hgt
      have h2 := mul_lt_mul_of_pos_left h1 hD_pos
      have h3 : D * (D - 2 / D) = D ^ 2 - 2 := by field_simp
      linarith only [h2, h3]
    have hfac : 2 * d - D * (D ^ 2 - d ^ 2 - 2) = (D * d - (D ^ 2 - 2)) * (d + D) := by ring
    nlinarith only [hDd, hfac, hd0, hD_pos]
  have hs_lt1 : s < 1 := lt_trans hs_lt_invD (by rw [div_lt_one hD_pos]; exact hD_gt1)
  have huR_ge : d / 2 ≤ uR 0 := by
    let fx : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => v 0
        map_add' := fun x y => rfl
        map_smul' := fun r x => rfl }
    obtain ⟨v, hv, hfv⟩ := exists_mem_le_linear hp₂ fx
    change d / 2 ≤ v 0 at hfv
    exact hfv.trans (huR_max v hv)
  set t₁ : ℝ := uR 0 - d / 2 with ht₁_def
  set t₂ : ℝ := -wL 0 - d / 2 with ht₂_def
  have ht₁_nn : 0 ≤ t₁ := by linarith only [huR_ge, ht₁_def]
  have ht₂_nn : 0 ≤ t₂ := le_trans ht₁_nn ht_le
  have ht₂_le_s : t₂ ≤ s := hboundL wL hwL
  have ht₂_lt_invD : t₂ < 1 / D := lt_of_le_of_lt ht₂_le_s hs_lt_invD
  have ht₂_lt1 : t₂ < 1 := lt_of_le_of_lt ht₂_le_s hs_lt1
  have ht₁_lt1 : t₁ < 1 := lt_of_le_of_lt ht_le ht₂_lt1
  set c₁ : ℝ := Real.sqrt (1 - t₁ ^ 2) with hc₁_def
  set c₂ : ℝ := Real.sqrt (1 - t₂ ^ 2) with hc₂_def
  have hc₁_sq : c₁ ^ 2 = 1 - t₁ ^ 2 := Real.sq_sqrt (by nlinarith only [ht₁_nn, ht₁_lt1])
  have hc₂_sq : c₂ ^ 2 = 1 - t₂ ^ 2 := Real.sq_sqrt (by nlinarith only [ht₂_nn, ht₂_lt1])
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.2 (by nlinarith only [ht₁_nn, ht₁_lt1])
  have hc₂_pos : 0 < c₂ := Real.sqrt_pos.2 (by nlinarith only [ht₂_nn, ht₂_lt1])
  have hc₂_le_c₁ : c₂ ≤ c₁ := Real.sqrt_le_sqrt (by nlinarith only [ht₁_nn, ht_le])
  have hD_t₂_lt1 : D * t₂ < 1 := by
    have h1 := mul_lt_mul_of_pos_left ht₂_lt_invD hD_pos
    rw [mul_one_div_cancel hD_pos.ne'] at h1
    exact h1
  have hdiag_gt : D ^ 2 < d ^ 2 + 4 * c₂ ^ 2 := by
    have hd_sq : (D - 2 / D) ^ 2 < d ^ 2 := by
      have hpos : 0 < D - 2 / D := by
        rw [sub_pos, div_lt_iff₀ hD_pos]; linarith only [hD2]
      nlinarith only [hpos, hgt]
    have hinv_sq : t₂ ^ 2 < (1 / D) ^ 2 := by
      have ht₂_nn : 0 ≤ t₂ := le_trans ht₁_nn ht_le
      nlinarith only [ht₂_nn, ht₂_lt_invD]
    have hD_id : (D - 2 / D) ^ 2 + 4 * (1 - (1 / D) ^ 2) = D ^ 2 := by field_simp; ring
    linarith only [hd_sq, hinv_sq, hD_id, hc₂_sq]
  have hwL_y : wL 1 ≤ -c₂ := by
    have h1 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) wL ^ 2 := by
      have := hsep₁ wL hwL; nlinarith only [this]
    rw [dist_sq_plane] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hw_sq : c₂ ^ 2 ≤ wL 1 ^ 2 := by
      have : (-d / 2 - wL 0) ^ 2 = t₂ ^ 2 := by rw [ht₂_def]; ring
      nlinarith only [h1, this, hc₂_sq]
    nlinarith only [hw_sq, hwL_neg, hc₂_pos]
  have hy_ne_zero : ∀ v ∈ E', v 1 ≠ 0 := by
    intro v hv hy0
    have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) v ^ 2 := by
      have := hsep₂ v hv; nlinarith only [this]
    have h2 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) v ^ 2 := by
      have := hsep₁ v hv; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy0, sub_zero] at h1 h2
    have hR : v 0 - d / 2 < 1 := lt_of_le_of_lt (hboundR v hv) hs_lt1
    have hL : -v 0 - d / 2 < 1 := lt_of_le_of_lt (hboundL v hv) hs_lt1
    have hR2 : v 0 - d / 2 ≤ -1 := by nlinarith only [h1, hR]
    have hL2 : 1 ≤ v 0 + d / 2 := by nlinarith only [h2, hL]
    linarith only [hR2, hL2, hd2]
  have hneg_half : ∀ v ∈ E', v 1 ≤ 0 → c₁ * (v 0 - d / 2) + t₁ * v 1 ≤ 0 := by
    intro v hv hvy
    by_cases hvx : v 0 - d / 2 ≤ 0
    · nlinarith only [hvx, hvy, hc₁_pos, ht₁_nn]
    · push Not at hvx
      have hvx_le : v 0 - d / 2 ≤ t₁ := by linarith only [huR_max v hv, ht₁_def]
      have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) v ^ 2 := by
        have := hsep₂ v hv; nlinarith only [this]
      rw [dist_sq_plane] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have hvy_sq : c₁ ^ 2 ≤ v 1 ^ 2 := by nlinarith only [h1, hvx, hvx_le, hc₁_sq]
      have hvy_le : v 1 ≤ -c₁ := by nlinarith only [hvy_sq, hvy, hc₁_pos]
      nlinarith only [hvx_le, hvy_le, hc₁_pos, ht₁_nn]
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp₂
  have hex_pos_y : ∃ v ∈ E', 0 < lam v ∧ 0 < v 1 := by
    by_contra hall
    push Not at hall
    have hsum_y : ∑ v ∈ E', lam v * v 1 = 0 := by
      have hy := congrArg (fun z : Plane => z 1) hlamp
      simpa [sum_plane_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero] using hy
    have hex_lam : ∃ v ∈ E', 0 < lam v := by
      by_contra h0
      push Not at h0
      have : ∑ v ∈ E', lam v = 0 :=
        Finset.sum_eq_zero (fun v hv => le_antisymm (h0 v hv) (hlam0 v hv))
      linarith only [this, hlam1]
    obtain ⟨v₀, hv₀E, hv₀_lam⟩ := hex_lam
    have hstrict : ∑ v ∈ E', lam v * v 1 < ∑ _v ∈ E', (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀E, ?_⟩
      · by_cases hl : 0 < lam v
        · exact mul_nonpos_of_nonneg_of_nonpos hl.le (hall v hv hl)
        · have hl0 : lam v = 0 := le_antisymm (le_of_not_gt hl) (hlam0 v hv)
          rw [hl0, zero_mul]
      · have hv₀_le : v₀ 1 ≤ 0 := hall v₀ hv₀E hv₀_lam
        have hv₀_lt : v₀ 1 < 0 := lt_of_le_of_ne hv₀_le (hy_ne_zero v₀ hv₀E)
        nlinarith only [hv₀_lam, hv₀_lt]
    simp only [Finset.sum_const_zero] at hstrict
    linarith only [hsum_y, hstrict]
  obtain ⟨v₀, hv₀E, hv₀_lam, hv₀_y⟩ := hex_pos_y
  have hex_vplus : ∃ v ∈ E', 0 < v 1 ∧ 0 ≤ c₁ * (v 0 - d / 2) + t₁ * v 1 := by
    by_contra hall
    push Not at hall
    have hsum_L : ∑ v ∈ E', lam v * (c₁ * (v 0 - d / 2) + t₁ * v 1) = 0 := by
      have hx := congrArg (fun z : Plane => z 0) hlamp
      have hy := congrArg (fun z : Plane => z 1) hlamp
      simp only [sum_plane_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      have hre : ∑ v ∈ E', lam v * (c₁ * (v 0 - d / 2) + t₁ * v 1) =
          c₁ * (∑ v ∈ E', lam v * v 0) - c₁ * (d / 2) * (∑ v ∈ E', lam v) +
          t₁ * (∑ v ∈ E', lam v * v 1) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ => by ring)
      rw [hre, hx, hlam1, hy]; ring
    have hstrict : ∑ v ∈ E', lam v * (c₁ * (v 0 - d / 2) + t₁ * v 1) < ∑ _v ∈ E', (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀E, ?_⟩
      · by_cases hvy : 0 < v 1
        · exact mul_nonpos_of_nonneg_of_nonpos (hlam0 v hv) (le_of_lt (hall v hv hvy))
        · exact mul_nonpos_of_nonneg_of_nonpos (hlam0 v hv) (hneg_half v hv (le_of_not_gt hvy))
      · exact mul_neg_of_pos_of_neg hv₀_lam (hall v₀ hv₀E hv₀_y)
    simp only [Finset.sum_const_zero] at hstrict
    linarith only [hsum_L, hstrict]
  obtain ⟨vp, hvpE, hvp_y, hvp_L⟩ := hex_vplus
  set a : ℝ := d / 2 - vp 0 with ha_def
  have hca : c₁ * a ≤ t₁ * vp 1 := by
    have hmul : c₁ * (vp 0 - d / 2) = -(c₁ * a) := by rw [ha_def]; ring
    linarith only [hvp_L, hmul]
  have hdist_le : dist vp wL ^ 2 ≤ D ^ 2 := by
    have h1 := hdiam vp hvpE wL hwL
    nlinarith only [h1, dist_nonneg (x := vp) (y := wL)]
  rw [dist_sq_plane] at hdist_le
  by_cases hat₂ : a ≤ t₂
  · have hdx : d ≤ vp 0 - wL 0 := by linarith only [ha_def, ht₂_def, hat₂]
    have hvp_c₁ : c₁ ≤ vp 1 := by
      by_cases hat₁ : a ≤ t₁
      · have ha_ge : -t₁ ≤ a := by linarith only [ha_def, ht₁_def, huR_max vp hvpE]
        have ha_sq : a ^ 2 ≤ t₁ ^ 2 := by nlinarith only [ha_ge, hat₁]
        have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) vp ^ 2 := by
          have := hsep₂ vp hvpE; nlinarith only [this]
        rw [dist_sq_plane] at h1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have ha2 : (d / 2 - vp 0) ^ 2 = a ^ 2 := rfl
        nlinarith only [h1, ha2, ha_sq, hc₁_sq, hc₁_pos, hvp_y]
      · push Not at hat₁
        have ht₁_pos : 0 < t₁ := by
          by_contra ht10
          have ht1e : t₁ = 0 := le_antisymm (le_of_not_gt ht10) ht₁_nn
          rw [ht1e] at hca hat₁
          nlinarith only [hca, hat₁, hc₁_pos]
        nlinarith only [hca, hat₁, hc₁_pos, ht₁_pos]
    have hdy : 2 * c₂ ≤ vp 1 - wL 1 := by linarith only [hvp_c₁, hc₂_le_c₁, hwL_y]
    nlinarith only [hdist_le, hdx, hd0, hdy, hc₂_pos, hdiag_gt]
  · push Not at hat₂
    have ht₁_pos : 0 < t₁ := by
      by_contra ht10
      have ht1e : t₁ = 0 := le_antisymm (le_of_not_gt ht10) ht₁_nn
      rw [ht1e] at hca ht_le
      nlinarith only [hca, ht_le, hat₂, hc₁_pos]
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht_le
    have hc₂a : c₂ * a ≤ t₂ * vp 1 := by
      have h1 : t₁ * (c₂ * a) ≤ t₁ * (t₂ * vp 1) := by
        have h2 : c₂ * t₁ ≤ c₁ * t₂ := by nlinarith only [hc₂_pos, hc₂_le_c₁, ht₁_pos, ht_le]
        have h3 : (c₂ * t₁) * a ≤ (c₁ * t₂) * a := by nlinarith only [h2, hat₂, ht₂_pos]
        nlinarith only [h3, hca, ht₂_pos]
      nlinarith only [h1, ht₁_pos]
    set δ : ℝ := a - t₂ with hδ_def
    have hδ_pos : 0 < δ := sub_pos.2 hat₂
    have hdx_eq : vp 0 - wL 0 = d - δ := by linarith only [ha_def, ht₂_def, hδ_def]
    have hdy_mul : 2 * t₂ * c₂ + c₂ * δ ≤ t₂ * (vp 1 - wL 1) := by
      have h1 : c₂ * (t₂ + δ) ≤ t₂ * vp 1 := by
        have : a = t₂ + δ := by linarith only [hδ_def]
        rwa [← this]
      nlinarith only [h1, hwL_y, ht₂_pos]
    have hdy_pos : 0 < 2 * t₂ * c₂ + c₂ * δ := by positivity
    have hsq_mul : t₂ ^ 2 * ((vp 0 - wL 0) ^ 2 + (vp 1 - wL 1) ^ 2) ≥
        t₂ ^ 2 * (d - δ) ^ 2 + (2 * t₂ * c₂ + c₂ * δ) ^ 2 := by
      rw [hdx_eq]
      have hsq_y : (2 * t₂ * c₂ + c₂ * δ) ^ 2 ≤ (t₂ * (vp 1 - wL 1)) ^ 2 := by
        nlinarith only [hdy_mul, hdy_pos]
      nlinarith only [hsq_y]
    have hcross_pos : 0 < 2 * c₂ ^ 2 - d * t₂ := by
      have h1 : 2 * t₂ ^ 2 < 1 := by
        have h0 : 0 ≤ D * t₂ := mul_nonneg hD_pos.le ht₂_pos.le
        have hDt : D ^ 2 * t₂ ^ 2 < 1 := by nlinarith only [h0, hD_t₂_lt1]
        nlinarith only [hD2, hDt, sq_nonneg t₂]
      have h2 : d * t₂ < 1 := by nlinarith only [hdD, ht₂_pos, hD_t₂_lt1]
      linarith only [h1, h2, hc₂_sq]
    have hexpand : t₂ ^ 2 * (d - δ) ^ 2 + (2 * t₂ * c₂ + c₂ * δ) ^ 2 =
        t₂ ^ 2 * (d ^ 2 + 4 * c₂ ^ 2) + δ ^ 2 * (t₂ ^ 2 + c₂ ^ 2) +
        2 * δ * t₂ * (2 * c₂ ^ 2 - d * t₂) := by ring
    have hmul_gt : t₂ ^ 2 * D ^ 2 < t₂ ^ 2 * ((vp 0 - wL 0) ^ 2 + (vp 1 - wL 1) ^ 2) := by
      have hterm1 : t₂ ^ 2 * D ^ 2 < t₂ ^ 2 * (d ^ 2 + 4 * c₂ ^ 2) :=
        mul_lt_mul_of_pos_left hdiag_gt (sq_pos_of_pos ht₂_pos)
      have hterm2 : 0 ≤ δ ^ 2 * (t₂ ^ 2 + c₂ ^ 2) := by positivity
      have hterm3 : 0 < 2 * δ * t₂ * (2 * c₂ ^ 2 - d * t₂) := by positivity
      linarith only [hsq_mul, hexpand, hterm1, hterm2, hterm3]
    nlinarith only [hdist_le, hmul_gt, sq_pos_of_pos ht₂_pos]

/-- **Universal Inner-Hull Shrinking Theorem:** Any two points `p₁, p₂ ∈ conv E` that are
unit-separated from every extreme vertex `v ∈ E` satisfy `dist p₁ p₂ ≤ D - 2 / D`
(for `√2 ≤ D < 9 / 4` and `dist p₁ p₂ ≤ D`). -/
private lemma dist_le_diam_sub_two_div {E : Finset Plane} {p₁ p₂ : Plane} {D : ℝ}
    (hp₁ : p₁ ∈ convexHull ℝ (E : Set Plane))
    (hp₂ : p₂ ∈ convexHull ℝ (E : Set Plane))
    (hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v)
    (hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v)
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D)
    (hd_le : dist p₁ p₂ ≤ D)
    (hD_lo : Real.sqrt 2 ≤ D)
    (hD_hi : D < 9 / 4) :
    dist p₁ p₂ ≤ D - 2 / D := by
  classical
  by_contra hnot
  push Not at hnot
  set d : ℝ := dist p₁ p₂ with hd_def
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hD_lo
  have hD_sq_ge2 : 2 ≤ D ^ 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hD_sub_nn : 0 ≤ D - 2 / D := by
    rw [sub_nonneg, div_le_iff₀ hD_pos]; linarith
  have hd0 : 0 < d := lt_of_le_of_lt hD_sub_nn hnot
  let M : Plane := ((1 : ℝ) / 2) • (p₁ + p₂)
  let e₁ : Plane := (1 / d) • (p₂ - p₁)
  let e₂ : Plane := !₂[-e₁ 1, e₁ 0]
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm : ‖p₂ - p₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    rw [hnorm]; field_simp
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := norm_sq_plane e₁
    rw [he₁, one_pow] at h; linarith
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [norm_sq_plane]
      simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      linarith
    nlinarith [norm_nonneg e₂]
  have horth : inner ℝ e₁ e₂ = 0 := by
    rw [inner_plane_eq]
    simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let iso := orthoFrameIsometry M e₁ e₂ he₁ he₂ horth
  have hiso_p₁ : iso !₂[-d / 2, 0] = p₁ := by
    rw [orthoFrameIsometry_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    apply plane_ext <;>
    · simp only [M, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd0.ne']; ring
  have hiso_p₂ : iso !₂[d / 2, 0] = p₂ := by
    rw [orthoFrameIsometry_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    apply plane_ext <;>
    · simp only [M, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd0.ne']; ring
  let E' : Finset Plane := E.image iso.symm
  have hmem_hull : ∀ {p : Plane}, p ∈ convexHull ℝ (E : Set Plane) →
      iso.symm p ∈ convexHull ℝ (E' : Set Plane) := by
    intro p hp
    obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp
    rw [mem_convexHull_finset_iff]
    refine ⟨fun y => lam (iso y), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hy
      dsimp only
      rw [iso.apply_symm_apply]
      exact hlam0 x hxE
    · rw [Finset.sum_image (fun _ _ _ _ h => iso.symm.injective h)]
      simpa [iso.apply_symm_apply] using hlam1
    · rw [Finset.sum_image (fun _ _ _ _ h => iso.symm.injective h)]
      apply iso.injective
      rw [iso.apply_symm_apply]
      have hlhs : iso (∑ x ∈ E, lam (iso (iso.symm x)) • iso.symm x) =
          ∑ x ∈ E, lam x • x := by
        rw [orthoFrameIsometry_apply]
        have hstep : ∀ x ∈ E, M + (iso.symm x 0) • e₁ + (iso.symm x 1) • e₂ = x := fun x _ => by
          rw [← orthoFrameIsometry_apply M e₁ e₂ he₁ he₂ horth, iso.apply_symm_apply]
        simp only [iso.apply_symm_apply, sum_plane_apply, PiLp.smul_apply, smul_eq_mul]
        calc M + (∑ x ∈ E, lam x * iso.symm x 0) • e₁ + (∑ x ∈ E, lam x * iso.symm x 1) • e₂
            = (∑ x ∈ E, lam x) • M + (∑ x ∈ E, (lam x * iso.symm x 0) • e₁) +
              (∑ x ∈ E, (lam x * iso.symm x 1) • e₂) := by
              rw [hlam1, one_smul, Finset.sum_smul, Finset.sum_smul]
          _ = ∑ x ∈ E, (lam x • M + (lam x * iso.symm x 0) • e₁ + (lam x * iso.symm x 1) • e₂) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          _ = ∑ x ∈ E, lam x • (M + (iso.symm x 0) • e₁ + (iso.symm x 1) • e₂) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [smul_add, smul_add, mul_smul, mul_smul]
          _ = ∑ x ∈ E, lam x • x :=
              Finset.sum_congr rfl (fun x hx => by rw [hstep x hx])
      rw [hlhs, hlamp]
  have hp₁' : (!₂[-d / 2, 0] : Plane) ∈ convexHull ℝ (E' : Set Plane) := by
    have := hmem_hull hp₁
    rwa [← hiso_p₁, iso.symm_apply_apply] at this
  have hp₂' : (!₂[d / 2, 0] : Plane) ∈ convexHull ℝ (E' : Set Plane) := by
    have := hmem_hull hp₂
    rwa [← hiso_p₂, iso.symm_apply_apply] at this
  have hsep₁' : ∀ v ∈ E', 1 ≤ dist (!₂[-d / 2, 0] : Plane) v := by
    intro v hv
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hv
    have := iso.dist_eq !₂[-d / 2, 0] (iso.symm x)
    rw [hiso_p₁, iso.apply_symm_apply] at this
    rw [← this]; exact hsep₁ x hxE
  have hsep₂' : ∀ v ∈ E', 1 ≤ dist (!₂[d / 2, 0] : Plane) v := by
    intro v hv
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hv
    have := iso.dist_eq !₂[d / 2, 0] (iso.symm x)
    rw [hiso_p₂, iso.apply_symm_apply] at this
    rw [← this]; exact hsep₂ x hxE
  have hdiam' : ∀ u ∈ E', ∀ v ∈ E', dist u v ≤ D := by
    intro u hu v hv
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.1 hv
    rw [iso.symm.dist_eq]
    exact hdiam x hxE y hyE
  have hE'_ne : E'.Nonempty := by
    obtain ⟨lam, _, hlam1, _⟩ := mem_convexHull_finset_iff.1 hp₁'
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty] at hlam1
    linarith
  obtain ⟨uR, huR, huR_max⟩ := Finset.exists_max_image E' (fun v : Plane => v 0) hE'_ne
  obtain ⟨wL, hwL, hwL_min⟩ := Finset.exists_min_image E' (fun v : Plane => v 0) hE'_ne
  have huR_ge : d / 2 ≤ uR 0 := by
    let fx : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    obtain ⟨v, hv, hfv⟩ := exists_mem_le_linear hp₂' fx
    change d / 2 ≤ v 0 at hfv
    exact hfv.trans (huR_max v hv)
  have hwL_le : wL 0 ≤ -d / 2 := by
    let fnx : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => -v 0, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp }
    obtain ⟨v, hv, hfv⟩ := exists_mem_le_linear hp₁' fnx
    change -(-d / 2) ≤ -v 0 at hfv
    linarith [hwL_min v hv]
  have h2d_uR : 2 * d * uR 0 ≤ D ^ 2 - 2 := by
    have h1 := dist_sq_le_diam_sq_sub_one hp₁' huR hsep₁' hdiam'
    have h2 : 1 ≤ dist (!₂[d / 2, 0] : Plane) uR ^ 2 := by
      have := hsep₂' uR huR; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    nlinarith only [h1, h2]
  have hd_sq_le : d ^ 2 ≤ D ^ 2 - 2 := by nlinarith only [hd0, huR_ge, h2d_uR]
  have hD2 : 2 < D ^ 2 := by nlinarith only [hd0, hd_sq_le]
  have hd2 : d < 2 := by nlinarith only [hd_sq_le, hD_hi, hD_pos]
  set s : ℝ := (D ^ 2 - d ^ 2 - 2) / (2 * d) with hs_def
  have hs_lt_invD : s < 1 / D := by
    rw [hs_def, div_lt_div_iff₀ (by positivity) hD_pos]
    have hDd : D ^ 2 - 2 < D * d := by
      have h2 := mul_lt_mul_of_pos_left hnot hD_pos
      have h3 : D * (D - 2 / D) = D ^ 2 - 2 := by field_simp
      linarith only [h2, h3]
    have hfac : 2 * d - D * (D ^ 2 - d ^ 2 - 2) = (D * d - (D ^ 2 - 2)) * (d + D) := by ring
    nlinarith only [hDd, hfac, hd0, hD_pos]
  have huR_le_s : uR 0 - d / 2 ≤ s := by
    rw [hs_def, le_div_iff₀ (by positivity)]; nlinarith only [h2d_uR]
  have hwL_le_s : -wL 0 - d / 2 ≤ s := by
    have h1 := dist_sq_le_diam_sq_sub_one hp₂' hwL hsep₂' hdiam'
    have h2 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) wL ^ 2 := by
      have := hsep₁' wL hwL; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    rw [hs_def, le_div_iff₀ (by positivity)]; nlinarith only [h1, h2]
  have hs_nn : 0 ≤ s := by linarith only [huR_ge, huR_le_s]
  have hs_lt1 : s < 1 := lt_trans hs_lt_invD (by rw [div_lt_one hD_pos]; nlinarith only [hD2, hD_pos])
  set y0 : ℝ := Real.sqrt (1 - s ^ 2) with hy0_def
  have hy0_sq : y0 ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith only [hs_nn, hs_lt1])
  have hy0_pos : 0 < y0 := Real.sqrt_pos.2 (by nlinarith only [hs_nn, hs_lt1])
  have huR_abs : y0 ≤ |uR 1| := by
    have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) uR ^ 2 := by
      have := hsep₂' uR huR; nlinarith only [this]
    rw [dist_sq_plane] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hsq : y0 ^ 2 ≤ uR 1 ^ 2 := by nlinarith only [h1, huR_ge, huR_le_s, hy0_sq]
    nlinarith only [hsq, hy0_pos, abs_nonneg (uR 1), sq_abs (uR 1)]
  have hwL_abs : y0 ≤ |wL 1| := by
    have h1 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) wL ^ 2 := by
      have := hsep₁' wL hwL; nlinarith only [this]
    rw [dist_sq_plane] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hsq : y0 ^ 2 ≤ wL 1 ^ 2 := by nlinarith only [h1, hwL_le, hwL_le_s, hy0_sq]
    nlinarith only [hsq, hy0_pos, abs_nonneg (wL 1), sq_abs (wL 1)]
  have hdiag_y0 : D ^ 2 < d ^ 2 + 4 * y0 ^ 2 := by
    have hd_sq : (D - 2 / D) ^ 2 < d ^ 2 := by
      have hpos : 0 < D - 2 / D := by
        rw [sub_pos, div_lt_iff₀ hD_pos]; linarith only [hD2]
      nlinarith only [hpos, hnot]
    have hinv_sq : s ^ 2 < (1 / D) ^ 2 := by nlinarith only [hs_nn, hs_lt_invD]
    have hD_id : (D - 2 / D) ^ 2 + 4 * (1 - (1 / D) ^ 2) = D ^ 2 := by field_simp; ring
    linarith only [hd_sq, hinv_sq, hD_id, hy0_sq]
  by_cases hopp : uR 1 * wL 1 ≤ 0
  · have hdist : dist uR wL ^ 2 ≤ D ^ 2 := by
      have := hdiam' uR huR wL hwL
      nlinarith only [this, dist_nonneg (x := uR) (y := wL)]
    rw [dist_sq_plane] at hdist
    have hdx : d ≤ uR 0 - wL 0 := by linarith only [huR_ge, hwL_le]
    have hdy_sq : 4 * y0 ^ 2 ≤ (uR 1 - wL 1) ^ 2 := by
      have hsum_sq : (|uR 1| + |wL 1|) ^ 2 ≤ (uR 1 - wL 1) ^ 2 := by
        have hmul : |uR 1| * |wL 1| = -(uR 1 * wL 1) := by
          rw [← abs_mul, abs_of_nonpos hopp]
        nlinarith only [hmul, sq_abs (uR 1), sq_abs (wL 1)]
      nlinarith only [hsum_sq, huR_abs, hwL_abs, hy0_pos]
    nlinarith only [hdist, hdx, hd0, hdy_sq, hdiag_y0]
  · push Not at hopp
    -- Same sign for `uR 1` and `wL 1`; apply `axisFlip sx sy` to reduce to `dist_le_diam_sub_two_div_core`.
    let sy : ℝ := if uR 1 < 0 then 1 else -1
    let sx : ℝ := if uR 0 - d / 2 ≤ -wL 0 - d / 2 then 1 else -1
    have hsy_sq : sy ^ 2 = 1 := by dsimp [sy]; split_ifs <;> norm_num
    have hsx_sq : sx ^ 2 = 1 := by dsimp [sx]; split_ifs <;> norm_num
    let f : Plane → Plane := axisFlip sx sy
    let E'' : Finset Plane := E'.image f
    have hsx_cases : sx = 1 ∨ sx = -1 := by dsimp [sx]; split_ifs <;> simp
    have hf_p₁ : f !₂[-d / 2, 0] = if sx = 1 then !₂[-d / 2, 0] else !₂[d / 2, 0] := by
      rcases hsx_cases with h | h
      · simp only [f, axisFlip, h, ↓reduceIte]; apply plane_ext <;> simp [neg_div]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [f, axisFlip, h, hne, ↓reduceIte]; apply plane_ext <;> simp [neg_div]
    have hf_p₂ : f !₂[d / 2, 0] = if sx = 1 then !₂[d / 2, 0] else !₂[-d / 2, 0] := by
      rcases hsx_cases with h | h
      · simp only [f, axisFlip, h, ↓reduceIte]; apply plane_ext <;> simp
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [f, axisFlip, h, hne, ↓reduceIte]; apply plane_ext <;> simp [neg_div]
    have hp₁'' : (!₂[-d / 2, 0] : Plane) ∈ convexHull ℝ (E'' : Set Plane) := by
      by_cases h1 : sx = 1
      · have h : f !₂[-d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) :=
          mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₁'
        have heq : f !₂[-d / 2, 0] = !₂[-d / 2, 0] := by simp [hf_p₁, h1]
        rwa [heq] at h
      · have h : f !₂[d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) :=
          mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₂'
        have heq : f !₂[d / 2, 0] = !₂[-d / 2, 0] := by simp [hf_p₂, h1]
        rwa [heq] at h
    have hp₂'' : (!₂[d / 2, 0] : Plane) ∈ convexHull ℝ (E'' : Set Plane) := by
      by_cases h1 : sx = 1
      · have h : f !₂[d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) :=
          mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₂'
        have heq : f !₂[d / 2, 0] = !₂[d / 2, 0] := by simp [hf_p₂, h1]
        rwa [heq] at h
      · have h : f !₂[-d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) :=
          mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₁'
        have heq : f !₂[-d / 2, 0] = !₂[d / 2, 0] := by simp [hf_p₁, h1]
        rwa [heq] at h
    have hsep₁'' : ∀ v ∈ E'', 1 ≤ dist (!₂[-d / 2, 0] : Plane) v := by
      intro v hv
      obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
      by_cases h1 : sx = 1
      · have heq : (!₂[-d / 2, 0] : Plane) = f !₂[-d / 2, 0] := by simp [hf_p₁, h1]
        rw [heq, axisFlip_dist hsx_sq hsy_sq]; exact hsep₁' x hxE'
      · have heq : (!₂[-d / 2, 0] : Plane) = f !₂[d / 2, 0] := by simp [hf_p₂, h1]
        rw [heq, axisFlip_dist hsx_sq hsy_sq]; exact hsep₂' x hxE'
    have hsep₂'' : ∀ v ∈ E'', 1 ≤ dist (!₂[d / 2, 0] : Plane) v := by
      intro v hv
      obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
      by_cases h1 : sx = 1
      · have heq : (!₂[d / 2, 0] : Plane) = f !₂[d / 2, 0] := by simp [hf_p₂, h1]
        rw [heq, axisFlip_dist hsx_sq hsy_sq]; exact hsep₂' x hxE'
      · have heq : (!₂[d / 2, 0] : Plane) = f !₂[-d / 2, 0] := by simp [hf_p₁, h1]
        rw [heq, axisFlip_dist hsx_sq hsy_sq]; exact hsep₁' x hxE'
    have hdiam'' : ∀ u ∈ E'', ∀ v ∈ E'', dist u v ≤ D := by
      intro u hu v hv
      obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, hyE', rfl⟩ := Finset.mem_image.1 hv
      rw [axisFlip_dist hsx_sq hsy_sq]; exact hdiam' x hxE' y hyE'
    have huR_y_neg : sy * uR 1 < 0 := by
      dsimp [sy]; split_ifs with h
      · linarith only [h]
      · push Not at h
        have hne : uR 1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hopp; linarith only [hopp]
        have hpos : 0 < uR 1 := lt_of_le_of_ne h hne.symm
        linarith only [hpos]
    have hwL_y_neg : sy * wL 1 < 0 := by
      dsimp [sy]; split_ifs with h
      · nlinarith only [h, hopp]
      · push Not at h
        have hne : uR 1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hopp; linarith only [hopp]
        have hpos : 0 < uR 1 := lt_of_le_of_ne h hne.symm
        nlinarith only [hpos, hopp]
    by_cases hord : uR 0 - d / 2 ≤ -wL 0 - d / 2
    · have hsx1 : sx = 1 := by simp [sx, hord]
      refine dist_le_diam_sub_two_div_core (uR := f uR) hd0 hd2 hd_le hD2 hnot hp₁'' hp₂''
        hsep₁'' hsep₂'' hdiam'' ?_ (Finset.mem_image_of_mem f hwL) ?_ ?_
      · intro v hv
        obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
        simp only [f, axisFlip, hsx1, one_mul, Matrix.cons_val_zero]
        exact huR_max x hxE'
      · simp only [f, axisFlip, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hwL_y_neg
      · simp only [f, axisFlip, hsx1, one_mul, Matrix.cons_val_zero]; exact hord
    · have hsxm1 : sx = -1 := by simp [sx, hord]
      refine dist_le_diam_sub_two_div_core (uR := f wL) hd0 hd2 hd_le hD2 hnot hp₁'' hp₂''
        hsep₁'' hsep₂'' hdiam'' ?_ (Finset.mem_image_of_mem f huR) ?_ ?_
      · intro v hv
        obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
        simp only [f, axisFlip, hsxm1, neg_mul, one_mul, Matrix.cons_val_zero]
        linarith only [hwL_min x hxE']
      · simp only [f, axisFlip, Matrix.cons_val_one, Matrix.cons_val_zero]; exact huR_y_neg
      · simp only [f, axisFlip, hsxm1, neg_mul, one_mul, Matrix.cons_val_zero]; linarith only [hord]

/-- **Elimination of `|E| ≤ 4`:** No 1-separated 8-point set with diameter `< 9 / 4` can have at
most 4 extreme vertices, because the remaining `≥ 4` interior points would form a 1-separated
4-point set of diameter `≤ D - 2 / D < 49 / 36 < √2 = minDiam 4`. -/
private lemma not_card_extreme_le_four {A : Finset Plane}
    (hA : A ∈ separatedSets 8)
    (hD_lt : Metric.diam (A : Set Plane) < 9 / 4)
    (hm : (extremePts A).card ≤ 4) : False := by
  classical
  set E := extremePts A
  set D := Metric.diam (A : Set Plane)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  -- First, `√2 ≤ D` since any 4-element subset of `A` lies in `separatedSets 4`.
  obtain ⟨C, hCA, hC4⟩ := Finset.exists_subset_card_eq (by rw [hA.1]; omega : 4 ≤ A.card)
  have hCmem : C ∈ separatedSets 4 :=
    ⟨hC4, hA.2.mono (Finset.coe_subset.2 hCA)⟩
  have hD_lo : Real.sqrt 2 ≤ D := by
    rw [← minDiam_four]
    exact (minDiam_le_of_mem hCmem).trans
      (Metric.diam_mono (Finset.coe_subset.2 hCA) A.finite_toSet.isBounded)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hD_lo
  -- Second, `4 ≤ (A \ E).card`, so pick a 4-element interior subset `B ⊆ A \ E`.
  have hcard_sdiff : 4 ≤ (A \ E).card := by
    have hEsub : E ⊆ A := extremePts_subset A
    rw [Finset.card_sdiff_of_subset hEsub, hA.1]
    omega
  obtain ⟨B, hBsdiff, hB4⟩ := Finset.exists_subset_card_eq hcard_sdiff
  have hBA : B ⊆ A := hBsdiff.trans Finset.sdiff_subset
  have hBmem : B ∈ separatedSets 4 :=
    ⟨hB4, hA.2.mono (Finset.coe_subset.2 hBA)⟩
  -- Every pair `p₁, p₂ ∈ B` satisfies `dist p₁ p₂ ≤ D - 2 / D`.
  have hBdiam_le : Metric.diam (B : Set Plane) ≤ D - 2 / D := by
    have hD_sub_nn : 0 ≤ D - 2 / D := by
      have : 2 ≤ D ^ 2 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      rw [sub_nonneg, div_le_iff₀ hD_pos]; linarith
    refine Metric.diam_le_of_forall_dist_le hD_sub_nn (fun p₁ hp₁ p₂ hp₂ => ?_)
    have hp₁s : p₁ ∈ A \ E := hBsdiff hp₁
    have hp₂s : p₂ ∈ A \ E := hBsdiff hp₂
    have hp₁E : p₁ ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₁s).1)
    have hp₂E : p₂ ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₂s).1)
    have hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v := fun v hv =>
      hsep (Finset.mem_sdiff.1 hp₁s).1 (extremePts_subset A hv)
        (fun h => (Finset.mem_sdiff.1 hp₁s).2 (h ▸ hv))
    have hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v := fun v hv =>
      hsep (Finset.mem_sdiff.1 hp₂s).1 (extremePts_subset A hv)
        (fun h => (Finset.mem_sdiff.1 hp₂s).2 (h ▸ hv))
    have hdiamE : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D := fun u hu v hv =>
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (extremePts_subset A hu) (extremePts_subset A hv)
    have hd_le : dist p₁ p₂ ≤ D :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hBA hp₁) (hBA hp₂)
    exact dist_le_diam_sub_two_div hp₁E hp₂E hsep₁ hsep₂ hdiamE hd_le hD_lo hD_lt
  have hBdiam_ge : Real.sqrt 2 ≤ Metric.diam (B : Set Plane) := by
    rw [← minDiam_four]; exact minDiam_le_of_mem hBmem
  have hsub_lt : D - 2 / D < 49 / 36 := by
    have h1 : 2 / (9 / 4 : ℝ) < 2 / D := by
      exact div_lt_div_of_pos_left (by norm_num) hD_pos hD_lt
    linarith
  have h49_lt : (49 / 36 : ℝ) < Real.sqrt 2 := by
    have hsq : (49 / 36 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-! ### 5. Finite Ray Exit, Stewart Opposite-Edge Bound, and Elimination of `|E| = 6, 5` -/

/-- **Finite Algebraic Ray Exit Lemma (Zero Topology):** Every ray `p + t • w` (`t ≥ 0`, `w ≠ 0`)
originating from `p ∈ conv E` exits `CyclicPoly E m` on an edge `i : Fin m` with
`det2 (edge i) w < 0`. -/
private lemma ray_exit_edge {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {p w : Plane} (hp : p ∈ convexHull ℝ (E : Set Plane)) (hw : w ≠ 0) :
    ∃ (i : Fin m) (t s : ℝ),
      0 ≤ t ∧ 0 ≤ s ∧ s ≤ 1 ∧
      det2 (P.v (cyclicNext (by have := P.hm; omega) i) - P.v i) w < 0 ∧
      p + t • w = (1 - s) • P.v i + s • P.v (cyclicNext (by have := P.hm; omega) i) := by
  classical
  have hm0 : 0 < m := by have := P.hm; omega
  let e : Fin m → Plane := fun i => P.v (cyclicNext hm0 i) - P.v i
  have hsum_e : ∑ i : Fin m, e i = 0 := by
    simp only [e, Finset.sum_sub_distrib]
    have hbij : ∑ i : Fin m, P.v (cyclicNext hm0 i) = ∑ i : Fin m, P.v i :=
      Fintype.sum_bijective (cyclicNext hm0) (cyclicNext_bijective hm0) _ _ (fun _ => rfl)
    rw [hbij, sub_self]
  have hsum_det : ∑ i : Fin m, det2 (e i) w = 0 := by
    have h1 : ∑ i : Fin m, det2 (e i) w = -∑ i : Fin m, det2 w (e i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => det2_anticomm (e i) w)
    rw [h1, ← det2_sum_right, hsum_e, det2_zero_right, neg_zero]
  let S : Finset (Fin m) := Finset.univ.filter (fun i => det2 (e i) w < 0)
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ det2 (e i) w := by
      intro i _
      by_contra hlt
      push Not at hlt
      have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩
      rw [hS] at this
      exact Finset.notMem_empty i this
    have hall0 : ∀ i : Fin m, det2 (e i) w = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum_det i (Finset.mem_univ i)
    let i0 : Fin m := ⟨0, hm0⟩
    have hd0 : det2 (e i0) w = 0 := hall0 i0
    have hd1 : det2 (e (cyclicNext hm0 i0)) w = 0 := hall0 (cyclicNext hm0 i0)
    have hpos : 0 < det2 (e i0) (e (cyclicNext hm0 i0)) := P.det_edge_pos i0
    have hw0 : w = 0 := by
      apply plane_ext
      · have hid : det2 (e i0) (e (cyclicNext hm0 i0)) * w 0 =
            (e (cyclicNext hm0 i0)) 0 * det2 (e i0) w - (e i0) 0 * det2 (e (cyclicNext hm0 i0)) w := by
          simp only [det2]; ring
        rw [hd0, hd1, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.1 hid).resolve_left hpos.ne'
      · have hid : det2 (e i0) (e (cyclicNext hm0 i0)) * w 1 =
            (e (cyclicNext hm0 i0)) 1 * det2 (e i0) w - (e i0) 1 * det2 (e (cyclicNext hm0 i0)) w := by
          simp only [det2]; ring
        rw [hd0, hd1, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.1 hid).resolve_left hpos.ne'
    exact hw hw0
  let tFun : Fin m → ℝ := fun i => det2 (e i) (p - P.v i) / (-det2 (e i) w)
  obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image S tFun hSne
  have hi_neg : det2 (e i) w < 0 := (Finset.mem_filter.1 hiS).2
  set t : ℝ := tFun i with ht_def
  have ht_nn : 0 ≤ t := div_nonneg (P.support_nonneg i p hp) (by linarith)
  set X : Plane := p + t • w with hX_def
  have hX_zero : det2 (e i) (X - P.v i) = 0 := by
    have hre : X - P.v i = (p - P.v i) + t • w := by rw [hX_def]; abel
    rw [hre, det2_add_right, det2_smul_right, ht_def]
    dsimp [tFun]
    have hmul : det2 (e i) (p - P.v i) / (-det2 (e i) w) * det2 (e i) w =
        -det2 (e i) (p - P.v i) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hi_neg.ne]
    linarith only [hmul]
  have hX_supp : ∀ j : Fin m, 0 ≤ det2 (e j) (X - P.v j) := by
    intro j
    have hre : X - P.v j = (p - P.v j) + t • w := by rw [hX_def]; abel
    rw [hre, det2_add_right, det2_smul_right]
    by_cases hj : det2 (e j) w < 0
    · have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
      have hle : t ≤ tFun j := himin j hjS
      dsimp [tFun] at hle
      rw [le_div_iff₀ (by linarith : 0 < -det2 (e j) w)] at hle
      linarith
    · push Not at hj
      have := P.support_nonneg j p hp
      nlinarith
  have hei_ne : e i ≠ 0 := by
    intro h0
    have hpos := P.det_edge_pos i
    change 0 < det2 (e i) (e (cyclicNext hm0 i)) at hpos
    rw [h0] at hpos
    simp [det2] at hpos
  have hnorm_sq_pos : 0 < ‖e i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hei_ne)
  set s : ℝ := inner ℝ (e i) (X - P.v i) / ‖e i‖ ^ 2 with hs_def
  have hX_param : X - P.v i = s • e i := by
    apply plane_ext
    · have h0 : ‖e i‖ ^ 2 * ((X - P.v i) 0 - s * (e i) 0) = -(e i) 1 * det2 (e i) (X - P.v i) := by
        rw [hs_def]
        have hmul : ‖e i‖ ^ 2 * (inner ℝ (e i) (X - P.v i) / ‖e i‖ ^ 2 * (e i) 0) =
            inner ℝ (e i) (X - P.v i) * (e i) 0 := by field_simp [hnorm_sq_pos.ne']
        rw [mul_sub, hmul, norm_sq_plane, inner_plane_eq, det2]
        ring
      rw [hX_zero, mul_zero] at h0
      have hdiff := (mul_eq_zero.1 h0).resolve_left hnorm_sq_pos.ne'
      simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    · have h1 : ‖e i‖ ^ 2 * ((X - P.v i) 1 - s * (e i) 1) = (e i) 0 * det2 (e i) (X - P.v i) := by
        rw [hs_def]
        have hmul : ‖e i‖ ^ 2 * (inner ℝ (e i) (X - P.v i) / ‖e i‖ ^ 2 * (e i) 1) =
            inner ℝ (e i) (X - P.v i) * (e i) 1 := by field_simp [hnorm_sq_pos.ne']
        rw [mul_sub, hmul, norm_sq_plane, inner_plane_eq, det2]
        ring
      rw [hX_zero, mul_zero] at h1
      have hdiff := (mul_eq_zero.1 h1).resolve_left hnorm_sq_pos.ne'
      simp only [PiLp.smul_apply, smul_eq_mul]; linarith
  have hs_nn : 0 ≤ s := by
    let j := cyclicPrev hm0 i
    have hji : cyclicNext hm0 j = i := cyclicNext_cyclicPrev hm0 i
    have h1 := hX_supp j
    have hre : X - P.v j = s • e i + e j := by
      have : P.v i - P.v j = e j := by simp only [e, hji]
      rw [← this, ← hX_param]; abel
    rw [hre, det2_add_right, det2_smul_right, det2_self, add_zero] at h1
    have hpos : 0 < det2 (e j) (e i) := by
      have := P.det_edge_pos j
      change 0 < det2 (e j) (e (cyclicNext hm0 j)) at this
      rwa [hji] at this
    nlinarith
  have hs_le1 : s ≤ 1 := by
    let k := cyclicNext hm0 i
    have h1 := hX_supp k
    have hre : X - P.v k = (s - 1) • e i := by
      have : P.v k - P.v i = e i := rfl
      rw [sub_smul, one_smul, ← hX_param, ← this]; abel
    rw [hre, det2_smul_right, det2_anticomm (e k) (e i)] at h1
    have hpos : 0 < det2 (e i) (e k) := P.det_edge_pos i
    nlinarith
  refine ⟨i, t, s, ht_nn, hs_nn, hs_le1, hi_neg, ?_⟩
  have hX_eq : X = (1 - s) • P.v i + s • P.v (cyclicNext hm0 i) := by
    have : X = P.v i + s • (P.v (cyclicNext hm0 i) - P.v i) := by
      have := eq_add_of_sub_eq' hX_param
      simpa [e, add_comm] using this
    rw [this, smul_sub, sub_smul, one_smul]; abel
  exact hX_eq

/-- Packaged Stewart opposite-edge data for a unit-separated interior pair `(p, q)`. -/
private structure RayPair {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) (D : ℝ) (p q : Plane) where
  iX : Fin m
  iY : Fin m
  hne : iX ≠ iY
  sX : ℝ
  sY : ℝ
  hsX : 0 ≤ sX ∧ sX ≤ 1
  hsY : 0 ≤ sY ∧ sY ≤ 1
  hdetX : det2 (P.v (cyclicNext (by omega : 0 < m) iX) - P.v iX) (p - q) < 0
  hdetY : det2 (P.v (cyclicNext (by omega : 0 < m) iY) - P.v iY) (q - p) < 0
  a : ℝ
  b : ℝ
  ha : 0 ≤ a ∧ a ≤ 1
  hb : 0 ≤ b ∧ b ≤ 1
  hdistX : a < 1 → dist ((1 - sX) • P.v iX + sX • P.v (cyclicNext (by omega : 0 < m) iX)) p = a
  hdistY : b < 1 → dist ((1 - sY) • P.v iY + sY • P.v (cyclicNext (by omega : 0 < m) iY)) q = b
  hprod : 1 + 2 * (1 + a) * (1 + b) ≤ D ^ 2
  hlX : 2 * Real.sqrt (1 - a ^ 2) ≤ dist (P.v iX) (P.v (cyclicNext (by omega : 0 < m) iX))
  hlY : 2 * Real.sqrt (1 - b ^ 2) ≤ dist (P.v iY) (P.v (cyclicNext (by omega : 0 < m) iY))

private def RayPair.symm {E : Finset Plane} {m : ℕ} {P : CyclicPoly E m} {D : ℝ} {p q : Plane}
    (R : RayPair P D p q) : RayPair P D q p where
  iX := R.iY
  iY := R.iX
  hne := R.hne.symm
  sX := R.sY
  sY := R.sX
  hsX := R.hsY
  hsY := R.hsX
  hdetX := R.hdetY
  hdetY := R.hdetX
  a := R.b
  b := R.a
  ha := R.hb
  hb := R.ha
  hdistX := R.hdistY
  hdistY := R.hdistX
  hprod := by linarith [R.hprod]
  hlX := R.hlY
  hlY := R.hlX

/-- **Stewart Opposite-Edge Inequality:** Shooting opposite rays from two unit-separated interior
points `p, q ∈ conv E` yields two distinct edges `iX ≠ iY` of `P` whose lengths and exit distances
`a, b ∈ [0, 1]` satisfy `1 + 2(1 + a)(1 + b) ≤ D²`, `l(iX) ≥ 2√(1 - a²)`, and `l(iY) ≥ 2√(1 - b²)`. -/
private lemma stewart_opposite_edges {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) {D : ℝ}
    {p q : Plane}
    (hp : p ∈ convexHull ℝ (E : Set Plane))
    (hq : q ∈ convexHull ℝ (E : Set Plane))
    (hpq : 1 ≤ dist p q)
    (hsepP : ∀ v ∈ E, 1 ≤ dist p v)
    (hsepQ : ∀ v ∈ E, 1 ≤ dist q v)
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D) :
    Nonempty (RayPair P D p q) := by
  have hm0 : 0 < m := by have := P.hm; omega
  have hpq_ne : p - q ≠ 0 := by
    intro h0
    have heq : p = q := sub_eq_zero.1 h0
    rw [heq, dist_self] at hpq; linarith
  have hqp_ne : q - p ≠ 0 := fun h0 => hpq_ne (by rw [← neg_sub, neg_eq_zero] at h0; exact h0)
  obtain ⟨iX, tX, sX, htX, hsX0, hsX1, hdetX, hXeq⟩ := ray_exit_edge P hp hpq_ne
  obtain ⟨iY, tY, sY, htY, hsY0, hsY1, hdetY, hYeq⟩ := ray_exit_edge P hq hqp_ne
  have hne : iX ≠ iY := by
    intro h
    subst h
    have hneg : det2 (P.v (cyclicNext hm0 iX) - P.v iX) (q - p) =
        -det2 (P.v (cyclicNext hm0 iX) - P.v iX) (p - q) := by
      rw [← det2_neg_right]; congr 1; abel
    linarith only [hdetX, hdetY, hneg]
  set u' := P.v iX
  set w' := P.v (cyclicNext hm0 iX)
  set u := P.v iY
  set w := P.v (cyclicNext hm0 iY)
  set X := (1 - sX) • u' + sX • w'
  set Y := (1 - sY) • u + sY • w
  set dX := dist X p
  set dY := dist Y q
  set a := min dX 1
  set b := min dY 1
  have ha0 : 0 ≤ a := le_min dist_nonneg zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb0 : 0 ≤ b := le_min dist_nonneg zero_le_one
  have hb1 : b ≤ 1 := min_le_right _ _
  set σ := sX * (1 - sX) * dist u' w' ^ 2
  set τ := sY * (1 - sY) * dist u w ^ 2
  have hstewartX : dX ^ 2 + σ = (1 - sX) * dist u' p ^ 2 + sX * dist w' p ^ 2 := by
    simp only [dX, σ, X, dist_sq_plane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hstewartY : dY ^ 2 + τ = (1 - sY) * dist u q ^ 2 + sY * dist w q ^ 2 := by
    simp only [dY, τ, Y, dist_sq_plane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdouble : dist X Y ^ 2 + σ + τ =
      (1 - sX) * (1 - sY) * dist u' u ^ 2 + (1 - sX) * sY * dist u' w ^ 2 +
      sX * (1 - sY) * dist w' u ^ 2 + sX * sY * dist w' w ^ 2 := by
    simp only [σ, τ, X, Y, dist_sq_plane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hσ_ge : 1 - a ^ 2 ≤ σ := by
    by_cases h1 : dX ≤ 1
    · have ha_eq : a = dX := min_eq_left h1
      have hpu' : 1 ≤ dist u' p ^ 2 := by
        have := hsepP u' (P.v_mem iX); rw [dist_comm] at this; nlinarith only [this]
      have hpw' : 1 ≤ dist w' p ^ 2 := by
        have := hsepP w' (P.v_mem _); rw [dist_comm] at this; nlinarith only [this]
      rw [ha_eq]; nlinarith only [hstewartX, hsX0, hsX1, hpu', hpw']
    · have ha_eq : a = 1 := min_eq_right (le_of_not_ge h1)
      rw [ha_eq]
      have hσ_nn : 0 ≤ σ := mul_nonneg (mul_nonneg hsX0 (by linarith only [hsX1])) (sq_nonneg _)
      linarith only [hσ_nn]
  have hτ_ge : 1 - b ^ 2 ≤ τ := by
    by_cases h1 : dY ≤ 1
    · have hb_eq : b = dY := min_eq_left h1
      have hqu : 1 ≤ dist u q ^ 2 := by
        have := hsepQ u (P.v_mem iY); rw [dist_comm] at this; nlinarith only [this]
      have hqw : 1 ≤ dist w q ^ 2 := by
        have := hsepQ w (P.v_mem _); rw [dist_comm] at this; nlinarith only [this]
      rw [hb_eq]; nlinarith only [hstewartY, hsY0, hsY1, hqu, hqw]
    · have hb_eq : b = 1 := min_eq_right (le_of_not_ge h1)
      rw [hb_eq]
      have hτ_nn : 0 ≤ τ := mul_nonneg (mul_nonneg hsY0 (by linarith only [hsY1])) (sq_nonneg _)
      linarith only [hτ_nn]
  have hdXY_ge : 1 + a + b ≤ dist X Y := by
    have hX_sub : X - p = tX • (p - q) := by
      have : X = p + tX • (p - q) := hXeq.symm
      rw [this]; abel
    have hY_sub : Y - q = tY • (q - p) := by
      have : Y = q + tY • (q - p) := hYeq.symm
      rw [this]; abel
    have hXY_sub : X - Y = (1 + tX + tY) • (p - q) := by
      have hX' : X = p + tX • (p - q) := hXeq.symm
      have hY' : Y = q + tY • (q - p) := hYeq.symm
      rw [hX', hY']
      have : tY • (q - p) = -(tY • (p - q)) := by rw [← smul_neg, neg_sub]
      rw [this, add_smul, add_smul, one_smul]; abel
    have hdX_eq : dX = tX * dist p q := by
      rw [show dX = ‖X - p‖ from dist_eq_norm X p, hX_sub, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg htX, ← dist_eq_norm]
    have hdY_eq : dY = tY * dist p q := by
      rw [show dY = ‖Y - q‖ from dist_eq_norm Y q, hY_sub, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg htY, ← dist_eq_norm, dist_comm]
    have hdXY_eq : dist X Y = (1 + tX + tY) * dist p q := by
      rw [dist_eq_norm, hXY_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), ← dist_eq_norm]
    have hsum_eq : dist X Y = dist p q + dX + dY := by rw [hdXY_eq, hdX_eq, hdY_eq]; ring
    have ha_le : a ≤ dX := min_le_left _ _
    have hb_le : b ≤ dY := min_le_left _ _
    linarith
  have hdouble_le : dist X Y ^ 2 + σ + τ ≤ D ^ 2 := by
    have hD0 : 0 ≤ D := le_trans dist_nonneg (hdiam u' (P.v_mem iX) u' (P.v_mem iX))
    have h1 : dist u' u ^ 2 ≤ D ^ 2 := by
      have := hdiam u' (P.v_mem iX) u (P.v_mem iY); nlinarith only [this, dist_nonneg (x := u') (y := u)]
    have h2 : dist u' w ^ 2 ≤ D ^ 2 := by
      have := hdiam u' (P.v_mem iX) w (P.v_mem _); nlinarith only [this, dist_nonneg (x := u') (y := w)]
    have h3 : dist w' u ^ 2 ≤ D ^ 2 := by
      have := hdiam w' (P.v_mem _) u (P.v_mem iY); nlinarith only [this, dist_nonneg (x := w') (y := u)]
    have h4 : dist w' w ^ 2 ≤ D ^ 2 := by
      have := hdiam w' (P.v_mem _) w (P.v_mem _); nlinarith only [this, dist_nonneg (x := w') (y := w)]
    rw [hdouble]
    have hc1 : 0 ≤ (1 - sX) * (1 - sY) := mul_nonneg (by linarith only [hsX1]) (by linarith only [hsY1])
    have hc2 : 0 ≤ (1 - sX) * sY := mul_nonneg (by linarith only [hsX1]) hsY0
    have hc3 : 0 ≤ sX * (1 - sY) := mul_nonneg hsX0 (by linarith only [hsY1])
    have hc4 : 0 ≤ sX * sY := mul_nonneg hsX0 hsY0
    have hsum1 : (1 - sX) * (1 - sY) + (1 - sX) * sY + sX * (1 - sY) + sX * sY = 1 := by ring
    nlinarith only [h1, h2, h3, h4, hc1, hc2, hc3, hc4, hsum1, hD0]
  have hprod : 1 + 2 * (1 + a) * (1 + b) ≤ D ^ 2 := by
    have hsq : (1 + a + b) ^ 2 ≤ dist X Y ^ 2 := by nlinarith only [ha0, hb0, hdXY_ge]
    have hid : (1 + a + b) ^ 2 + (1 - a ^ 2) + (1 - b ^ 2) = 1 + 2 * (1 + a) * (1 + b) := by ring
    linarith only [hsq, hσ_ge, hτ_ge, hdouble_le, hid]
  have hlX : 2 * Real.sqrt (1 - a ^ 2) ≤ dist u' w' := by
    have hq4 : sX * (1 - sX) ≤ 1 / 4 := by nlinarith only [sq_nonneg (sX - 1 / 2)]
    have h4 : 4 * (1 - a ^ 2) ≤ dist u' w' ^ 2 := by
      have hmul : σ ≤ (1 / 4) * dist u' w' ^ 2 := mul_le_mul_of_nonneg_right hq4 (sq_nonneg _)
      linarith only [hσ_ge, hmul]
    have hsqrt_sq : (2 * Real.sqrt (1 - a ^ 2)) ^ 2 = 4 * (1 - a ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith only [ha0, ha1])]; norm_num
    nlinarith only [h4, hsqrt_sq, Real.sqrt_nonneg (1 - a ^ 2), dist_nonneg (x := u') (y := w')]
  have hlY : 2 * Real.sqrt (1 - b ^ 2) ≤ dist u w := by
    have hq4 : sY * (1 - sY) ≤ 1 / 4 := by nlinarith only [sq_nonneg (sY - 1 / 2)]
    have h4 : 4 * (1 - b ^ 2) ≤ dist u w ^ 2 := by
      have hmul : τ ≤ (1 / 4) * dist u w ^ 2 := mul_le_mul_of_nonneg_right hq4 (sq_nonneg _)
      linarith only [hτ_ge, hmul]
    have hsqrt_sq : (2 * Real.sqrt (1 - b ^ 2)) ^ 2 = 4 * (1 - b ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith only [hb0, hb1])]; norm_num
    nlinarith only [h4, hsqrt_sq, Real.sqrt_nonneg (1 - b ^ 2), dist_nonneg (x := u) (y := w)]
  refine ⟨⟨iX, iY, hne, sX, sY, ⟨hsX0, hsX1⟩, ⟨hsY0, hsY1⟩, hdetX, hdetY, a, b,
    ⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ?_, ?_, hprod, hlX, hlY⟩⟩
  · intro ha_lt
    by_cases hd : dX ≤ 1
    · exact (min_eq_left hd).symm
    · have : a = 1 := min_eq_right (le_of_not_ge hd)
      linarith
  · intro hb_lt
    by_cases hd : dY ≤ 1
    · exact (min_eq_left hd).symm
    · have : b = 1 := min_eq_right (le_of_not_ge hd)
      linarith

/-- Pure polynomial lower bound `2.986 < lX + lY` for any Stewart opposite-edge pair under
`D² < 5.049` (so `(1 + a)(1 + b) ≤ 4049 / 2000`). -/
private lemma stewart_pair_sum_gt {a b lX lY : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hprod : (1 + a) * (1 + b) ≤ 4049 / 2000)
    (hlX1 : 1 ≤ lX) (hlY1 : 1 ≤ lY)
    (hlX2 : 2 * Real.sqrt (1 - a ^ 2) ≤ lX)
    (hlY2 : 2 * Real.sqrt (1 - b ^ 2) ≤ lY) :
    2986 / 1000 < lX + lY := by
  have hsqrt_quad : ∀ x : ℝ, x ^ 2 ≤ 3 / 4 → 1 - (2 / 3) * x ^ 2 ≤ Real.sqrt (1 - x ^ 2) := by
    intro x hx
    have hsq : (1 - (2 / 3) * x ^ 2) ^ 2 ≤ 1 - x ^ 2 := by
      have hid : (1 - x ^ 2) - (1 - (2 / 3) * x ^ 2) ^ 2 = x ^ 2 * (3 - 4 * x ^ 2) / 9 := by ring
      nlinarith [sq_nonneg x]
    have hnn : 0 ≤ 1 - (2 / 3) * x ^ 2 := by linarith
    have hsr := Real.sq_sqrt (by linarith : 0 ≤ 1 - x ^ 2)
    nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
  have hcore : ∀ x y lx ly : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → y ≤ x →
      (1 + x) * (1 + y) ≤ 4049 / 2000 →
      1 ≤ lx → 2 * Real.sqrt (1 - x ^ 2) ≤ lx → 2 * Real.sqrt (1 - y ^ 2) ≤ ly →
      2986 / 1000 < lx + ly := by
    intro x y lx ly hx0 hx1 hy0 hy1 hyx hp hlx1 hlx2 hly2
    by_cases hx866 : 866 / 1000 ≤ x
    · have hy_lt : y < 85 / 1000 := by nlinarith only [hx866, hy0, hp]
      have hsr : 996 / 1000 < Real.sqrt (1 - y ^ 2) :=
        sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hy0, hy_lt])
      linarith only [hlx1, hly2, hsr]
    · push Not at hx866
      have hx_sq : x ^ 2 ≤ 3 / 4 := by nlinarith only [hx0, hx866]
      have hy_sq : y ^ 2 ≤ 3 / 4 := by nlinarith only [hy0, hyx, hx866]
      have hqx := hsqrt_quad x hx_sq
      have hqy := hsqrt_quad y hy_sq
      have hsum_sq : x ^ 2 + y ^ 2 < 7605 / 10000 := by
        by_cases h1 : x ≤ 61 / 100
        · nlinarith only [hx0, hy0, hyx, h1]
        · push Not at h1
          by_cases h2 : x ≤ 75 / 100
          · have hy_lt : y < 258 / 1000 := by nlinarith only [h1, hy0, hp]
            nlinarith only [hx0, h2, hy0, hy_lt]
          · push Not at h2
            by_cases h3 : x ≤ 84 / 100
            · have hy_lt : y < 157 / 1000 := by nlinarith only [h2, hy0, hp]
              nlinarith only [hx0, h3, hy0, hy_lt]
            · push Not at h3
              have hy_lt : y < 1003 / 10000 := by nlinarith only [h3, hy0, hp]
              nlinarith only [hx0, hx866, hy0, hy_lt]
      linarith only [hlx2, hly2, hqx, hqy, hsum_sq]
  by_cases hba : b ≤ a
  · exact hcore a b lX lY ha0 ha1 hb0 hb1 hba hprod hlX1 hlX2 hlY2
  · have h := hcore b a lY lX hb0 hb1 ha0 ha1 (le_of_not_ge hba) (by linarith) hlY1 hlY2 hlX2
    linarith

/-- **Elimination of `|E| = 6`:** One Stewart pair among the 2 interior points forces
`Perim > 2.986 + 4 = 6.986 > 6.979 > 12 D₈ sin(π/12) ≥ Perim`. -/
private lemma not_card_extreme_six {A : Finset Plane}
    (hA : A ∈ separatedSets 8)
    (hD_lt : Metric.diam (A : Set Plane) < 1 / (2 * Real.sin (Real.pi / 14)))
    (hm : (extremePts A).card = 6) : False := by
  classical
  set E := extremePts A
  set D := Metric.diam (A : Set Plane)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hD_sq_lt : D ^ 2 < 5049 / 1000 := by
    have h8 := heptagonDiam_sq_lt
    have hD8_pos : 0 < 1 / (2 * Real.sin (Real.pi / 14)) := by
      have := sin_pi_div_14_pos; positivity
    nlinarith
  obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 6) hm
    (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hcard_sdiff : (A \ E).card = 2 := by
    rw [Finset.card_sdiff_of_subset (extremePts_subset A), hA.1, hm]
  obtain ⟨p, q, hpq_ne, hsdiff_eq⟩ := Finset.card_eq_two.1 hcard_sdiff
  have hp_mem : p ∈ A \ E := by rw [hsdiff_eq]; simp
  have hq_mem : q ∈ A \ E := by rw [hsdiff_eq]; simp
  have hp_hull : p ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp_mem).1)
  have hq_hull : q ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hq_mem).1)
  have hsepP : ∀ v ∈ E, 1 ≤ dist p v := fun v hv =>
    hsep (Finset.mem_sdiff.1 hp_mem).1 (extremePts_subset A hv)
      (fun h => (Finset.mem_sdiff.1 hp_mem).2 (h ▸ hv))
  have hsepQ : ∀ v ∈ E, 1 ≤ dist q v := fun v hv =>
    hsep (Finset.mem_sdiff.1 hq_mem).1 (extremePts_subset A hv)
      (fun h => (Finset.mem_sdiff.1 hq_mem).2 (h ▸ hv))
  have hdiamE : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D := fun u hu v hv =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hu) (extremePts_subset A hv)
  have hpq_dist : 1 ≤ dist p q :=
    hsep (Finset.mem_sdiff.1 hp_mem).1 (Finset.mem_sdiff.1 hq_mem).1 hpq_ne
  obtain ⟨R⟩ := stewart_opposite_edges P hp_hull hq_hull hpq_dist hsepP hsepQ hdiamE
  let l : Fin 6 → ℝ := fun i => dist (P.v i) (P.v (cyclicNext (by omega) i))
  have hl_ge1 : ∀ i : Fin 6, 1 ≤ l i := fun i =>
    hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
      (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
  have hpair : 2986 / 1000 < l R.iX + l R.iY :=
    stewart_pair_sum_gt R.ha.1 R.ha.2 R.hb.1 R.hb.2 (by linarith [R.hprod])
      (hl_ge1 R.iX) (hl_ge1 R.iY) R.hlX R.hlY
  let S : Finset (Fin 6) := {R.iX, R.iY}
  have hScard : S.card = 2 := Finset.card_pair R.hne
  have hsum_ge : l R.iX + l R.iY + 4 ≤ ∑ i : Fin 6, l i := by
    have hsplit : ∑ i : Fin 6, l i = (∑ i ∈ S, l i) + ∑ i ∈ Finset.univ \ S, l i := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have hSsum : ∑ i ∈ S, l i = l R.iX + l R.iY := Finset.sum_pair R.hne
    have hrest_card : (Finset.univ \ S).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
    have hrest : (4 : ℝ) ≤ ∑ i ∈ Finset.univ \ S, l i := by
      calc (4 : ℝ) = ((Finset.univ \ S).card : ℝ) * 1 := by rw [hrest_card]; norm_num
        _ = ∑ _i ∈ Finset.univ \ S, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.univ \ S, l i := Finset.sum_le_sum (fun i _ => hl_ge1 i)
    linarith
  have hperim_le := P.perim_le D hD0 hdiamE
  have h12 : (2 : ℝ) * (6 : ℕ) = 12 := by norm_num
  rw [h12] at hperim_le
  have hsin12_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcap : 12 * D * Real.sin (Real.pi / 12) < 6979 / 1000 := by
    have := reinhardt_m6_cap_lt
    nlinarith
  linarith

/-- **Two-Point-on-Edge Projection Lower Bound:** If two unit-separated points `p, q` lie on the
same closed side of a segment `[u, w]` (`u ≠ w`), are unit-separated from both endpoints `u, w`,
and approach `[u, w]` within distances `a < 1` and `b < 1`, then
`√(1 - a²) + √(1 - b²) + √(1 - max(a, b)²) ≤ dist u w`. -/
private lemma edge_two_points_lb {u w p q : Plane} {s₁ s₂ : ℝ}
    (huw : u ≠ w)
    (hs₁ : 0 ≤ s₁ ∧ s₁ ≤ 1) (hs₂ : 0 ≤ s₂ ∧ s₂ ≤ 1)
    (hp_side : 0 ≤ det2 (w - u) (p - u)) (hq_side : 0 ≤ det2 (w - u) (q - u))
    (hpq : 1 ≤ dist p q)
    (hpu : 1 ≤ dist p u) (hpw : 1 ≤ dist p w)
    (hqu : 1 ≤ dist q u) (hqw : 1 ≤ dist q w)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hd₁ : dist ((1 - s₁) • u + s₁ • w) p ≤ a)
    (hd₂ : dist ((1 - s₂) • u + s₂ • w) q ≤ b) :
    Real.sqrt (1 - a ^ 2) + Real.sqrt (1 - b ^ 2) + Real.sqrt (1 - max a b ^ 2) ≤ dist u w := by
  set L : ℝ := dist u w with hL_def
  have hL_pos : 0 < L := dist_pos.2 huw
  let e : Plane := (1 / L) • (w - u)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖w - u‖ = L := by rw [← dist_eq_norm, dist_comm]
    rw [this]; field_simp
  have hwu : w - u = L • e := by
    dsimp [e]; rw [smul_smul]; field_simp [hL_pos.ne']; simp
  have hinner_ee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hde_id : ∀ z : Plane, inner ℝ e z ^ 2 + det2 e z ^ 2 = ‖z‖ ^ 2 := fun z => by
    have := inner_sq_add_det2_sq e z
    rw [he_norm, one_pow, one_mul] at this
    exact this
  set px := inner ℝ e (p - u)
  set h₁ := det2 e (p - u)
  set qx := inner ℝ e (q - u)
  set h₂ := det2 e (q - u)
  have hh₁_nn : 0 ≤ h₁ := by
    dsimp [h₁, e]; rw [det2_smul_left]; exact mul_nonneg (by positivity) hp_side
  have hh₂_nn : 0 ≤ h₂ := by
    dsimp [h₂, e]; rw [det2_smul_left]; exact mul_nonneg (by positivity) hq_side
  have hpu_sq : 1 ≤ px ^ 2 + h₁ ^ 2 := by
    rw [hde_id (p - u), ← dist_eq_norm]; nlinarith only [hpu]
  have hpw_sq : 1 ≤ (px - L) ^ 2 + h₁ ^ 2 := by
    have hre : p - w = (p - u) - L • e := by rw [← hwu]; abel
    have h1 := hde_id (p - w)
    rw [← dist_eq_norm] at h1
    have hin : inner ℝ e (p - w) = px - L := by
      rw [hre, inner_sub_right, inner_smul_right, hinner_ee, mul_one]
    have hdt : det2 e (p - w) = h₁ := by
      rw [hre, det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero]
    rw [hin, hdt] at h1
    nlinarith only [h1, hpw]
  have hpX_sq : (px - s₁ * L) ^ 2 + h₁ ^ 2 ≤ a ^ 2 := by
    have hre : p - ((1 - s₁) • u + s₁ • w) = (p - u) - (s₁ * L) • e := by
      rw [mul_smul, ← hwu, smul_sub, sub_smul, one_smul]; abel
    have h1 := hde_id (p - ((1 - s₁) • u + s₁ • w))
    have h2 : ‖p - ((1 - s₁) • u + s₁ • w)‖ = dist ((1 - s₁) • u + s₁ • w) p := by
      rw [← dist_eq_norm, dist_comm]
    rw [h2] at h1
    have hin : inner ℝ e (p - ((1 - s₁) • u + s₁ • w)) = px - s₁ * L := by
      rw [hre, inner_sub_right, inner_smul_right, hinner_ee, mul_one]
    have hdt : det2 e (p - ((1 - s₁) • u + s₁ • w)) = h₁ := by
      rw [hre, det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero]
    rw [hin, hdt] at h1
    nlinarith only [h1, hd₁, dist_nonneg (x := (1 - s₁) • u + s₁ • w) (y := p)]
  have hpx_nn : 0 ≤ px := by
    by_contra hneg; push Not at hneg
    have hsL : 0 ≤ s₁ * L := mul_nonneg hs₁.1 hL_pos.le
    have hsq : px ^ 2 ≤ (px - s₁ * L) ^ 2 := by nlinarith only [hneg, hsL]
    nlinarith only [hpu_sq, hpX_sq, hsq, ha0, ha1]
  have hpx_le : px ≤ L := by
    by_contra hgt; push Not at hgt
    have hsL : s₁ * L ≤ L := by nlinarith only [hs₁.2, hL_pos]
    have hsq : (px - L) ^ 2 ≤ (px - s₁ * L) ^ 2 := by nlinarith only [hgt, hsL]
    nlinarith only [hpw_sq, hpX_sq, hsq, ha0, ha1]
  have hh₁_le : h₁ ≤ a := by nlinarith only [hpX_sq, sq_nonneg (px - s₁ * L), hh₁_nn, ha0]
  have hpx_lb : Real.sqrt (1 - a ^ 2) ≤ px :=
    sqrt_le_of_le_sq (by nlinarith only [ha0, ha1]) hpx_nn
      (by nlinarith only [hpu_sq, hh₁_nn, hh₁_le])
  have hLpx_lb : Real.sqrt (1 - a ^ 2) ≤ L - px :=
    sqrt_le_of_le_sq (by nlinarith only [ha0, ha1]) (by linarith only [hpx_le])
      (by nlinarith only [hpw_sq, hh₁_nn, hh₁_le])
  have hqu_sq : 1 ≤ qx ^ 2 + h₂ ^ 2 := by
    rw [hde_id (q - u), ← dist_eq_norm]; nlinarith only [hqu]
  have hqw_sq : 1 ≤ (qx - L) ^ 2 + h₂ ^ 2 := by
    have hre : q - w = (q - u) - L • e := by rw [← hwu]; abel
    have h1 := hde_id (q - w)
    rw [← dist_eq_norm] at h1
    have hin : inner ℝ e (q - w) = qx - L := by
      rw [hre, inner_sub_right, inner_smul_right, hinner_ee, mul_one]
    have hdt : det2 e (q - w) = h₂ := by
      rw [hre, det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero]
    rw [hin, hdt] at h1
    nlinarith only [h1, hqw]
  have hqY_sq : (qx - s₂ * L) ^ 2 + h₂ ^ 2 ≤ b ^ 2 := by
    have hre : q - ((1 - s₂) • u + s₂ • w) = (q - u) - (s₂ * L) • e := by
      rw [mul_smul, ← hwu, smul_sub, sub_smul, one_smul]; abel
    have h1 := hde_id (q - ((1 - s₂) • u + s₂ • w))
    have h2 : ‖q - ((1 - s₂) • u + s₂ • w)‖ = dist ((1 - s₂) • u + s₂ • w) q := by
      rw [← dist_eq_norm, dist_comm]
    rw [h2] at h1
    have hin : inner ℝ e (q - ((1 - s₂) • u + s₂ • w)) = qx - s₂ * L := by
      rw [hre, inner_sub_right, inner_smul_right, hinner_ee, mul_one]
    have hdt : det2 e (q - ((1 - s₂) • u + s₂ • w)) = h₂ := by
      rw [hre, det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero]
    rw [hin, hdt] at h1
    nlinarith only [h1, hd₂, dist_nonneg (x := (1 - s₂) • u + s₂ • w) (y := q)]
  have hqx_nn : 0 ≤ qx := by
    by_contra hneg; push Not at hneg
    have hsL : 0 ≤ s₂ * L := mul_nonneg hs₂.1 hL_pos.le
    have hsq : qx ^ 2 ≤ (qx - s₂ * L) ^ 2 := by nlinarith only [hneg, hsL]
    nlinarith only [hqu_sq, hqY_sq, hsq, hb0, hb1]
  have hqx_le : qx ≤ L := by
    by_contra hgt; push Not at hgt
    have hsL : s₂ * L ≤ L := by nlinarith only [hs₂.2, hL_pos]
    have hsq : (qx - L) ^ 2 ≤ (qx - s₂ * L) ^ 2 := by nlinarith only [hgt, hsL]
    nlinarith only [hqw_sq, hqY_sq, hsq, hb0, hb1]
  have hh₂_le : h₂ ≤ b := by nlinarith only [hqY_sq, sq_nonneg (qx - s₂ * L), hh₂_nn, hb0]
  have hqx_lb : Real.sqrt (1 - b ^ 2) ≤ qx :=
    sqrt_le_of_le_sq (by nlinarith only [hb0, hb1]) hqx_nn
      (by nlinarith only [hqu_sq, hh₂_nn, hh₂_le])
  have hLqx_lb : Real.sqrt (1 - b ^ 2) ≤ L - qx :=
    sqrt_le_of_le_sq (by nlinarith only [hb0, hb1]) (by linarith only [hqx_le])
      (by nlinarith only [hqw_sq, hh₂_nn, hh₂_le])
  have hpq_sq : 1 ≤ (px - qx) ^ 2 + (h₁ - h₂) ^ 2 := by
    have hre : p - q = (p - u) - (q - u) := by abel
    have h1 := hde_id (p - q)
    rw [← dist_eq_norm] at h1
    have hin : inner ℝ e (p - q) = px - qx := by rw [hre, inner_sub_right]
    have hdt : det2 e (p - q) = h₁ - h₂ := by rw [hre, det2_sub_right]
    rw [hin, hdt] at h1
    nlinarith only [h1, hpq]
  have hdiff_h : (h₁ - h₂) ^ 2 ≤ max a b ^ 2 := by
    have hm1 : h₁ ≤ max a b := le_trans hh₁_le (le_max_left a b)
    have hm2 : h₂ ≤ max a b := le_trans hh₂_le (le_max_right a b)
    nlinarith only [hh₁_nn, hh₂_nn, hm1, hm2]
  have hmax_lt1 : max a b < 1 := max_lt ha1 hb1
  have hmax_nn : 0 ≤ max a b := le_trans ha0 (le_max_left a b)
  have hdiff_x : Real.sqrt (1 - max a b ^ 2) ≤ |px - qx| :=
    sqrt_le_of_le_sq (by nlinarith only [hmax_nn, hmax_lt1]) (abs_nonneg (px - qx))
      (by rw [sq_abs]; linarith only [hpq_sq, hdiff_h])
  by_cases hpqx : px ≤ qx
  · rw [abs_of_nonpos (by linarith only [hpqx])] at hdiff_x
    linarith only [hpx_lb, hLqx_lb, hdiff_x]
  · rw [abs_of_pos (by linarith only [hpqx])] at hdiff_x
    linarith only [hqx_lb, hLpx_lb, hdiff_x]

/-- Helper: sum of `l : Fin 5 → ℝ` lower-bounded by any 2 distinct edges plus `3`. -/
private lemma sum_fin5_pair_ge {l : Fin 5 → ℝ} (hl1 : ∀ i, 1 ≤ l i) {i j : Fin 5} (hij : i ≠ j) :
    l i + l j + 3 ≤ ∑ k : Fin 5, l k := by
  classical
  let S : Finset (Fin 5) := {i, j}
  have hScard : S.card = 2 := Finset.card_pair hij
  have hsplit : ∑ k : Fin 5, l k = (∑ k ∈ S, l k) + ∑ k ∈ Finset.univ \ S, l k := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hSsum : ∑ k ∈ S, l k = l i + l j := Finset.sum_pair hij
  have hrcard : (Finset.univ \ S).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hrest : (3 : ℝ) ≤ ∑ k ∈ Finset.univ \ S, l k := by
    calc (3 : ℝ) = ((Finset.univ \ S).card : ℝ) * 1 := by rw [hrcard]; norm_num
      _ = ∑ _k ∈ Finset.univ \ S, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.univ \ S, l k := Finset.sum_le_sum (fun k _ => hl1 k)
  linarith

/-- Helper: sum of `l : Fin 5 → ℝ` lower-bounded by any 3 pairwise distinct edges plus `2`. -/
private lemma sum_fin5_triple_ge {l : Fin 5 → ℝ} (hl1 : ∀ i, 1 ≤ l i)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l i + l j + l k + 2 ≤ ∑ r : Fin 5, l r := by
  classical
  let S : Finset (Fin 5) := {i, j, k}
  have hi_not : i ∉ ({j, k} : Finset (Fin 5)) := by simp [hij, hik]
  have hScard : S.card = 3 := by
    rw [show S = insert i {j, k} from rfl, Finset.card_insert_of_notMem hi_not,
      Finset.card_pair hjk]
  have hSsum : ∑ r ∈ S, l r = l i + l j + l k := by
    rw [show S = insert i {j, k} from rfl, Finset.sum_insert hi_not, Finset.sum_pair hjk]; ring
  have hsplit : ∑ r : Fin 5, l r = (∑ r ∈ S, l r) + ∑ r ∈ Finset.univ \ S, l r := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hrcard : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hrest : (2 : ℝ) ≤ ∑ r ∈ Finset.univ \ S, l r := by
    calc (2 : ℝ) = ((Finset.univ \ S).card : ℝ) * 1 := by rw [hrcard]; norm_num
      _ = ∑ _r ∈ Finset.univ \ S, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ Finset.univ \ S, l r := Finset.sum_le_sum (fun r _ => hl1 r)
  linarith

/-- Helper: sum of `l : Fin 5 → ℝ` lower-bounded by any 4 pairwise distinct edges plus `1`. -/
private lemma sum_fin5_quad_ge {l : Fin 5 → ℝ} (hl1 : ∀ i, 1 ≤ l i)
    {i₁ j₁ i₂ j₂ : Fin 5}
    (h1 : i₁ ≠ j₁) (h2 : i₁ ≠ i₂) (h3 : i₁ ≠ j₂)
    (h4 : j₁ ≠ i₂) (h5 : j₁ ≠ j₂) (h6 : i₂ ≠ j₂) :
    l i₁ + l j₁ + l i₂ + l j₂ + 1 ≤ ∑ r : Fin 5, l r := by
  classical
  let S : Finset (Fin 5) := {i₁, j₁, i₂, j₂}
  have hi₁_not : i₁ ∉ ({j₁, i₂, j₂} : Finset (Fin 5)) := by simp [h1, h2, h3]
  have hj₁_not : j₁ ∉ ({i₂, j₂} : Finset (Fin 5)) := by simp [h4, h5]
  have hScard : S.card = 4 := by
    rw [show S = insert i₁ (insert j₁ {i₂, j₂}) from rfl,
      Finset.card_insert_of_notMem hi₁_not, Finset.card_insert_of_notMem hj₁_not,
      Finset.card_pair h6]
  have hSsum : ∑ r ∈ S, l r = l i₁ + l j₁ + l i₂ + l j₂ := by
    rw [show S = insert i₁ (insert j₁ {i₂, j₂}) from rfl,
      Finset.sum_insert hi₁_not, Finset.sum_insert hj₁_not, Finset.sum_pair h6]; ring
  have hsplit : ∑ r : Fin 5, l r = (∑ r ∈ S, l r) + ∑ r ∈ Finset.univ \ S, l r := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hrcard : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hrest : (1 : ℝ) ≤ ∑ r ∈ Finset.univ \ S, l r := by
    calc (1 : ℝ) = ((Finset.univ \ S).card : ℝ) * 1 := by rw [hrcard]; norm_num
      _ = ∑ _r ∈ Finset.univ \ S, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ Finset.univ \ S, l r := Finset.sum_le_sum (fun r _ => hl1 r)
  linarith

/-- Triangle case for `|E| = 5`: if 3 pairwise distinct edges `i₀, i₁, i₂` satisfy
`l i₀ ≤ l i₁ ≤ l i₂` and the smallest pair `{i₀, i₁}` comes from a Stewart pair with
`(1 + a)(1 + b) ≤ 4049 / 2000`, then `∑ l > 6.944`. -/
private lemma m5_triangle_contradiction {l : Fin 5 → ℝ}
    (hl1 : ∀ i, 1 ≤ l i) (hperim : ∑ i : Fin 5, l i < 6944 / 1000)
    {i₀ i₁ i₂ : Fin 5} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hle01 : l i₀ ≤ l i₁) (hle12 : l i₁ ≤ l i₂)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hprod : (1 + a) * (1 + b) ≤ 4049 / 2000)
    (hl_a : 2 * Real.sqrt (1 - a ^ 2) ≤ l i₀) (hl_b : 2 * Real.sqrt (1 - b ^ 2) ≤ l i₁)
    (hpair : 2986 / 1000 < l i₀ + l i₁) : False := by
  have htri : l i₀ + l i₁ + l i₂ < 4944 / 1000 := by
    linarith [sum_fin5_triple_ge hl1 h01 h02 h12]
  set M := max a b
  set m_ := min a b
  have hM_nn : 0 ≤ M := le_trans ha0 (le_max_left a b)
  have hm_nn : 0 ≤ m_ := le_min ha0 hb0
  have hM_le1 : M ≤ 1 := max_le ha1 hb1
  have hm_le1 : m_ ≤ 1 := le_trans (min_le_left a b) ha1
  have hMm_prod : (1 + M) * (1 + m_) ≤ 4049 / 2000 := by
    by_cases hab : a ≤ b
    · rw [show M = b from max_eq_right hab, show m_ = a from min_eq_left hab]; linarith
    · rw [show M = a from max_eq_left (le_of_not_ge hab),
        show m_ = b from min_eq_right (le_of_not_ge hab)]; linarith
  have hl0_ge : 2 * Real.sqrt (1 - M ^ 2) ≤ l i₀ := by
    have : Real.sqrt (1 - M ^ 2) ≤ Real.sqrt (1 - a ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [le_max_left a b])
    linarith
  have hl1_ge : 2 * Real.sqrt (1 - m_ ^ 2) ≤ l i₁ := by
    by_cases hab : a ≤ b
    · rw [show m_ = a from min_eq_left hab]; linarith
    · rw [show m_ = b from min_eq_right (le_of_not_ge hab)]; linarith
  by_cases hM5 : M ≤ 1 / 2
  · have hsr : 86 / 100 < Real.sqrt (1 - M ^ 2) :=
      sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hM_nn, hM5])
    linarith only [htri, hle01, hle12, hl0_ge, hsr]
  · push Not at hM5
    by_cases hM7 : M ≤ 7 / 10
    · have hsr0 : 71 / 100 < Real.sqrt (1 - M ^ 2) :=
        sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hM_nn, hM7])
      have hm_lt : m_ < 35 / 100 := by nlinarith only [hM5, hm_nn, hMm_prod]
      have hsr1 : 93 / 100 < Real.sqrt (1 - m_ ^ 2) :=
        sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hm_nn, hm_lt])
      linarith only [htri, hle12, hl0_ge, hl1_ge, hsr0, hsr1]
    · push Not at hM7
      have hm_lt : m_ < 191 / 1000 := by nlinarith only [hM7, hm_nn, hMm_prod]
      have hsr1 : 981 / 1000 < Real.sqrt (1 - m_ ^ 2) :=
        sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hm_nn, hm_lt])
      linarith only [htri, hle12, hpair, hl1_ge, hsr1]

/-- Symmetric wrapper for `m5_triangle_contradiction` that does not require pre-sorting `l`
or ordering the pair `(i₀, i₁)`. -/
private lemma m5_triangle_unordered {E : Finset Plane} {P : CyclicPoly E 5} {D : ℝ}
    {q₁ q₂ q₃ : Plane}
    (hD_sq : D ^ 2 < 5049 / 1000)
    (hl1 : ∀ i : Fin 5, 1 ≤ dist (P.v i) (P.v (cyclicNext (by omega) i)))
    (hperim : ∑ i : Fin 5, dist (P.v i) (P.v (cyclicNext (by omega) i)) < 6944 / 1000)
    (R12 : RayPair P D q₁ q₂) (R23 : RayPair P D q₂ q₃) (R31 : RayPair P D q₃ q₁)
    {i₀ i₁ i₂ : Fin 5} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hhas : ∀ x y : Fin 5, x ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) →
      y ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) → x ≠ y →
      ∃ p q : Plane, ∃ R : RayPair P D p q, (R.iX = x ∧ R.iY = y) ∨ (R.iX = y ∧ R.iY = x)) :
    False := by
  let l : Fin 5 → ℝ := fun i => dist (P.v i) (P.v (cyclicNext (by omega) i))
  have hgo : ∀ a b c : Fin 5,
      a ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) → b ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) →
      a ≠ b → a ≠ c → b ≠ c → l a ≤ l b → l b ≤ l c → False := by
    intro a b c ha hb hab hac hbc hlab hlbc
    obtain ⟨p, q, R, hR⟩ := hhas a b ha hb hab
    have hprod : (1 + R.a) * (1 + R.b) ≤ 4049 / 2000 := by linarith [R.hprod]
    rcases hR with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · have hlX : 2 * Real.sqrt (1 - R.a ^ 2) ≤ l a := by simpa [l, hX] using R.hlX
      have hlY : 2 * Real.sqrt (1 - R.b ^ 2) ≤ l b := by simpa [l, hY] using R.hlY
      have hpair := stewart_pair_sum_gt R.ha.1 R.ha.2 R.hb.1 R.hb.2 hprod (hl1 a) (hl1 b) hlX hlY
      exact m5_triangle_contradiction hl1 hperim hab hac hbc hlab hlbc
        R.ha.1 R.ha.2 R.hb.1 R.hb.2 hprod hlX hlY hpair
    · have hlX : 2 * Real.sqrt (1 - R.a ^ 2) ≤ l b := by simpa [l, hX] using R.hlX
      have hlY : 2 * Real.sqrt (1 - R.b ^ 2) ≤ l a := by simpa [l, hY] using R.hlY
      have hpair := stewart_pair_sum_gt R.hb.1 R.hb.2 R.ha.1 R.ha.2 (by linarith)
        (hl1 a) (hl1 b) hlY hlX
      exact m5_triangle_contradiction hl1 hperim hab hac hbc hlab hlbc
        R.hb.1 R.hb.2 R.ha.1 R.ha.2 (by linarith) hlY hlX hpair
  have _ := (R12, R23, R31)
  have hm0 : i₀ ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) := by simp
  have hm1 : i₁ ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) := by simp
  have hm2 : i₂ ∈ ({i₀, i₁, i₂} : Finset (Fin 5)) := by simp
  by_cases h01l : l i₀ ≤ l i₁
  · by_cases h12l : l i₁ ≤ l i₂
    · exact hgo i₀ i₁ i₂ hm0 hm1 h01 h02 h12 h01l h12l
    · by_cases h02l : l i₀ ≤ l i₂
      · exact hgo i₀ i₂ i₁ hm0 hm2 h02 h01 h12.symm h02l (le_of_not_ge h12l)
      · exact hgo i₂ i₀ i₁ hm2 hm0 h02.symm h12.symm h01 (le_of_not_ge h02l) h01l
  · by_cases h02l : l i₀ ≤ l i₂
    · exact hgo i₁ i₀ i₂ hm1 hm0 h01.symm h12 h02 (le_of_not_ge h01l) h02l
    · by_cases h12l : l i₁ ≤ l i₂
      · exact hgo i₁ i₂ i₀ hm1 hm2 h12 h01.symm h02.symm h12l (le_of_not_ge h02l)
      · exact hgo i₂ i₁ i₀ hm2 hm1 h12.symm h02.symm h01.symm (le_of_not_ge h12l) (le_of_not_ge h01l)

/-- Star case for `|E| = 5` once `q₁, q₂, q₃` are height-ordered relative to the common edge `e₀`
so that all three `RayPair`s hit `e₀` on their `iX` side (`Q₃₁.iX = Q₃₂.iX = Q₂₁.iX = e₀`). -/
private lemma m5_star_ordered {E : Finset Plane} {P : CyclicPoly E 5} {D : ℝ}
    {q₁ q₂ q₃ : Plane} {e₀ : Fin 5}
    (hD_lt : D < 2247 / 1000) (hD_sq : D ^ 2 < 5049 / 1000)
    (hq₁_hull : q₁ ∈ convexHull ℝ (E : Set Plane))
    (hq₂_hull : q₂ ∈ convexHull ℝ (E : Set Plane))
    (hq₃_hull : q₃ ∈ convexHull ℝ (E : Set Plane))
    (hsep₁ : ∀ v ∈ E, 1 ≤ dist q₁ v)
    (hsep₂ : ∀ v ∈ E, 1 ≤ dist q₂ v)
    (hsep₃ : ∀ v ∈ E, 1 ≤ dist q₃ v)
    (hd12 : 1 ≤ dist q₁ q₂) (hd23 : 1 ≤ dist q₂ q₃)
    (hl1 : ∀ i : Fin 5, 1 ≤ dist (P.v i) (P.v (cyclicNext (by omega) i)))
    (hlD : ∀ i : Fin 5, dist (P.v i) (P.v (cyclicNext (by omega) i)) ≤ D)
    (hperim : ∑ i : Fin 5, dist (P.v i) (P.v (cyclicNext (by omega) i)) < 6944 / 1000)
    (Q31 : RayPair P D q₁ q₃) (Q32 : RayPair P D q₂ q₃) (Q21 : RayPair P D q₁ q₂)
    (he31 : Q31.iX = e₀) (he32 : Q32.iX = e₀) (he21 : Q21.iX = e₀) : False := by
  let l : Fin 5 → ℝ := fun i => dist (P.v i) (P.v (cyclicNext (by omega) i))
  have hl_lt : ∀ i : Fin 5, l i < 2247 / 1000 := fun i => lt_of_le_of_lt (hlD i) hD_lt
  have hne_v : ∀ i : Fin 5, P.v i ≠ P.v (cyclicNext (by omega) i) := fun i h =>
    (cyclicNext_ne_self (by omega) i).symm (P.v_inj h)
  have he_a_ne : Q31.iY ≠ e₀ := he31 ▸ Q31.hne.symm
  have he_b_ne : Q32.iY ≠ e₀ := he32 ▸ Q32.hne.symm
  have he_c_ne : Q21.iY ≠ e₀ := he21 ▸ Q21.hne.symm
  have hpair32 : 2986 / 1000 < l e₀ + l Q32.iY := by
    have hlX : 2 * Real.sqrt (1 - Q32.a ^ 2) ≤ l e₀ := by simpa [l, he32] using Q32.hlX
    exact stewart_pair_sum_gt Q32.ha.1 Q32.ha.2 Q32.hb.1 Q32.hb.2 (by linarith [Q32.hprod])
      (hl1 e₀) (hl1 Q32.iY) hlX Q32.hlY
  have hpair21 : 2986 / 1000 < l e₀ + l Q21.iY := by
    have hlX : 2 * Real.sqrt (1 - Q21.a ^ 2) ≤ l e₀ := by simpa [l, he21] using Q21.hlX
    exact stewart_pair_sum_gt Q21.ha.1 Q21.ha.2 Q21.hb.1 Q21.hb.2 (by linarith [Q21.hprod])
      (hl1 e₀) (hl1 Q21.iY) hlX Q21.hlY
  -- Helper: from `73/100 < x` and `(1 + x)(1 + y) ≤ 4049/2000`, deduce `y < 171/1000` and `√(1 - y²) > 985/1000`.
  have h73_opp : ∀ {x y : ℝ}, 0 ≤ y → 73 / 100 < x → 1 + 2 * (1 + x) * (1 + y) ≤ D ^ 2 →
      y < 171 / 1000 ∧ 985 / 1000 < Real.sqrt (1 - y ^ 2) := by
    intro x y hy0 hx hp
    have hy_lt : y < 171 / 1000 := by nlinarith only [hy0, hx, hp, hD_sq]
    have hsr : 985 / 1000 < Real.sqrt (1 - y ^ 2) :=
      sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hy0, hy_lt])
    exact ⟨hy_lt, hsr⟩
  -- Subcase 1: `(Q31.a ≤ 73/100 ∨ Q21.a ≤ 73/100) ∧ Q32.a ≤ 73/100`
  by_cases ha2 : Q32.a ≤ 73 / 100
  · by_cases ha13 : Q31.a ≤ 73 / 100 ∨ Q21.a ≤ 73 / 100
    · -- Unified Subcase 1 helper for `u` (at `q₁` on `e₀`) and `v = Q32.a` (at `q₂` on `e₀`)
      have hsub1 : ∀ (u bu : ℝ) (su : ℝ) (eu : Fin 5),
          0 ≤ u → u ≤ 73 / 100 → 0 ≤ bu → eu ≠ e₀ →
          0 ≤ su ∧ su ≤ 1 →
          dist ((1 - su) • P.v e₀ + su • P.v (cyclicNext (by omega) e₀)) q₁ = u →
          1 + 2 * (1 + u) * (1 + bu) ≤ D ^ 2 →
          2 * Real.sqrt (1 - bu ^ 2) ≤ l eu → False := by
        intro u bu su eu hu0 hu73 hbu0 heu_ne hsu hdu hpu hlbu
        have hv_dist : dist ((1 - Q32.sX) • P.v e₀ + Q32.sX • P.v (cyclicNext (by omega) e₀)) q₂ =
            Q32.a := by
          have h := Q32.hdistX (by linarith only [ha2])
          simpa [he32] using h
        have hlb : Real.sqrt (1 - u ^ 2) + Real.sqrt (1 - Q32.a ^ 2) +
            Real.sqrt (1 - max u Q32.a ^ 2) ≤ l e₀ :=
          edge_two_points_lb (hne_v e₀) hsu Q32.hsX
            (P.support_nonneg e₀ q₁ hq₁_hull) (P.support_nonneg e₀ q₂ hq₂_hull)
            hd12 (hsep₁ _ (P.v_mem e₀)) (hsep₁ _ (P.v_mem _))
            (hsep₂ _ (P.v_mem e₀)) (hsep₂ _ (P.v_mem _))
            hu0 (by linarith only [hu73]) Q32.ha.1 (by linarith only [ha2]) hdu.le hv_dist.le
        have hsr73 : ∀ x : ℝ, 0 ≤ x → x ≤ 73 / 100 → 683 / 1000 < Real.sqrt (1 - x ^ 2) :=
          fun x hx0 hx73 => sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hx0, hx73])
        have hl_e0_ge : 2049 / 1000 < l e₀ := by
          have h1 := hsr73 u hu0 hu73
          have h2 := hsr73 Q32.a Q32.ha.1 ha2
          have h3 := hsr73 (max u Q32.a) (le_trans hu0 (le_max_left _ _)) (max_le hu73 ha2)
          linarith only [hlb, h1, h2, h3]
        have hmax_gt : 662 / 1000 < max u Q32.a := by
          by_contra hle; push Not at hle
          have hsr662 : ∀ x : ℝ, 0 ≤ x → x ≤ 662 / 1000 → 749 / 1000 < Real.sqrt (1 - x ^ 2) :=
            fun x hx0 hx662 => sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hx0, hx662])
          have h1 := hsr662 u hu0 (le_trans (le_max_left _ _) hle)
          have h2 := hsr662 Q32.a Q32.ha.1 (le_trans (le_max_right _ _) hle)
          have h3 := hsr662 (max u Q32.a) (le_trans hu0 (le_max_left _ _)) hle
          linarith only [hlb, h1, h2, h3, hl_lt e₀]
        have h662_opp : ∀ {x y : ℝ} {ey : Fin 5},
            0 ≤ y → 662 / 1000 < x → ey ≠ e₀ →
            1 + 2 * (1 + x) * (1 + y) ≤ D ^ 2 → 2 * Real.sqrt (1 - y ^ 2) ≤ l ey → False := by
          intro x y ey hy0 hx hey hp hly
          have hy_lt : y < 219 / 1000 := by nlinarith only [hy0, hx, hp, hD_sq]
          have hsr : 975 / 1000 < Real.sqrt (1 - y ^ 2) :=
            sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hy0, hy_lt])
          have hsum := sum_fin5_pair_ge hl1 hey.symm
          linarith only [hl_e0_ge, hly, hsr, hsum, hperim]
        rcases lt_max_iff.1 hmax_gt with hu_gt | hv_gt
        · exact h662_opp hbu0 hu_gt heu_ne hpu hlbu
        · exact h662_opp Q32.hb.1 hv_gt he_b_ne Q32.hprod Q32.hlY
      rcases ha13 with ha1 | ha3
      · exact hsub1 Q31.a Q31.b Q31.sX Q31.iY Q31.ha.1 ha1 Q31.hb.1 he_a_ne Q31.hsX
          (by simpa [he31] using Q31.hdistX (by linarith only [ha1])) Q31.hprod Q31.hlY
      · exact hsub1 Q21.a Q21.b Q21.sX Q21.iY Q21.ha.1 ha3 Q21.hb.1 he_c_ne Q21.hsX
          (by simpa [he21] using Q21.hdistX (by linarith only [ha3])) Q21.hprod Q21.hlY
    · -- Subcase 3: `73/100 < Q31.a ∧ 73/100 < Q21.a`
      push Not at ha13
      obtain ⟨hb1_lt, hsr1⟩ := h73_opp Q31.hb.1 ha13.1 Q31.hprod
      obtain ⟨hb3_lt, hsr3⟩ := h73_opp Q21.hb.1 ha13.2 Q21.hprod
      have hl_a : 1970 / 1000 < l Q31.iY := by linarith only [Q31.hlY, hsr1]
      have hl_c : 1970 / 1000 < l Q21.iY := by linarith only [Q21.hlY, hsr3]
      by_cases heac : Q31.iY = Q21.iY
      · have hdist1 : dist ((1 - Q31.sY) • P.v Q31.iY + Q31.sY • P.v (cyclicNext (by omega) Q31.iY)) q₃ =
            Q31.b := Q31.hdistY (by linarith only [hb1_lt])
        have hdist3 : dist ((1 - Q21.sY) • P.v Q31.iY + Q21.sY • P.v (cyclicNext (by omega) Q31.iY)) q₂ =
            Q21.b := by
          have h := Q21.hdistY (by linarith only [hb3_lt])
          simpa [heac] using h
        have hlb : Real.sqrt (1 - Q31.b ^ 2) + Real.sqrt (1 - Q21.b ^ 2) +
            Real.sqrt (1 - max Q31.b Q21.b ^ 2) ≤ l Q31.iY :=
          edge_two_points_lb (hne_v Q31.iY) Q31.hsY Q21.hsY
            (P.support_nonneg Q31.iY q₃ hq₃_hull) (P.support_nonneg Q31.iY q₂ hq₂_hull)
            (by rw [dist_comm]; exact hd23)
            (hsep₃ _ (P.v_mem Q31.iY)) (hsep₃ _ (P.v_mem _))
            (hsep₂ _ (P.v_mem Q31.iY)) (hsep₂ _ (P.v_mem _))
            Q31.hb.1 (by linarith only [hb1_lt]) Q21.hb.1 (by linarith only [hb3_lt]) hdist1.le hdist3.le
        have hsr_max : 985 / 1000 < Real.sqrt (1 - max Q31.b Q21.b ^ 2) := by
          have hmax_lt : max Q31.b Q21.b < 171 / 1000 := max_lt hb1_lt hb3_lt
          have hmax_nn : 0 ≤ max Q31.b Q21.b := le_trans Q31.hb.1 (le_max_left _ _)
          exact sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hmax_nn, hmax_lt])
        linarith only [hlb, hsr1, hsr3, hsr_max, hl_lt Q31.iY]
      · by_cases heba : Q32.iY = Q31.iY
        · have hebc : Q32.iY ≠ Q21.iY := heba ▸ heac
          have hsum := sum_fin5_triple_ge hl1 he_b_ne.symm he_c_ne.symm hebc
          linarith only [hpair32, hl_c, hsum, hperim]
        · have hsum := sum_fin5_triple_ge hl1 he_b_ne.symm he_a_ne.symm heba
          linarith only [hpair32, hl_a, hsum, hperim]
  · -- Subcase 2: `73/100 < Q32.a`
    push Not at ha2
    obtain ⟨hb2_lt, hsr2⟩ := h73_opp Q32.hb.1 ha2 Q32.hprod
    have hl_b : 1970 / 1000 < l Q32.iY := by linarith only [Q32.hlY, hsr2]
    by_cases hecb : Q21.iY = Q32.iY
    · by_cases hb3 : Q21.b ≤ 77 / 100
      · have hdist2 : dist ((1 - Q32.sY) • P.v Q32.iY + Q32.sY • P.v (cyclicNext (by omega) Q32.iY)) q₃ =
            Q32.b := Q32.hdistY (by linarith only [hb2_lt])
        have hdist3 : dist ((1 - Q21.sY) • P.v Q32.iY + Q21.sY • P.v (cyclicNext (by omega) Q32.iY)) q₂ =
            Q21.b := by
          have h := Q21.hdistY (by linarith only [hb3])
          simpa [hecb] using h
        have hlb : Real.sqrt (1 - Q32.b ^ 2) + Real.sqrt (1 - Q21.b ^ 2) +
            Real.sqrt (1 - max Q32.b Q21.b ^ 2) ≤ l Q32.iY :=
          edge_two_points_lb (hne_v Q32.iY) Q32.hsY Q21.hsY
            (P.support_nonneg Q32.iY q₃ hq₃_hull) (P.support_nonneg Q32.iY q₂ hq₂_hull)
            (by rw [dist_comm]; exact hd23)
            (hsep₃ _ (P.v_mem Q32.iY)) (hsep₃ _ (P.v_mem _))
            (hsep₂ _ (P.v_mem Q32.iY)) (hsep₂ _ (P.v_mem _))
            Q32.hb.1 (by linarith only [hb2_lt]) Q21.hb.1 (by linarith only [hb3]) hdist2.le hdist3.le
        have hsr77 : ∀ x : ℝ, 0 ≤ x → x ≤ 77 / 100 → 638 / 1000 < Real.sqrt (1 - x ^ 2) :=
          fun x hx0 hx77 => sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [hx0, hx77])
        have h1 := hsr77 Q21.b Q21.hb.1 hb3
        have h2 := hsr77 (max Q32.b Q21.b) (le_trans Q32.hb.1 (le_max_left _ _))
          (max_le (by linarith only [hb2_lt]) hb3)
        linarith only [hlb, hsr2, h1, h2, hl_lt Q32.iY]
      · push Not at hb3
        have ha3_lt : Q21.a < 144 / 1000 := by nlinarith only [Q21.ha.1, hb3, Q21.hprod, hD_sq]
        have hsr3 : 989 / 1000 < Real.sqrt (1 - Q21.a ^ 2) :=
          sqrt_gt_of_lt_sq (by norm_num) (by nlinarith only [Q21.ha.1, ha3_lt])
        have hl_e0 : 1978 / 1000 < l e₀ := by
          have hlX : 2 * Real.sqrt (1 - Q21.a ^ 2) ≤ l e₀ := by simpa [l, he21] using Q21.hlX
          linarith only [hlX, hsr3]
        have hsum := sum_fin5_pair_ge hl1 he_b_ne.symm
        linarith only [hl_e0, hl_b, hsum, hperim]
    · have hsum := sum_fin5_triple_ge hl1 he_c_ne.symm he_b_ne.symm hecb
      linarith only [hpair21, hl_b, hsum, hperim]

/-- Star case wrapper: sorts `{p₁, p₂, p₃}` by signed height `H(x) = det2 (edge e₀) (x - v e₀)`
and orientates the existing three `RayPair`s so `e₀` lies on the `iX` side of all three. -/
private lemma m5_star_contradiction {E : Finset Plane} {P : CyclicPoly E 5} {D : ℝ}
    {p₁ p₂ p₃ : Plane} {e₀ : Fin 5}
    (hD_lt : D < 2247 / 1000) (hD_sq : D ^ 2 < 5049 / 1000)
    (hp₁_hull : p₁ ∈ convexHull ℝ (E : Set Plane))
    (hp₂_hull : p₂ ∈ convexHull ℝ (E : Set Plane))
    (hp₃_hull : p₃ ∈ convexHull ℝ (E : Set Plane))
    (hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v)
    (hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v)
    (hsep₃ : ∀ v ∈ E, 1 ≤ dist p₃ v)
    (hd12 : 1 ≤ dist p₁ p₂) (hd23 : 1 ≤ dist p₂ p₃) (hd31 : 1 ≤ dist p₃ p₁)
    (hl1 : ∀ i : Fin 5, 1 ≤ dist (P.v i) (P.v (cyclicNext (by omega) i)))
    (hlD : ∀ i : Fin 5, dist (P.v i) (P.v (cyclicNext (by omega) i)) ≤ D)
    (hperim : ∑ i : Fin 5, dist (P.v i) (P.v (cyclicNext (by omega) i)) < 6944 / 1000)
    (R12 : RayPair P D p₁ p₂) (R23 : RayPair P D p₂ p₃) (R31 : RayPair P D p₃ p₁)
    (he12 : R12.iX = e₀ ∨ R12.iY = e₀)
    (he23 : R23.iX = e₀ ∨ R23.iY = e₀)
    (he31 : R31.iX = e₀ ∨ R31.iY = e₀) : False := by
  let H : Plane → ℝ := fun x =>
    det2 (P.v (cyclicNext (by omega) e₀) - P.v e₀) (x - P.v e₀)
  have hforce : ∀ {x y : Plane} (R : RayPair P D x y),
      H x ≤ H y → (R.iX = e₀ ∨ R.iY = e₀) → R.iX = e₀ := by
    intro x y R hH hmem
    rcases hmem with hX | hY
    · exact hX
    · exfalso
      have hdet : det2 (P.v (cyclicNext (by omega) e₀) - P.v e₀) (y - x) < 0 := by
        simpa [hY] using R.hdetY
      have hsub : H y - H x = det2 (P.v (cyclicNext (by omega) e₀) - P.v e₀) (y - x) := by
        dsimp [H]; rw [← det2_sub_right]; congr 1; abel
      linarith
  have hgo : ∀ (q₁ q₂ q₃ : Plane)
      (hq₁ : q₁ ∈ convexHull ℝ (E : Set Plane))
      (hq₂ : q₂ ∈ convexHull ℝ (E : Set Plane))
      (hq₃ : q₃ ∈ convexHull ℝ (E : Set Plane))
      (hs₁ : ∀ v ∈ E, 1 ≤ dist q₁ v)
      (hs₂ : ∀ v ∈ E, 1 ≤ dist q₂ v)
      (hs₃ : ∀ v ∈ E, 1 ≤ dist q₃ v)
      (hd12' : 1 ≤ dist q₁ q₂) (hd23' : 1 ≤ dist q₂ q₃)
      (Q31 : RayPair P D q₁ q₃) (Q32 : RayPair P D q₂ q₃) (Q21 : RayPair P D q₁ q₂),
      H q₁ ≤ H q₂ → H q₂ ≤ H q₃ →
      (Q31.iX = e₀ ∨ Q31.iY = e₀) →
      (Q32.iX = e₀ ∨ Q32.iY = e₀) →
      (Q21.iX = e₀ ∨ Q21.iY = e₀) → False := by
    intro q₁ q₂ q₃ hq₁ hq₂ hq₃ hs₁ hs₂ hs₃ hd12' hd23' Q31 Q32 Q21 h12 h23 hm31 hm32 hm21
    exact m5_star_ordered hD_lt hD_sq hq₁ hq₂ hq₃ hs₁ hs₂ hs₃ hd12' hd23' hl1 hlD hperim
      Q31 Q32 Q21 (hforce Q31 (le_trans h12 h23) hm31) (hforce Q32 h23 hm32) (hforce Q21 h12 hm21)
  by_cases h12 : H p₁ ≤ H p₂
  · by_cases h23 : H p₂ ≤ H p₃
    · exact hgo p₁ p₂ p₃ hp₁_hull hp₂_hull hp₃_hull hsep₁ hsep₂ hsep₃ hd12 hd23
        R31.symm R23 R12 h12 h23 he31.symm he23 he12
    · by_cases h13 : H p₁ ≤ H p₃
      · exact hgo p₁ p₃ p₂ hp₁_hull hp₃_hull hp₂_hull hsep₁ hsep₃ hsep₂
          (by rw [dist_comm]; exact hd31) (by rw [dist_comm]; exact hd23)
          R12 R23.symm R31.symm h13 (le_of_not_ge h23) he12 he23.symm he31.symm
      · exact hgo p₃ p₁ p₂ hp₃_hull hp₁_hull hp₂_hull hsep₃ hsep₁ hsep₂ hd31 hd12
          R23.symm R12 R31 (le_of_not_ge h13) h12 he23.symm he12 he31
  · by_cases h13 : H p₁ ≤ H p₃
    · exact hgo p₂ p₁ p₃ hp₂_hull hp₁_hull hp₃_hull hsep₂ hsep₁ hsep₃
        (by rw [dist_comm]; exact hd12) (by rw [dist_comm]; exact hd31)
        R23 R31.symm R12.symm (le_of_not_ge h12) h13 he23 he31.symm he12.symm
    · by_cases h23 : H p₂ ≤ H p₃
      · exact hgo p₂ p₃ p₁ hp₂_hull hp₃_hull hp₁_hull hsep₂ hsep₃ hsep₁ hd23 hd31
          R12.symm R31 R23 h23 (le_of_not_ge h13) he12.symm he31 he23
      · exact hgo p₃ p₂ p₁ hp₃_hull hp₂_hull hp₁_hull hsep₃ hsep₂ hsep₁
          (by rw [dist_comm]; exact hd23) (by rw [dist_comm]; exact hd12)
          R31 R12.symm R23.symm (le_of_not_ge h23) (le_of_not_ge h12) he31 he12.symm he23.symm

/-- **Elimination of `|E| = 5`:** The three interior points yield three Stewart edge pairs in
`Fin 5`, forming two disjoint pairs, a triangle, or a height-ordered star — every shape
contradicts `Perim < 6.944` and `D < 2.247`. -/
private lemma not_card_extreme_five {A : Finset Plane}
    (hA : A ∈ separatedSets 8)
    (hD_lt : Metric.diam (A : Set Plane) < 1 / (2 * Real.sin (Real.pi / 14)))
    (hm : (extremePts A).card = 5) : False := by
  classical
  set E := extremePts A
  set D := Metric.diam (A : Set Plane)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hD_lt_num : D < 2247 / 1000 := lt_trans hD_lt heptagonDiam_lt
  have hD_sq_lt : D ^ 2 < 5049 / 1000 := by
    have h8 := heptagonDiam_sq_lt
    have hD8_pos : 0 < 1 / (2 * Real.sin (Real.pi / 14)) := by
      have := sin_pi_div_14_pos; positivity
    nlinarith
  obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 5) hm
    (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hcard_sdiff : (A \ E).card = 3 := by
    rw [Finset.card_sdiff_of_subset (extremePts_subset A), hA.1, hm]
  obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, hsdiff_eq⟩ := Finset.card_eq_three.1 hcard_sdiff
  have hp₁_mem : p₁ ∈ A \ E := by rw [hsdiff_eq]; simp
  have hp₂_mem : p₂ ∈ A \ E := by rw [hsdiff_eq]; simp
  have hp₃_mem : p₃ ∈ A \ E := by rw [hsdiff_eq]; simp
  have hp₁_hull : p₁ ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₁_mem).1)
  have hp₂_hull : p₂ ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₂_mem).1)
  have hp₃_hull : p₃ ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₃_mem).1)
  have hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v := fun v hv =>
    hsep (Finset.mem_sdiff.1 hp₁_mem).1 (extremePts_subset A hv)
      (fun h => (Finset.mem_sdiff.1 hp₁_mem).2 (h ▸ hv))
  have hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v := fun v hv =>
    hsep (Finset.mem_sdiff.1 hp₂_mem).1 (extremePts_subset A hv)
      (fun h => (Finset.mem_sdiff.1 hp₂_mem).2 (h ▸ hv))
  have hsep₃ : ∀ v ∈ E, 1 ≤ dist p₃ v := fun v hv =>
    hsep (Finset.mem_sdiff.1 hp₃_mem).1 (extremePts_subset A hv)
      (fun h => (Finset.mem_sdiff.1 hp₃_mem).2 (h ▸ hv))
  have hdiamE : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D := fun u hu v hv =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hu) (extremePts_subset A hv)
  have hd12 : 1 ≤ dist p₁ p₂ :=
    hsep (Finset.mem_sdiff.1 hp₁_mem).1 (Finset.mem_sdiff.1 hp₂_mem).1 hp12
  have hd23 : 1 ≤ dist p₂ p₃ :=
    hsep (Finset.mem_sdiff.1 hp₂_mem).1 (Finset.mem_sdiff.1 hp₃_mem).1 hp23
  have hd31 : 1 ≤ dist p₃ p₁ :=
    hsep (Finset.mem_sdiff.1 hp₃_mem).1 (Finset.mem_sdiff.1 hp₁_mem).1 hp13.symm
  obtain ⟨R12⟩ := stewart_opposite_edges P hp₁_hull hp₂_hull hd12 hsep₁ hsep₂ hdiamE
  obtain ⟨R23⟩ := stewart_opposite_edges P hp₂_hull hp₃_hull hd23 hsep₂ hsep₃ hdiamE
  obtain ⟨R31⟩ := stewart_opposite_edges P hp₃_hull hp₁_hull hd31 hsep₃ hsep₁ hdiamE
  let l : Fin 5 → ℝ := fun i => dist (P.v i) (P.v (cyclicNext (by omega) i))
  have hl1 : ∀ i : Fin 5, 1 ≤ l i := fun i =>
    hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
      (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
  have hlD : ∀ i : Fin 5, l i ≤ D := fun i => hdiamE (P.v i) (P.v_mem i) _ (P.v_mem _)
  have hperim_lt : ∑ i : Fin 5, l i < 6944 / 1000 := by
    have hperim_le := P.perim_le D hD0 hdiamE
    have h10 : (2 : ℝ) * (5 : ℕ) = 10 := by norm_num
    rw [h10] at hperim_le
    have hsin10_pos : 0 < Real.sin (Real.pi / 10) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcap := reinhardt_m5_cap_lt
    nlinarith
  have hdisj : ∀ {x₁ y₁ x₂ y₂ : Plane} (Ra : RayPair P D x₁ y₁) (Rb : RayPair P D x₂ y₂),
      Ra.iX ≠ Rb.iX → Ra.iX ≠ Rb.iY → Ra.iY ≠ Rb.iX → Ra.iY ≠ Rb.iY → False := by
    intro x₁ y₁ x₂ y₂ Ra Rb h1 h2 h3 h4
    have hpa := stewart_pair_sum_gt Ra.ha.1 Ra.ha.2 Ra.hb.1 Ra.hb.2 (by linarith [Ra.hprod])
      (hl1 Ra.iX) (hl1 Ra.iY) Ra.hlX Ra.hlY
    have hpb := stewart_pair_sum_gt Rb.ha.1 Rb.ha.2 Rb.hb.1 Rb.hb.2 (by linarith [Rb.hprod])
      (hl1 Rb.iX) (hl1 Rb.iY) Rb.hlX Rb.hlY
    have hq := sum_fin5_quad_ge hl1 Ra.hne h1 h2 h3 h4 Rb.hne
    linarith
  -- Case 1: any two pairs are disjoint
  by_cases hd12_23 : R12.iX ≠ R23.iX ∧ R12.iX ≠ R23.iY ∧ R12.iY ≠ R23.iX ∧ R12.iY ≠ R23.iY
  · exact hdisj R12 R23 hd12_23.1 hd12_23.2.1 hd12_23.2.2.1 hd12_23.2.2.2
  by_cases hd12_31 : R12.iX ≠ R31.iX ∧ R12.iX ≠ R31.iY ∧ R12.iY ≠ R31.iX ∧ R12.iY ≠ R31.iY
  · exact hdisj R12 R31 hd12_31.1 hd12_31.2.1 hd12_31.2.2.1 hd12_31.2.2.2
  by_cases hd23_31 : R23.iX ≠ R31.iX ∧ R23.iX ≠ R31.iY ∧ R23.iY ≠ R31.iX ∧ R23.iY ≠ R31.iY
  · exact hdisj R23 R31 hd23_31.1 hd23_31.2.1 hd23_31.2.2.1 hd23_31.2.2.2
  -- Case 3: common edge `e₀` in all three pairs
  by_cases hstar : ∃ e₀ : Fin 5,
      (R12.iX = e₀ ∨ R12.iY = e₀) ∧ (R23.iX = e₀ ∨ R23.iY = e₀) ∧ (R31.iX = e₀ ∨ R31.iY = e₀)
  · obtain ⟨e₀, h1, h2, h3⟩ := hstar
    exact m5_star_contradiction hD_lt_num hD_sq_lt hp₁_hull hp₂_hull hp₃_hull
      hsep₁ hsep₂ hsep₃ hd12 hd23 hd31 hl1 hlD hperim_lt R12 R23 R31 h1 h2 h3
  -- Case 2: no disjoint pairs and no common edge → triangle `{i₀, i₁, i₂}`!
  push Not at hstar
  have h12_23 : ∃ i₀ : Fin 5, (R12.iX = i₀ ∨ R12.iY = i₀) ∧ (R23.iX = i₀ ∨ R23.iY = i₀) := by
    by_contra hnone; push Not at hnone
    apply hd12_23
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact (hnone R12.iX (Or.inl rfl)).1 h.symm
    · intro h; exact (hnone R12.iX (Or.inl rfl)).2 h.symm
    · intro h; exact (hnone R12.iY (Or.inr rfl)).1 h.symm
    · intro h; exact (hnone R12.iY (Or.inr rfl)).2 h.symm
  obtain ⟨i₀, hi₀_12, hi₀_23⟩ := h12_23
  let i₁ : Fin 5 := if R12.iX = i₀ then R12.iY else R12.iX
  let i₂ : Fin 5 := if R23.iX = i₀ then R23.iY else R23.iX
  have hR12_eq : (R12.iX = i₀ ∧ R12.iY = i₁) ∨ (R12.iX = i₁ ∧ R12.iY = i₀) := by
    dsimp [i₁]; rcases hi₀_12 with h | h
    · left; simp [h]
    · right; have hne : R12.iX ≠ i₀ := fun h' => R12.hne (h'.trans h.symm); simp [hne, h]
  have hR23_eq : (R23.iX = i₀ ∧ R23.iY = i₂) ∨ (R23.iX = i₂ ∧ R23.iY = i₀) := by
    dsimp [i₂]; rcases hi₀_23 with h | h
    · left; simp [h]
    · right; have hne : R23.iX ≠ i₀ := fun h' => R23.hne (h'.trans h.symm); simp [hne, h]
  have h01 : i₀ ≠ i₁ := by rcases hR12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1 ▸ h2 ▸ R12.hne; exact h1 ▸ h2 ▸ R12.hne.symm]
  have h02 : i₀ ≠ i₂ := by rcases hR23_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1 ▸ h2 ▸ R23.hne; exact h1 ▸ h2 ▸ R23.hne.symm]
  have hi₀_not31 : R31.iX ≠ i₀ ∧ R31.iY ≠ i₀ := hstar i₀ hi₀_12 hi₀_23
  have hi₁_in31 : R31.iX = i₁ ∨ R31.iY = i₁ := by
    by_contra hno; push Not at hno
    apply hd12_31
    rcases hR12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hi₀_not31.1.symm, h1 ▸ hi₀_not31.2.symm, h2 ▸ hno.1.symm, h2 ▸ hno.2.symm⟩
    · exact ⟨h1 ▸ hno.1.symm, h1 ▸ hno.2.symm, h2 ▸ hi₀_not31.1.symm, h2 ▸ hi₀_not31.2.symm⟩
  have hi₂_in31 : R31.iX = i₂ ∨ R31.iY = i₂ := by
    by_contra hno; push Not at hno
    apply hd23_31
    rcases hR23_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hi₀_not31.1.symm, h1 ▸ hi₀_not31.2.symm, h2 ▸ hno.1.symm, h2 ▸ hno.2.symm⟩
    · exact ⟨h1 ▸ hno.1.symm, h1 ▸ hno.2.symm, h2 ▸ hi₀_not31.1.symm, h2 ▸ hi₀_not31.2.symm⟩
  have h12_ne : i₁ ≠ i₂ := by
    intro heq
    have h1 : R12.iX = i₁ ∨ R12.iY = i₁ := by rcases hR12_eq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]
    have h2 : R23.iX = i₁ ∨ R23.iY = i₁ := by rcases hR23_eq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h, heq]
    have h3 := hstar i₁ h1 h2
    rcases hi₁_in31 with h | h
    · exact h3.1 h
    · exact h3.2 h
  have hR31_eq : (R31.iX = i₁ ∧ R31.iY = i₂) ∨ (R31.iX = i₂ ∧ R31.iY = i₁) := by
    rcases hi₁_in31 with h1 | h1 <;> rcases hi₂_in31 with h2 | h2
    · exact (h12_ne (h1.symm.trans h2)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact (h12_ne (h1.symm.trans h2)).elim
  refine m5_triangle_unordered hD_sq_lt hl1 hperim_lt R12 R23 R31 h01 h02 h12_ne ?_
  intro x y hx hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact ⟨p₁, p₂, R12, hR12_eq⟩
  · exact ⟨p₂, p₃, R23, hR23_eq⟩
  · exact ⟨p₁, p₂, R12, hR12_eq.symm⟩
  · exact (hxy rfl).elim
  · exact ⟨p₃, p₁, R31, hR31_eq⟩
  · exact ⟨p₂, p₃, R23, hR23_eq.symm⟩
  · exact ⟨p₃, p₁, R31, hR31_eq.symm⟩
  · exact (hxy rfl).elim

/-- **Master `n = 8` Diameter Lower Bound:** Every 1-separated 8-point planar set has diameter
at least `1 / (2 * sin(π / 14))`. -/
theorem diam_ge_heptagonDiam {A : Finset Plane} (hA : A ∈ separatedSets 8) :
    1 / (2 * Real.sin (Real.pi / 14)) ≤ Metric.diam (A : Set Plane) := by
  have hm_le : (extremePts A).card ≤ 8 := by
    calc (extremePts A).card ≤ A.card := Finset.card_le_card (extremePts_subset A)
      _ = 8 := hA.1
  by_contra hlt
  push Not at hlt
  by_cases h4 : (extremePts A).card ≤ 4
  · exact not_card_extreme_le_four hA (lt_trans hlt (lt_trans heptagonDiam_lt (by norm_num))) h4
  · by_cases h5 : (extremePts A).card = 5
    · exact not_card_extreme_five hA hlt h5
    · by_cases h6 : (extremePts A).card = 6
      · exact not_card_extreme_six hA hlt h6
      · have h78 : (extremePts A).card = 7 ∨ (extremePts A).card = 8 := by omega
        linarith [diam_ge_of_card_extreme_seven_or_eight hA h78]

end BezdekFodor8

/-! ### 6. Public Unconditional Bezdek–Fodor Headlines (`n = 8`) -/

/-- **Bezdek–Fodor Theorem (`n = 8` Exact Minimal Diameter, Unconditional):**
The minimal diameter of an 8-point unit-separated planar set is `1 / (2 * sin(π / 14))`,
the circumdiameter of a regular heptagon of side length `1`. -/
theorem minDiam_eight : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14)) := by
  refine le_antisymm minDiam_eight_le ?_
  obtain ⟨A, hmin⟩ := exists_isMinimiser 8
  rw [← hmin.diam_eq]
  exact BezdekFodor8.diam_ge_heptagonDiam hmin.1

/-- **Bezdek–Fodor Continuum Theorem (`n = 8`, Unconditional):**
There are infinitely many (indeed a continuum via the free-point release argument) pairwise
incongruent diameter minimisers at `n = 8`, so `h 8 = ⊤`. -/
theorem h_eight : h 8 = ⊤ :=
  h_eight_eq_top_of_minDiam_eq minDiam_eight

end Erdos103
