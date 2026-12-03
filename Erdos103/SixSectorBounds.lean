module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.SecondOrderBounds
public import Erdos103.SharpOffLatticeAndStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Erdős Problem 103 — 6-Sector 5-Band Uphill-Shifted Armchair Packing (`c_* ≥ 1 / 250`)

Self-contained `sorry`-free Lean 4 formalization (quantifying Schürmann 2002, 2006 and
tightening the lower bound `0 ≤ c_n` of Thue 1892, 1910 / Bondarenko–Hardin–Saff 2014) boosting
the uniform asymptotic lower bound on the second-order diameter defect from `1 / 100000`
(`SecondOrderBounds.lean`) by **400×** to:
$$
  \forall^{\infty} n,\qquad \frac{1}{250} \le \mathrm{secondOrderDefect}(n)
    := \sqrt{\frac{2\sqrt{3}}{\pi} n} - \mathrm{minDiam}(n),
$$
and instantiating `SharpOffLatticeAndStability.eventually_uniform_offLattice_ge_sqrt_of_defect_ge`
to upgrade the unconditional uniform off-lattice defect across **every** unit-separated planar
lattice (including degenerate `covolume = 0` bases, with zero `h n < ⊤` hypothesis) to
$$
  \forall^{\infty} n,\quad \frac{3}{500}\sqrt{n} \le |f(A) \setminus \Lambda|.
$$

## Proof Architecture (Algebraic Separation Bounds + 1D Semicircle Integration; Zero 2D Measure Theory)
1. **Parametric 5-Band Uphill-Shifted Armchair Structure (`ArmBand`):**
   Across `|x| / R ∈ [0, 3/40]` partitioned into five bands of width `3/200` each, every band uses
   exact `dx = 1/2`, exact `hCut = 1 - tLo`, and places modified points on the upper circle arc
   `y = armF6 R x = √(R² - x²)`: doubled pairs shifted uphill by `s0` toward `x = 0` when
   `t ≥ tDbl` and `k % 4 ∈ {0, 1}`, and a single replacement point `(x_k, armF6 R x_k)` in the
   remaining `t ≥ tLo` branch. All pairwise separation inequalities are proved once parametrically
   via elementary algebraic secant bounds on `armF6 R x = √(R² - x²)` (zero derivatives in the
   separation verification).
2. **Simultaneous 6-Sector Construction & Discrete `C₆` Shift Bijection:**
   Working on the finite shift grid `ZMod 100000 × ZMod 100000` with `e₁ = (0, 1)` and
   `e₂ = (√3/2, 1/2)`, the clockwise `60°` linear isometry `rot60` sends `e₁ ↦ e₂` and
   `e₂ ↦ e₂ - e₁`, mapping `L(a, b)` bijectively onto `L(-b, a + b)` via
   `phi60 : (a, b) ↦ (-b, a + b)`. Applying the top-sector modification under all six rotations
   yields six pairwise-distant (`> 0.7 R ≫ 1`) modified boundary arcs whose discrete shift averages
   are identical by `Equiv.sum_comp`.
3. **1D Discrete Uniformity & Derivative-Based 1D Semicircle Integration:**
   Fixing `b` and averaging over `a ∈ ZMod 100000` shifts column fractional recesses uniformly by
   `1 / 100000`, while averaging the base count over `ZMod 100000 × ZMod 100000` equals
   `|A₂ ∩ B(0, 100000 R)| / 100000² ≥ (2π / √3) R² - O(R / 100000)` via a 1D monotone Riemann sum
   compared against `∫ x in (-R')..R', 2 * √(R'² - x²) = π R'²`, evaluated by derivative-based 1D
   trigonometric substitution and the fundamental theorem of calculus (`integral_two_mul_armF6`,
   using `HasDerivAt` and `intervalIntegral.integral_eq_sub_of_hasDerivAt`). At `R ≥ 200000`,
   discrete pigeonhole produces a unit-separated packing in `B(0, R)` exceeding `(2π / √3) R²` by
   more than `(2π / √3) (1 / 250) R`.
-/

open scoped BigOperators Classical
open MeasureTheory Set Filter

@[expose] public section

namespace Erdos103

/-! ### 1. Constants, Algebraic Secant Bounds, and Parametric 5-Band Table -/

private noncomputable def dArm6 : ℝ := Real.sqrt 3 / 2

private lemma sqrt3_gt6 : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
  have h1 : ((173205 : ℝ) / 100000) ^ 2 < 3 := by norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma sqrt3_lt6 : Real.sqrt 3 < (173206 : ℝ) / 100000 := by
  have h1 : (3 : ℝ) < ((173206 : ℝ) / 100000) ^ 2 := by norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma dArm6_pos : 0 < dArm6 := by unfold dArm6; positivity

private lemma dArm6_sq : dArm6 ^ 2 = 3 / 4 := by
  unfold dArm6
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma dArm6_gt : (866025 : ℝ) / 1000000 < dArm6 := by
  unfold dArm6; linarith [sqrt3_gt6]

private lemma dArm6_lt : dArm6 < (86603 : ℝ) / 100000 := by
  unfold dArm6; linarith [sqrt3_lt6]

private noncomputable def armF6 (R x : ℝ) : ℝ := Real.sqrt (R ^ 2 - x ^ 2)

private lemma armF6_neg (R x : ℝ) : armF6 R (-x) = armF6 R x := by
  unfold armF6; rw [neg_sq]

private lemma armF6_abs (R x : ℝ) : armF6 R |x| = armF6 R x := by
  unfold armF6; rw [sq_abs]

private lemma armF6_sq {R x : ℝ} (hx : |x| ≤ R) : armF6 R x ^ 2 = R ^ 2 - x ^ 2 := by
  unfold armF6
  refine Real.sq_sqrt ?_
  have : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  linarith

private lemma armF6_ge_99_100 {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ (1 / 10 : ℝ) * R) :
    (99 / 100 : ℝ) * R ≤ armF6 R x := by
  unfold armF6
  have hx2 : x ^ 2 ≤ ((1 / 10 : ℝ) * R) ^ 2 := by
    rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have hsub : ((99 / 100 : ℝ) * R) ^ 2 ≤ R ^ 2 - x ^ 2 := by nlinarith
  calc (99 / 100 : ℝ) * R
      = Real.sqrt (((99 / 100 : ℝ) * R) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (R ^ 2 - x ^ 2) := Real.sqrt_le_sqrt hsub

private lemma armF6_anti {R a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    armF6 R b ≤ armF6 R a := by
  unfold armF6
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Exact algebraic secant bounds for `armF6 R a - armF6 R b` (`0 ≤ a ≤ b < R`), requiring
zero derivatives or Taylor remainders. -/
private lemma armF6_secant_bounds {R a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < R) :
    (b - a) * (a / armF6 R a) ≤ armF6 R a - armF6 R b ∧
    armF6 R a - armF6 R b ≤ (b - a) * (b / armF6 R b) := by
  have hfa_pos : 0 < armF6 R a := Real.sqrt_pos.2 (by nlinarith)
  have hfb_pos : 0 < armF6 R b := Real.sqrt_pos.2 (by nlinarith)
  have hfa_ge : armF6 R b ≤ armF6 R a := armF6_anti ha hab
  have hsum_pos : 0 < armF6 R a + armF6 R b := by linarith
  have hfa2 : armF6 R a ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hfb2 : armF6 R b ^ 2 = R ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hdiff : (armF6 R a - armF6 R b) * (armF6 R a + armF6 R b) = (b - a) * (b + a) := by
    nlinarith
  have hcross : a * armF6 R b ≤ b * armF6 R a := by nlinarith
  constructor
  · have h1 : (b - a) * (a / armF6 R a) * (armF6 R a + armF6 R b) ≤ (b - a) * (b + a) := by
      have h2 : (a / armF6 R a) * (armF6 R a + armF6 R b) ≤ b + a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hfa_pos]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hab)]
    exact le_of_mul_le_mul_right (by linarith) hsum_pos
  · have h1 : (b - a) * (b + a) ≤ (b - a) * (b / armF6 R b) * (armF6 R a + armF6 R b) := by
      have h2 : b + a ≤ (b / armF6 R b) * (armF6 R a + armF6 R b) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hfb_pos]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hab)]
    exact le_of_mul_le_mul_right (by linarith) hsum_pos

private lemma slope_ge_of_ge {R a u sl : ℝ} (hR : 0 < R) (hu0 : 0 ≤ u) (_hu1 : u < 1)
    (ha : u * R ≤ a) (haR : a < R) (hsl_nn : 0 ≤ sl) (hsl : sl ^ 2 * (1 - u ^ 2) ≤ u ^ 2) :
    sl ≤ a / armF6 R a := by
  have ha_nn : 0 ≤ a := by nlinarith
  have hfa_pos : 0 < armF6 R a := Real.sqrt_pos.2 (by nlinarith)
  have hfa2 : armF6 R a ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [le_div_iff₀ hfa_pos]
  have hsq : (sl * armF6 R a) ^ 2 ≤ a ^ 2 := by
    have h1 : sl ^ 2 * (R ^ 2 - a ^ 2) ≤ sl ^ 2 * (1 - u ^ 2) * R ^ 2 := by
      have huR : u ^ 2 * R ^ 2 ≤ a ^ 2 := by nlinarith [mul_nonneg hu0 hR.le]
      have : R ^ 2 - a ^ 2 ≤ (1 - u ^ 2) * R ^ 2 := by nlinarith
      nlinarith [sq_nonneg sl]
    have h2 : sl ^ 2 * (1 - u ^ 2) * R ^ 2 ≤ u ^ 2 * R ^ 2 := by
      nlinarith [sq_nonneg R]
    have h3 : u ^ 2 * R ^ 2 ≤ a ^ 2 := by nlinarith [mul_nonneg hu0 hR.le]
    rw [mul_pow, hfa2]; linarith
  have hmul_nn : 0 ≤ sl * armF6 R a := mul_nonneg hsl_nn hfa_pos.le
  nlinarith

private lemma slope_le_of_le {R b u sl : ℝ} (hR : 0 < R) (_hu0 : 0 ≤ u) (hu1 : u < 1)
    (hb0 : 0 ≤ b) (hb : b ≤ u * R) (hsl_pos : 0 < sl) (hsl : u ^ 2 ≤ sl ^ 2 * (1 - u ^ 2)) :
    b / armF6 R b ≤ sl := by
  have hbR : b < R := by nlinarith
  have hfb_pos : 0 < armF6 R b := Real.sqrt_pos.2 (by nlinarith)
  have hfb2 : armF6 R b ^ 2 = R ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [div_le_iff₀ hfb_pos]
  have hsq : b ^ 2 ≤ (sl * armF6 R b) ^ 2 := by
    have h1 : b ^ 2 ≤ u ^ 2 * R ^ 2 := by nlinarith
    have h2 : u ^ 2 * R ^ 2 ≤ sl ^ 2 * (1 - u ^ 2) * R ^ 2 := by nlinarith [sq_nonneg R]
    have h3 : sl ^ 2 * (1 - u ^ 2) * R ^ 2 ≤ sl ^ 2 * (R ^ 2 - b ^ 2) := by
      have : (1 - u ^ 2) * R ^ 2 ≤ R ^ 2 - b ^ 2 := by nlinarith
      nlinarith [sq_nonneg sl]
    rw [mul_pow, hfb2]; linarith
  nlinarith [mul_nonneg hsl_pos.le hfb_pos.le]

/-- Parametric armchair modification band on `|x| / R ∈ [u0, u1]`. -/
private structure ArmBand where
  u0 : ℝ
  u1 : ℝ
  s0 : ℝ
  hCut : ℝ
  tLo : ℝ
  tDbl : ℝ
  sl0 : ℝ
  sl1 : ℝ
  hu0_nn : 0 ≤ u0
  hu_lt : u0 < u1
  hu_width : 3 / 200 ≤ u1 - u0
  hu1_le : u1 ≤ 3 / 40
  hs0_pos : 0 < s0
  hs0_lt : s0 < 1 / 10
  hhCut_pos : 0 < hCut
  hhCut_lt : hCut < 1 / 2
  htLo_eq : hCut + tLo = 1
  htDbl_gt : tLo < tDbl
  htDbl_le : tDbl ≤ 99 / 100
  htDbl_lt : tDbl < 1
  hsl0_nn : 0 ≤ sl0
  hsl0_le : sl0 ^ 2 * (1 - u0 ^ 2) ≤ u0 ^ 2
  hsl1_pos : 0 < sl1
  hsl1_ge : u1 ^ 2 ≤ sl1 ^ 2 * (1 - u1 ^ 2)
  htLo_margin : 1 / 2 + sl1 * dArm6 < tLo
  hIn_margin : 1 ≤ (dArm6 - (1 / 2 + s0)) ^ 2 + ((1 / 2 + s0) * sl0 + hCut + tDbl - 1 / 2) ^ 2
  hOut_margin : 1 ≤ (dArm6 - (1 / 2 - s0)) ^ 2 + (hCut + tDbl - 1 / 2 - (1 / 2 - s0) * sl1) ^ 2
  hCol_margin : 1 ≤ (1 / 2 - s0) ^ 2 + (hCut + tDbl - (1 / 2 - s0) * sl1) ^ 2

private noncomputable def band0 : ArmBand where
  u0 := 0
  u1 := 3 / 200
  s0 := 19 / 2000
  hCut := 1217 / 2500
  tLo := 1283 / 2500
  tDbl := 9477 / 10000
  sl0 := 0
  sl1 := 1501 / 100000
  hu0_nn := by norm_num
  hu_lt := by norm_num
  hu_width := by norm_num
  hu1_le := by norm_num
  hs0_pos := by norm_num
  hs0_lt := by norm_num
  hhCut_pos := by norm_num
  hhCut_lt := by norm_num
  htLo_eq := by norm_num
  htDbl_gt := by norm_num
  htDbl_le := by norm_num
  htDbl_lt := by norm_num
  hsl0_nn := by norm_num
  hsl0_le := by norm_num
  hsl1_pos := by norm_num
  hsl1_ge := by norm_num
  htLo_margin := by linarith [dArm6_lt]
  hIn_margin := by nlinarith [dArm6_gt]
  hOut_margin := by nlinarith [dArm6_gt]
  hCol_margin := by norm_num

private noncomputable def band1 : ArmBand where
  u0 := 3 / 200
  u1 := 3 / 100
  s0 := 7 / 250
  hCut := 2369 / 5000
  tLo := 2631 / 5000
  tDbl := 4799 / 5000
  sl0 := 1500 / 100000
  sl1 := 3002 / 100000
  hu0_nn := by norm_num
  hu_lt := by norm_num
  hu_width := by norm_num
  hu1_le := by norm_num
  hs0_pos := by norm_num
  hs0_lt := by norm_num
  hhCut_pos := by norm_num
  hhCut_lt := by norm_num
  htLo_eq := by norm_num
  htDbl_gt := by norm_num
  htDbl_le := by norm_num
  htDbl_lt := by norm_num
  hsl0_nn := by norm_num
  hsl0_le := by norm_num
  hsl1_pos := by norm_num
  hsl1_ge := by norm_num
  htLo_margin := by linarith [dArm6_lt]
  hIn_margin := by nlinarith [dArm6_gt]
  hOut_margin := by nlinarith [dArm6_gt]
  hCol_margin := by norm_num

private noncomputable def band2 : ArmBand where
  u0 := 3 / 100
  u1 := 9 / 200
  s0 := 47 / 1000
  hCut := 288 / 625
  tLo := 337 / 625
  tDbl := 2427 / 2500
  sl0 := 3001 / 100000
  sl1 := 4505 / 100000
  hu0_nn := by norm_num
  hu_lt := by norm_num
  hu_width := by norm_num
  hu1_le := by norm_num
  hs0_pos := by norm_num
  hs0_lt := by norm_num
  hhCut_pos := by norm_num
  hhCut_lt := by norm_num
  htLo_eq := by norm_num
  htDbl_gt := by norm_num
  htDbl_le := by norm_num
  htDbl_lt := by norm_num
  hsl0_nn := by norm_num
  hsl0_le := by norm_num
  hsl1_pos := by norm_num
  hsl1_ge := by norm_num
  htLo_margin := by linarith [dArm6_lt]
  hIn_margin := by nlinarith [dArm6_gt]
  hOut_margin := by nlinarith [dArm6_gt]
  hCol_margin := by norm_num

private noncomputable def band3 : ArmBand where
  u0 := 9 / 200
  u1 := 3 / 50
  s0 := 131 / 2000
  hCut := 4477 / 10000
  tLo := 5523 / 10000
  tDbl := 9809 / 10000
  sl0 := 4504 / 100000
  sl1 := 6011 / 100000
  hu0_nn := by norm_num
  hu_lt := by norm_num
  hu_width := by norm_num
  hu1_le := by norm_num
  hs0_pos := by norm_num
  hs0_lt := by norm_num
  hhCut_pos := by norm_num
  hhCut_lt := by norm_num
  htLo_eq := by norm_num
  htDbl_gt := by norm_num
  htDbl_le := by norm_num
  htDbl_lt := by norm_num
  hsl0_nn := by norm_num
  hsl0_le := by norm_num
  hsl1_pos := by norm_num
  hsl1_ge := by norm_num
  htLo_margin := by linarith [dArm6_lt]
  hIn_margin := by nlinarith [dArm6_gt]
  hOut_margin := by nlinarith [dArm6_gt]
  hCol_margin := by norm_num

private noncomputable def band4 : ArmBand where
  u0 := 3 / 50
  u1 := 3 / 40
  s0 := 21 / 250
  hCut := 2173 / 5000
  tLo := 2827 / 5000
  tDbl := 99 / 100
  sl0 := 6010 / 100000
  sl1 := 7522 / 100000
  hu0_nn := by norm_num
  hu_lt := by norm_num
  hu_width := by norm_num
  hu1_le := by norm_num
  hs0_pos := by norm_num
  hs0_lt := by norm_num
  hhCut_pos := by norm_num
  hhCut_lt := by norm_num
  htLo_eq := by norm_num
  htDbl_gt := by norm_num
  htDbl_le := by norm_num
  htDbl_lt := by norm_num
  hsl0_nn := by norm_num
  hsl0_le := by norm_num
  hsl1_pos := by norm_num
  hsl1_ge := by norm_num
  htLo_margin := by linarith [dArm6_lt]
  hIn_margin := by nlinarith [dArm6_gt]
  hOut_margin := by nlinarith [dArm6_gt]
  hCol_margin := by norm_num

private noncomputable def bands5 : Fin 5 → ArmBand
  | ⟨0, _⟩ => band0
  | ⟨1, _⟩ => band1
  | ⟨2, _⟩ => band2
  | ⟨3, _⟩ => band3
  | ⟨4, _⟩ => band4

private lemma bands5_disjoint {i j : Fin 5} (hij : i ≠ j) {R x : ℝ} (hR : 1000 ≤ R)
    (hi : (bands5 i).u0 * R + 2 ≤ |x| ∧ |x| ≤ (bands5 i).u1 * R - 2)
    (hj : (bands5 j).u0 * R + 2 ≤ |x| ∧ |x| ≤ (bands5 j).u1 * R - 2) : False := by
  fin_cases i <;> fin_cases j <;>
    simp_all [bands5, band0, band1, band2, band3, band4] <;> linarith

private lemma bands5_gap {i j : Fin 5} (hij : i ≠ j) {R x y : ℝ} (hR : 1000 ≤ R)
    (hi : (bands5 i).u0 * R + 4 ≤ |x| ∧ |x| ≤ (bands5 i).u1 * R - 4)
    (hj : (bands5 j).u0 * R + 4 ≤ |y| ∧ |y| ≤ (bands5 j).u1 * R - 4) :
    8 ≤ |x - y| := by
  have habs : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  have h8 : 8 ≤ |(|x| - |y|)| := by
    fin_cases i <;> fin_cases j <;>
      simp_all [bands5, band0, band1, band2, band3, band4] <;>
      rcases abs_cases (|x| - |y|) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  linarith

/-! ### 2. `A₂` Lattice, Clockwise `60°` Linear Isometry `rot60`, and Discrete Shift Grid -/

private def NGrid : ℕ := 100000

private instance : NeZero NGrid := ⟨by unfold NGrid; decide⟩

private noncomputable def e1Vec : Plane := !₂[(0 : ℝ), 1]
private noncomputable def e2Vec : Plane := !₂[dArm6, 1 / 2]

private noncomputable def rot60Linear : Plane →ₗ[ℝ] Plane where
  toFun p := !₂[(1 / 2 : ℝ) * p 0 + dArm6 * p 1, -dArm6 * p 0 + (1 / 2 : ℝ) * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

private lemma rot60Linear_norm (p : Plane) : ‖rot60Linear p‖ = ‖p‖ := by
  have hsq : ‖rot60Linear p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rot60Linear, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd := dArm6_sq
    nlinarith
  nlinarith [norm_nonneg (rot60Linear p), norm_nonneg p]

private noncomputable def rot60InvLinear : Plane →ₗ[ℝ] Plane where
  toFun p := !₂[(1 / 2 : ℝ) * p 0 - dArm6 * p 1, dArm6 * p 0 + (1 / 2 : ℝ) * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

private noncomputable def rot60 : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv := LinearEquiv.ofLinearMap rot60Linear rot60InvLinear
      (by
        ext p i
        fin_cases i <;>
          (simp [rot60Linear, rot60InvLinear]; ring_nf; rw [dArm6_sq]; ring))
      (by
        ext p i
        fin_cases i <;>
          (simp [rot60Linear, rot60InvLinear]; ring_nf; rw [dArm6_sq]; ring))
    norm_map' := rot60Linear_norm }

private lemma rot60_apply_zero (p : Plane) :
    rot60 p 0 = (1 / 2 : ℝ) * p 0 + dArm6 * p 1 := by
  rfl

private lemma rot60_apply_one (p : Plane) :
    rot60 p 1 = -dArm6 * p 0 + (1 / 2 : ℝ) * p 1 := by
  rfl

private lemma rot60_e1 : rot60 e1Vec = e2Vec := by
  ext i; fin_cases i <;> simp [rot60_apply_zero, rot60_apply_one, e1Vec, e2Vec]

private lemma rot60_e2 : rot60 e2Vec = e2Vec - e1Vec := by
  ext i; fin_cases i
  · simp [rot60_apply_zero, e1Vec, e2Vec]; ring
  · simp [rot60_apply_one, e1Vec, e2Vec]; nlinarith [dArm6_sq]

/-- Bijection `(a, b) ↦ (-b, a + b)` on `ZMod NGrid × ZMod NGrid` induced by `rot60`. -/
private noncomputable def phi60 : ZMod NGrid × ZMod NGrid ≃ ZMod NGrid × ZMod NGrid where
  toFun p := (-p.2, p.1 + p.2)
  invFun q := (q.1 + q.2, -q.1)
  left_inv p := by ext <;> ring
  right_inv q := by ext <;> ring

private noncomputable def shiftVec (p : ZMod NGrid × ZMod NGrid) : Plane :=
  ((p.1.val : ℝ) / (NGrid : ℝ)) • e1Vec + ((p.2.val : ℝ) / (NGrid : ℝ)) • e2Vec

private lemma shiftVec_zero (p : ZMod NGrid × ZMod NGrid) :
    shiftVec p 0 = ((p.2.val : ℝ) / (NGrid : ℝ)) * dArm6 := by
  simp [shiftVec, e1Vec, e2Vec]

private lemma shiftVec_one (p : ZMod NGrid × ZMod NGrid) :
    shiftVec p 1 = (p.1.val : ℝ) / (NGrid : ℝ) + ((p.2.val : ℝ) / (NGrid : ℝ)) * (1 / 2) := by
  simp [shiftVec, e1Vec, e2Vec]

private lemma shiftVec_zero_bounds (p : ZMod NGrid × ZMod NGrid) :
    0 ≤ shiftVec p 0 ∧ shiftVec p 0 < dArm6 := by
  rw [shiftVec_zero]
  have hlt : (p.2.val : ℝ) < (NGrid : ℝ) := by exact_mod_cast ZMod.val_lt p.2
  have hpos : (0 : ℝ) < (NGrid : ℝ) := by norm_num [NGrid]
  constructor
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le) dArm6_pos.le
  · have hdiv : (p.2.val : ℝ) / (NGrid : ℝ) < 1 := (div_lt_one hpos).2 hlt
    nlinarith [dArm6_pos]

private lemma shiftVec_one_bounds (p : ZMod NGrid × ZMod NGrid) :
    0 ≤ shiftVec p 1 ∧ shiftVec p 1 < 3 / 2 := by
  rw [shiftVec_one]
  have ha : (p.1.val : ℝ) < (NGrid : ℝ) := by exact_mod_cast ZMod.val_lt p.1
  have hb : (p.2.val : ℝ) < (NGrid : ℝ) := by exact_mod_cast ZMod.val_lt p.2
  have hpos : (0 : ℝ) < (NGrid : ℝ) := by norm_num [NGrid]
  have hda : (p.1.val : ℝ) / (NGrid : ℝ) < 1 := (div_lt_one hpos).2 ha
  have hdb : (p.2.val : ℝ) / (NGrid : ℝ) < 1 := (div_lt_one hpos).2 hb
  constructor
  · positivity
  · linarith

private lemma rot60_shiftVec_sub (p : ZMod NGrid × ZMod NGrid) :
    ∃ m₁ m₂ : ℤ, rot60 (shiftVec p) - shiftVec (phi60 p) =
      (m₁ : ℝ) • e1Vec + (m₂ : ℝ) • e2Vec := by
  rcases p with ⟨a, b⟩
  refine ⟨if b.val = 0 then 0 else -1, if a.val + b.val < NGrid then 0 else 1, ?_⟩
  have hNpos : (0 : ℝ) < (NGrid : ℝ) := by norm_num [NGrid]
  have hneg_val : ((-b : ZMod NGrid).val : ℝ) =
      if b.val = 0 then 0 else (NGrid : ℝ) - (b.val : ℝ) := by
    by_cases hb0 : b.val = 0
    · have hb : b = 0 := by
        have := ZMod.natCast_zmod_val b
        rw [hb0, Nat.cast_zero] at this
        exact this.symm
      simp [hb]
    · have hsum : (-b + b).val = 0 := by simp
      rw [ZMod.val_add] at hsum
      have h1 : (-b).val < NGrid := ZMod.val_lt (-b)
      have h2 : b.val < NGrid := ZMod.val_lt b
      have hv : (-b).val = NGrid - b.val := by
        change ((-b).val + b.val) % 100000 = 0 at hsum
        change (-b).val < 100000 at h1
        change b.val < 100000 at h2
        change (-b).val = 100000 - b.val
        omega
      have hle : b.val ≤ NGrid := h2.le
      simp only [hb0, ↓reduceIte, hv]
      exact Nat.cast_sub hle
  have hadd_val : ((a + b : ZMod NGrid).val : ℝ) =
      if a.val + b.val < NGrid then (a.val : ℝ) + (b.val : ℝ)
      else (a.val : ℝ) + (b.val : ℝ) - (NGrid : ℝ) := by
    have hlt_a : a.val < NGrid := ZMod.val_lt a
    have hlt_b : b.val < NGrid := ZMod.val_lt b
    have hmod : (a + b).val = (a.val + b.val) % NGrid := ZMod.val_add a b
    by_cases hsum : a.val + b.val < NGrid
    · rw [hmod, Nat.mod_eq_of_lt hsum]; simp [hsum]
    · have hge : NGrid ≤ a.val + b.val := Nat.le_of_not_lt hsum
      have hlt2 : a.val + b.val - NGrid < NGrid := by omega
      have hmod2 : (a.val + b.val) % NGrid = a.val + b.val - NGrid := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod, hmod2]; simp only [hsum, ↓reduceIte]
      rw [Nat.cast_sub hge, Nat.cast_add]
  have hrot : rot60 (shiftVec (a, b)) =
      (-((b.val : ℝ) / (NGrid : ℝ))) • e1Vec +
      (((a.val : ℝ) + (b.val : ℝ)) / (NGrid : ℝ)) • e2Vec := by
    unfold shiftVec
    rw [map_add, map_smul, map_smul, rot60_e1, rot60_e2, smul_sub]
    module
  rw [hrot]
  unfold shiftVec phi60
  dsimp only [Equiv.coe_fn_mk]
  rw [hneg_val, hadd_val]
  split_ifs with hb0 hsum <;> ext i <;> fin_cases i <;>
    simp [e1Vec, e2Vec, hb0] <;> field_simp [hNpos.ne'] <;> ring

private noncomputable def latPt (s : Plane) (k j : ℤ) : Plane :=
  (j : ℝ) • e1Vec + (k : ℝ) • e2Vec + s

private lemma latPt_zero (s : Plane) (k j : ℤ) :
    latPt s k j 0 = dArm6 * (k : ℝ) + s 0 := by
  simp [latPt, e1Vec, e2Vec]; ring

private lemma latPt_one (s : Plane) (k j : ℤ) :
    latPt s k j 1 = (j : ℝ) + (k : ℝ) / 2 + s 1 := by
  simp [latPt, e1Vec, e2Vec]; ring

private lemma latPt_injective (s : Plane) :
    Function.Injective (fun p : ℤ × ℤ => latPt s p.1 p.2) := by
  intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hx := congrArg (fun v : Plane => v 0) h
  have hy := congrArg (fun v : Plane => v 1) h
  rw [latPt_zero, latPt_zero] at hx
  rw [latPt_one, latPt_one] at hy
  have hk_r : (k₁ : ℝ) = (k₂ : ℝ) := mul_left_cancel₀ dArm6_pos.ne' (by linarith)
  have hk : k₁ = k₂ := by exact_mod_cast hk_r
  subst hk
  have hj_r : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
  exact Prod.ext rfl (by exact_mod_cast hj_r)

private lemma latPt_dist_ge_one (s : Plane) {k₁ j₁ k₂ j₂ : ℤ} (hne : (k₁, j₁) ≠ (k₂, j₂)) :
    (1 : ℝ) ≤ dist (latPt s k₁ j₁) (latPt s k₂ j₂) := by
  have hsq : (1 : ℝ) ≤ dist (latPt s k₁ j₁) (latPt s k₂ j₂) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, latPt_zero, latPt_one]
    have hdk : dArm6 * (k₁ : ℝ) + s 0 - (dArm6 * (k₂ : ℝ) + s 0) = dArm6 * ((k₁ - k₂ : ℤ) : ℝ) := by
      push_cast; ring
    have hdj : (j₁ : ℝ) + (k₁ : ℝ) / 2 + s 1 - ((j₂ : ℝ) + (k₂ : ℝ) / 2 + s 1) =
        ((j₁ - j₂ : ℤ) : ℝ) + ((k₁ - k₂ : ℤ) : ℝ) / 2 := by push_cast; ring
    rw [hdk, hdj]
    have hexp : (dArm6 * ((k₁ - k₂ : ℤ) : ℝ)) ^ 2 +
        (((j₁ - j₂ : ℤ) : ℝ) + ((k₁ - k₂ : ℤ) : ℝ) / 2) ^ 2 =
        (((k₁ - k₂) ^ 2 + (j₁ - j₂) * (k₁ - k₂) + (j₁ - j₂) ^ 2 : ℤ) : ℝ) := by
      push_cast
      have hd := dArm6_sq
      nlinarith
    rw [hexp]
    have hpos_z : (1 : ℤ) ≤ (k₁ - k₂) ^ 2 + (j₁ - j₂) * (k₁ - k₂) + (j₁ - j₂) ^ 2 := by
      have hne' : k₁ - k₂ ≠ 0 ∨ j₁ - j₂ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (Prod.ext (by omega) (by omega))
      rcases hne' with hk | hj
      · have h1 : (1 : ℤ) ≤ (k₁ - k₂) ^ 2 := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        nlinarith [sq_nonneg (2 * (j₁ - j₂) + (k₁ - k₂))]
      · have h1 : (1 : ℤ) ≤ (j₁ - j₂) ^ 2 := by rcases lt_or_gt_of_ne hj with h | h <;> nlinarith
        nlinarith [sq_nonneg (2 * (k₁ - k₂) + (j₁ - j₂))]
    exact_mod_cast hpos_z
  nlinarith [dist_nonneg (x := latPt s k₁ j₁) (y := latPt s k₂ j₂)]

private noncomputable def armParity6 (k : ℤ) : ℝ := ((k % 2 : ℤ) : ℝ) / 2

private lemma armParity6_eq (k : ℤ) : armParity6 k = 0 ∨ armParity6 k = 1 / 2 := by
  unfold armParity6
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left; simp [h]
  · right; simp [h]

private lemma armParity6_bounds (k : ℤ) : 0 ≤ armParity6 k ∧ armParity6 k ≤ 1 / 2 := by
  rcases armParity6_eq k with h | h <;> constructor <;> linarith

private noncomputable def armColX6 (s : Plane) (k : ℤ) : ℝ := dArm6 * (k : ℝ) + s 0

private noncomputable def armPt6 (s : Plane) (k m : ℤ) : Plane :=
  !₂[armColX6 s k, (m : ℝ) + armParity6 k + s 1]

private lemma armPt6_eq_latPt (s : Plane) (k m : ℤ) :
    armPt6 s k m = latPt s k (m - k / 2) := by
  ext i; fin_cases i
  · change armColX6 s k = (latPt s k (m - k / 2)) 0
    rw [latPt_zero]; rfl
  · change (m : ℝ) + armParity6 k + s 1 = (latPt s k (m - k / 2)) 1
    rw [latPt_one]; unfold armParity6
    have hdiv : (2 : ℤ) * (k / 2) + k % 2 = k := by omega
    have hdiv_r : (2 : ℝ) * ((k / 2 : ℤ) : ℝ) + ((k % 2 : ℤ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hdiv
    push_cast; linarith

private lemma latPt_eq_armPt6 (s : Plane) (k j : ℤ) :
    latPt s k j = armPt6 s k (j + k / 2) := by
  rw [armPt6_eq_latPt]; congr 1; omega

/-! ### 3. Finite Shifted `A₂` Disk & Exact `rot60` Equivariance -/

private noncomputable def kBox6 (R : ℝ) : ℕ := Nat.ceil (2 * R) + 10

private noncomputable def idxRange6 (R : ℝ) : Finset ℤ :=
  Finset.Icc (-(kBox6 R : ℤ)) (kBox6 R : ℤ)

private lemma mem_idxRange6_of_latPt_norm_le {R : ℝ} {p : ZMod NGrid × ZMod NGrid} {k j : ℤ}
    (hR : 1000 ≤ R) (hnorm : ‖latPt (shiftVec p) k j‖ ≤ R) :
    k ∈ idxRange6 R ∧ j ∈ idxRange6 R ∧ (j + k / 2) ∈ idxRange6 R := by
  have hx_le : |latPt (shiftVec p) k j 0| ≤ R := by
    have h := Real.norm_eq_abs (latPt (shiftVec p) k j 0) ▸
      PiLp.norm_apply_le (latPt (shiftVec p) k j) (0 : Fin 2)
    exact h.trans hnorm
  have hy_le : |latPt (shiftVec p) k j 1| ≤ R := by
    have h := Real.norm_eq_abs (latPt (shiftVec p) k j 1) ▸
      PiLp.norm_apply_le (latPt (shiftVec p) k j) (1 : Fin 2)
    exact h.trans hnorm
  rw [latPt_zero] at hx_le
  rw [latPt_one] at hy_le
  have hs0 := shiftVec_zero_bounds p
  have hs1 := shiftVec_one_bounds p
  have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
  have hk_abs : |(k : ℝ)| ≤ (kBox6 R : ℝ) - 5 := by
    have h1 : dArm6 * |(k : ℝ)| ≤ R + dArm6 := by
      have htri := abs_add_le (dArm6 * (k : ℝ) + shiftVec p 0) (-shiftVec p 0)
      rw [add_neg_cancel_right, abs_mul, abs_of_pos dArm6_pos, abs_neg, abs_of_nonneg hs0.1] at htri
      linarith
    have hk_le : |(k : ℝ)| ≤ 2 * R + 2 := by nlinarith [dArm6_gt, dArm6_lt, abs_nonneg (k : ℝ)]
    unfold kBox6; push_cast; linarith
  have hk_mem : k ∈ idxRange6 R := by
    unfold idxRange6; rw [Finset.mem_Icc]
    have hlo : -((kBox6 R : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith [(abs_le.1 hk_abs).1]
    have hhi : (k : ℝ) ≤ ((kBox6 R : ℤ) : ℝ) := by push_cast; linarith [(abs_le.1 hk_abs).2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hjm_abs : |((j + k / 2 : ℤ) : ℝ)| ≤ R + 3 := by
    have hdiv : (2 : ℤ) * (k / 2) + k % 2 = k := by omega
    have hdiv_r : (2 : ℝ) * ((k / 2 : ℤ) : ℝ) + ((k % 2 : ℤ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hdiv
    have hpar := armParity6_bounds k
    have heq : (j : ℝ) + (k : ℝ) / 2 + shiftVec p 1 =
        ((j + k / 2 : ℤ) : ℝ) + armParity6 k + shiftVec p 1 := by
      unfold armParity6; push_cast; linarith
    rw [heq] at hy_le
    rw [abs_le] at hy_le ⊢
    constructor <;> linarith
  have hjm_mem : (j + k / 2) ∈ idxRange6 R := by
    unfold idxRange6; rw [Finset.mem_Icc]
    have hbox : R + 3 ≤ (kBox6 R : ℝ) := by unfold kBox6; push_cast; linarith
    have hlo : -((kBox6 R : ℤ) : ℝ) ≤ ((j + k / 2 : ℤ) : ℝ) := by
      have h1 := (abs_le.1 hjm_abs).1
      have h2 : -((kBox6 R : ℤ) : ℝ) = -(kBox6 R : ℝ) := by push_cast; rfl
      linarith
    have hhi : ((j + k / 2 : ℤ) : ℝ) ≤ ((kBox6 R : ℤ) : ℝ) := by
      have h1 := (abs_le.1 hjm_abs).2
      have h2 : ((kBox6 R : ℤ) : ℝ) = (kBox6 R : ℝ) := by push_cast; rfl
      linarith
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hj_abs : |(j : ℝ)| ≤ (kBox6 R : ℝ) := by
    have hkd : |(k : ℝ)| ≤ 2 * R + 2 := by
      have h1 : dArm6 * |(k : ℝ)| ≤ R + dArm6 := by
        have htri := abs_add_le (dArm6 * (k : ℝ) + shiftVec p 0) (-shiftVec p 0)
        rw [add_neg_cancel_right, abs_mul, abs_of_pos dArm6_pos, abs_neg, abs_of_nonneg hs0.1] at htri
        linarith
      nlinarith [dArm6_gt, dArm6_lt, abs_nonneg (k : ℝ)]
    rw [abs_le] at hy_le hkd ⊢
    have hbox : 2 * R + 3 ≤ (kBox6 R : ℝ) := by unfold kBox6; push_cast; linarith
    constructor <;> linarith
  have hj_mem : j ∈ idxRange6 R := by
    unfold idxRange6; rw [Finset.mem_Icc]
    have hlo : -((kBox6 R : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith [(abs_le.1 hj_abs).1]
    have hhi : (j : ℝ) ≤ ((kBox6 R : ℤ) : ℝ) := by push_cast; linarith [(abs_le.1 hj_abs).2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact ⟨hk_mem, hj_mem, hjm_mem⟩

private noncomputable def baseDisk6 (R : ℝ) (p : ZMod NGrid × ZMod NGrid) : Finset Plane :=
  (((idxRange6 R) ×ˢ (idxRange6 R)).image (fun kj => latPt (shiftVec p) kj.1 kj.2)).filter
    (fun x => ‖x‖ ≤ R)

private lemma mem_baseDisk6_iff {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) (x : Plane) :
    x ∈ baseDisk6 R p ↔ (∃ k j : ℤ, x = latPt (shiftVec p) k j) ∧ ‖x‖ ≤ R := by
  unfold baseDisk6
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨k, j, _, rfl⟩, hnorm⟩
    exact ⟨⟨k, j, rfl⟩, hnorm⟩
  · rintro ⟨⟨k, j, rfl⟩, hnorm⟩
    have hm := mem_idxRange6_of_latPt_norm_le hR hnorm
    exact ⟨⟨k, j, ⟨hm.1, hm.2.1⟩, rfl⟩, hnorm⟩

private lemma mem_baseDisk6_iff_armPt6 {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid)
    (x : Plane) :
    x ∈ baseDisk6 R p ↔ (∃ k m : ℤ, x = armPt6 (shiftVec p) k m) ∧ ‖x‖ ≤ R := by
  rw [mem_baseDisk6_iff hR]
  constructor
  · rintro ⟨⟨k, j, rfl⟩, hnorm⟩
    exact ⟨⟨k, j + k / 2, latPt_eq_armPt6 _ k j⟩, hnorm⟩
  · rintro ⟨⟨k, m, rfl⟩, hnorm⟩
    exact ⟨⟨k, m - k / 2, armPt6_eq_latPt _ k m⟩, hnorm⟩

private lemma baseDisk6_isSeparated {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) :
    IsSeparated' 1 (baseDisk6 R p : Set Plane) := by
  rw [isSeparated'_one_iff_dist]
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_baseDisk6_iff hR] at hx hy
  rcases hx.1 with ⟨k₁, j₁, rfl⟩
  rcases hy.1 with ⟨k₂, j₂, rfl⟩
  have hne : (k₁, j₁) ≠ (k₂, j₂) := fun h => hxy (by cases h; rfl)
  exact latPt_dist_ge_one (shiftVec p) hne

private lemma image_rot60_baseDisk6 {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) :
    (baseDisk6 R p).image rot60 = baseDisk6 R (phi60 p) := by
  obtain ⟨m₁, m₂, hshift⟩ := rot60_shiftVec_sub p
  ext y
  rw [Finset.mem_image, mem_baseDisk6_iff hR]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_baseDisk6_iff hR] at hx
    rcases hx with ⟨⟨k, j, rfl⟩, hnorm⟩
    refine ⟨⟨j + k + m₂, -k + m₁, ?_⟩, by simpa using hnorm⟩
    have h1 : rot60 (latPt (shiftVec p) k j) =
        (j : ℝ) • e2Vec + (k : ℝ) • (e2Vec - e1Vec) + rot60 (shiftVec p) := by
      unfold latPt; rw [map_add, map_add, map_smul, map_smul, rot60_e1, rot60_e2]
    have h2 : rot60 (shiftVec p) = shiftVec (phi60 p) + (m₁ : ℝ) • e1Vec + (m₂ : ℝ) • e2Vec := by
      have := eq_add_of_sub_eq hshift
      rw [this]; abel
    rw [h1, h2]
    unfold latPt; push_cast; module
  · rintro ⟨⟨k', j', rfl⟩, hnorm⟩
    refine ⟨rot60.symm (latPt (shiftVec (phi60 p)) k' j'), ?_, rot60.apply_symm_apply _⟩
    rw [mem_baseDisk6_iff hR]
    refine ⟨⟨-j' + m₁, k' + j' - m₁ - m₂, ?_⟩, by simpa using hnorm⟩
    apply rot60.injective
    rw [rot60.apply_symm_apply]
    have h1 : rot60 (latPt (shiftVec p) (-j' + m₁) (k' + j' - m₁ - m₂)) =
        ((k' + j' - m₁ - m₂ : ℤ) : ℝ) • e2Vec +
        ((-j' + m₁ : ℤ) : ℝ) • (e2Vec - e1Vec) + rot60 (shiftVec p) := by
      unfold latPt; rw [map_add, map_add, map_smul, map_smul, rot60_e1, rot60_e2]
    have h2 : rot60 (shiftVec p) = shiftVec (phi60 p) + (m₁ : ℝ) • e1Vec + (m₂ : ℝ) • e2Vec := by
      have := eq_add_of_sub_eq hshift
      rw [this]; abel
    rw [h1, h2]
    unfold latPt; push_cast; module

private lemma image_rot60_iter_baseDisk6 {R : ℝ} (hR : 1000 ≤ R) (r : ℕ)
    (p : ZMod NGrid × ZMod NGrid) :
    (baseDisk6 R p).image (rot60^[r]) = baseDisk6 R (phi60^[r] p) := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ← ih, ← image_rot60_baseDisk6 hR, Finset.image_image]
    rfl

/-! ### 4. Single-Sector 5-Band Modification & Complete Separation Proof -/

private noncomputable def armTopIdx6 (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) : ℤ :=
  ⌊armF6 R (armColX6 s k) - b.hCut - armParity6 k - s 1⌋

private noncomputable def armTopY6 (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) : ℝ :=
  (armTopIdx6 b R s k : ℝ) + armParity6 k + s 1

private noncomputable def armRecess6 (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) : ℝ :=
  armF6 R (armColX6 s k) - b.hCut - armTopY6 b R s k

private lemma armRecess6_eq_fract (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) :
    armRecess6 b R s k = Int.fract (armF6 R (armColX6 s k) - b.hCut - armParity6 k - s 1) := by
  unfold armRecess6 armTopY6 armTopIdx6 Int.fract
  ring

private lemma armRecess6_bounds (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) :
    0 ≤ armRecess6 b R s k ∧ armRecess6 b R s k < 1 := by
  rw [armRecess6_eq_fract]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma int_abs_eq_one_6 {a b : ℤ} (hne : a ≠ b) (hnot : ¬ (2 ≤ |a - b|)) :
    |a - b| = 1 := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma int_parity_opp_6 {a b : ℤ} (h : |a - b| = 1) :
    (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma int_not_both_mod4_6 {a b : ℤ} (h : |a - b| = 2) :
    ¬ ((a % 4 = 0 ∨ a % 4 = 1) ∧ (b % 4 = 0 ∨ b % 4 = 1)) := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Exact adjacent-column identity: when column `k` lies in the placement window of band `b` and
has `armRecess6 ≥ b.tLo`, both adjacent columns `k' = k ± 1` lie in the carve window of band `b`,
satisfy `armTopY6 k' = armTopY6 k + 1 / 2` (exact, zero wrap!), and have `armRecess6 k' < b.tLo`. -/
private lemma adj_col_exact {b : ArmBand} {R : ℝ} {s : Plane} {k k' : ℤ}
    (hR : 1000 ≤ R)
    (hxk : b.u0 * R + 4 ≤ |armColX6 s k| ∧ |armColX6 s k| ≤ b.u1 * R - 4)
    (htk : b.tLo ≤ armRecess6 b R s k)
    (hadj : |k' - k| = 1) :
    (b.u0 * R + 2 ≤ |armColX6 s k'| ∧ |armColX6 s k'| ≤ b.u1 * R - 2) ∧
    armTopY6 b R s k' = armTopY6 b R s k + 1 / 2 ∧
    armRecess6 b R s k' < b.tLo := by
  have hdx_abs : |armColX6 s k' - armColX6 s k| = dArm6 := by
    have h1 : armColX6 s k' - armColX6 s k = dArm6 * ((k' - k : ℤ) : ℝ) := by
      unfold armColX6; push_cast; ring
    rw [h1, abs_mul, abs_of_pos dArm6_pos]
    have h2 : |((k' - k : ℤ) : ℝ)| = 1 := by rw [← Int.cast_abs, hadj]; simp
    rw [h2, mul_one]
  have hxk'_win : b.u0 * R + 2 ≤ |armColX6 s k'| ∧ |armColX6 s k'| ≤ b.u1 * R - 2 := by
    have htri := abs_abs_sub_abs_le_abs_sub (armColX6 s k') (armColX6 s k)
    rw [hdx_abs] at htri
    rw [abs_le] at htri
    constructor <;> linarith [dArm6_lt]
  -- Bound `|armF6 R (armColX6 s k') - armF6 R (armColX6 s k)| ≤ b.sl1 * dArm6` via secant bound
  have hδ_bound : |armF6 R (armColX6 s k') - armF6 R (armColX6 s k)| ≤ b.sl1 * dArm6 := by
    rw [← armF6_abs R (armColX6 s k'), ← armF6_abs R (armColX6 s k)]
    have hdiff_le : |(|armColX6 s k'| - |armColX6 s k|)| ≤ dArm6 := by
      linarith [abs_abs_sub_abs_le_abs_sub (armColX6 s k') (armColX6 s k), hdx_abs]
    have hu1_nn : 0 ≤ b.u1 := by linarith [b.hu0_nn, b.hu_lt]
    have hu1_lt1 : b.u1 < 1 := by linarith [b.hu1_le]
    have hRpos : 0 < R := by linarith
    rcases le_total |armColX6 s k| |armColX6 s k'| with hle | hle
    · have hltR : |armColX6 s k'| < R := by nlinarith [b.hu1_le]
      have hsec := (armF6_secant_bounds (abs_nonneg _) hle hltR).2
      have hanti : armF6 R |armColX6 s k'| ≤ armF6 R |armColX6 s k| := armF6_anti (abs_nonneg _) hle
      have hsl : |armColX6 s k'| / armF6 R |armColX6 s k'| ≤ b.sl1 :=
        slope_le_of_le hRpos hu1_nn hu1_lt1 (abs_nonneg _) (by linarith) b.hsl1_pos b.hsl1_ge
      have hsub_le : |armColX6 s k'| - |armColX6 s k| ≤ dArm6 := by
        linarith [(abs_le.1 hdiff_le).2]
      rw [abs_of_nonpos (sub_nonpos.2 hanti), neg_sub]
      calc armF6 R |armColX6 s k| - armF6 R |armColX6 s k'|
          ≤ (|armColX6 s k'| - |armColX6 s k|) * (|armColX6 s k'| / armF6 R |armColX6 s k'|) := hsec
        _ ≤ dArm6 * b.sl1 := mul_le_mul hsub_le hsl (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
            dArm6_pos.le
        _ = b.sl1 * dArm6 := by ring
    · have hltR : |armColX6 s k| < R := by nlinarith [b.hu1_le]
      have hsec := (armF6_secant_bounds (abs_nonneg _) hle hltR).2
      have hanti : armF6 R |armColX6 s k| ≤ armF6 R |armColX6 s k'| := armF6_anti (abs_nonneg _) hle
      have hsl : |armColX6 s k| / armF6 R |armColX6 s k| ≤ b.sl1 :=
        slope_le_of_le hRpos hu1_nn hu1_lt1 (abs_nonneg _) (by linarith) b.hsl1_pos b.hsl1_ge
      have hsub_le : |armColX6 s k| - |armColX6 s k'| ≤ dArm6 := by
        linarith [(abs_le.1 hdiff_le).1]
      rw [abs_of_nonneg (sub_nonneg.2 hanti)]
      calc armF6 R |armColX6 s k'| - armF6 R |armColX6 s k|
          ≤ (|armColX6 s k| - |armColX6 s k'|) * (|armColX6 s k| / armF6 R |armColX6 s k|) := hsec
        _ ≤ dArm6 * b.sl1 := mul_le_mul hsub_le hsl (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
            dArm6_pos.le
        _ = b.sl1 * dArm6 := by ring
  set δ : ℝ := armF6 R (armColX6 s k') - armF6 R (armColX6 s k)
  have htk_lt1 : armRecess6 b R s k < 1 := (armRecess6_bounds b R s k).2
  have hΔ_lo : 0 < armRecess6 b R s k - 1 / 2 + δ := by
    have := (abs_le.1 hδ_bound).1; linarith [b.htLo_margin]
  have hΔ_hi : armRecess6 b R s k - 1 / 2 + δ < b.tLo := by
    have := (abs_le.1 hδ_bound).2; linarith [b.htLo_margin]
  have hΔ_lt1 : armRecess6 b R s k - 1 / 2 + δ < 1 := by
    linarith [b.htLo_eq, b.hhCut_pos]
  have hpar_opp : (k % 2 = 0 ∧ k' % 2 = 1) ∨ (k % 2 = 1 ∧ k' % 2 = 0) :=
    int_parity_opp_6 (by rw [abs_sub_comm]; exact hadj)
  have htop_eq : armTopY6 b R s k' = armTopY6 b R s k + 1 / 2 := by
    rcases hpar_opp with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hp0 : armParity6 k = 0 := by unfold armParity6; simp [h0]
      have hp1 : armParity6 k' = 1 / 2 := by unfold armParity6; simp [h1]
      have hidx : armTopIdx6 b R s k' = armTopIdx6 b R s k := by
        change ⌊armF6 R (armColX6 s k') - b.hCut - armParity6 k' - s 1⌋ = armTopIdx6 b R s k
        rw [Int.floor_eq_iff]
        have hβ : armF6 R (armColX6 s k') - b.hCut - armParity6 k' - s 1 =
            (armTopIdx6 b R s k : ℝ) + (armRecess6 b R s k - 1 / 2 + δ) := by
          unfold armRecess6 armTopY6; rw [hp0, hp1]; dsimp only [δ]; ring
        rw [hβ]; exact ⟨by linarith, by linarith⟩
      unfold armTopY6; rw [hidx, hp0, hp1]; ring
    · have hp1 : armParity6 k = 1 / 2 := by unfold armParity6; simp [h1]
      have hp0 : armParity6 k' = 0 := by unfold armParity6; simp [h0]
      have hidx : armTopIdx6 b R s k' = armTopIdx6 b R s k + 1 := by
        change ⌊armF6 R (armColX6 s k') - b.hCut - armParity6 k' - s 1⌋ = armTopIdx6 b R s k + 1
        rw [Int.floor_eq_iff]
        have hβ : armF6 R (armColX6 s k') - b.hCut - armParity6 k' - s 1 =
            ((armTopIdx6 b R s k + 1 : ℤ) : ℝ) + (armRecess6 b R s k - 1 / 2 + δ) := by
          unfold armRecess6 armTopY6; rw [hp0, hp1]; push_cast; dsimp only [δ]; ring
        rw [hβ]; exact ⟨by linarith, by linarith⟩
      unfold armTopY6; rw [hidx, hp0, hp1]; push_cast; ring
  have hrec_eq : armRecess6 b R s k' = armRecess6 b R s k - 1 / 2 + δ := by
    unfold armRecess6; rw [htop_eq]; dsimp only [δ]; ring
  exact ⟨hxk'_win, htop_eq, by rw [hrec_eq]; exact hΔ_hi⟩

/-- Sign `±1` of a nonzero real `x` (`+1` if `0 ≤ x`, `-1` if `x < 0`). -/
private noncomputable def sgnPos (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma sgnPos_sq (x : ℝ) : sgnPos x ^ 2 = 1 := by
  unfold sgnPos; split_ifs <;> norm_num

private lemma sgnPos_mul_self (x : ℝ) : sgnPos x * x = |x| := by
  unfold sgnPos; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma abs_sub_sgnPos_mul {x d : ℝ} (hxd : d ≤ |x|) :
    |x - sgnPos x * d| = |x| - d := by
  unfold sgnPos; split_ifs with h0
  · rw [abs_of_nonneg h0] at hxd ⊢; rw [one_mul, abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge h0)] at hxd ⊢; rw [neg_one_mul, abs_of_nonpos (by linarith)]; ring

private lemma abs_add_sgnPos_mul {x d : ℝ} (hd : 0 ≤ d) :
    |x + sgnPos x * d| = |x| + d := by
  unfold sgnPos; split_ifs with h0
  · rw [abs_of_nonneg h0, one_mul, abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge h0), neg_one_mul, abs_of_nonpos (by linarith)]; ring

/-- Points added in column `k` for band `b` (0, 1, or 2 points on the upper circle arc). -/
private noncomputable def addedColBand (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) : Finset Plane :=
  let xk := armColX6 s k
  if b.u0 * R + 4 ≤ |xk| ∧ |xk| ≤ b.u1 * R - 4 then
    let t := armRecess6 b R s k
    if b.tDbl ≤ t ∧ (k % 4 = 0 ∨ k % 4 = 1) then
      let sg := sgnPos xk
      let xIn := xk - sg * (1 / 2 + b.s0)
      let xOut := xk + sg * (1 / 2 - b.s0)
      {!₂[xIn, armF6 R xIn], !₂[xOut, armF6 R xOut]}
    else if b.tLo ≤ t then
      {!₂[xk, armF6 R xk]}
    else ∅
  else ∅

private lemma addedColBand_card_eq (b : ArmBand) (R : ℝ) (s : Plane) (k : ℤ) :
    (addedColBand b R s k).card =
      if b.u0 * R + 4 ≤ |armColX6 s k| ∧ |armColX6 s k| ≤ b.u1 * R - 4 then
        if b.tDbl ≤ armRecess6 b R s k ∧ (k % 4 = 0 ∨ k % 4 = 1) then 2
        else if b.tLo ≤ armRecess6 b R s k then 1
        else 0
      else 0 := by
  unfold addedColBand
  dsimp only
  split_ifs with hwin hdbl hlo
  · refine Finset.card_pair ?_
    intro heq
    have hx := congrArg (fun v : Plane => v 0) heq
    simp only [Matrix.cons_val_zero] at hx
    unfold sgnPos at hx
    split_ifs at hx <;> linarith
  · exact Finset.card_singleton _
  · exact Finset.card_empty
  · exact Finset.card_empty

/-- Top-sector carved points of `baseDisk6 R p` across all 5 bands. -/
private noncomputable def sectorCarved6 (R : ℝ) (p : ZMod NGrid × ZMod NGrid) : Finset Plane :=
  (baseDisk6 R p).filter fun q =>
    ∃ i : Fin 5,
      (bands5 i).u0 * R + 2 ≤ |q 0| ∧ |q 0| ≤ (bands5 i).u1 * R - 2 ∧
      armF6 R (q 0) - (bands5 i).hCut < q 1

/-- Top-sector added points across all 5 bands and all columns `k ∈ idxRange6 R`. -/
private noncomputable def sectorAdded6 (R : ℝ) (p : ZMod NGrid × ZMod NGrid) : Finset Plane :=
  (Finset.univ : Finset (Fin 5)).biUnion fun i =>
    (idxRange6 R).biUnion fun k =>
      addedColBand (bands5 i) R (shiftVec p) k

/-- Every point in `addedColBand b R s k` lies on the upper circle `‖q‖ = R` and inside the
top-sector cone `|q 0| ≤ (3/40) R`, `q 1 ≥ (99/100) R`. -/
private lemma mem_addedColBand_props {b : ArmBand} {R : ℝ} {s : Plane} {k : ℤ} {q : Plane}
    (hR : 1000 ≤ R) (hq : q ∈ addedColBand b R s k) :
    (b.u0 * R + 4 ≤ |armColX6 s k| ∧ |armColX6 s k| ≤ b.u1 * R - 4) ∧
    b.tLo ≤ armRecess6 b R s k ∧
    ‖q‖ = R ∧
    (b.u0 * R + 3 ≤ |q 0| ∧ |q 0| ≤ b.u1 * R - 3) ∧
    (99 / 100 : ℝ) * R ≤ q 1 := by
  unfold addedColBand at hq
  dsimp only at hq
  split_ifs at hq with hwin hdbl hlo
  · rw [Finset.mem_insert, Finset.mem_singleton] at hq
    have hxk_ge4 : 4 ≤ |armColX6 s k| := by nlinarith [b.hu0_nn]
    rcases hq with rfl | rfl
    · have habs_in : |armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)| =
          |armColX6 s k| - (1 / 2 + b.s0) :=
        abs_sub_sgnPos_mul (by linarith [b.hs0_lt])
      have hcap : |armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)| ≤ (1 / 10 : ℝ) * R := by
        rw [habs_in]; nlinarith [b.hu1_le, b.hs0_pos]
      have hnorm : ‖!₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
          armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))]‖ = R := by
        have hsq : ‖!₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
            armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))]‖ ^ 2 = R ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [armF6_sq (by linarith)]; ring
        nlinarith [norm_nonneg (!₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
          armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))])]
      refine ⟨hwin, le_of_lt (lt_of_lt_of_le b.htDbl_gt hdbl.1), hnorm, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero]; rw [habs_in]
        constructor <;> linarith [b.hs0_pos, b.hs0_lt]
      · simp only [Matrix.cons_val_one]
        exact armF6_ge_99_100 (by linarith) hcap
    · have habs_out : |armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)| =
          |armColX6 s k| + (1 / 2 - b.s0) :=
        abs_add_sgnPos_mul (by linarith [b.hs0_lt])
      have hcap : |armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)| ≤ (1 / 10 : ℝ) * R := by
        rw [habs_out]; nlinarith [b.hu1_le, b.hs0_pos, b.hs0_lt]
      have hnorm : ‖!₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
          armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))]‖ = R := by
        have hsq : ‖!₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
            armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))]‖ ^ 2 = R ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [armF6_sq (by linarith)]; ring
        nlinarith [norm_nonneg (!₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
          armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))])]
      refine ⟨hwin, le_of_lt (lt_of_lt_of_le b.htDbl_gt hdbl.1), hnorm, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero]; rw [habs_out]
        constructor <;> linarith [b.hs0_pos, b.hs0_lt]
      · simp only [Matrix.cons_val_one]
        exact armF6_ge_99_100 (by linarith) hcap
  · rw [Finset.mem_singleton] at hq; subst hq
    have hcap : |armColX6 s k| ≤ (1 / 10 : ℝ) * R := by nlinarith [b.hu1_le]
    have hnorm : ‖!₂[armColX6 s k, armF6 R (armColX6 s k)]‖ = R := by
      have hsq : ‖!₂[armColX6 s k, armF6 R (armColX6 s k)]‖ ^ 2 = R ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [armF6_sq (by linarith)]; ring
      nlinarith [norm_nonneg (!₂[armColX6 s k, armF6 R (armColX6 s k)])]
    refine ⟨hwin, hlo, hnorm, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero]; constructor <;> linarith
    · simp only [Matrix.cons_val_one]; exact armF6_ge_99_100 (by linarith) hcap
  · simp at hq
  · simp at hq

/-- Helper for `dist_added_uncarved_ge_one`: adjacent-column case (`|k' - k| = 1`),
separated out to keep elaboration fast and well within default heartbeats. -/
private lemma dist_added_uncarved_adj_col {b : ArmBand} {R : ℝ} {s : Plane} {k k' m' : ℤ}
    {x : Plane} (hR : 1000 ≤ R)
    (hx : x ∈ addedColBand b R s k)
    (hy_le : (m' : ℝ) + armParity6 k' + s 1 ≤
      armF6 R (armColX6 s k) - b.hCut - armRecess6 b R s k + 1 / 2)
    (hdx_k' : |armColX6 s k' - armColX6 s k| = dArm6)
    (hstep : armColX6 s k' - armColX6 s k = dArm6 ∨ armColX6 s k' - armColX6 s k = -dArm6) :
    (1 : ℝ) ≤ dist x (armPt6 s k' m') := by
  have hRpos : 0 < R := by linarith
  have hu1_nn : 0 ≤ b.u1 := by linarith [b.hu0_nn, b.hu_lt]
  have hu1_lt1 : b.u1 < 1 := by linarith [b.hu1_le]
  have hu0_lt1 : b.u0 < 1 := by linarith [b.hu_lt, b.hu1_le]
  unfold addedColBand at hx; dsimp only at hx
  split_ifs at hx with hwin hdbl hlo
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · -- `x = p_in` vs adjacent col `k'`!
      have habs_in : |armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)| =
          |armColX6 s k| - (1 / 2 + b.s0) :=
        abs_sub_sgnPos_mul (by nlinarith [b.hu0_nn, b.hs0_lt])
      have hdx_in_ge : dArm6 - (1 / 2 + b.s0) ≤
          |armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0) - armColX6 s k'| := by
        have h1 : armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0) - armColX6 s k' =
            -(armColX6 s k' - armColX6 s k) - sgnPos (armColX6 s k) * (1 / 2 + b.s0) := by ring
        rw [h1]
        rcases hstep with hs | hs <;> rw [hs] <;> unfold sgnPos <;> split_ifs
        · rw [one_mul, abs_of_neg (by linarith [dArm6_gt, b.hs0_pos])]; linarith [dArm6_gt, b.hs0_pos]
        · rw [neg_one_mul, abs_of_neg (by linarith [dArm6_gt, b.hs0_lt])]; linarith [dArm6_gt, b.hs0_lt]
        · rw [one_mul, neg_neg, abs_of_pos (by linarith [dArm6_gt, b.hs0_lt])]
        · rw [neg_one_mul, neg_neg, abs_of_pos (by linarith [dArm6_gt, b.hs0_pos])]; linarith [dArm6_gt, b.hs0_pos]
      have hf_gain : (1 / 2 + b.s0) * b.sl0 ≤
          armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)) -
          armF6 R (armColX6 s k) := by
        rw [← armF6_abs R (armColX6 s k - _), ← armF6_abs R (armColX6 s k), habs_in]
        have hsec := (armF6_secant_bounds (R := R) (a := |armColX6 s k| - (1 / 2 + b.s0))
          (b := |armColX6 s k|) (by nlinarith [b.hu0_nn, b.hs0_lt])
          (by linarith [b.hs0_pos]) (by nlinarith [b.hu1_le])).1
        have hsl := slope_ge_of_ge hRpos b.hu0_nn hu0_lt1
          (a := |armColX6 s k| - (1 / 2 + b.s0))
          (by linarith [b.hs0_lt]) (by nlinarith [b.hu1_le, b.hs0_pos]) b.hsl0_nn b.hsl0_le
        calc (1 / 2 + b.s0) * b.sl0
            ≤ (1 / 2 + b.s0) *
              ((|armColX6 s k| - (1 / 2 + b.s0)) / armF6 R (|armColX6 s k| - (1 / 2 + b.s0))) :=
                mul_le_mul_of_nonneg_left hsl (by linarith [b.hs0_pos])
          _ = (|armColX6 s k| - (|armColX6 s k| - (1 / 2 + b.s0))) *
              ((|armColX6 s k| - (1 / 2 + b.s0)) / armF6 R (|armColX6 s k| - (1 / 2 + b.s0))) := by ring
          _ ≤ armF6 R (|armColX6 s k| - (1 / 2 + b.s0)) - armF6 R |armColX6 s k| := hsec
      have hdy : (1 / 2 + b.s0) * b.sl0 + b.hCut + b.tDbl - 1 / 2 ≤
          armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)) -
          ((m' : ℝ) + armParity6 k' + s 1) := by linarith only [hf_gain, hy_le, hdbl.1]
      have hdx_nn : 0 ≤ dArm6 - (1 / 2 + b.s0) := by linarith only [dArm6_gt, b.hs0_lt]
      have hdy_nn : 0 ≤ (1 / 2 + b.s0) * b.sl0 + b.hCut + b.tDbl - 1 / 2 := by
        nlinarith only [b.hsl0_nn, b.hs0_pos, b.htLo_eq, b.htDbl_gt]
      have hsq : (1 : ℝ) ≤ dist (!₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
          armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))]) (armPt6 s k' m') ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, armPt6]
        have hdx2 : (dArm6 - (1 / 2 + b.s0)) ^ 2 ≤
            (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0) - armColX6 s k') ^ 2 := by
          rw [← sq_abs (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0) - armColX6 s k')]
          nlinarith only [hdx_in_ge, hdx_nn]
        nlinarith only [b.hIn_margin, hdx2, hdy, hdy_nn]
      nlinarith only [hsq, dist_nonneg (x := !₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
        armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))]) (y := armPt6 s k' m')]
    · -- `x = p_out` vs adjacent col `k'`!
      have habs_out : |armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)| =
          |armColX6 s k| + (1 / 2 - b.s0) :=
        abs_add_sgnPos_mul (by linarith only [b.hs0_lt])
      have hdx_out_ge : dArm6 - (1 / 2 - b.s0) ≤
          |armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k'| := by
        have h1 : armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k' =
            -(armColX6 s k' - armColX6 s k) + sgnPos (armColX6 s k) * (1 / 2 - b.s0) := by ring
        rw [h1]
        rcases hstep with hs | hs <;> rw [hs] <;> unfold sgnPos <;> split_ifs
        · rw [one_mul, abs_of_neg (by linarith only [dArm6_gt, b.hs0_pos, b.hs0_lt])]; linarith only [dArm6_gt, b.hs0_pos]
        · rw [neg_one_mul, abs_of_neg (by linarith only [dArm6_gt, b.hs0_lt])]; linarith only [dArm6_gt, b.hs0_lt]
        · rw [one_mul, neg_neg, abs_of_pos (by linarith only [dArm6_gt, b.hs0_lt])]; linarith only [dArm6_gt, b.hs0_lt]
        · rw [neg_one_mul, neg_neg, abs_of_pos (by linarith only [dArm6_gt, b.hs0_pos, b.hs0_lt])]; linarith only [dArm6_gt, b.hs0_pos]
      have hf_drop : armF6 R (armColX6 s k) -
          armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)) ≤
          (1 / 2 - b.s0) * b.sl1 := by
        rw [← armF6_abs R (armColX6 s k), ← armF6_abs R (armColX6 s k + _), habs_out]
        have hsec := (armF6_secant_bounds (R := R) (a := |armColX6 s k|)
          (b := |armColX6 s k| + (1 / 2 - b.s0)) (abs_nonneg _) (by linarith only [b.hs0_lt])
          (by nlinarith only [hwin.2, b.hu1_le, b.hs0_pos, hR])).2
        have hsl := slope_le_of_le hRpos hu1_nn hu1_lt1 (b := |armColX6 s k| + (1 / 2 - b.s0))
          (by linarith only [abs_nonneg (armColX6 s k), b.hs0_lt])
          (by linarith only [hwin.2, b.hs0_pos]) b.hsl1_pos b.hsl1_ge
        calc armF6 R |armColX6 s k| - armF6 R (|armColX6 s k| + (1 / 2 - b.s0))
            ≤ (|armColX6 s k| + (1 / 2 - b.s0) - |armColX6 s k|) *
              ((|armColX6 s k| + (1 / 2 - b.s0)) / armF6 R (|armColX6 s k| + (1 / 2 - b.s0))) := hsec
          _ = (1 / 2 - b.s0) *
              ((|armColX6 s k| + (1 / 2 - b.s0)) / armF6 R (|armColX6 s k| + (1 / 2 - b.s0))) := by ring
          _ ≤ (1 / 2 - b.s0) * b.sl1 := mul_le_mul_of_nonneg_left hsl (by linarith only [b.hs0_lt])
      have hdy : b.hCut + b.tDbl - 1 / 2 - (1 / 2 - b.s0) * b.sl1 ≤
          armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)) -
          ((m' : ℝ) + armParity6 k' + s 1) := by linarith only [hf_drop, hy_le, hdbl.1]
      have hdx_nn : 0 ≤ dArm6 - (1 / 2 - b.s0) := by linarith only [dArm6_gt, b.hs0_pos]
      have hdy_nn : 0 ≤ b.hCut + b.tDbl - 1 / 2 - (1 / 2 - b.s0) * b.sl1 := by
        have hmul : (1 / 2 - b.s0) * b.sl1 ≤ b.sl1 * dArm6 := by
          nlinarith only [dArm6_gt, b.hs0_pos, b.hsl1_pos]
        linarith only [b.htLo_margin, hmul, b.htDbl_gt, b.hhCut_pos]
      have hsq : (1 : ℝ) ≤ dist (!₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
          armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))]) (armPt6 s k' m') ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, armPt6]
        have hdx2 : (dArm6 - (1 / 2 - b.s0)) ^ 2 ≤
            (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k') ^ 2 := by
          rw [← sq_abs (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k')]
          nlinarith only [hdx_out_ge, hdx_nn]
        nlinarith only [b.hOut_margin, hdx2, hdy, hdy_nn]
      nlinarith only [hsq, dist_nonneg (x := !₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
        armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))]) (y := armPt6 s k' m')]
  · -- Single placement vs adjacent col `k'`: exact `dArm6^2 + (1/2)^2 = 1`!
    rw [Finset.mem_singleton] at hx; subst hx
    have hdy : (1 / 2 : ℝ) ≤ armF6 R (armColX6 s k) - ((m' : ℝ) + armParity6 k' + s 1) := by
      linarith only [hy_le, hlo, b.htLo_eq]
    have hdx2 : (armColX6 s k - armColX6 s k') ^ 2 = 3 / 4 := by
      rw [← sq_abs, abs_sub_comm, hdx_k', dArm6_sq]
    have hsq : (1 : ℝ) ≤ dist (!₂[armColX6 s k, armF6 R (armColX6 s k)]) (armPt6 s k' m') ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, armPt6]
      rw [hdx2]; nlinarith only [hdy]
    nlinarith only [hsq, dist_nonneg (x := !₂[armColX6 s k, armF6 R (armColX6 s k)]) (y := armPt6 s k' m')]
  · simp at hx
  · simp at hx

/-- Key single-sector separation Lemma A: any added point in `addedColBand (bands5 i) R (shiftVec p) k`
has distance `≥ 1` from every uncarved lattice point `q ∈ baseDisk6 R p \ sectorCarved6 R p`. -/
private lemma dist_added_uncarved_ge_one {R : ℝ} {p : ZMod NGrid × ZMod NGrid} {i : Fin 5} {k : ℤ}
    {x q : Plane} (hR : 1000 ≤ R)
    (hx : x ∈ addedColBand (bands5 i) R (shiftVec p) k)
    (hq : q ∈ baseDisk6 R p \ sectorCarved6 R p) :
    (1 : ℝ) ≤ dist x q := by
  set b := bands5 i
  set s := shiftVec p
  have hxP := mem_addedColBand_props hR hx
  have hq_mem := (Finset.mem_sdiff.1 hq).1
  have hq_not := (Finset.mem_sdiff.1 hq).2
  rw [mem_baseDisk6_iff_armPt6 hR] at hq_mem
  rcases hq_mem with ⟨⟨k', m', rfl⟩, hq_norm⟩
  -- For any `|k' - k| ≥ 2`, horizontal separation is already ≥ 1!
  by_cases hfar : 2 ≤ |k' - k|
  · have hcol_sep : 2 * dArm6 ≤ |armColX6 s k' - armColX6 s k| := by
      have h1 : armColX6 s k' - armColX6 s k = dArm6 * ((k' - k : ℤ) : ℝ) := by
        unfold armColX6; push_cast; ring
      rw [h1, abs_mul, abs_of_pos dArm6_pos]
      have h2 : (2 : ℝ) ≤ |((k' - k : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hfar
      nlinarith [dArm6_pos]
    have hx_near : |x 0 - armColX6 s k| ≤ 1 / 2 + b.s0 := by
      unfold addedColBand at hx; dsimp only at hx
      split_ifs at hx with hwin hdbl hlo
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp only [Matrix.cons_val_zero]
        · have : armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0) - armColX6 s k =
              -(sgnPos (armColX6 s k) * (1 / 2 + b.s0)) := by ring
          rw [this, abs_neg, abs_mul]
          have hsg : |sgnPos (armColX6 s k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
          rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_pos])]
        · have : armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k =
              sgnPos (armColX6 s k) * (1 / 2 - b.s0) := by ring
          rw [this, abs_mul]
          have hsg : |sgnPos (armColX6 s k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
          rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_lt])]
          linarith [b.hs0_pos]
      · rw [Finset.mem_singleton] at hx; subst hx
        simp only [Matrix.cons_val_zero, sub_self, abs_zero]; linarith [b.hs0_pos]
      · simp at hx
      · simp at hx
    have hdx_ge : (1 : ℝ) ≤ |x 0 - armPt6 s k' m' 0| := by
      have hq0 : armPt6 s k' m' 0 = armColX6 s k' := by simp [armPt6]
      rw [hq0]
      have htri := abs_add_le (x 0 - armColX6 s k) (armColX6 s k' - x 0)
      have hsum : x 0 - armColX6 s k + (armColX6 s k' - x 0) = armColX6 s k' - armColX6 s k := by ring
      rw [hsum, abs_sub_comm (armColX6 s k') (x 0)] at htri
      linarith [dArm6_gt, b.hs0_lt]
    have hsq : (1 : ℝ) ≤ dist x (armPt6 s k' m') ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      nlinarith [sq_abs (x 0 - armPt6 s k' m' 0), sq_nonneg (x 1 - armPt6 s k' m' 1)]
    nlinarith [dist_nonneg (x := x) (y := armPt6 s k' m')]
  · -- Remaining cases: `k' = k` or `|k' - k| = 1`. In BOTH cases `k'` is in band `b`'s carve window!
    have hq_not_carved :
        ¬ (b.u0 * R + 2 ≤ |armColX6 s k'| ∧ |armColX6 s k'| ≤ b.u1 * R - 2 ∧
           armF6 R (armColX6 s k') - b.hCut < (m' : ℝ) + armParity6 k' + s 1) := by
      intro hcarv
      apply hq_not
      unfold sectorCarved6
      rw [Finset.mem_filter]
      refine ⟨(mem_baseDisk6_iff_armPt6 hR p _).2 ⟨⟨k', m', rfl⟩, hq_norm⟩, i, ?_⟩
      simpa [armPt6, b] using hcarv
    have htop_bound : ∀ (hwin' : b.u0 * R + 2 ≤ |armColX6 s k'| ∧ |armColX6 s k'| ≤ b.u1 * R - 2),
        (m' : ℝ) + armParity6 k' + s 1 ≤ armTopY6 b R s k' := by
      intro hwin'
      have hle_cut : (m' : ℝ) + armParity6 k' + s 1 ≤ armF6 R (armColX6 s k') - b.hCut := by
        by_contra hgt; push Not at hgt; exact hq_not_carved ⟨hwin'.1, hwin'.2, hgt⟩
      have hm_le : m' ≤ armTopIdx6 b R s k' := by
        unfold armTopIdx6
        exact Int.le_floor.2 (by linarith)
      unfold armTopY6
      have hm_r : (m' : ℝ) ≤ (armTopIdx6 b R s k' : ℝ) := by exact_mod_cast hm_le
      linarith
    have hRpos : 0 < R := by linarith
    have hu1_nn : 0 ≤ b.u1 := by linarith [b.hu0_nn, b.hu_lt]
    have hu1_lt1 : b.u1 < 1 := by linarith [b.hu1_le]
    by_cases hkk' : k = k'
    · rcases hkk' with rfl
      have hwin' : b.u0 * R + 2 ≤ |armColX6 s k| ∧ |armColX6 s k| ≤ b.u1 * R - 2 :=
        ⟨by linarith [hxP.1.1], by linarith [hxP.1.2]⟩
      have hy_le : (m' : ℝ) + armParity6 k + s 1 ≤
          armF6 R (armColX6 s k) - b.hCut - armRecess6 b R s k := by
        have := htop_bound hwin'; unfold armRecess6; linarith
      unfold addedColBand at hx; dsimp only at hx
      split_ifs at hx with hwin hdbl hlo
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · -- `x = p_in`, same col `k`
          have habs_in : |armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)| =
              |armColX6 s k| - (1 / 2 + b.s0) :=
            abs_sub_sgnPos_mul (by nlinarith [b.hu0_nn, b.hs0_lt])
          have hf_ge : armF6 R (armColX6 s k) ≤
              armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)) := by
            rw [← armF6_abs R (armColX6 s k), ← armF6_abs R (armColX6 s k - _), habs_in]
            exact armF6_anti (by nlinarith [b.hu0_nn, b.hs0_lt]) (by linarith [b.hs0_pos])
          have hdy : (1 : ℝ) ≤ armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0)) -
              ((m' : ℝ) + armParity6 k + s 1) := by
            linarith only [hf_ge, hy_le, b.htLo_eq, b.htDbl_gt, hdbl.1]
          have hsq : (1 : ℝ) ≤ dist (!₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
              armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))]) (armPt6 s k m') ^ 2 := by
            rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
            simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, armPt6]
            nlinarith only [hdy, sq_nonneg (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0) - armColX6 s k)]
          nlinarith only [hsq, dist_nonneg (x := !₂[armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0),
            armF6 R (armColX6 s k - sgnPos (armColX6 s k) * (1 / 2 + b.s0))]) (y := armPt6 s k m')]
        · -- `x = p_out`, same col `k`
          have habs_out : |armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)| =
              |armColX6 s k| + (1 / 2 - b.s0) :=
            abs_add_sgnPos_mul (by linarith [b.hs0_lt])
          have hf_drop : armF6 R (armColX6 s k) -
              armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)) ≤
              (1 / 2 - b.s0) * b.sl1 := by
            rw [← armF6_abs R (armColX6 s k), ← armF6_abs R (armColX6 s k + _), habs_out]
            have hsec := (armF6_secant_bounds (R := R) (a := |armColX6 s k|)
              (b := |armColX6 s k| + (1 / 2 - b.s0)) (abs_nonneg _) (by linarith [b.hs0_lt])
              (by nlinarith [b.hu1_le, b.hs0_pos])).2
            have hsl := slope_le_of_le hRpos hu1_nn hu1_lt1 (b := |armColX6 s k| + (1 / 2 - b.s0))
              (by linarith [abs_nonneg (armColX6 s k), b.hs0_lt])
              (by linarith [b.hs0_pos, hwin.2]) b.hsl1_pos b.hsl1_ge
            calc armF6 R |armColX6 s k| - armF6 R (|armColX6 s k| + (1 / 2 - b.s0))
                ≤ (|armColX6 s k| + (1 / 2 - b.s0) - |armColX6 s k|) *
                  ((|armColX6 s k| + (1 / 2 - b.s0)) / armF6 R (|armColX6 s k| + (1 / 2 - b.s0))) := hsec
              _ = (1 / 2 - b.s0) *
                  ((|armColX6 s k| + (1 / 2 - b.s0)) / armF6 R (|armColX6 s k| + (1 / 2 - b.s0))) := by ring
              _ ≤ (1 / 2 - b.s0) * b.sl1 := mul_le_mul_of_nonneg_left hsl (by linarith [b.hs0_lt])
          have hdy : b.hCut + b.tDbl - (1 / 2 - b.s0) * b.sl1 ≤
              armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0)) -
              ((m' : ℝ) + armParity6 k + s 1) := by linarith only [hf_drop, hy_le, hdbl.1]
          have hdy_nn : 0 ≤ b.hCut + b.tDbl - (1 / 2 - b.s0) * b.sl1 := by
            have hmul : (1 / 2 - b.s0) * b.sl1 ≤ b.sl1 * dArm6 := by
              nlinarith only [dArm6_gt, b.hs0_pos, b.hsl1_pos]
            linarith only [b.htLo_margin, hmul, b.htDbl_gt, b.hhCut_pos]
          have hdx_sq : (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k) ^ 2 =
              (1 / 2 - b.s0) ^ 2 := by
            have h1 : armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0) - armColX6 s k =
                sgnPos (armColX6 s k) * (1 / 2 - b.s0) := by ring
            rw [h1, mul_pow, sgnPos_sq, one_mul]
          have hsq : (1 : ℝ) ≤ dist (!₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
              armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))]) (armPt6 s k m') ^ 2 := by
            rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
            simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, armPt6]
            rw [hdx_sq]
            nlinarith only [b.hCol_margin, hdy, hdy_nn]
          nlinarith only [hsq, dist_nonneg (x := !₂[armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0),
            armF6 R (armColX6 s k + sgnPos (armColX6 s k) * (1 / 2 - b.s0))]) (y := armPt6 s k m')]
      · -- Single placement vs same col `k`
        rw [Finset.mem_singleton] at hx; subst hx
        have hdy : (1 : ℝ) ≤ armF6 R (armColX6 s k) - ((m' : ℝ) + armParity6 k + s 1) := by
          linarith only [hy_le, hlo, b.htLo_eq]
        have hsq : (1 : ℝ) ≤ dist (!₂[armColX6 s k, armF6 R (armColX6 s k)]) (armPt6 s k m') ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
          simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, armPt6]
          nlinarith only [hdy]
        nlinarith only [hsq, dist_nonneg (x := !₂[armColX6 s k, armF6 R (armColX6 s k)]) (y := armPt6 s k m')]
      · simp at hx
      · simp at hx
    · -- Adjacent column `|k' - k| = 1`
      have hadj : |k' - k| = 1 := int_abs_eq_one_6 (Ne.symm hkk') hfar
      have hadj_res := adj_col_exact hR hxP.1 hxP.2.1 hadj
      have hy_le : (m' : ℝ) + armParity6 k' + s 1 ≤
          armF6 R (armColX6 s k) - b.hCut - armRecess6 b R s k + 1 / 2 := by
        have h1 := htop_bound hadj_res.1
        rw [hadj_res.2.1] at h1
        unfold armRecess6; linarith
      have hdx_k' : |armColX6 s k' - armColX6 s k| = dArm6 := by
        have h1 : armColX6 s k' - armColX6 s k = dArm6 * ((k' - k : ℤ) : ℝ) := by
          unfold armColX6; push_cast; ring
        rw [h1, abs_mul, abs_of_pos dArm6_pos]
        have h2 : |((k' - k : ℤ) : ℝ)| = 1 := by rw [← Int.cast_abs, hadj]; simp
        rw [h2, mul_one]
      have hstep : armColX6 s k' - armColX6 s k = dArm6 ∨ armColX6 s k' - armColX6 s k = -dArm6 :=
        eq_or_eq_neg_of_abs_eq hdx_k'
      exact dist_added_uncarved_adj_col hR hx hy_le hdx_k' hstep

/-- Key single-sector separation Lemma B: any two distinct points in `sectorAdded6 R p` have
distance `≥ 1`. -/
private lemma sectorAdded6_isSeparated {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) :
    IsSeparated' 1 (sectorAdded6 R p : Set Plane) := by
  rw [isSeparated'_one_iff_dist]
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  unfold sectorAdded6 at hx hy
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx hy
  rcases hx with ⟨i, k, _, hxk⟩
  rcases hy with ⟨j, k', _, hyk'⟩
  have hxP := mem_addedColBand_props hR hxk
  have hyP := mem_addedColBand_props hR hyk'
  -- Helper: distance ≥ 1 whenever horizontal separation `|x 0 - y 0| ≥ 1`
  have dist_of_dx : (1 : ℝ) ≤ |x 0 - y 0| → (1 : ℝ) ≤ dist x y := fun hdx => by
    have hsq : (1 : ℝ) ≤ dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      nlinarith [sq_abs (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    nlinarith [dist_nonneg (x := x) (y := y)]
  by_cases hij : i ≠ j
  · -- Different bands: placement windows are separated by ≥ 8 (`bands5_gap`), so `|x 0 - y 0| ≥ 6 ≥ 1`!
    have hgap := bands5_gap hij hR hxP.1 hyP.1
    have hnear_x : |x 0 - armColX6 (shiftVec p) k| ≤ 1 := by
      unfold addedColBand at hxk; dsimp only at hxk
      split_ifs at hxk with hwin hdbl hlo
      · rw [Finset.mem_insert, Finset.mem_singleton] at hxk
        rcases hxk with rfl | rfl <;> simp only [Matrix.cons_val_zero]
        · have h1 : armColX6 (shiftVec p) k - sgnPos (armColX6 (shiftVec p) k) *
              (1 / 2 + (bands5 i).s0) - armColX6 (shiftVec p) k =
              -(sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + (bands5 i).s0)) := by ring
          rw [h1, abs_neg, abs_mul]
          have hsg : |sgnPos (armColX6 (shiftVec p) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
          rw [hsg, one_mul, abs_of_pos (by linarith [(bands5 i).hs0_pos])]
          linarith [(bands5 i).hs0_lt]
        · have h1 : armColX6 (shiftVec p) k + sgnPos (armColX6 (shiftVec p) k) *
              (1 / 2 - (bands5 i).s0) - armColX6 (shiftVec p) k =
              sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - (bands5 i).s0) := by ring
          rw [h1, abs_mul]
          have hsg : |sgnPos (armColX6 (shiftVec p) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
          rw [hsg, one_mul, abs_of_pos (by linarith [(bands5 i).hs0_lt])]
          linarith [(bands5 i).hs0_pos]
      · rw [Finset.mem_singleton] at hxk; subst hxk; simp
      · simp at hxk
      · simp at hxk
    have hnear_y : |y 0 - armColX6 (shiftVec p) k'| ≤ 1 := by
      unfold addedColBand at hyk'; dsimp only at hyk'
      split_ifs at hyk' with hwin hdbl hlo
      · rw [Finset.mem_insert, Finset.mem_singleton] at hyk'
        rcases hyk' with rfl | rfl <;> simp only [Matrix.cons_val_zero]
        · have h1 : armColX6 (shiftVec p) k' - sgnPos (armColX6 (shiftVec p) k') *
              (1 / 2 + (bands5 j).s0) - armColX6 (shiftVec p) k' =
              -(sgnPos (armColX6 (shiftVec p) k') * (1 / 2 + (bands5 j).s0)) := by ring
          rw [h1, abs_neg, abs_mul]
          have hsg : |sgnPos (armColX6 (shiftVec p) k')| = 1 := by unfold sgnPos; split_ifs <;> norm_num
          rw [hsg, one_mul, abs_of_pos (by linarith [(bands5 j).hs0_pos])]
          linarith [(bands5 j).hs0_lt]
        · have h1 : armColX6 (shiftVec p) k' + sgnPos (armColX6 (shiftVec p) k') *
              (1 / 2 - (bands5 j).s0) - armColX6 (shiftVec p) k' =
              sgnPos (armColX6 (shiftVec p) k') * (1 / 2 - (bands5 j).s0) := by ring
          rw [h1, abs_mul]
          have hsg : |sgnPos (armColX6 (shiftVec p) k')| = 1 := by unfold sgnPos; split_ifs <;> norm_num
          rw [hsg, one_mul, abs_of_pos (by linarith [(bands5 j).hs0_lt])]
          linarith [(bands5 j).hs0_pos]
      · rw [Finset.mem_singleton] at hyk'; subst hyk'; simp
      · simp at hyk'
      · simp at hyk'
    apply dist_of_dx
    have htri1 := abs_add_le (armColX6 (shiftVec p) k - x 0) (x 0 - armColX6 (shiftVec p) k')
    have htri2 := abs_add_le (x 0 - y 0) (y 0 - armColX6 (shiftVec p) k')
    have heq1 : armColX6 (shiftVec p) k - x 0 + (x 0 - armColX6 (shiftVec p) k') =
        armColX6 (shiftVec p) k - armColX6 (shiftVec p) k' := by ring
    have heq2 : x 0 - y 0 + (y 0 - armColX6 (shiftVec p) k') = x 0 - armColX6 (shiftVec p) k' := by ring
    rw [heq1, abs_sub_comm (armColX6 (shiftVec p) k) (x 0)] at htri1
    rw [heq2] at htri2
    linarith
  · push Not at hij; subst hij
    set b := bands5 i
    by_cases hkk' : k = k'
    · -- Same column `k`: must be `{p_in, p_out}`, horizontal separation is EXACTLY `1`!
      subst hkk'
      unfold addedColBand at hxk hyk'; dsimp only at hxk hyk'
      split_ifs at hxk hyk' with hwin hdbl hlo
      · rw [Finset.mem_insert, Finset.mem_singleton] at hxk hyk'
        rcases hxk with rfl | rfl <;> rcases hyk' with rfl | rfl
        · exact absurd rfl hxy
        · apply dist_of_dx; simp only [Matrix.cons_val_zero]
          have h1 : armColX6 (shiftVec p) k - sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + b.s0) -
              (armColX6 (shiftVec p) k + sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - b.s0)) =
              -sgnPos (armColX6 (shiftVec p) k) := by ring
          rw [h1, abs_neg]; unfold sgnPos; split_ifs <;> norm_num
        · apply dist_of_dx; simp only [Matrix.cons_val_zero]
          have h1 : armColX6 (shiftVec p) k + sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - b.s0) -
              (armColX6 (shiftVec p) k - sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + b.s0)) =
              sgnPos (armColX6 (shiftVec p) k) := by ring
          rw [h1]; unfold sgnPos; split_ifs <;> norm_num
        · exact absurd rfl hxy
      · rw [Finset.mem_singleton] at hxk hyk'; exact absurd (hxk.trans hyk'.symm) hxy
      · simp at hxk
      · simp at hxk
    · -- Different columns `k ≠ k'` in the same band `b`:
      by_cases h1 : |k' - k| = 1
      · -- Impossible! By `adj_col_exact`, `armRecess6 b R (shiftVec p) k' < b.tLo`, contradicting `hyP.2.1`!
        have hadj := adj_col_exact hR hxP.1 hxP.2.1 h1
        linarith [hadj.2.2, hyP.2.1]
      · by_cases h2 : |k' - k| = 2
        · -- `|k' - k| = 2`: by mod-4 rule, AT MOST ONE of `k, k'` is doubled!
          -- So `|x 0 - x_k| + |y 0 - x_{k'}| ≤ 1/2 + b.s0 < 0.6`, whereas `|x_k - x_{k'}| = 2 dArm6 > 1.73`!
          have hnotboth := int_not_both_mod4_6 (by rw [abs_sub_comm]; exact h2)
          have hcol2 : 2 * dArm6 = |armColX6 (shiftVec p) k - armColX6 (shiftVec p) k'| := by
            have he : armColX6 (shiftVec p) k - armColX6 (shiftVec p) k' = dArm6 * ((k - k' : ℤ) : ℝ) := by
              unfold armColX6; push_cast; ring
            rw [he, abs_mul, abs_of_pos dArm6_pos]
            have h2' : |((k - k' : ℤ) : ℝ)| = 2 := by
              rw [← Int.cast_abs, abs_sub_comm, h2]; norm_num
            rw [h2']; ring
          have hsum_off : |x 0 - armColX6 (shiftVec p) k| + |y 0 - armColX6 (shiftVec p) k'| ≤
              1 / 2 + b.s0 := by
            unfold addedColBand at hxk hyk'; dsimp only at hxk hyk'
            split_ifs at hxk with hw1 hd1 hl1 <;> split_ifs at hyk' with hw2 hd2 hl2
            · exact absurd ⟨hd1.2, hd2.2⟩ hnotboth
            · -- `k` doubled, `k'` single!
              rw [Finset.mem_singleton] at hyk'; subst hyk'
              simp only [Matrix.cons_val_zero, sub_self, abs_zero, add_zero]
              rw [Finset.mem_insert, Finset.mem_singleton] at hxk
              rcases hxk with rfl | rfl <;> simp only [Matrix.cons_val_zero]
              · have h1 : armColX6 (shiftVec p) k - sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + b.s0) -
                    armColX6 (shiftVec p) k = -(sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + b.s0)) := by ring
                rw [h1, abs_neg, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_pos])]
              · have h1 : armColX6 (shiftVec p) k + sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - b.s0) -
                    armColX6 (shiftVec p) k = sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - b.s0) := by ring
                rw [h1, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_lt])]; linarith [b.hs0_pos]
            · simp at hyk'
            · simp at hyk'
            · -- `k` single, `k'` doubled!
              rw [Finset.mem_singleton] at hxk; subst hxk
              simp only [Matrix.cons_val_zero, sub_self, abs_zero, zero_add]
              rw [Finset.mem_insert, Finset.mem_singleton] at hyk'
              rcases hyk' with rfl | rfl <;> simp only [Matrix.cons_val_zero]
              · have h1 : armColX6 (shiftVec p) k' - sgnPos (armColX6 (shiftVec p) k') * (1 / 2 + b.s0) -
                    armColX6 (shiftVec p) k' = -(sgnPos (armColX6 (shiftVec p) k') * (1 / 2 + b.s0)) := by ring
                rw [h1, abs_neg, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k')| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_pos])]
              · have h1 : armColX6 (shiftVec p) k' + sgnPos (armColX6 (shiftVec p) k') * (1 / 2 - b.s0) -
                    armColX6 (shiftVec p) k' = sgnPos (armColX6 (shiftVec p) k') * (1 / 2 - b.s0) := by ring
                rw [h1, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k')| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_lt])]; linarith [b.hs0_pos]
            · -- Both single!
              rw [Finset.mem_singleton] at hxk hyk'; subst hxk; subst hyk'
              simp; linarith [b.hs0_pos]
            all_goals simp at hxk hyk'
          apply dist_of_dx
          have htri1 := abs_add_le (armColX6 (shiftVec p) k - x 0) (x 0 - armColX6 (shiftVec p) k')
          have htri2 := abs_add_le (x 0 - y 0) (y 0 - armColX6 (shiftVec p) k')
          have heq1 : armColX6 (shiftVec p) k - x 0 + (x 0 - armColX6 (shiftVec p) k') =
              armColX6 (shiftVec p) k - armColX6 (shiftVec p) k' := by ring
          have heq2 : x 0 - y 0 + (y 0 - armColX6 (shiftVec p) k') = x 0 - armColX6 (shiftVec p) k' := by ring
          rw [heq1, abs_sub_comm (armColX6 (shiftVec p) k) (x 0)] at htri1
          rw [heq2] at htri2
          linarith [dArm6_gt, b.hs0_lt]
        · -- `|k' - k| ≥ 3`: `|x_k - x_{k'}| ≥ 3 dArm6 > 2.59`, offsets each `≤ 0.6`, so `|x 0 - y 0| ≥ 1.39 ≥ 1`!
          have hge3 : (3 : ℤ) ≤ |k - k'| := by
            rcases abs_cases (k' - k) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
              rcases abs_cases (k - k') with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
          have hcol3 : 3 * dArm6 ≤ |armColX6 (shiftVec p) k - armColX6 (shiftVec p) k'| := by
            have he : armColX6 (shiftVec p) k - armColX6 (shiftVec p) k' = dArm6 * ((k - k' : ℤ) : ℝ) := by
              unfold armColX6; push_cast; ring
            rw [he, abs_mul, abs_of_pos dArm6_pos]
            have h3' : (3 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hge3
            nlinarith [dArm6_pos]
          have hnear_x : |x 0 - armColX6 (shiftVec p) k| ≤ 1 / 2 + b.s0 := by
            unfold addedColBand at hxk; dsimp only at hxk
            split_ifs at hxk with hwin hdbl hlo
            · rw [Finset.mem_insert, Finset.mem_singleton] at hxk
              rcases hxk with rfl | rfl <;> simp only [Matrix.cons_val_zero]
              · have h1 : armColX6 (shiftVec p) k - sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + b.s0) -
                    armColX6 (shiftVec p) k = -(sgnPos (armColX6 (shiftVec p) k) * (1 / 2 + b.s0)) := by ring
                rw [h1, abs_neg, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_pos])]
              · have h1 : armColX6 (shiftVec p) k + sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - b.s0) -
                    armColX6 (shiftVec p) k = sgnPos (armColX6 (shiftVec p) k) * (1 / 2 - b.s0) := by ring
                rw [h1, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_lt])]; linarith [b.hs0_pos]
            · rw [Finset.mem_singleton] at hxk; subst hxk; simp; linarith [b.hs0_pos]
            · simp at hxk
            · simp at hxk
          have hnear_y : |y 0 - armColX6 (shiftVec p) k'| ≤ 1 / 2 + b.s0 := by
            unfold addedColBand at hyk'; dsimp only at hyk'
            split_ifs at hyk' with hwin hdbl hlo
            · rw [Finset.mem_insert, Finset.mem_singleton] at hyk'
              rcases hyk' with rfl | rfl <;> simp only [Matrix.cons_val_zero]
              · have h1 : armColX6 (shiftVec p) k' - sgnPos (armColX6 (shiftVec p) k') * (1 / 2 + b.s0) -
                    armColX6 (shiftVec p) k' = -(sgnPos (armColX6 (shiftVec p) k') * (1 / 2 + b.s0)) := by ring
                rw [h1, abs_neg, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k')| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_pos])]
              · have h1 : armColX6 (shiftVec p) k' + sgnPos (armColX6 (shiftVec p) k') * (1 / 2 - b.s0) -
                    armColX6 (shiftVec p) k' = sgnPos (armColX6 (shiftVec p) k') * (1 / 2 - b.s0) := by ring
                rw [h1, abs_mul]
                have hsg : |sgnPos (armColX6 (shiftVec p) k')| = 1 := by unfold sgnPos; split_ifs <;> norm_num
                rw [hsg, one_mul, abs_of_pos (by linarith [b.hs0_lt])]; linarith [b.hs0_pos]
            · rw [Finset.mem_singleton] at hyk'; subst hyk'; simp; linarith [b.hs0_pos]
            · simp at hyk'
            · simp at hyk'
          apply dist_of_dx
          have htri1 := abs_add_le (armColX6 (shiftVec p) k - x 0) (x 0 - armColX6 (shiftVec p) k')
          have htri2 := abs_add_le (x 0 - y 0) (y 0 - armColX6 (shiftVec p) k')
          have heq1 : armColX6 (shiftVec p) k - x 0 + (x 0 - armColX6 (shiftVec p) k') =
              armColX6 (shiftVec p) k - armColX6 (shiftVec p) k' := by ring
          have heq2 : x 0 - y 0 + (y 0 - armColX6 (shiftVec p) k') = x 0 - armColX6 (shiftVec p) k' := by ring
          rw [heq1, abs_sub_comm (armColX6 (shiftVec p) k) (x 0)] at htri1
          rw [heq2] at htri2
          linarith [dArm6_gt, b.hs0_lt]

/-! ### 5. Simultaneous 6-Sector Packing, Disjointness, Separation & Exact Cardinality -/

/-- Top-sector cone predicate: `|q 0| ≤ (3/40) R` and `q 1 ≥ (99/100) R` (and `‖q‖ ≤ R`). -/
private def inTopCone (R : ℝ) (q : Plane) : Prop :=
  |q 0| ≤ (3 / 40 : ℝ) * R ∧ (99 / 100 : ℝ) * R ≤ q 1 ∧ ‖q‖ ≤ R

private lemma mem_sectorCarved6_inTopCone {R : ℝ} (hR : 1000 ≤ R) {p : ZMod NGrid × ZMod NGrid}
    {q : Plane} (hq : q ∈ sectorCarved6 R p) : inTopCone R q := by
  unfold sectorCarved6 at hq
  rw [Finset.mem_filter] at hq
  rcases hq with ⟨hbase, i, hlo, hhi, hy⟩
  have hnorm : ‖q‖ ≤ R := ((mem_baseDisk6_iff hR p q).1 hbase).2
  have hq0 : |q 0| ≤ (3 / 40 : ℝ) * R := by nlinarith [(bands5 i).hu1_le]
  have hf := armF6_ge_99_100 (by linarith) (by linarith : |q 0| ≤ (1 / 10 : ℝ) * R)
  -- Actually `|q 0| ≤ (3/40) R` gives `armF6 R (q 0) ≥ (997/1000) R`, so `armF6 - hCut ≥ (99/100) R`!
  have hf2 : (995 / 1000 : ℝ) * R ≤ armF6 R (q 0) := by
    unfold armF6
    have hx2 : q 0 ^ 2 ≤ ((3 / 40 : ℝ) * R) ^ 2 := by rw [← sq_abs (q 0)]; nlinarith [abs_nonneg (q 0)]
    have hsub : ((995 / 1000 : ℝ) * R) ^ 2 ≤ R ^ 2 - q 0 ^ 2 := by nlinarith
    calc (995 / 1000 : ℝ) * R = Real.sqrt (((995 / 1000 : ℝ) * R) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (R ^ 2 - q 0 ^ 2) := Real.sqrt_le_sqrt hsub
  exact ⟨hq0, by linarith [(bands5 i).hhCut_lt], hnorm⟩

private lemma mem_sectorAdded6_inTopCone {R : ℝ} (hR : 1000 ≤ R) {p : ZMod NGrid × ZMod NGrid}
    {q : Plane} (hq : q ∈ sectorAdded6 R p) : inTopCone R q := by
  unfold sectorAdded6 at hq
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨i, k, _, hqk⟩
  have hP := mem_addedColBand_props hR hqk
  exact ⟨by nlinarith [(bands5 i).hu1_le, hP.2.2.2.1.2], hP.2.2.2.2, le_of_eq hP.2.2.1⟩

/-- Explicit inner-product upper bound between two points in distinct `60°`-rotated cones. -/
private lemma rot60_iter_cone_dist_ge {R : ℝ} (hR : 1000 ≤ R) {r : Fin 6} (hr : r.val ≠ 0)
    {u v : Plane} (hu : inTopCone R u) (hv : inTopCone R v) :
    (1 : ℝ) ≤ dist u ((rot60.symm^[r.val]) v) := by
  have hdist_eq : dist u ((rot60.symm^[r.val]) v) = dist ((rot60^[r.val]) u) v := by
    have hiso : ∀ m : ℕ, ∀ a b : Plane, dist ((rot60^[m]) a) ((rot60^[m]) b) = dist a b := by
      intro m; induction m with
      | zero => intro a b; rfl
      | succ m ih => intro a b; simp only [Function.iterate_succ_apply', rot60.dist_map, ih]
    have hinv : ∀ m : ℕ, ∀ b : Plane, (rot60^[m]) ((rot60.symm^[m]) b) = b := by
      intro m; induction m with
      | zero => intro b; rfl
      | succ m ih =>
        intro b
        rw [Function.iterate_succ_apply' rot60, Function.iterate_succ_apply rot60.symm, ih,
          rot60.apply_symm_apply]
    rw [← hiso r.val, hinv]
  rw [hdist_eq]
  have hu0 : -(3 / 40 : ℝ) * R ≤ u 0 ∧ u 0 ≤ (3 / 40 : ℝ) * R := by
    have := abs_le.1 hu.1; constructor <;> linarith
  have hu1_le : u 1 ≤ R := by
    have h := Real.norm_eq_abs (u 1) ▸ PiLp.norm_apply_le u (1 : Fin 2)
    exact (le_abs_self _).trans (h.trans hu.2.2)
  have hu1_ge : (99 / 100 : ℝ) * R ≤ u 1 := hu.2.1
  have hv1_ge : (99 / 100 : ℝ) * R ≤ v 1 := hv.2.1
  have hy_le : ((rot60^[r.val]) u) 1 ≤ (65 / 100 : ℝ) * R := by
    fin_cases r
    · exact absurd rfl hr
    · simp only [Function.iterate_one, rot60_apply_one]
      nlinarith [dArm6_lt, dArm6_gt]
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        rot60_apply_zero, rot60_apply_one]
      have hsimpl : -dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1) =
          -dArm6 * u 0 - (dArm6 ^ 2 - 1 / 4) * u 1 := by ring
      rw [hsimpl, dArm6_sq]
      nlinarith [dArm6_lt, dArm6_gt]
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        rot60_apply_zero, rot60_apply_one]
      have hsimpl : -dArm6 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          1 / 2 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1)) =
          dArm6 * (dArm6 ^ 2 - 3 / 4) * u 0 + (1 / 8 - 3 / 2 * dArm6 ^ 2) * u 1 := by ring
      rw [hsimpl, dArm6_sq]
      linarith
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        rot60_apply_zero, rot60_apply_one]
      have hsimpl : -dArm6 * (1 / 2 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          dArm6 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1))) +
          1 / 2 * (-dArm6 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          1 / 2 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1))) =
          dArm6 * (2 * dArm6 ^ 2 - 1 / 2) * u 0 + (dArm6 ^ 2 * (dArm6 ^ 2 - 3 / 2) + 1 / 16) * u 1 := by ring
      rw [hsimpl, dArm6_sq]
      nlinarith [dArm6_lt, dArm6_gt]
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
        rot60_apply_zero, rot60_apply_one]
      have hsimpl : -dArm6 * (1 / 2 * (1 / 2 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          dArm6 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1))) +
          dArm6 * (-dArm6 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          1 / 2 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1)))) +
          1 / 2 * (-dArm6 * (1 / 2 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          dArm6 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1))) +
          1 / 2 * (-dArm6 * (1 / 2 * (1 / 2 * u 0 + dArm6 * u 1) + dArm6 * (-dArm6 * u 0 + 1 / 2 * u 1)) +
          1 / 2 * (-dArm6 * (1 / 2 * u 0 + dArm6 * u 1) + 1 / 2 * (-dArm6 * u 0 + 1 / 2 * u 1)))) =
          dArm6 * (-dArm6 ^ 4 + 5 / 2 * dArm6 ^ 2 - 5 / 16) * u 0 +
          (5 / 2 * dArm6 ^ 4 - 5 / 4 * dArm6 ^ 2 + 1 / 32) * u 1 := by ring
      rw [hsimpl]
      have h4 : dArm6 ^ 4 = 9 / 16 := by have := dArm6_sq; nlinarith
      rw [h4, dArm6_sq]
      nlinarith [dArm6_lt, dArm6_gt]
  have hdy : (3 / 10 : ℝ) * R ≤ v 1 - ((rot60^[r.val]) u) 1 := by linarith
  have hsq : (1 : ℝ) ≤ dist ((rot60^[r.val]) u) v ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg (((rot60^[r.val]) u) 0 - v 0)]
  nlinarith [dist_nonneg (x := (rot60^[r.val]) u) (y := v)]

/-- General pair of distinct sectors `r₁ ≠ r₂ : Fin 6`: rotated cone points are `≥ 1` apart! -/
private lemma distinct_sectors_dist_ge {R : ℝ} (hR : 1000 ≤ R) {r₁ r₂ : Fin 6} (hne : r₁ ≠ r₂)
    {u v : Plane} (hu : inTopCone R u) (hv : inTopCone R v) :
    (1 : ℝ) ≤ dist ((rot60.symm^[r₁.val]) u) ((rot60.symm^[r₂.val]) v) := by
  have hiso : ∀ m : ℕ, ∀ a b : Plane, dist ((rot60^[m]) a) ((rot60^[m]) b) = dist a b := by
    intro m; induction m with
    | zero => intro a b; rfl
    | succ m ih => intro a b; simp only [Function.iterate_succ_apply', rot60.dist_map, ih]
  have hinv : ∀ m : ℕ, ∀ b : Plane, (rot60^[m]) ((rot60.symm^[m]) b) = b := by
    intro m; induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply' rot60, Function.iterate_succ_apply rot60.symm, ih,
        rot60.apply_symm_apply]
  have hsub : ∀ a b : ℕ, a ≤ b → ∀ x : Plane,
      (rot60^[a]) ((rot60.symm^[b]) x) = (rot60.symm^[b - a]) x := by
    intro a b hab x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    rw [Function.iterate_add_apply, hinv a]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [← hiso r₁.val, hinv r₁.val, hsub r₁.val r₂.val hlt.le]
    exact rot60_iter_cone_dist_ge hR (r := ⟨r₂.val - r₁.val, by omega⟩) (by dsimp; omega) hu hv
  · rw [dist_comm, ← hiso r₂.val, hinv r₂.val, hsub r₂.val r₁.val hgt.le]
    exact rot60_iter_cone_dist_ge hR (r := ⟨r₁.val - r₂.val, by omega⟩) (by dsimp; omega) hv hu

/-- Simultaneous 6-sector carved points, added points, and final packing for shift `p`. -/
private noncomputable def allCarved6 (R : ℝ) (p : ZMod NGrid × ZMod NGrid) : Finset Plane :=
  (Finset.univ : Finset (Fin 6)).biUnion fun r =>
    (sectorCarved6 R (phi60^[r.val] p)).image (rot60.symm^[r.val])

private noncomputable def allAdded6 (R : ℝ) (p : ZMod NGrid × ZMod NGrid) : Finset Plane :=
  (Finset.univ : Finset (Fin 6)).biUnion fun r =>
    (sectorAdded6 R (phi60^[r.val] p)).image (rot60.symm^[r.val])

private noncomputable def sixSectorPack (R : ℝ) (p : ZMod NGrid × ZMod NGrid) : Finset Plane :=
  (baseDisk6 R p \ allCarved6 R p) ∪ allAdded6 R p

private lemma rot60_symm_iter_injective (m : ℕ) : Function.Injective (rot60.symm^[m]) := by
  induction m with
  | zero => exact Function.injective_id
  | succ m ih => exact ih.comp rot60.symm.injective

private lemma rot60_iter_symm_iter (m : ℕ) (x : Plane) : (rot60^[m]) ((rot60.symm^[m]) x) = x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' rot60, Function.iterate_succ_apply rot60.symm, ih,
      rot60.apply_symm_apply]

private lemma rot60_symm_iter_rot60_iter (m : ℕ) (x : Plane) : (rot60.symm^[m]) ((rot60^[m]) x) = x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' rot60.symm, Function.iterate_succ_apply rot60, ih,
      rot60.symm_apply_apply]

private lemma rot60_iter_dist (m : ℕ) (a b : Plane) : dist ((rot60^[m]) a) ((rot60^[m]) b) = dist a b := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', rot60.dist_map, ih]

private lemma rot60_symm_iter_norm (m : ℕ) (x : Plane) : ‖(rot60.symm^[m]) x‖ = ‖x‖ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', rot60.symm.norm_map, ih]

private lemma allCarved6_subset_baseDisk6 {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) :
    allCarved6 R p ⊆ baseDisk6 R p := by
  intro x hx
  unfold allCarved6 at hx
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hx
  rcases hx with ⟨r, y, hy, rfl⟩
  have hy_base : y ∈ baseDisk6 R (phi60^[r.val] p) := (Finset.mem_filter.1 hy).1
  rw [← image_rot60_iter_baseDisk6 hR r.val p, Finset.mem_image] at hy_base
  rcases hy_base with ⟨z, hz, hzy⟩
  rw [← hzy, rot60_symm_iter_rot60_iter]
  exact hz

private lemma sixSectorPack_norm_le {R : ℝ} (hR : 1000 ≤ R) {p : ZMod NGrid × ZMod NGrid}
    {x : Plane} (hx : x ∈ sixSectorPack R p) : ‖x‖ ≤ R := by
  unfold sixSectorPack at hx
  rcases Finset.mem_union.1 hx with hbase | hadd
  · exact ((mem_baseDisk6_iff hR p x).1 (Finset.mem_sdiff.1 hbase).1).2
  · unfold allAdded6 at hadd
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hadd
    rcases hadd with ⟨r, y, hy, rfl⟩
    rw [rot60_symm_iter_norm]
    exact (mem_sectorAdded6_inTopCone hR hy).2.2

private lemma dist_allAdded6_uncarved_ge_one {R : ℝ} (hR : 1000 ≤ R)
    {p : ZMod NGrid × ZMod NGrid} {x q : Plane}
    (hx : x ∈ allAdded6 R p) (hq : q ∈ baseDisk6 R p \ allCarved6 R p) :
    (1 : ℝ) ≤ dist x q := by
  unfold allAdded6 at hx
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hx
  rcases hx with ⟨r, x', hx', rfl⟩
  rw [← rot60_iter_dist r.val, rot60_iter_symm_iter]
  -- `rot60^[r] q ∈ baseDisk6 R (phi60^[r] p) \ sectorCarved6 R (phi60^[r] p)`!
  have hq_rot : (rot60^[r.val]) q ∈ baseDisk6 R (phi60^[r.val] p) \ sectorCarved6 R (phi60^[r.val] p) := by
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [← image_rot60_iter_baseDisk6 hR r.val p]
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hq).1
    · intro hcarv
      apply (Finset.mem_sdiff.1 hq).2
      unfold allCarved6
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨r, (rot60^[r.val]) q, hcarv, rot60_symm_iter_rot60_iter r.val q⟩
  unfold sectorAdded6 at hx'
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx'
  rcases hx' with ⟨i, k, _, hxk⟩
  exact dist_added_uncarved_ge_one hR hxk hq_rot

private lemma sixSectorPack_isSeparated {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) :
    IsSeparated' 1 (sixSectorPack R p : Set Plane) := by
  rw [isSeparated'_one_iff_dist]
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  unfold sixSectorPack at hx hy
  rcases Finset.mem_union.1 hx with hxb | hxa <;> rcases Finset.mem_union.1 hy with hyb | hya
  · exact (isSeparated'_one_iff_dist _).1 (baseDisk6_isSeparated hR p)
      (Finset.mem_sdiff.1 hxb).1 (Finset.mem_sdiff.1 hyb).1 hxy
  · rw [dist_comm]; exact dist_allAdded6_uncarved_ge_one hR hya hxb
  · exact dist_allAdded6_uncarved_ge_one hR hxa hyb
  · unfold allAdded6 at hxa hya
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hxa hya
    rcases hxa with ⟨r₁, x', hx', rfl⟩
    rcases hya with ⟨r₂, y', hy', rfl⟩
    by_cases hr : r₁ = r₂
    · subst hr
      rw [← rot60_iter_dist r₁.val, rot60_iter_symm_iter, rot60_iter_symm_iter]
      have hne' : x' ≠ y' := fun h => hxy (congrArg _ h)
      exact (isSeparated'_one_iff_dist _).1 (sectorAdded6_isSeparated hR (phi60^[r₁.val] p)) hx' hy' hne'
    · exact distinct_sectors_dist_ge hR hr
        (mem_sectorAdded6_inTopCone hR hx') (mem_sectorAdded6_inTopCone hR hy')

private lemma sixSectorPack_card_eq {R : ℝ} (hR : 1000 ≤ R) (p : ZMod NGrid × ZMod NGrid) :
    ((sixSectorPack R p).card : ℝ) =
      ((baseDisk6 R p).card : ℝ) +
      ∑ r : Fin 6, (((sectorAdded6 R (phi60^[r.val] p)).card : ℝ) -
        ((sectorCarved6 R (phi60^[r.val] p)).card : ℝ)) := by
  have hdisj_main : Disjoint (baseDisk6 R p \ allCarved6 R p) (allAdded6 R p) := by
    rw [Finset.disjoint_left]
    intro q hq hqa
    have hd := dist_allAdded6_uncarved_ge_one hR hqa hq
    rw [dist_self] at hd; linarith
  have hsub : allCarved6 R p ⊆ baseDisk6 R p := allCarved6_subset_baseDisk6 hR p
  have hcard_carv : (allCarved6 R p).card =
      ∑ r : Fin 6, (sectorCarved6 R (phi60^[r.val] p)).card := by
    unfold allCarved6
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.card_image_of_injective _ (rot60_symm_iter_injective r.val)
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨v, hv, heq⟩
      have hd := distinct_sectors_dist_ge hR hne
        (mem_sectorCarved6_inTopCone hR hu) (mem_sectorCarved6_inTopCone hR hv)
      rw [heq, dist_self] at hd; linarith
  have hcard_add : (allAdded6 R p).card =
      ∑ r : Fin 6, (sectorAdded6 R (phi60^[r.val] p)).card := by
    unfold allAdded6
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.card_image_of_injective _ (rot60_symm_iter_injective r.val)
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨v, hv, heq⟩
      have hd := distinct_sectors_dist_ge hR hne
        (mem_sectorAdded6_inTopCone hR hu) (mem_sectorAdded6_inTopCone hR hv)
      rw [heq, dist_self] at hd; linarith
  have hnat : (sixSectorPack R p).card + (allCarved6 R p).card =
      (baseDisk6 R p).card + (allAdded6 R p).card := by
    unfold sixSectorPack
    rw [Finset.card_union_of_disjoint hdisj_main]
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hreal : ((sixSectorPack R p).card : ℝ) + ((allCarved6 R p).card : ℝ) =
      ((baseDisk6 R p).card : ℝ) + ((allAdded6 R p).card : ℝ) := by exact_mod_cast hnat
  rw [hcard_carv, hcard_add, Nat.cast_sum, Nat.cast_sum] at hreal
  rw [Finset.sum_sub_distrib]
  linarith

/-! ### 6. 1D Discrete `ZMod NGrid` Fractional-Part Counting & Per-Sector Net Gain -/

/-- Fundamental 1D discrete uniformity bound: for any `c : ℝ` and `α ∈ [0, 1]`, at most
`NGrid * α + 1` shifts `a : ZMod NGrid` satisfy `Int.fract (c - a.val / NGrid) < α`. -/
private lemma card_zmod_fract_lt_le (c α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (((Finset.univ : Finset (ZMod NGrid)).filter
      (fun a => Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < α)).card : ℝ) ≤
    (NGrid : ℝ) * α + 1 := by
  set r : ℝ := Int.fract c
  have hr0 : 0 ≤ r := Int.fract_nonneg c
  have hr1 : r < 1 := Int.fract_lt_one c
  have hNpos : (0 : ℝ) < (NGrid : ℝ) := by norm_num [NGrid]
  have hfr_eq : ∀ a : ZMod NGrid,
      Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) = Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) := by
    intro a
    have hc : c - (a.val : ℝ) / (NGrid : ℝ) =
        (r - (a.val : ℝ) / (NGrid : ℝ)) + (⌊c⌋ : ℤ) := by
      dsimp only [r]; unfold Int.fract; ring
    rw [hc, Int.fract_add_intCast]
  -- Map `ZMod NGrid` injectively into `Finset.range NGrid` via `ZMod.val`
  set S := (Finset.univ : Finset (ZMod NGrid)).filter
    (fun a => Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < α)
  have hinj : Set.InjOn ZMod.val (S : Set (ZMod NGrid)) := fun x _ y _ h => ZMod.val_injective NGrid h
  rw [← Finset.card_image_of_injOn hinj]
  set T := S.image ZMod.val
  by_cases hαr : α ≤ r
  · -- Case 1: `α ≤ r`. Every `n ∈ T` satisfies `⌊N*(r - α)⌋ + 1 ≤ n ≤ ⌊N*r⌋`!
    set lo : ℕ := Nat.floor ((NGrid : ℝ) * (r - α))
    set hi : ℕ := Nat.floor ((NGrid : ℝ) * r)
    have hsub : T ⊆ Finset.Icc (lo + 1) hi := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter] at ha
      have hlt : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) < α := by
        rw [← hfr_eq]; exact ha.2
      have ha_lt : (a.val : ℝ) / (NGrid : ℝ) < 1 := (div_lt_one hNpos).2 (by exact_mod_cast ZMod.val_lt a)
      have ha_le_r : (a.val : ℝ) / (NGrid : ℝ) ≤ r := by
        by_contra hgt; push Not at hgt
        have hfr : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) = 1 + r - (a.val : ℝ) / (NGrid : ℝ) := by
          have h1 : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) =
              Int.fract (1 + r - (a.val : ℝ) / (NGrid : ℝ)) := by
            have : r - (a.val : ℝ) / (NGrid : ℝ) = (1 + r - (a.val : ℝ) / (NGrid : ℝ)) + ((-1 : ℤ) : ℝ) := by
              push_cast; ring
            rw [this, Int.fract_add_intCast]
          rw [h1, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
        linarith
      have ha_nn : 0 ≤ (a.val : ℝ) / (NGrid : ℝ) := by positivity
      have hfr : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) = r - (a.val : ℝ) / (NGrid : ℝ) :=
        Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
      rw [hfr] at hlt
      rw [Finset.mem_Icc]
      have hlo_real : (NGrid : ℝ) * (r - α) < (a.val : ℝ) := by
        have := (lt_div_iff₀ hNpos).1 (show r - α < (a.val : ℝ) / (NGrid : ℝ) by linarith)
        linarith
      have hhi_real : (a.val : ℝ) ≤ (NGrid : ℝ) * r := by
        have := (div_le_iff₀ hNpos).1 ha_le_r; linarith
      have h1 : lo < a.val := by
        have hfl : (lo : ℝ) ≤ (NGrid : ℝ) * (r - α) := Nat.floor_le (by nlinarith)
        exact_mod_cast (lt_of_le_of_lt hfl hlo_real)
      have h2 : a.val ≤ hi := Nat.le_floor hhi_real
      exact ⟨by omega, h2⟩
    have hcard_le : T.card ≤ hi - lo := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hlo_gt : (NGrid : ℝ) * (r - α) - 1 < (lo : ℝ) := by
      have := Nat.lt_floor_add_one ((NGrid : ℝ) * (r - α)); linarith
    have hhi_le : (hi : ℝ) ≤ (NGrid : ℝ) * r := Nat.floor_le (by positivity)
    by_cases hle : lo ≤ hi
    · have hc : (T.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
        have h1 : (T.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rwa [Nat.cast_sub hle] at h1
      linarith
    · have hzero : T.card = 0 := by omega
      rw [hzero, Nat.cast_zero]; positivity
  · -- Case 2: `r < α`. Every `n ∈ T` is either `≤ ⌊N*r⌋` OR `≥ ⌊N*(1 + r - α)⌋ + 1` (and `< N`)!
    push Not at hαr
    set hi1 : ℕ := Nat.floor ((NGrid : ℝ) * r)
    set lo2 : ℕ := Nat.floor ((NGrid : ℝ) * (1 + r - α))
    have hsub : T ⊆ Finset.Icc 0 hi1 ∪ Finset.Icc (lo2 + 1) (NGrid - 1) := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter] at ha
      have hlt : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) < α := by
        rw [← hfr_eq]; exact ha.2
      have ha_ltN : a.val < NGrid := ZMod.val_lt a
      have ha_lt1 : (a.val : ℝ) / (NGrid : ℝ) < 1 := (div_lt_one hNpos).2 (by exact_mod_cast ha_ltN)
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hle : (a.val : ℝ) / (NGrid : ℝ) ≤ r
      · left
        have hhi_real : (a.val : ℝ) ≤ (NGrid : ℝ) * r := by
          have := (div_le_iff₀ hNpos).1 hle; linarith
        exact ⟨Nat.zero_le _, Nat.le_floor hhi_real⟩
      · right
        push Not at hle
        have hfr : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) = 1 + r - (a.val : ℝ) / (NGrid : ℝ) := by
          have h1 : Int.fract (r - (a.val : ℝ) / (NGrid : ℝ)) =
              Int.fract (1 + r - (a.val : ℝ) / (NGrid : ℝ)) := by
            have : r - (a.val : ℝ) / (NGrid : ℝ) = (1 + r - (a.val : ℝ) / (NGrid : ℝ)) + ((-1 : ℤ) : ℝ) := by
              push_cast; ring
            rw [this, Int.fract_add_intCast]
          rw [h1, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
        rw [hfr] at hlt
        have hlo_real : (NGrid : ℝ) * (1 + r - α) < (a.val : ℝ) := by
          have := (lt_div_iff₀ hNpos).1 (show 1 + r - α < (a.val : ℝ) / (NGrid : ℝ) by linarith)
          linarith
        have h1 : lo2 < a.val := by
          have hfl : (lo2 : ℝ) ≤ (NGrid : ℝ) * (1 + r - α) := Nat.floor_le (by nlinarith)
          exact_mod_cast (lt_of_le_of_lt hfl hlo_real)
        exact ⟨by omega, by omega⟩
    have hcard_le : T.card ≤ (hi1 + 1) + (NGrid - 1 - lo2) := by
      calc T.card ≤ (Finset.Icc 0 hi1 ∪ Finset.Icc (lo2 + 1) (NGrid - 1)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 0 hi1).card + (Finset.Icc (lo2 + 1) (NGrid - 1)).card :=
            Finset.card_union_le _ _
        _ = (hi1 + 1) + (NGrid - 1 - lo2) := by rw [Nat.card_Icc, Nat.card_Icc]; omega
    have hhi1_le : (hi1 : ℝ) ≤ (NGrid : ℝ) * r := Nat.floor_le (mul_nonneg hNpos.le hr0)
    have hlo2_gt : (NGrid : ℝ) * (1 + r - α) - 1 < (lo2 : ℝ) := by
      have := Nat.lt_floor_add_one ((NGrid : ℝ) * (1 + r - α)); linarith
    have hlo2_leN : lo2 ≤ NGrid - 1 := by
      have h1 : (NGrid : ℝ) * (1 + r - α) < (NGrid : ℝ) :=
        mul_lt_of_lt_one_right hNpos (by linarith)
      have h2 : lo2 < NGrid := by
        have hfl : (lo2 : ℝ) ≤ (NGrid : ℝ) * (1 + r - α) := Nat.floor_le (mul_nonneg hNpos.le (by linarith))
        exact_mod_cast (lt_of_le_of_lt hfl h1)
      exact Nat.le_sub_one_of_lt h2
    have hcard_r : (T.card : ℝ) ≤ ((hi1 : ℝ) + 1) + ((NGrid : ℝ) - 1 - (lo2 : ℝ)) := by
      have hN1 : 1 ≤ NGrid := by norm_num [NGrid]
      have hsum_nat : T.card + lo2 + 1 ≤ hi1 + 1 + NGrid := by omega
      have hsum_real : (T.card : ℝ) + (lo2 : ℝ) + 1 ≤ (hi1 : ℝ) + 1 + (NGrid : ℝ) := by
        exact_mod_cast hsum_nat
      linarith
    linarith

private lemma card_zmod_fract_ge_ge (c α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (NGrid : ℝ) * (1 - α) - 1 ≤
    (((Finset.univ : Finset (ZMod NGrid)).filter
      (fun a => α ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)))).card : ℝ) := by
  have hlt := card_zmod_fract_lt_le c α hα0 hα1
  set S_ge := (Finset.univ : Finset (ZMod NGrid)).filter
    (fun a => α ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)))
  set S_lt := (Finset.univ : Finset (ZMod NGrid)).filter
    (fun a => Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < α)
  have hdisj : Disjoint S_ge S_lt := Finset.disjoint_filter.2 (fun _ _ h1 h2 => not_lt_of_ge h1 h2)
  have hunion : S_ge ∪ S_lt = Finset.univ := by
    ext a; simp only [S_ge, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt α (Int.fract (c - (a.val : ℝ) / (NGrid : ℝ))))
  have hsum : S_ge.card + S_lt.card = NGrid := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hsum_r : (S_ge.card : ℝ) + (S_lt.card : ℝ) = (NGrid : ℝ) := by exact_mod_cast hsum
  linarith

/-- Helper: exact count of carved points in a fixed column `k` of band `b` summed over `a : ZMod NGrid`. -/
private lemma sum_carved_col_le {b : ArmBand} {R : ℝ} (hR : 1000 ≤ R) (b_idx : ZMod NGrid) (k : ℤ)
    (hwin : b.u0 * R + 2 ≤ |armColX6 (shiftVec (0, b_idx)) k| ∧
            |armColX6 (shiftVec (0, b_idx)) k| ≤ b.u1 * R - 2) :
    (∑ a : ZMod NGrid,
      ((((baseDisk6 R (a, b_idx)).filter fun q =>
        q 0 = armColX6 (shiftVec (0, b_idx)) k ∧
        armF6 R (q 0) - b.hCut < q 1).card : ℝ))) ≤
    (NGrid : ℝ) * b.hCut + 1 := by
  set xk := armColX6 (shiftVec (0, b_idx)) k
  have hcol_eq : ∀ a : ZMod NGrid, armColX6 (shiftVec (a, b_idx)) k = xk := by
    intro a; dsimp only [xk]; unfold armColX6; rw [shiftVec_zero, shiftVec_zero]
  set c : ℝ := armF6 R xk - armParity6 k - ((b_idx.val : ℝ) / (NGrid : ℝ)) * (1 / 2)
  have hcard_le_ind : ∀ a : ZMod NGrid,
      (((baseDisk6 R (a, b_idx)).filter fun q =>
        q 0 = xk ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ) ≤
      if Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < b.hCut then 1 else 0 := by
    intro a
    set F := (baseDisk6 R (a, b_idx)).filter fun q => q 0 = xk ∧ armF6 R (q 0) - b.hCut < q 1
    by_cases hne : F.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      have hq₀' := Finset.mem_filter.1 hq₀
      have hbase₀ := (mem_baseDisk6_iff_armPt6 hR (a, b_idx) q₀).1 hq₀'.1
      rcases hbase₀ with ⟨⟨k₀, m₀, rfl⟩, hnorm₀⟩
      have hk₀ : k₀ = k := by
        have hx0 : armColX6 (shiftVec (a, b_idx)) k₀ = armColX6 (shiftVec (a, b_idx)) k := by
          rw [hcol_eq a]; simpa [armPt6] using hq₀'.2.1
        unfold armColX6 at hx0
        have : (k₀ : ℝ) = (k : ℝ) := mul_left_cancel₀ dArm6_pos.ne' (by linarith)
        exact_mod_cast this
      subst k₀
      -- Every element of `F` equals `armPt6 (shiftVec (a, b_idx)) k ⌊c - a.val/N⌋`!
      have hy_le_armF : ∀ m : ℤ, ‖armPt6 (shiftVec (a, b_idx)) k m‖ ≤ R →
          (m : ℝ) + armParity6 k + shiftVec (a, b_idx) 1 ≤ armF6 R xk := by
        intro m hm
        have hsq : xk ^ 2 + ((m : ℝ) + armParity6 k + shiftVec (a, b_idx) 1) ^ 2 ≤ R ^ 2 := by
          have h1 : ‖armPt6 (shiftVec (a, b_idx)) k m‖ ^ 2 ≤ R ^ 2 := by
            nlinarith [norm_nonneg (armPt6 (shiftVec (a, b_idx)) k m)]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
          simp only [Real.norm_eq_abs, sq_abs, armPt6, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
          rwa [hcol_eq a] at h1
        have hf2 : armF6 R xk ^ 2 = R ^ 2 - xk ^ 2 := armF6_sq (by nlinarith [b.hu1_le])
        have hf_nn : 0 ≤ armF6 R xk := Real.sqrt_nonneg _
        nlinarith
      have huniq : ∀ q ∈ F, q = armPt6 (shiftVec (a, b_idx)) k ⌊c - (a.val : ℝ) / (NGrid : ℝ)⌋ := by
        intro q hq
        have hq' := Finset.mem_filter.1 hq
        rcases (mem_baseDisk6_iff_armPt6 hR (a, b_idx) q).1 hq'.1 with ⟨⟨k₁, m₁, rfl⟩, hnorm₁⟩
        have hk₁ : k₁ = k := by
          have hx1 : armColX6 (shiftVec (a, b_idx)) k₁ = armColX6 (shiftVec (a, b_idx)) k := by
            rw [hcol_eq a]; simpa [armPt6] using hq'.2.1
          unfold armColX6 at hx1
          have : (k₁ : ℝ) = (k : ℝ) := mul_left_cancel₀ dArm6_pos.ne' (by linarith)
          exact_mod_cast this
        subst k₁
        have hy_top := hy_le_armF m₁ hnorm₁
        have hy_gt : armF6 R xk - b.hCut < (m₁ : ℝ) + armParity6 k + shiftVec (a, b_idx) 1 := by
          have := hq'.2.2; simp only [armPt6, Matrix.cons_val_zero, Matrix.cons_val_one, hcol_eq a] at this
          exact this
        have hc_eq : c - (a.val : ℝ) / (NGrid : ℝ) = armF6 R xk - armParity6 k - shiftVec (a, b_idx) 1 := by
          dsimp only [c]; rw [shiftVec_one]; ring
        have hm₁_eq : m₁ = ⌊c - (a.val : ℝ) / (NGrid : ℝ)⌋ := by
          symm; rw [Int.floor_eq_iff, hc_eq]
          constructor <;> linarith [b.hhCut_lt]
        rw [hm₁_eq]
      have hF_sub : F ⊆ {armPt6 (shiftVec (a, b_idx)) k ⌊c - (a.val : ℝ) / (NGrid : ℝ)⌋} :=
        fun q hq => Finset.mem_singleton.2 (huniq q hq)
      have hF_card : F.card ≤ 1 := (Finset.card_le_card hF_sub).trans (by simp)
      have hfr_lt : Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < b.hCut := by
        have hq₀_eq := huniq _ hq₀
        have hy_gt : armF6 R xk - b.hCut <
            ((⌊c - (a.val : ℝ) / (NGrid : ℝ)⌋ : ℤ) : ℝ) + armParity6 k + shiftVec (a, b_idx) 1 := by
          have := hq₀'.2.2
          rw [hq₀_eq] at this
          simpa [armPt6, hcol_eq a] using this
        have hc_eq : c - (a.val : ℝ) / (NGrid : ℝ) = armF6 R xk - armParity6 k - shiftVec (a, b_idx) 1 := by
          dsimp only [c]; rw [shiftVec_one]; ring
        unfold Int.fract
        linarith
      simp only [hfr_lt, ↓reduceIte]
      exact_mod_cast hF_card
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      split_ifs <;> norm_num
  calc ∑ a : ZMod NGrid,
        (((baseDisk6 R (a, b_idx)).filter fun q => q 0 = xk ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ)
      ≤ ∑ a : ZMod NGrid, (if Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < b.hCut then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun a _ => hcard_le_ind a
    _ = (((Finset.univ : Finset (ZMod NGrid)).filter
          (fun a => Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) < b.hCut)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ (NGrid : ℝ) * b.hCut + 1 := card_zmod_fract_lt_le c b.hCut b.hhCut_pos.le (by linarith [b.hhCut_lt])

/-- Per-column lower bound on `∑_a (addedColBand b R (shiftVec (a, b_idx)) k).card`. -/
private lemma sum_added_col_ge {b : ArmBand} {R : ℝ} (b_idx : ZMod NGrid) (k : ℤ)
    (hwin : b.u0 * R + 4 ≤ |armColX6 (shiftVec (0, b_idx)) k| ∧
            |armColX6 (shiftVec (0, b_idx)) k| ≤ b.u1 * R - 4) :
    (if k % 4 = 0 ∨ k % 4 = 1 then
      (NGrid : ℝ) * b.hCut + (NGrid : ℝ) * (1 - b.tDbl) - 2
    else
      (NGrid : ℝ) * b.hCut - 1) ≤
    ∑ a : ZMod NGrid, ((addedColBand b R (shiftVec (a, b_idx)) k).card : ℝ) := by
  set xk := armColX6 (shiftVec (0, b_idx)) k
  have hcol_eq : ∀ a : ZMod NGrid, armColX6 (shiftVec (a, b_idx)) k = xk := by
    intro a; dsimp only [xk]; unfold armColX6; rw [shiftVec_zero, shiftVec_zero]
  set c : ℝ := armF6 R xk - b.hCut - armParity6 k - ((b_idx.val : ℝ) / (NGrid : ℝ)) * (1 / 2)
  have hrec_eq : ∀ a : ZMod NGrid,
      armRecess6 b R (shiftVec (a, b_idx)) k = Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) := by
    intro a
    rw [armRecess6_eq_fract, hcol_eq a, shiftVec_one]
    congr 1; dsimp only [c]; ring
  have hcard_eq : ∀ a : ZMod NGrid,
      ((addedColBand b R (shiftVec (a, b_idx)) k).card : ℝ) =
        (if b.tLo ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) then 1 else 0) +
        (if k % 4 = 0 ∨ k % 4 = 1 then
          if b.tDbl ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) then 1 else 0
        else 0) := by
    intro a
    rw [addedColBand_card_eq, hcol_eq a, hrec_eq a]
    simp only [hwin, and_self, ↓reduceIte]
    by_cases hmod : k % 4 = 0 ∨ k % 4 = 1
    · simp only [hmod, and_true, ↓reduceIte]
      by_cases hd : b.tDbl ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ))
      · have hl : b.tLo ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ)) := le_of_lt (lt_of_lt_of_le b.htDbl_gt hd)
        simp only [hd, hl, ↓reduceIte]; norm_num
      · by_cases hl : b.tLo ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ))
        · simp only [hd, hl, ↓reduceIte]; norm_num
        · simp only [hd, hl, ↓reduceIte]; norm_num
    · simp only [hmod, and_false, ↓reduceIte]
      by_cases hl : b.tLo ≤ Int.fract (c - (a.val : ℝ) / (NGrid : ℝ))
      · simp only [hl, ↓reduceIte]; norm_num
      · simp only [hl, ↓reduceIte]; norm_num
  simp_rw [hcard_eq]
  rw [Finset.sum_add_distrib, Finset.sum_boole]
  have hlo_ge := card_zmod_fract_ge_ge c b.tLo (by linarith [b.htLo_eq, b.hhCut_lt])
    (by linarith [b.htLo_eq, b.hhCut_pos])
  have h1tLo : 1 - b.tLo = b.hCut := by linarith [b.htLo_eq]
  rw [h1tLo] at hlo_ge
  split_ifs with hmod
  · rw [Finset.sum_boole]
    have hd_ge := card_zmod_fract_ge_ge c b.tDbl (by linarith [b.htDbl_gt, b.htLo_eq, b.hhCut_lt])
      b.htDbl_lt.le
    linarith
  · simp only [Finset.sum_const_zero, add_zero]
    linarith

/-- Lower bound on the number of consecutive integers `k` in a real interval `[L, U]` (`L ≤ U`),
split into `q` full mod-4 blocks (`4 * q ≤ M`, `M - 3 ≤ 4 * q`). -/
private lemma sum_halfBand_net_ge {b : ArmBand} {R : ℝ} (hR : 200000 ≤ R) (b_idx : ZMod NGrid)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    let u0 := b.u0; let u1 := b.u1
    let colsCarve := (idxRange6 R).filter (fun k =>
      u0 * R + 2 ≤ sg * armColX6 (shiftVec (0, b_idx)) k ∧
      sg * armColX6 (shiftVec (0, b_idx)) k ≤ u1 * R - 2)
    let colsPlace := (idxRange6 R).filter (fun k =>
      u0 * R + 4 ≤ sg * armColX6 (shiftVec (0, b_idx)) k ∧
      sg * armColX6 (shiftVec (0, b_idx)) k ≤ u1 * R - 4)
    (NGrid : ℝ) * (((u1 - u0) * R - 8) / (4 * dArm6) - 1) * (2 * (1 - b.tDbl) - 10 / (NGrid : ℝ)) -
      3 * 2 - 6 * ((NGrid : ℝ) * b.hCut + 1) ≤
    (∑ k ∈ colsPlace, ∑ a : ZMod NGrid, ((addedColBand b R (shiftVec (a, b_idx)) k).card : ℝ)) -
    (∑ k ∈ colsCarve, ∑ a : ZMod NGrid,
      ((((baseDisk6 R (a, b_idx)).filter fun q =>
        q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) := by
  intro u0 u1 colsCarve colsPlace
  have hR1000 : 1000 ≤ R := by linarith
  have hNpos : (0 : ℝ) < (NGrid : ℝ) := by norm_num [NGrid]
  have hsub : colsPlace ⊆ colsCarve := by
    intro k hk; simp only [colsPlace, colsCarve, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, by linarith [hk.2.1], by linarith [hk.2.2]⟩
  have habs_eq : ∀ k ∈ colsCarve, |armColX6 (shiftVec (0, b_idx)) k| =
      sg * armColX6 (shiftVec (0, b_idx)) k := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have hnn : 0 ≤ sg * armColX6 (shiftVec (0, b_idx)) k := by nlinarith [b.hu0_nn]
    rcases hsg with rfl | rfl
    · rw [one_mul] at hnn ⊢; exact abs_of_nonneg hnn
    · rw [neg_one_mul] at hnn ⊢; exact abs_of_nonpos (by linarith)
  -- Split `colsCarve = colsPlace ∪ (colsCarve \ colsPlace)`
  have hsplit_carv :
      (∑ k ∈ colsCarve, ∑ a : ZMod NGrid,
        ((((baseDisk6 R (a, b_idx)).filter fun q =>
          q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) =
      (∑ k ∈ colsPlace, ∑ a : ZMod NGrid,
        ((((baseDisk6 R (a, b_idx)).filter fun q =>
          q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) +
      (∑ k ∈ colsCarve \ colsPlace, ∑ a : ZMod NGrid,
        ((((baseDisk6 R (a, b_idx)).filter fun q =>
          q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  -- Bound the guard-strip columns `colsCarve \ colsPlace`: at most 6 columns (`3` on each side of width `2`)!
  have hguard_card : (colsCarve \ colsPlace).card ≤ 6 := by
    set s0 := shiftVec (0, b_idx) 0
    have hleft_card : ((colsCarve \ colsPlace).filter (fun k =>
        sg * armColX6 (shiftVec (0, b_idx)) k < u0 * R + 4)).card ≤ 3 := by
      set G := (colsCarve \ colsPlace).filter (fun k =>
        sg * armColX6 (shiftVec (0, b_idx)) k < u0 * R + 4)
      by_cases hne : G.Nonempty
      · set k0 := G.min' hne
        have hk0 : k0 ∈ G := Finset.min'_mem G hne
        have hG_sub : G ⊆ Finset.Icc k0 (k0 + 2) := by
          intro k hk
          rw [Finset.mem_Icc]
          have hge : k0 ≤ k := Finset.min'_le G k hk
          have h0c := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk0).1).1).2
          have h0u := (Finset.mem_filter.1 hk0).2
          have hkc := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk).1).1).2
          have hku := (Finset.mem_filter.1 hk).2
          have hdiff : dArm6 * ((k - k0 : ℤ) : ℝ) < 2 := by
            have h1 : sg * armColX6 (shiftVec (0, b_idx)) k - sg * armColX6 (shiftVec (0, b_idx)) k0 =
                sg * dArm6 * ((k - k0 : ℤ) : ℝ) := by unfold armColX6; push_cast; ring
            rcases hsg with rfl | rfl <;> linarith
          have hk_le : (k - k0 : ℤ) ≤ 2 := by
            by_contra hgt; push Not at hgt
            have h3 : (3 : ℝ) ≤ ((k - k0 : ℤ) : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ k - k0)
            nlinarith [dArm6_gt]
          exact ⟨hge, by omega⟩
        calc G.card ≤ (Finset.Icc k0 (k0 + 2)).card := Finset.card_le_card hG_sub
          _ = 3 := by rw [Int.card_Icc]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    have hright_card : ((colsCarve \ colsPlace).filter (fun k =>
        u1 * R - 4 < sg * armColX6 (shiftVec (0, b_idx)) k)).card ≤ 3 := by
      set G := (colsCarve \ colsPlace).filter (fun k =>
        u1 * R - 4 < sg * armColX6 (shiftVec (0, b_idx)) k)
      by_cases hne : G.Nonempty
      · set k0 := G.min' hne
        have hk0 : k0 ∈ G := Finset.min'_mem G hne
        have hG_sub : G ⊆ Finset.Icc k0 (k0 + 2) := by
          intro k hk
          rw [Finset.mem_Icc]
          have hge : k0 ≤ k := Finset.min'_le G k hk
          have h0c := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk0).1).1).2
          have h0l := (Finset.mem_filter.1 hk0).2
          have hkc := (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk).1).1).2
          have hkl := (Finset.mem_filter.1 hk).2
          have hdiff : dArm6 * ((k - k0 : ℤ) : ℝ) < 2 := by
            have h1 : sg * armColX6 (shiftVec (0, b_idx)) k - sg * armColX6 (shiftVec (0, b_idx)) k0 =
                sg * dArm6 * ((k - k0 : ℤ) : ℝ) := by unfold armColX6; push_cast; ring
            rcases hsg with rfl | rfl <;> linarith
          have hk_le : (k - k0 : ℤ) ≤ 2 := by
            by_contra hgt; push Not at hgt
            have h3 : (3 : ℝ) ≤ ((k - k0 : ℤ) : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ k - k0)
            nlinarith [dArm6_gt]
          exact ⟨hge, by omega⟩
        calc G.card ≤ (Finset.Icc k0 (k0 + 2)).card := Finset.card_le_card hG_sub
          _ = 3 := by rw [Int.card_Icc]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    have hcov : colsCarve \ colsPlace ⊆
        ((colsCarve \ colsPlace).filter (fun k => sg * armColX6 (shiftVec (0, b_idx)) k < u0 * R + 4)) ∪
        ((colsCarve \ colsPlace).filter (fun k => u1 * R - 4 < sg * armColX6 (shiftVec (0, b_idx)) k)) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hkc := (Finset.mem_sdiff.1 hk).1
      have hknp := (Finset.mem_sdiff.1 hk).2
      simp only [colsCarve, colsPlace, Finset.mem_filter] at hkc hknp
      by_cases hlt : sg * armColX6 (shiftVec (0, b_idx)) k < u0 * R + 4
      · exact Or.inl ⟨hk, hlt⟩
      · right; refine ⟨hk, ?_⟩
        by_contra hle; push Not at hlt hle
        exact hknp ⟨hkc.1, hlt, hle⟩
    calc (colsCarve \ colsPlace).card
        ≤ _ := Finset.card_le_card hcov
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 3 + 3 := Nat.add_le_add hleft_card hright_card
      _ = 6 := rfl
  have hguard_sum :
      (∑ k ∈ colsCarve \ colsPlace, ∑ a : ZMod NGrid,
        ((((baseDisk6 R (a, b_idx)).filter fun q =>
          q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) ≤
      6 * ((NGrid : ℝ) * b.hCut + 1) := by
    have hterm : ∀ k ∈ colsCarve \ colsPlace,
        (∑ a : ZMod NGrid,
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) ≤
        (NGrid : ℝ) * b.hCut + 1 := by
      intro k hk
      have hkc := (Finset.mem_sdiff.1 hk).1
      have hwin := (Finset.mem_filter.1 hkc).2
      rw [← habs_eq k hkc] at hwin
      exact sum_carved_col_le hR1000 b_idx k hwin
    calc _ ≤ ∑ _k ∈ colsCarve \ colsPlace, ((NGrid : ℝ) * b.hCut + 1) := Finset.sum_le_sum hterm
      _ = ((colsCarve \ colsPlace).card : ℝ) * ((NGrid : ℝ) * b.hCut + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * ((NGrid : ℝ) * b.hCut + 1) := by
          have hg6 : ((colsCarve \ colsPlace).card : ℝ) ≤ 6 := by exact_mod_cast hguard_card
          have hnn : 0 ≤ (NGrid : ℝ) * b.hCut + 1 := by nlinarith [b.hhCut_pos]
          nlinarith
  -- Now lower bound the placement-window net sum!
  -- Show `colsPlace = Finset.Icc kLo kHi` with explicit endpoints!
  set s0 := shiftVec (0, b_idx) 0
  have hs0 := shiftVec_zero_bounds (0, b_idx)
  set loR : ℝ := if sg = 1 then (u0 * R + 4 - s0) / dArm6 else (-(u1 * R - 4) - s0) / dArm6
  set hiR : ℝ := if sg = 1 then (u1 * R - 4 - s0) / dArm6 else (-(u0 * R + 4) - s0) / dArm6
  set kLo : ℤ := ⌈loR⌉
  set kHi : ℤ := ⌊hiR⌋
  have hIcc_eq : colsPlace = Finset.Icc kLo kHi := by
    ext k
    simp only [colsPlace, Finset.mem_filter, Finset.mem_Icc]
    have hiff : u0 * R + 4 ≤ sg * armColX6 (shiftVec (0, b_idx)) k ∧
        sg * armColX6 (shiftVec (0, b_idx)) k ≤ u1 * R - 4 ↔ kLo ≤ k ∧ k ≤ kHi := by
      rw [Int.ceil_le, Int.le_floor]
      unfold armColX6; dsimp only [kLo, kHi, loR, hiR, s0]
      rcases hsg with rfl | rfl
      · simp only [↓reduceIte, one_mul, div_le_iff₀ dArm6_pos, le_div_iff₀ dArm6_pos]
        constructor <;> intro h <;> constructor <;> linarith
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul,
          div_le_iff₀ dArm6_pos, le_div_iff₀ dArm6_pos]
        constructor <;> intro h <;> constructor <;> linarith
    constructor
    · exact fun h => hiff.1 h.2
    · intro h
      have hbounds := hiff.2 h
      refine ⟨?_, hbounds⟩
      unfold idxRange6; rw [Finset.mem_Icc]
      have habs : |armColX6 (shiftVec (0, b_idx)) k| ≤ R := by
        have hnn : 0 ≤ sg * armColX6 (shiftVec (0, b_idx)) k := by nlinarith [b.hu0_nn]
        have h1 : |armColX6 (shiftVec (0, b_idx)) k| = sg * armColX6 (shiftVec (0, b_idx)) k := by
          rcases hsg with rfl | rfl
          · rw [one_mul] at hnn ⊢; exact abs_of_nonneg hnn
          · rw [neg_one_mul] at hnn ⊢; exact abs_of_nonpos (by linarith)
        rw [h1]; nlinarith [b.hu1_le]
      have hk_abs : |(k : ℝ)| ≤ 2 * R + 2 := by
        unfold armColX6 at habs
        have htri := abs_add_le (dArm6 * (k : ℝ) + s0) (-s0)
        rw [add_neg_cancel_right, abs_mul, abs_of_pos dArm6_pos, abs_neg, abs_of_nonneg hs0.1] at htri
        nlinarith [dArm6_gt, dArm6_lt, abs_nonneg (k : ℝ)]
      have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
      have hlo : -((kBox6 R : ℤ) : ℝ) ≤ (k : ℝ) := by
        unfold kBox6; push_cast; linarith [(abs_le.1 hk_abs).1]
      have hhi : (k : ℝ) ≤ ((kBox6 R : ℤ) : ℝ) := by
        unfold kBox6; push_cast; linarith [(abs_le.1 hk_abs).2]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  -- Length of `Icc kLo kHi`
  have hdiffR : hiR - loR = ((u1 - u0) * R - 8) / dArm6 := by
    dsimp only [hiR, loR]
    rcases hsg with rfl | rfl
    · simp only [↓reduceIte]; ring
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; ring
  have hkLo_le_kHi : kLo ≤ kHi := by
    have hlen : 10 ≤ hiR - loR := by
      rw [hdiffR, le_div_iff₀ dArm6_pos]
      nlinarith [b.hu_width, dArm6_lt]
    have h1 : (kLo : ℝ) < loR + 1 := Int.ceil_lt_add_one loR
    have h2 : hiR - 1 < (kHi : ℝ) := Int.sub_one_lt_floor hiR
    have h3 : (kLo : ℝ) ≤ (kHi : ℝ) := by linarith
    exact_mod_cast h3
  set M : ℕ := (kHi - kLo + 1).toNat
  have hM_cast : (M : ℤ) = kHi - kLo + 1 := Int.toNat_of_nonneg (by omega)
  have hM_real : ((u1 - u0) * R - 8) / dArm6 - 1 ≤ (M : ℝ) := by
    have h1 : (kLo : ℝ) < loR + 1 := Int.ceil_lt_add_one loR
    have h2 : hiR - 1 < (kHi : ℝ) := Int.sub_one_lt_floor hiR
    have h3 : (M : ℝ) = (kHi : ℝ) - (kLo : ℝ) + 1 := by exact_mod_cast hM_cast
    linarith [hdiffR]
  -- Per-column lower bound on `net(k) = added_sum(k) - carved_sum(k)` for `k ∈ colsPlace`
  have hnet_col : ∀ k ∈ colsPlace,
      (if k % 4 = 0 ∨ k % 4 = 1 then (NGrid : ℝ) * (1 - b.tDbl) - 3 else -2) ≤
      (∑ a : ZMod NGrid, ((addedColBand b R (shiftVec (a, b_idx)) k).card : ℝ)) -
      (∑ a : ZMod NGrid,
        ((((baseDisk6 R (a, b_idx)).filter fun q =>
          q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) := by
    intro k hk
    have hkc := hsub hk
    have hwin_p := (Finset.mem_filter.1 hk).2
    rw [← habs_eq k hkc] at hwin_p
    have hwin_c : b.u0 * R + 2 ≤ |armColX6 (shiftVec (0, b_idx)) k| ∧
        |armColX6 (shiftVec (0, b_idx)) k| ≤ b.u1 * R - 2 :=
      ⟨by linarith [hwin_p.1], by linarith [hwin_p.2]⟩
    have hadd := sum_added_col_ge b_idx k hwin_p
    have hcar := sum_carved_col_le hR1000 b_idx k hwin_c
    split_ifs at hadd ⊢ <;> linarith
  -- Sum over `colsPlace = Icc kLo kHi`, split into `q = M / 4` blocks of 4 + `rem = M % 4` remainder
  set q : ℕ := M / 4
  set rem : ℕ := M % 4
  have hM_eq : M = 4 * q + rem := (Nat.div_add_mod M 4).symm
  have hrem_le : rem ≤ 3 := by have := Nat.mod_lt M (by omega : 0 < 4); omega
  let fnet : ℤ → ℝ := fun k =>
    if k % 4 = 0 ∨ k % 4 = 1 then (NGrid : ℝ) * (1 - b.tDbl) - 3 else -2
  have hsum_fnet :
      (q : ℝ) * (2 * (NGrid : ℝ) * (1 - b.tDbl) - 10) - 3 * 2 ≤ ∑ k ∈ colsPlace, fnet k := by
    rw [hIcc_eq]
    have hbij : ∑ k ∈ Finset.Icc kLo kHi, fnet k = ∑ m ∈ Finset.range M, fnet (kLo + m) := by
      refine Finset.sum_nbij' (fun k => (k - kLo).toNat) (fun m => kLo + (m : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro m hm; rw [Finset.mem_range] at hm; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
    rw [hbij, hM_eq, Finset.sum_range_add]
    have hblocks : ∑ m ∈ Finset.range (4 * q), fnet (kLo + m) =
        ∑ j ∈ Finset.range q, (fnet (kLo + (4 * j : ℕ)) + fnet (kLo + (4 * j + 1 : ℕ)) +
          fnet (kLo + (4 * j + 2 : ℕ)) + fnet (kLo + (4 * j + 3 : ℕ))) := by
      induction q with
      | zero => simp
      | succ q ih =>
        conv_rhs => rw [Finset.sum_range_succ]
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        have h4 : ∑ x ∈ Finset.range 4, fnet (kLo + ↑(4 * q + x)) =
            fnet (kLo + (4 * q : ℕ)) + fnet (kLo + (4 * q + 1 : ℕ)) +
            fnet (kLo + (4 * q + 2 : ℕ)) + fnet (kLo + (4 * q + 3 : ℕ)) := by
          simp [Finset.sum_range_succ]
        rw [h4]
    have hblock_val : ∀ j : ℕ,
        fnet (kLo + (4 * j : ℕ)) + fnet (kLo + (4 * j + 1 : ℕ)) +
        fnet (kLo + (4 * j + 2 : ℕ)) + fnet (kLo + (4 * j + 3 : ℕ)) =
        2 * (NGrid : ℝ) * (1 - b.tDbl) - 10 := by
      intro j
      dsimp only [fnet]
      have hmod : (kLo + (4 * j : ℕ)) % 4 = kLo % 4 := by omega
      have hmod1 : (kLo + (4 * j + 1 : ℕ)) % 4 = (kLo + 1) % 4 := by omega
      have hmod2 : (kLo + (4 * j + 2 : ℕ)) % 4 = (kLo + 2) % 4 := by omega
      have hmod3 : (kLo + (4 * j + 3 : ℕ)) % 4 = (kLo + 3) % 4 := by omega
      rw [hmod, hmod1, hmod2, hmod3]
      have hcases : kLo % 4 = 0 ∨ kLo % 4 = 1 ∨ kLo % 4 = 2 ∨ kLo % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · have a1 : (kLo + 1) % 4 = 1 := by omega
        have a2 : (kLo + 2) % 4 = 2 := by omega
        have a3 : (kLo + 3) % 4 = 3 := by omega
        simp only [h0, a1, a2, a3]; norm_num; ring
      · have a1 : (kLo + 1) % 4 = 2 := by omega
        have a2 : (kLo + 2) % 4 = 3 := by omega
        have a3 : (kLo + 3) % 4 = 0 := by omega
        simp only [h1, a1, a2, a3]; norm_num; ring
      · have a1 : (kLo + 1) % 4 = 3 := by omega
        have a2 : (kLo + 2) % 4 = 0 := by omega
        have a3 : (kLo + 3) % 4 = 1 := by omega
        simp only [h2, a1, a2, a3]; norm_num; ring
      · have a1 : (kLo + 1) % 4 = 0 := by omega
        have a2 : (kLo + 2) % 4 = 1 := by omega
        have a3 : (kLo + 3) % 4 = 2 := by omega
        simp only [h3, a1, a2, a3]; norm_num; ring
    have hrem_ge : -(3 * 2 : ℝ) ≤ ∑ x ∈ Finset.range rem, fnet (kLo + ↑(4 * q + x)) := by
      have hterm : ∀ x ∈ Finset.range rem, (-2 : ℝ) ≤ fnet (kLo + ↑(4 * q + x)) := by
        intro x _; dsimp only [fnet]; split_ifs
        · have : (10 : ℝ) ≤ (NGrid : ℝ) * (1 - b.tDbl) := by
            have hN : (NGrid : ℝ) = 100000 := by norm_num [NGrid]
            rw [hN]; linarith [b.htDbl_le]
          linarith
        · linarith
      calc -(3 * 2 : ℝ) ≤ ((rem : ℝ)) * (-2) := by
            have hr : (rem : ℝ) ≤ 3 := by exact_mod_cast hrem_le
            linarith
        _ = ∑ _x ∈ Finset.range rem, (-2 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    rw [hblocks]
    simp_rw [hblock_val]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  -- Combine `q ≥ (M - 3) / 4 ≥ ((u1 - u0)*R - 8)/(4*dArm6) - 1`
  have hq_ge : ((u1 - u0) * R - 8) / (4 * dArm6) - 1 ≤ (q : ℝ) := by
    have hMq : (M : ℝ) = 4 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hM_eq
    have hrem_r : (rem : ℝ) ≤ 3 := by exact_mod_cast hrem_le
    have h1 : (((u1 - u0) * R - 8) / dArm6 - 1 - 3) / 4 ≤ (q : ℝ) := by linarith
    have h2 : (((u1 - u0) * R - 8) / dArm6 - 1 - 3) / 4 = ((u1 - u0) * R - 8) / (4 * dArm6) - 1 := by
      field_simp [dArm6_pos.ne']; ring
    linarith
  have hgain_pos : 0 ≤ 2 * (1 - b.tDbl) - 10 / (NGrid : ℝ) := by
    have hN : (NGrid : ℝ) = 100000 := by norm_num [NGrid]
    rw [hN]; linarith [b.htDbl_le]
  have hprod : (NGrid : ℝ) * (((u1 - u0) * R - 8) / (4 * dArm6) - 1) * (2 * (1 - b.tDbl) - 10 / (NGrid : ℝ)) =
      (((u1 - u0) * R - 8) / (4 * dArm6) - 1) * (2 * (NGrid : ℝ) * (1 - b.tDbl) - 10) := by
    field_simp [hNpos.ne']
  have hnet_place : ∑ k ∈ colsPlace, fnet k ≤
      (∑ k ∈ colsPlace, ∑ a : ZMod NGrid, ((addedColBand b R (shiftVec (a, b_idx)) k).card : ℝ)) -
      (∑ k ∈ colsPlace, ∑ a : ZMod NGrid,
        ((((baseDisk6 R (a, b_idx)).filter fun q =>
          q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hnet_col
  rw [hsplit_carv]
  have hcoeff_ge : 0 ≤ 2 * (NGrid : ℝ) * (1 - b.tDbl) - 10 := by
    have h1 : 0 ≤ (NGrid : ℝ) * (2 * (1 - b.tDbl) - 10 / (NGrid : ℝ)) := mul_nonneg hNpos.le hgain_pos
    have heq : (NGrid : ℝ) * (2 * (1 - b.tDbl) - 10 / (NGrid : ℝ)) = 2 * (NGrid : ℝ) * (1 - b.tDbl) - 10 := by
      field_simp [hNpos.ne']
    rw [← heq]; exact h1
  have hq_mul : (((u1 - u0) * R - 8) / (4 * dArm6) - 1) * (2 * (NGrid : ℝ) * (1 - b.tDbl) - 10) ≤
      (q : ℝ) * (2 * (NGrid : ℝ) * (1 - b.tDbl) - 10) :=
    mul_le_mul_of_nonneg_right hq_ge hcoeff_ge
  rw [hprod]
  calc (((u1 - u0) * R - 8) / (4 * dArm6) - 1) * (2 * (NGrid : ℝ) * (1 - b.tDbl) - 10) -
        3 * 2 - 6 * ((NGrid : ℝ) * b.hCut + 1)
      ≤ (q : ℝ) * (2 * (NGrid : ℝ) * (1 - b.tDbl) - 10) -
        3 * 2 - 6 * ((NGrid : ℝ) * b.hCut + 1) := by linarith only [hq_mul]
    _ ≤ (∑ k ∈ colsPlace, fnet k) - 6 * ((NGrid : ℝ) * b.hCut + 1) := by linarith only [hsum_fnet]
    _ ≤ ((∑ k ∈ colsPlace, ∑ a : ZMod NGrid, ((addedColBand b R (shiftVec (a, b_idx)) k).card : ℝ)) -
        (∑ k ∈ colsPlace, ∑ a : ZMod NGrid,
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ)))) -
        (∑ k ∈ colsCarve \ colsPlace, ∑ a : ZMod NGrid,
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - b.hCut < q 1).card : ℝ))) :=
        sub_le_sub hnet_place hguard_sum
    _ = _ := by ring

/-! ### 7. Base `A₂` Disk Average via 1D Monotone Semicircle Riemann Sum -/

/-- Exact 1D semicircle integral `∫ x in (-R)..R, 2 * √(R^2 - x^2) = π * R^2`. -/
private lemma integral_two_mul_armF6 {R : ℝ} (hR : 0 < R) :
    (∫ x in (-R)..R, 2 * armF6 R x) = Real.pi * R ^ 2 := by
  let g : ℝ → ℝ := fun θ => R * Real.sin θ
  have hg_deriv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt g (R * Real.cos θ) θ := fun θ _ => (Real.hasDerivAt_sin θ).const_mul R
  have hg'_cont : ContinuousOn (fun θ => R * Real.cos θ) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hf_cont : Continuous (fun x : ℝ => 2 * armF6 R x) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hsub := intervalIntegral.integral_comp_mul_deriv hg_deriv hg'_cont hf_cont
  have hg_a : g (-(Real.pi / 2)) = -R := by simp [g]
  have hg_b : g (Real.pi / 2) = R := by simp [g]
  rw [hg_a, hg_b] at hsub
  rw [← hsub]
  have hintegrand : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      ((fun x : ℝ => 2 * armF6 R x) ∘ g) θ * (R * Real.cos θ) = 2 * R ^ 2 * Real.cos θ ^ 2 := by
    intro θ hθ
    dsimp only [Function.comp_apply]
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsq : R ^ 2 - (g θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      dsimp [g]; have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
    unfold armF6
    rw [hsq, Real.sqrt_sq (mul_nonneg hR.le hcos_nn)]; ring
  rw [intervalIntegral.integral_congr hintegrand]
  let F : ℝ → ℝ := fun θ => R ^ 2 * (θ + Real.sin θ * Real.cos θ)
  have hF_deriv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (2 * R ^ 2 * Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t => t + Real.sin t * Real.cos t)
        (1 + (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) θ :=
      (hasDerivAt_id θ).add ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))
    have h2 := h1.const_mul (R ^ 2)
    have heq : R ^ 2 * (1 + (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ)) =
        2 * R ^ 2 * Real.cos θ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
    rwa [heq] at h2
  have hF_int : IntervalIntegrable (fun θ => 2 * R ^ 2 * Real.cos θ ^ 2) volume
      (-(Real.pi / 2)) (Real.pi / 2) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int]
  simp only [F, Real.cos_pi_div_two, Real.cos_neg, mul_zero, add_zero]; ring

/-- Lower bound on `|A₂ ∩ B(0, R')|` via a 1D monotone semicircle Riemann sum. -/
private lemma card_a2_ball_ge {R' : ℝ} (hR' : 1000 ≤ R') :
    let K : ℕ := Nat.ceil (2 * R') + 10
    let box : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
    (2 * Real.pi / Real.sqrt 3) * R' ^ 2 - (2 + 2 / dArm6) * R' - 3 ≤
    ((box.filter (fun kj => ‖latPt 0 kj.1 kj.2‖ ≤ R')).card : ℝ) := by
  intro K box
  have hR'pos : 0 < R' := by linarith
  have hK_ge : R' ≤ dArm6 * (K : ℝ) := by
    have hceil : 2 * R' ≤ (Nat.ceil (2 * R') : ℝ) := Nat.le_ceil (2 * R')
    have hKr : 2 * R' + 10 ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    nlinarith [dArm6_gt]
  -- 1) Monotone Riemann sum: `π R'² ≤ dArm6 * (2 R' + ∑_{k ∈ [-K, K]} 2 armF6 R' (k dArm6))`
  have hf_cont : Continuous (fun x : ℝ => 2 * armF6 R' x) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hpos_int : (∫ x in (0 : ℝ)..(dArm6 * (K : ℝ)), 2 * armF6 R' x) ≤
      ∑ m ∈ Finset.range K, dArm6 * (2 * armF6 R' (dArm6 * (m : ℝ))) := by
    let f : ℕ → ℝ := fun m => dArm6 * (m : ℝ)
    have hsplit : (∫ x in (0 : ℝ)..(dArm6 * (K : ℝ)), 2 * armF6 R' x) =
        ∑ m ∈ Finset.range K, ∫ x in f m..f (m + 1), 2 * armF6 R' x := by
      have hind : ∀ n : ℕ, (∫ x in f 0..f n, 2 * armF6 R' x) =
          ∑ m ∈ Finset.range n, ∫ x in f m..f (m + 1), 2 * armF6 R' x := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih,
            intervalIntegral.integral_add_adjacent_intervals
              (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
      have h0 := hind K
      simp only [f, Nat.cast_zero, mul_zero] at h0
      exact h0
    rw [hsplit]
    refine Finset.sum_le_sum fun m _ => ?_
    have hle : f m ≤ f (m + 1) := by dsimp [f]; push_cast; nlinarith [dArm6_pos]
    have hbound : ∀ x ∈ Set.Icc (f m) (f (m + 1)), 2 * armF6 R' x ≤ 2 * armF6 R' (f m) := by
      intro x hx
      have hfm_nn : 0 ≤ f m := mul_nonneg dArm6_pos.le (Nat.cast_nonneg m)
      have := armF6_anti (R := R') hfm_nn hx.1
      linarith
    have hint := intervalIntegral.integral_mono_on hle (hf_cont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : f (m + 1) - f m = dArm6 := by dsimp [f]; push_cast; ring
    rw [hlen] at hint
    exact hint
  have hneg_int : (∫ x in (-(dArm6 * (K : ℝ)))..(0 : ℝ), 2 * armF6 R' x) ≤
      ∑ m ∈ Finset.range K, dArm6 * (2 * armF6 R' (-(dArm6 * (m : ℝ)))) := by
    -- By evenness `armF6 R' (-x) = armF6 R' x`, equal to `hpos_int`!
    have hev : (∫ x in (-(dArm6 * (K : ℝ)))..(0 : ℝ), 2 * armF6 R' x) =
        ∫ x in (0 : ℝ)..(dArm6 * (K : ℝ)), 2 * armF6 R' x := by
      have h1 := intervalIntegral.integral_comp_neg (fun x => 2 * armF6 R' x)
        (a := (0 : ℝ)) (b := dArm6 * (K : ℝ))
      simp only [neg_zero, armF6_neg] at h1
      exact h1.symm
    rw [hev]
    simp_rw [armF6_neg]
    exact hpos_int
  have hfull_int : Real.pi * R' ^ 2 = ∫ x in (-(dArm6 * (K : ℝ)))..(dArm6 * (K : ℝ)), 2 * armF6 R' x := by
    have h1 : (∫ x in (-(dArm6 * (K : ℝ)))..(dArm6 * (K : ℝ)), 2 * armF6 R' x) =
        (∫ x in (-(dArm6 * (K : ℝ)))..(-R'), 2 * armF6 R' x) +
        (∫ x in (-R')..R', 2 * armF6 R' x) +
        (∫ x in R'..(dArm6 * (K : ℝ)), 2 * armF6 R' x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
    have hzeroL : (∫ x in (-(dArm6 * (K : ℝ)))..(-R'), 2 * armF6 R' x) = 0 := by
      have hz : ∀ x ∈ Set.uIcc (-(dArm6 * (K : ℝ))) (-R'), 2 * armF6 R' x = 0 := by
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        unfold armF6; rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [hx.2]), mul_zero]
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    have hzeroR : (∫ x in R'..(dArm6 * (K : ℝ)), 2 * armF6 R' x) = 0 := by
      have hz : ∀ x ∈ Set.uIcc R' (dArm6 * (K : ℝ)), 2 * armF6 R' x = 0 := by
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        unfold armF6; rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [hx.1]), mul_zero]
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    rw [h1, hzeroL, hzeroR, zero_add, add_zero, integral_two_mul_armF6 hR'pos]
  have hsum_riem :
      (2 * Real.pi / Real.sqrt 3) * R' ^ 2 - 2 * R' ≤
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), 2 * armF6 R' (dArm6 * (k : ℝ)) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(dArm6 * (K : ℝ))) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 (dArm6 * (K : ℝ)))
    have htot : Real.pi * R' ^ 2 ≤
        dArm6 * (∑ m ∈ Finset.range K, 2 * armF6 R' (dArm6 * (m : ℝ)) +
                 ∑ m ∈ Finset.range K, 2 * armF6 R' (-(dArm6 * (m : ℝ)))) := by
      rw [hfull_int, ← hadd, mul_add, Finset.mul_sum, Finset.mul_sum]
      linarith [hpos_int, hneg_int]
    -- Compare the two `range K` sums with `∑_{k ∈ [-K, K]}`, noting `k = 0` appears twice (`2 armF6 R' 0 = 2 R'`)
    have hsplit_sum :
        (∑ m ∈ Finset.range K, 2 * armF6 R' (dArm6 * (m : ℝ))) +
        (∑ m ∈ Finset.range K, 2 * armF6 R' (-(dArm6 * (m : ℝ)))) ≤
        2 * R' + ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), 2 * armF6 R' (dArm6 * (k : ℝ)) := by
      have hK_pos : 1 ≤ K := by dsimp [K]; omega
      have hK_eq : K = (K - 1) + 1 := by omega
      have hneg_split : ∑ m ∈ Finset.range K, 2 * armF6 R' (-(dArm6 * (m : ℝ))) =
          2 * R' + ∑ m ∈ Finset.range (K - 1), 2 * armF6 R' (-(dArm6 * ((m + 1 : ℕ) : ℝ))) := by
        conv_lhs => rw [hK_eq, Finset.sum_range_succ']
        have h0 : 2 * armF6 R' (-(dArm6 * ((0 : ℕ) : ℝ))) = 2 * R' := by
          unfold armF6; simp [Real.sqrt_sq hR'pos.le]
        rw [h0]; ring
      rw [hneg_split]
      have hpos_eq : ∑ m ∈ Finset.range K, 2 * armF6 R' (dArm6 * (m : ℝ)) =
          ∑ k ∈ Finset.Icc (0 : ℤ) ((K : ℤ) - 1), 2 * armF6 R' (dArm6 * (k : ℝ)) := by
        refine Finset.sum_nbij' (fun m => (m : ℤ)) (fun k => k.toNat) ?_ ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro m _; simp
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro m _; simp
      have hneg_eq : ∑ m ∈ Finset.range (K - 1), 2 * armF6 R' (-(dArm6 * ((m + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.Icc (-((K : ℤ) - 1)) (-1 : ℤ), 2 * armF6 R' (dArm6 * (k : ℝ)) := by
        refine Finset.sum_nbij' (fun m => -((m + 1 : ℕ) : ℤ)) (fun k => ((-k) - 1).toNat) ?_ ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro m _; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro m _; push_cast; ring_nf
      have hdisj : Disjoint (Finset.Icc (-((K : ℤ) - 1)) (-1 : ℤ))
          (Finset.Icc (0 : ℤ) ((K : ℤ) - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      have hsub : Finset.Icc (-((K : ℤ) - 1)) (-1 : ℤ) ∪ Finset.Icc (0 : ℤ) ((K : ℤ) - 1) ⊆
          Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        intro k hk; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hk
        rw [Finset.mem_Icc]; omega
      have hle_sum :
          (∑ k ∈ Finset.Icc (-((K : ℤ) - 1)) (-1 : ℤ), 2 * armF6 R' (dArm6 * (k : ℝ))) +
          (∑ k ∈ Finset.Icc (0 : ℤ) ((K : ℤ) - 1), 2 * armF6 R' (dArm6 * (k : ℝ))) ≤
          ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), 2 * armF6 R' (dArm6 * (k : ℝ)) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold armF6; positivity)
      linarith
    have hmul : dArm6 * ((2 * Real.pi / Real.sqrt 3) * R' ^ 2 - 2 * R') ≤
        dArm6 * (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), 2 * armF6 R' (dArm6 * (k : ℝ))) := by
      have heq : dArm6 * ((2 * Real.pi / Real.sqrt 3) * R' ^ 2) = Real.pi * R' ^ 2 := by
        unfold dArm6
        have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        field_simp [hrt3]
      nlinarith [dArm6_pos]
    exact le_of_mul_le_mul_left hmul dArm6_pos
  -- 2) Count lattice points per column `k ∈ [-K, K]`
  have hcard_split :
      ((box.filter (fun kj => ‖latPt 0 kj.1 kj.2‖ ≤ R')).card : ℝ) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j => ‖latPt 0 k j‖ ≤ R')).card : ℝ) := by
    have hnat : (box.filter (fun kj => ‖latPt 0 kj.1 kj.2‖ ≤ R')).card =
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j => ‖latPt 0 k j‖ ≤ R')).card := by
      dsimp only [box]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hnat
  have hcol_ge : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      2 * armF6 R' (dArm6 * (k : ℝ)) - (if |dArm6 * (k : ℝ)| ≤ R' then (1 : ℝ) else 0) ≤
      (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j => ‖latPt 0 k j‖ ≤ R')).card : ℝ) := by
    intro k _
    by_cases hxk : |dArm6 * (k : ℝ)| ≤ R'
    · simp only [hxk, ↓reduceIte]
      set c : ℝ := -(k : ℝ) / 2
      set L : ℝ := armF6 R' (dArm6 * (k : ℝ))
      have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
      have hL_le : L ≤ R' := by
        have hsq : L ^ 2 ≤ R' ^ 2 := by rw [armF6_sq hxk]; nlinarith [sq_nonneg (dArm6 * (k : ℝ))]
        nlinarith
      set jLo : ℤ := ⌈c - L⌉
      set jHi : ℤ := ⌊c + L⌋
      by_cases hle : jLo ≤ jHi
      · have hsub : Finset.Icc jLo jHi ⊆
            (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j => ‖latPt 0 k j‖ ≤ R') := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hj_lo : c - L ≤ (j : ℝ) := (Int.ceil_le.1 hj.1)
          have hj_hi : (j : ℝ) ≤ c + L := (Int.le_floor.1 hj.2)
          have hjk_abs : |(j : ℝ) + (k : ℝ) / 2| ≤ L := by
            rw [abs_le]; dsimp only [c] at hj_lo hj_hi; constructor <;> linarith
          have hk_abs : |(k : ℝ)| ≤ 2 * R' := by
            rw [abs_mul, abs_of_pos dArm6_pos] at hxk; nlinarith [dArm6_gt, abs_nonneg (k : ℝ)]
          have hj_abs : |(j : ℝ)| ≤ 2 * R' := by
            rw [abs_le] at hjk_abs hk_abs ⊢; constructor <;> linarith
          have hK_ge2 : 2 * R' ≤ (K : ℝ) := by
            have := Nat.le_ceil (2 * R'); dsimp [K]; push_cast; linarith
          have hnorm : ‖latPt 0 k j‖ ≤ R' := by
            have hsq : ‖latPt 0 k j‖ ^ 2 ≤ R' ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [Real.norm_eq_abs, sq_abs, latPt_zero, latPt_one, PiLp.zero_apply, add_zero]
              have hL2 : L ^ 2 = R' ^ 2 - (dArm6 * (k : ℝ)) ^ 2 := armF6_sq hxk
              have h1 : ((j : ℝ) + (k : ℝ) / 2) ^ 2 ≤ L ^ 2 := by
                rw [← sq_abs]; nlinarith [abs_nonneg ((j : ℝ) + (k : ℝ) / 2)]
              linarith
            nlinarith [norm_nonneg (latPt 0 k j)]
          refine ⟨⟨?_, ?_⟩, hnorm⟩
          · have h1 : -((K : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith [(abs_le.1 hj_abs).1]
            exact_mod_cast h1
          · have h1 : (j : ℝ) ≤ ((K : ℤ) : ℝ) := by push_cast; linarith [(abs_le.1 hj_abs).2]
            exact_mod_cast h1
        have hcard_ge : ((Finset.Icc jLo jHi).card : ℝ) ≤
            (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j => ‖latPt 0 k j‖ ≤ R')).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hIcc_r : ((Finset.Icc jLo jHi).card : ℝ) = (jHi : ℝ) - (jLo : ℝ) + 1 := by
          have hz : ((Finset.Icc jLo jHi).card : ℤ) = jHi + 1 - jLo := by
            rw [Int.card_Icc]; omega
          have hr : ((Finset.Icc jLo jHi).card : ℝ) = ((jHi + 1 - jLo : ℤ) : ℝ) := by exact_mod_cast hz
          push_cast at hr; linarith
        have h1 : (jLo : ℝ) < c - L + 1 := Int.ceil_lt_add_one (c - L)
        have h2 : c + L - 1 < (jHi : ℝ) := Int.sub_one_lt_floor (c + L)
        linarith
      · -- `jHi < jLo`, so `2 * L < 1`, hence `2 * L - 1 < 0 ≤ card`!
        have hlt : (jHi : ℝ) + 1 ≤ (jLo : ℝ) := by exact_mod_cast (show jHi + 1 ≤ jLo by omega)
        have h1 : (jLo : ℝ) < c - L + 1 := Int.ceil_lt_add_one (c - L)
        have h2 : c + L - 1 < (jHi : ℝ) := Int.sub_one_lt_floor (c + L)
        have h2L : 2 * L - 1 < 0 := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j => ‖latPt 0 k j‖ ≤ R')).card]
    · simp only [hxk, ↓reduceIte, sub_zero]
      have hgt : R' < |dArm6 * (k : ℝ)| := lt_of_not_ge hxk
      have h0 : armF6 R' (dArm6 * (k : ℝ)) = 0 := by
        unfold armF6; refine Real.sqrt_eq_zero_of_nonpos ?_
        rw [← sq_abs (dArm6 * (k : ℝ))]; nlinarith [abs_nonneg (dArm6 * (k : ℝ))]
      rw [h0, mul_zero]
      exact Nat.cast_nonneg _
  have hactive_cols :
      (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), if |dArm6 * (k : ℝ)| ≤ R' then (1 : ℝ) else 0) ≤
      (2 / dArm6) * R' + 3 := by
    rw [Finset.sum_boole]
    set m0 : ℤ := ⌊R' / dArm6⌋
    have hsub : (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k : ℤ => |dArm6 * (k : ℝ)| ≤ R') ⊆
        Finset.Icc (-m0) m0 := by
      intro k hk
      have hxk := (Finset.mem_filter.1 hk).2
      rw [abs_mul, abs_of_pos dArm6_pos] at hxk
      have hle : |(k : ℝ)| ≤ R' / dArm6 := (le_div_iff₀ dArm6_pos).2 (by linarith)
      rw [Finset.mem_Icc]
      have h1 : k ≤ m0 := Int.le_floor.2 (abs_le.1 hle).2
      have h2 : -k ≤ m0 := Int.le_floor.2 (by push_cast; linarith [(abs_le.1 hle).1])
      exact ⟨by omega, h1⟩
    have hm0_nn : 0 ≤ m0 := Int.floor_nonneg.2 (div_nonneg hR'pos.le dArm6_pos.le)
    have hcard_le : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k : ℤ => |dArm6 * (k : ℝ)| ≤ R')).card ≤
        (Finset.Icc (-m0) m0).card := Finset.card_le_card hsub
    have hcard_Icc : ((Finset.Icc (-m0) m0).card : ℝ) = 2 * (m0 : ℝ) + 1 := by
      have hz : ((Finset.Icc (-m0) m0).card : ℤ) = 2 * m0 + 1 := by rw [Int.card_Icc]; omega
      have hr : ((Finset.Icc (-m0) m0).card : ℝ) = ((2 * m0 + 1 : ℤ) : ℝ) := by exact_mod_cast hz
      push_cast at hr; linarith
    have hm0_le : (m0 : ℝ) ≤ R' / dArm6 := Int.floor_le _
    have hc_r : (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k : ℤ => |dArm6 * (k : ℝ)| ≤ R')).card : ℝ) ≤
        ((Finset.Icc (-m0) m0).card : ℝ) := by exact_mod_cast hcard_le
    have h2div : 2 * (R' / dArm6) = (2 / dArm6) * R' := by ring
    linarith
  have hsum_all := Finset.sum_le_sum hcol_ge
  rw [Finset.sum_sub_distrib] at hsum_all
  rw [hcard_split]
  linarith

/-- Exact bijection between the disjoint union of `baseDisk6 R p` over `p : ZMod NGrid × ZMod NGrid`
and `A₂ ∩ B(0, NGrid * R)`. -/
private lemma sum_baseDisk6_card_ge {R : ℝ} (hR : 1000 ≤ R) :
    (2 * Real.pi / Real.sqrt 3) * ((NGrid : ℝ) * R) ^ 2 -
      (2 + 2 / dArm6) * ((NGrid : ℝ) * R) - 3 ≤
    ∑ p : ZMod NGrid × ZMod NGrid, ((baseDisk6 R p).card : ℝ) := by
  set R' : ℝ := (NGrid : ℝ) * R
  have hR' : 1000 ≤ R' := by
    have hN : (NGrid : ℝ) = 100000 := by norm_num [NGrid]
    dsimp [R']; nlinarith
  have hNpos : (0 : ℝ) < (NGrid : ℝ) := by norm_num [NGrid]
  have hNpos_nat : 0 < NGrid := by norm_num [NGrid]
  set K : ℕ := Nat.ceil (2 * R') + 10
  set box : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  set A2ball : Finset (ℤ × ℤ) := box.filter (fun kj => ‖latPt 0 kj.1 kj.2‖ ≤ R')
  have hball := card_a2_ball_ge hR'
  -- Map `A2ball` injectively into `Σ p, baseDisk6 R p` via Euclidean division by `NGrid`!
  let toSigma : ℤ × ℤ → (p : ZMod NGrid × ZMod NGrid) × Plane := fun kj =>
    let b : ZMod NGrid := ((kj.1 % (NGrid : ℤ)).toNat : ZMod NGrid)
    let a : ZMod NGrid := ((kj.2 % (NGrid : ℤ)).toNat : ZMod NGrid)
    let k : ℤ := kj.1 / (NGrid : ℤ)
    let j : ℤ := kj.2 / (NGrid : ℤ)
    ⟨(a, b), latPt (shiftVec (a, b)) k j⟩
  have hscale : ∀ kj : ℤ × ℤ,
      (NGrid : ℝ) • (toSigma kj).2 = latPt 0 kj.1 kj.2 := by
    intro ⟨K', J'⟩
    dsimp only [toSigma]
    have hN_z : (0 : ℤ) < (NGrid : ℤ) := by exact_mod_cast hNpos_nat
    have hK_mod_nn : 0 ≤ K' % (NGrid : ℤ) := Int.emod_nonneg K' hN_z.ne'
    have hK_mod_lt : K' % (NGrid : ℤ) < (NGrid : ℤ) := Int.emod_lt_of_pos K' hN_z
    have hJ_mod_nn : 0 ≤ J' % (NGrid : ℤ) := Int.emod_nonneg J' hN_z.ne'
    have hJ_mod_lt : J' % (NGrid : ℤ) < (NGrid : ℤ) := Int.emod_lt_of_pos J' hN_z
    have hb_val : (((K' % (NGrid : ℤ)).toNat : ZMod NGrid).val : ℤ) = K' % (NGrid : ℤ) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (K' % (NGrid : ℤ)).toNat < NGrid)]
      exact Int.toNat_of_nonneg hK_mod_nn
    have ha_val : (((J' % (NGrid : ℤ)).toNat : ZMod NGrid).val : ℤ) = J' % (NGrid : ℤ) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (J' % (NGrid : ℤ)).toNat < NGrid)]
      exact Int.toNat_of_nonneg hJ_mod_nn
    have hb_r : ((((K' % (NGrid : ℤ)).toNat : ZMod NGrid).val : ℕ) : ℝ) = ((K' % (NGrid : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hb_val
    have ha_r : ((((J' % (NGrid : ℤ)).toNat : ZMod NGrid).val : ℕ) : ℝ) = ((J' % (NGrid : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast ha_val
    have hdivK : (NGrid : ℝ) * ((K' / (NGrid : ℤ) : ℤ) : ℝ) + ((K' % (NGrid : ℤ) : ℤ) : ℝ) = (K' : ℝ) := by
      have : (NGrid : ℤ) * (K' / (NGrid : ℤ)) + K' % (NGrid : ℤ) = K' := Int.mul_ediv_add_emod K' (NGrid : ℤ)
      exact_mod_cast this
    have hdivJ : (NGrid : ℝ) * ((J' / (NGrid : ℤ) : ℤ) : ℝ) + ((J' % (NGrid : ℤ) : ℤ) : ℝ) = (J' : ℝ) := by
      have : (NGrid : ℤ) * (J' / (NGrid : ℤ)) + J' % (NGrid : ℤ) = J' := Int.mul_ediv_add_emod J' (NGrid : ℤ)
      exact_mod_cast this
    ext i; fin_cases i
    · change (NGrid : ℝ) * (latPt (shiftVec (((J' % (NGrid : ℤ)).toNat : ZMod NGrid),
        ((K' % (NGrid : ℤ)).toNat : ZMod NGrid))) (K' / (NGrid : ℤ)) (J' / (NGrid : ℤ))) 0 =
        (latPt 0 K' J') 0
      rw [latPt_zero, latPt_zero, shiftVec_zero, PiLp.zero_apply, add_zero, hb_r]
      field_simp [hNpos.ne']
      rw [← hdivK]
    · change (NGrid : ℝ) * (latPt (shiftVec (((J' % (NGrid : ℤ)).toNat : ZMod NGrid),
        ((K' % (NGrid : ℤ)).toNat : ZMod NGrid))) (K' / (NGrid : ℤ)) (J' / (NGrid : ℤ))) 1 =
        (latPt 0 K' J') 1
      rw [latPt_one, latPt_one, shiftVec_one, PiLp.zero_apply, add_zero, ha_r, hb_r]
      field_simp [hNpos.ne']
      rw [← hdivK, ← hdivJ]; ring
  have hfib : A2ball.card = ∑ p : ZMod NGrid × ZMod NGrid,
      (A2ball.filter (fun kj => (toSigma kj).1 = p)).card := by
    calc A2ball.card
        = ∑ _kj ∈ A2ball, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ kj ∈ A2ball, ∑ p : ZMod NGrid × ZMod NGrid,
            if (toSigma kj).1 = p then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun kj _ => ?_
          rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
      _ = ∑ p : ZMod NGrid × ZMod NGrid, ∑ kj ∈ A2ball,
            if (toSigma kj).1 = p then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ p : ZMod NGrid × ZMod NGrid,
            (A2ball.filter (fun kj => (toSigma kj).1 = p)).card := by
          refine Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
  have hcard_le : A2ball.card ≤ ∑ p : ZMod NGrid × ZMod NGrid, (baseDisk6 R p).card := by
    rw [hfib]
    refine Finset.sum_le_sum fun p _ => ?_
    have hinj_p : Set.InjOn (fun kj => (toSigma kj).2)
        ((A2ball.filter (fun kj => (toSigma kj).1 = p)) : Set (ℤ × ℤ)) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have hsc : latPt 0 x.1 x.2 = latPt 0 y.1 y.2 := by
        rw [← hscale x, ← hscale y, hxy]
      exact latPt_injective 0 hsc
    have hsub_p : (A2ball.filter (fun kj => (toSigma kj).1 = p)).image (fun kj => (toSigma kj).2) ⊆
        baseDisk6 R p := by
      rw [Finset.image_subset_iff]
      intro kj hkj
      have hkj' := Finset.mem_filter.1 hkj
      have hp_eq : (toSigma kj).1 = p := hkj'.2
      have hnorm' : ‖latPt 0 kj.1 kj.2‖ ≤ R' := (Finset.mem_filter.1 hkj'.1).2
      have hsc : (NGrid : ℝ) * ‖(toSigma kj).2‖ = ‖latPt 0 kj.1 kj.2‖ := by
        rw [← hscale kj, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
      have hnorm : ‖(toSigma kj).2‖ ≤ R := by
        apply le_of_mul_le_mul_left _ hNpos
        dsimp only [R'] at hnorm'; linarith
      have hmem : (toSigma kj).2 ∈ baseDisk6 R (toSigma kj).1 :=
        (mem_baseDisk6_iff hR (toSigma kj).1 (toSigma kj).2).2
          ⟨⟨kj.1 / (NGrid : ℤ), kj.2 / (NGrid : ℤ), rfl⟩, hnorm⟩
      rwa [hp_eq] at hmem
    calc (A2ball.filter (fun kj => (toSigma kj).1 = p)).card
        = ((A2ball.filter (fun kj => (toSigma kj).1 = p)).image (fun kj => (toSigma kj).2)).card :=
            (Finset.card_image_of_injOn hinj_p).symm
      _ ≤ (baseDisk6 R p).card := Finset.card_le_card hsub_p
  have hcard_r : (A2ball.card : ℝ) ≤ ∑ p : ZMod NGrid × ZMod NGrid, ((baseDisk6 R p).card : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hcard_le
  exact hball.trans hcard_r

/-! ### 8. 6-Sector Discrete `C₆` Shift Averaging & Main Theorems (`c_* ≥ 1 / 250`) -/

/-- Exact decomposition of `sectorAdded6` and `sectorCarved6` across the 5 bands and 2 signs,
summing `sum_halfBand_net_ge` over all 10 half-bands for fixed `b_idx`. -/
private lemma sum_sector_net_ge_for_b {R : ℝ} (hR : 200000 ≤ R) (b_idx : ZMod NGrid) :
    (NGrid : ℝ) * (2 * ((3 / 200 * R - 8) / (4 * dArm6) - 1) *
      (2 * (1508 / 10000 : ℝ) - 5 * (10 / (NGrid : ℝ)))) -
      60 - 12 * ((NGrid : ℝ) * (231 / 100 : ℝ) + 5) ≤
    ∑ a : ZMod NGrid, (((sectorAdded6 R (a, b_idx)).card : ℝ) -
      ((sectorCarved6 R (a, b_idx)).card : ℝ)) := by
  have hR1000 : 1000 ≤ R := by linarith
  have hcol_eq : ∀ a : ZMod NGrid, ∀ k : ℤ,
      armColX6 (shiftVec (a, b_idx)) k = armColX6 (shiftVec (0, b_idx)) k := by
    intro a k; unfold armColX6; rw [shiftVec_zero, shiftVec_zero]
  -- 1) Exact cardinality of `sectorAdded6 R (a, b_idx)` as sum over `i : Fin 5` and `sg ∈ {+1, -1}`
  have hadd_card : ∀ a : ZMod NGrid,
      ((sectorAdded6 R (a, b_idx)).card : ℝ) =
      ∑ i : Fin 5,
        ((∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 4 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
            1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
          ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ)) +
         (∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 4 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
            (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
          ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ))) := by
    intro a
    -- First show `sectorAdded6` is pairwise disjoint across `i : Fin 5` and across `k ∈ idxRange6 R`
    have hbi_i : (sectorAdded6 R (a, b_idx)).card =
        ∑ i : Fin 5, ((idxRange6 R).biUnion fun k => addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card := by
      unfold sectorAdded6
      refine Finset.card_biUnion fun i _ j _ hij => ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion] at hx1 hx2
      rcases hx1 with ⟨k1, _, h1⟩; rcases hx2 with ⟨k2, _, h2⟩
      have hP1 := mem_addedColBand_props hR1000 h1
      have hP2 := mem_addedColBand_props hR1000 h2
      exact bands5_disjoint (x := x 0) hij hR1000
        ⟨by linarith [hP1.2.2.2.1.1], by linarith [hP1.2.2.2.1.2]⟩
        ⟨by linarith [hP2.2.2.2.1.1], by linarith [hP2.2.2.2.1.2]⟩
    have hbi_k : ∀ i : Fin 5,
        ((idxRange6 R).biUnion fun k => addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card =
        ∑ k ∈ idxRange6 R, (addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card := by
      intro i
      refine Finset.card_biUnion fun k1 _ k2 _ hk12 => ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      -- If `k1 ≠ k2`, either `|k1 - k2| = 1` (impossible by `adj_col_exact`), or `|k1 - k2| ≥ 2` (`|x 0 - x_{k1}|, |x 0 - x_{k2}| ≤ 0.6` contradicts `|x_{k1} - x_{k2}| ≥ 1.73`)!
      have hP1 := mem_addedColBand_props hR1000 hx1
      have hP2 := mem_addedColBand_props hR1000 hx2
      by_cases h1 : |k2 - k1| = 1
      · have hadj := adj_col_exact hR1000 hP1.1 hP1.2.1 h1
        linarith [hadj.2.2, hP2.2.1]
      · have hge2 : (2 : ℤ) ≤ |k2 - k1| := by
          rcases abs_cases (k2 - k1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
        have hcol2 : 2 * dArm6 ≤ |armColX6 (shiftVec (a, b_idx)) k2 - armColX6 (shiftVec (a, b_idx)) k1| := by
          have he : armColX6 (shiftVec (a, b_idx)) k2 - armColX6 (shiftVec (a, b_idx)) k1 =
              dArm6 * ((k2 - k1 : ℤ) : ℝ) := by unfold armColX6; push_cast; ring
          rw [he, abs_mul, abs_of_pos dArm6_pos]
          have h2' : (2 : ℝ) ≤ |((k2 - k1 : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hge2
          nlinarith [dArm6_pos]
        have hnear : ∀ {k : ℤ}, x ∈ addedColBand (bands5 i) R (shiftVec (a, b_idx)) k →
            |x 0 - armColX6 (shiftVec (a, b_idx)) k| ≤ 6 / 10 := by
          intro k hxk
          unfold addedColBand at hxk; dsimp only at hxk
          split_ifs at hxk with hwin hdbl hlo
          · rw [Finset.mem_insert, Finset.mem_singleton] at hxk
            rcases hxk with rfl | rfl <;> simp only [Matrix.cons_val_zero]
            · have h1 : armColX6 (shiftVec (a, b_idx)) k - sgnPos (armColX6 (shiftVec (a, b_idx)) k) *
                  (1 / 2 + (bands5 i).s0) - armColX6 (shiftVec (a, b_idx)) k =
                  -(sgnPos (armColX6 (shiftVec (a, b_idx)) k) * (1 / 2 + (bands5 i).s0)) := by ring
              rw [h1, abs_neg, abs_mul]
              have hsg : |sgnPos (armColX6 (shiftVec (a, b_idx)) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
              rw [hsg, one_mul, abs_of_pos (by linarith [(bands5 i).hs0_pos])]; linarith [(bands5 i).hs0_lt]
            · have h1 : armColX6 (shiftVec (a, b_idx)) k + sgnPos (armColX6 (shiftVec (a, b_idx)) k) *
                  (1 / 2 - (bands5 i).s0) - armColX6 (shiftVec (a, b_idx)) k =
                  sgnPos (armColX6 (shiftVec (a, b_idx)) k) * (1 / 2 - (bands5 i).s0) := by ring
              rw [h1, abs_mul]
              have hsg : |sgnPos (armColX6 (shiftVec (a, b_idx)) k)| = 1 := by unfold sgnPos; split_ifs <;> norm_num
              rw [hsg, one_mul, abs_of_pos (by linarith [(bands5 i).hs0_lt])]; linarith [(bands5 i).hs0_pos]
          · rw [Finset.mem_singleton] at hxk; subst hxk; simp; norm_num
          · simp at hxk
          · simp at hxk
        have hn1 := hnear hx1; have hn2 := hnear hx2
        have htri := abs_add_le (armColX6 (shiftVec (a, b_idx)) k2 - x 0)
          (x 0 - armColX6 (shiftVec (a, b_idx)) k1)
        have heq : armColX6 (shiftVec (a, b_idx)) k2 - x 0 + (x 0 - armColX6 (shiftVec (a, b_idx)) k1) =
            armColX6 (shiftVec (a, b_idx)) k2 - armColX6 (shiftVec (a, b_idx)) k1 := by ring
        rw [heq, abs_sub_comm (armColX6 (shiftVec (a, b_idx)) k2) (x 0)] at htri
        linarith [dArm6_gt]
    rw [hbi_i]
    simp_rw [hbi_k]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum]
    set Spos := (idxRange6 R).filter (fun k =>
      (bands5 i).u0 * R + 4 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
      1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4)
    set Sneg := (idxRange6 R).filter (fun k =>
      (bands5 i).u0 * R + 4 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
      (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4)
    have hdisj_sn : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have hk1 := (Finset.mem_filter.1 h1).2; have hk2 := (Finset.mem_filter.1 h2).2
      nlinarith [(bands5 i).hu0_nn]
    rw [← Finset.sum_union hdisj_sn]
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro k hk hnot
    have hnot_win : ¬ ((bands5 i).u0 * R + 4 ≤ |armColX6 (shiftVec (a, b_idx)) k| ∧
        |armColX6 (shiftVec (a, b_idx)) k| ≤ (bands5 i).u1 * R - 4) := by
      intro hwin
      rw [hcol_eq a k] at hwin
      apply hnot
      rw [Finset.mem_union]
      rcases le_total 0 (armColX6 (shiftVec (0, b_idx)) k) with h0 | h0
      · left; rw [Finset.mem_filter]; refine ⟨hk, ?_⟩
        rw [abs_of_nonneg h0] at hwin; simpa using hwin
      · right; rw [Finset.mem_filter]; refine ⟨hk, ?_⟩
        rw [abs_of_nonpos h0] at hwin; simpa using hwin
    rw [addedColBand_card_eq]; simp [hnot_win]
  -- 2) Upper bound on `sectorCarved6 R (a, b_idx)` as sum over `i : Fin 5` and `sg ∈ {+1, -1}`
  have hcarv_card : ∀ a : ZMod NGrid,
      ((sectorCarved6 R (a, b_idx)).card : ℝ) ≤
      ∑ i : Fin 5,
        ((∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
            1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ))) +
         (∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
            (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ)))) := by
    intro a
    set U : Finset Plane :=
      (Finset.univ : Finset (Fin 5)).biUnion fun i =>
        (((idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
            1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2)) ∪
         ((idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
            (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2))).biUnion fun k =>
          (baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1
    have hsub : sectorCarved6 R (a, b_idx) ⊆ U := by
      intro q hq
      unfold sectorCarved6 at hq
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨hbase, i, hlo, hhi, hy⟩
      have hbase_ll := (mem_baseDisk6_iff hR1000 (a, b_idx) q).1 hbase
      rcases hbase_ll with ⟨⟨k, j, rfl⟩, hnorm⟩
      have hk_mem := (mem_idxRange6_of_latPt_norm_le hR1000 hnorm).1
      have hq0 : latPt (shiftVec (a, b_idx)) k j 0 = armColX6 (shiftVec (0, b_idx)) k := by
        rw [latPt_zero]; unfold armColX6; rw [shiftVec_zero, shiftVec_zero]
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter]
      refine ⟨i, k, ?_, hbase, hq0, hy⟩
      rw [hq0] at hlo hhi
      rcases le_total 0 (armColX6 (shiftVec (0, b_idx)) k) with h0 | h0
      · left; rw [abs_of_nonneg h0] at hlo hhi; exact ⟨hk_mem, by linarith, by linarith⟩
      · right; rw [abs_of_nonpos h0] at hlo hhi; exact ⟨hk_mem, by linarith, by linarith⟩
    have hcard_le : (sectorCarved6 R (a, b_idx)).card ≤
        ∑ i : Fin 5,
          ((∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
              1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
            ((baseDisk6 R (a, b_idx)).filter fun q =>
              q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card) +
           (∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
              (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
            ((baseDisk6 R (a, b_idx)).filter fun q =>
              q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card)) := by
      calc (sectorCarved6 R (a, b_idx)).card ≤ U.card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin 5, _ := Finset.card_biUnion_le
        _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdisj : Disjoint
              ((idxRange6 R).filter (fun k =>
                (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
                1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2))
              ((idxRange6 R).filter (fun k =>
                (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
                (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2)) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            have hk1 := (Finset.mem_filter.1 h1).2; have hk2 := (Finset.mem_filter.1 h2).2
            nlinarith [(bands5 i).hu0_nn]
          exact Finset.card_biUnion_le.trans (by rw [Finset.sum_union hdisj])
    have hr := (Nat.cast_le (α := ℝ)).2 hcard_le
    simpa [Nat.cast_sum, Nat.cast_add] using hr
  -- 3) Sum over `a : ZMod NGrid`, swap `∑ a` inside `∑ i` and `∑ k`, and apply `sum_halfBand_net_ge`!
  have hsum_swap :
      (∑ i : Fin 5,
        (((∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 4 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
              1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
            ∑ a : ZMod NGrid, ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ)) -
          (∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
              1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
            ∑ a : ZMod NGrid, ((((baseDisk6 R (a, b_idx)).filter fun q =>
              q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ)))) +
         ((∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 4 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
              (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
            ∑ a : ZMod NGrid, ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ)) -
          (∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
              (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
            ∑ a : ZMod NGrid, ((((baseDisk6 R (a, b_idx)).filter fun q =>
              q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ)))))) ≤
      ∑ a : ZMod NGrid, (((sectorAdded6 R (a, b_idx)).card : ℝ) -
        ((sectorCarved6 R (a, b_idx)).card : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [hadd_card]
    have hcarv_tot := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcarv_card a
    have hswap1 : ∑ a : ZMod NGrid, ∑ i : Fin 5,
        ((∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 4 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
            1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
          ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ)) +
         (∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 4 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
            (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
          ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ))) =
        ∑ i : Fin 5,
          ((∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 4 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
              1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
            ∑ a : ZMod NGrid, ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ)) +
           (∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 4 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
              (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 4),
            ∑ a : ZMod NGrid, ((addedColBand (bands5 i) R (shiftVec (a, b_idx)) k).card : ℝ))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib]
      exact congrArg₂ HAdd.hAdd Finset.sum_comm Finset.sum_comm
    have hswap2 : ∑ a : ZMod NGrid, ∑ i : Fin 5,
        ((∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
            1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ))) +
         (∑ k ∈ (idxRange6 R).filter (fun k =>
            (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
            (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
          ((((baseDisk6 R (a, b_idx)).filter fun q =>
            q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ)))) =
        ∑ i : Fin 5,
          ((∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 2 ≤ 1 * armColX6 (shiftVec (0, b_idx)) k ∧
              1 * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
            ∑ a : ZMod NGrid, ((((baseDisk6 R (a, b_idx)).filter fun q =>
              q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ))) +
           (∑ k ∈ (idxRange6 R).filter (fun k =>
              (bands5 i).u0 * R + 2 ≤ (-1) * armColX6 (shiftVec (0, b_idx)) k ∧
              (-1) * armColX6 (shiftVec (0, b_idx)) k ≤ (bands5 i).u1 * R - 2),
            ∑ a : ZMod NGrid, ((((baseDisk6 R (a, b_idx)).filter fun q =>
              q 0 = armColX6 (shiftVec (0, b_idx)) k ∧ armF6 R (q 0) - (bands5 i).hCut < q 1).card : ℝ)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib]
      exact congrArg₂ HAdd.hAdd Finset.sum_comm Finset.sum_comm
    rw [hswap1]
    rw [hswap2] at hcarv_tot
    refine le_trans ?_ (sub_le_sub_left hcarv_tot _)
    rw [← Finset.sum_sub_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  have hband_sum :
      ∑ i : Fin 5,
        (2 * ((NGrid : ℝ) * (((bands5 i).u1 - (bands5 i).u0) * R - 8) / (4 * dArm6) * 0 +
          (NGrid : ℝ) * ((((bands5 i).u1 - (bands5 i).u0) * R - 8) / (4 * dArm6) - 1) *
            (2 * (1 - (bands5 i).tDbl) - 10 / (NGrid : ℝ)) -
          3 * 2 - 6 * ((NGrid : ℝ) * (bands5 i).hCut + 1))) ≤
      ∑ a : ZMod NGrid, (((sectorAdded6 R (a, b_idx)).card : ℝ) -
        ((sectorCarved6 R (a, b_idx)).card : ℝ)) := by
    refine le_trans ?_ hsum_swap
    refine Finset.sum_le_sum fun i _ => ?_
    have hp := sum_halfBand_net_ge (b := bands5 i) hR b_idx 1 (Or.inl rfl)
    have hn := sum_halfBand_net_ge (b := bands5 i) hR b_idx (-1) (Or.inr rfl)
    linarith
  -- Evaluate the finite 5-band sum explicitly (`Fin.sum_univ_five`)!
  rw [Fin.sum_univ_five] at hband_sum
  simp only [bands5, band0, band1, band2, band3, band4] at hband_sum
  have hN_eq : (NGrid : ℝ) = 100000 := by norm_num [NGrid]
  have hwidth : ∀ (a b : ℝ), (3 / 200 : ℝ) * R - 8 = (b - a) * R - 8 → True := fun _ _ _ => trivial
  nlinarith [hband_sum, hN_eq, dArm6_pos]

/-- **6-Sector 5-Band Uphill-Shifted Armchair Packing Theorem (`R ≥ 200000`):**
For every radius `R ≥ 200000`, there exists a unit-separated finite planar point set `S ⊂ B(0, R)`
exceeding the Thue / `A₂`-averaging area benchmark `(2π / √3) R²` by at least `(146 / 10000) * R`
points (exceeding `(2π / √3) * (1 / 250) * R`). -/
theorem exists_sixSector_pack_gt_thue {R : ℝ} (hR : 200000 ≤ R) :
    ∃ S : Finset Plane, IsSeparated' 1 (S : Set Plane) ∧
      (∀ p ∈ S, ‖p‖ ≤ R) ∧
      (2 * Real.pi / Real.sqrt 3) * R ^ 2 + (146 / 10000 : ℝ) * R ≤ (S.card : ℝ) := by
  have hR1000 : 1000 ≤ R := by linarith
  have hN_eq : (NGrid : ℝ) = 100000 := by norm_num [NGrid]
  have hNpos : (0 : ℝ) < (NGrid : ℝ) := by rw [hN_eq]; norm_num
  -- Sum `((sixSectorPack R p).card : ℝ)` over `p : ZMod NGrid × ZMod NGrid`
  have hsum_eq :
      ∑ p : ZMod NGrid × ZMod NGrid, ((sixSectorPack R p).card : ℝ) =
      (∑ p : ZMod NGrid × ZMod NGrid, ((baseDisk6 R p).card : ℝ)) +
      6 * (∑ p : ZMod NGrid × ZMod NGrid,
        (((sectorAdded6 R p).card : ℝ) - ((sectorCarved6 R p).card : ℝ))) := by
    simp_rw [sixSectorPack_card_eq hR1000]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    have hrot_inv : ∀ r : Fin 6,
        ∑ p : ZMod NGrid × ZMod NGrid,
          (((sectorAdded6 R (phi60^[r.val] p)).card : ℝ) -
            ((sectorCarved6 R (phi60^[r.val] p)).card : ℝ)) =
        ∑ p : ZMod NGrid × ZMod NGrid,
          (((sectorAdded6 R p).card : ℝ) - ((sectorCarved6 R p).card : ℝ)) := by
      intro r
      let e : ZMod NGrid × ZMod NGrid ≃ ZMod NGrid × ZMod NGrid := phi60 ^ r.val
      have he_coe : (e : ZMod NGrid × ZMod NGrid → ZMod NGrid × ZMod NGrid) = phi60^[r.val] := by
        dsimp [e]; rfl
      rw [← he_coe]
      exact Equiv.sum_comp e (fun p => ((sectorAdded6 R p).card : ℝ) - ((sectorCarved6 R p).card : ℝ))
    simp_rw [hrot_inv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  -- Bound the sector sum by summing `sum_sector_net_ge_for_b` over `b_idx : ZMod NGrid`
  have hsec_sum :
      (NGrid : ℝ) *
        ((NGrid : ℝ) * (2 * ((3 / 200 * R - 8) / (4 * dArm6) - 1) *
          (2 * (1508 / 10000 : ℝ) - 5 * (10 / (NGrid : ℝ)))) -
          60 - 12 * ((NGrid : ℝ) * (231 / 100 : ℝ) + 5)) ≤
      ∑ p : ZMod NGrid × ZMod NGrid,
        (((sectorAdded6 R p).card : ℝ) - ((sectorCarved6 R p).card : ℝ)) := by
    rw [Fintype.sum_prod_type_right]
    calc _ = ∑ _b : ZMod NGrid,
            ((NGrid : ℝ) * (2 * ((3 / 200 * R - 8) / (4 * dArm6) - 1) *
              (2 * (1508 / 10000 : ℝ) - 5 * (10 / (NGrid : ℝ)))) -
              60 - 12 * ((NGrid : ℝ) * (231 / 100 : ℝ) + 5)) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => sum_sector_net_ge_for_b hR b
  have hbase_sum := sum_baseDisk6_card_ge hR1000
  -- Combine into `(NGrid : ℝ) ^ 2 * ((2π / √3) R^2 + (146 / 10000) R) ≤ ∑ p, (sixSectorPack R p).card`
  have havg_ge :
      (NGrid : ℝ) ^ 2 * ((2 * Real.pi / Real.sqrt 3) * R ^ 2 + (146 / 10000 : ℝ) * R) ≤
      ∑ p : ZMod NGrid × ZMod NGrid, ((sixSectorPack R p).card : ℝ) := by
    rw [hsum_eq]
    have hdiv_d : (3 / 200 * R - 8) / (4 * dArm6) ≥ (3 / 200 * R - 8) / (4 * (86603 / 100000 : ℝ)) := by
      have hnum : 0 ≤ 3 / 200 * R - 8 := by linarith
      exact div_le_div_of_nonneg_left hnum (mul_pos (by norm_num) dArm6_pos) (by linarith [dArm6_lt])
    have h2d : 2 / dArm6 ≤ 2 / (866025 / 1000000 : ℝ) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) dArm6_gt.le
    have hbase_expand : (2 * Real.pi / Real.sqrt 3) * ((NGrid : ℝ) * R) ^ 2 =
        (NGrid : ℝ) ^ 2 * ((2 * Real.pi / Real.sqrt 3) * R ^ 2) := by ring
    rw [hbase_expand] at hbase_sum
    have hgain_r : (146 / 10000 : ℝ) * (NGrid : ℝ) ^ 2 * R ≤
        6 * ((NGrid : ℝ) *
          ((NGrid : ℝ) * (2 * ((3 / 200 * R - 8) / (4 * dArm6) - 1) *
            (2 * (1508 / 10000 : ℝ) - 5 * (10 / (NGrid : ℝ)))) -
            60 - 12 * ((NGrid : ℝ) * (231 / 100 : ℝ) + 5))) -
        ((2 + 2 / dArm6) * ((NGrid : ℝ) * R) + 3) := by
      rw [hN_eq]
      have hdiv_d' : (375 / 86603 : ℝ) * R - 200000 / 86603 ≤ (3 / 200 * R - 8) / (4 * dArm6) := by
        calc (375 / 86603 : ℝ) * R - 200000 / 86603
            = (3 / 200 * R - 8) / (4 * (86603 / 100000 : ℝ)) := by ring
          _ ≤ (3 / 200 * R - 8) / (4 * dArm6) := hdiv_d
      have hterm2 : (2 + 2 / dArm6) * (100000 * R) ≤ 430941 * R := by
        calc (2 + 2 / dArm6) * (100000 * R)
            ≤ (2 + 2 / (866025 / 1000000 : ℝ)) * (100000 * R) :=
              mul_le_mul_of_nonneg_right (by linarith [h2d]) (by linarith)
          _ ≤ 430941 * R := by nlinarith [hR]
      linarith [hdiv_d', hterm2, hR]
    nlinarith [hbase_sum, hsec_sum, hgain_r]
  -- Discrete pigeonhole over `Finset.univ : Finset (ZMod NGrid × ZMod NGrid)`
  have hne : (Finset.univ : Finset (ZMod NGrid × ZMod NGrid)).Nonempty := Finset.univ_nonempty
  have hcard_univ : ((Finset.univ : Finset (ZMod NGrid × ZMod NGrid)).card : ℝ) = (NGrid : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hsum_const : ∑ _p : ZMod NGrid × ZMod NGrid,
      ((2 * Real.pi / Real.sqrt 3) * R ^ 2 + (146 / 10000 : ℝ) * R) ≤
      ∑ p : ZMod NGrid × ZMod NGrid, ((sixSectorPack R p).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_univ]
    exact havg_ge
  obtain ⟨p, _, hp_ge⟩ := Finset.exists_le_of_sum_le hne hsum_const
  exact ⟨sixSectorPack R p, sixSectorPack_isSeparated hR1000 p,
    fun x hx => sixSectorPack_norm_le hR1000 hx, hp_ge⟩

/-- **400× Boosted Uniform Asymptotic Second-Order Defect Lower Bound (`c_* ≥ 1 / 250`):**
For all sufficiently large `n`,
$$
  \frac{1}{250} \le \mathrm{secondOrderDefect}(n) := \sqrt{\frac{2\sqrt{3}}{\pi} n} - \mathrm{minDiam}(n).
$$
Improves `SecondOrderBounds.eventually_secondOrderDefect_ge` (`1 / 100000`) by a factor of `400`. -/
theorem eventually_secondOrderDefect_ge_inv_250 :
    ∀ᶠ n in Filter.atTop, (1 / 250 : ℝ) ≤ secondOrderDefect n := by
  rw [Filter.eventually_atTop]
  refine ⟨160000000000, fun n hn => ?_⟩
  have hn_r : (160000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set T : ℝ := Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))
  have hT_sq : T ^ 2 = (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hT_ge : (400002 : ℝ) ≤ T := by
    have h1 : (400002 : ℝ) ^ 2 ≤ (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by
      have hcoef : (11 / 10 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [sqrt3_gt6, hpi_lt]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))]
  set R : ℝ := T / 2 - 1 / 500
  have hR_ge : (200000 : ℝ) ≤ R := by dsimp [R]; linarith
  obtain ⟨S, hsep, hnorm, hcard_ge⟩ := exists_sixSector_pack_gt_thue hR_ge
  have hn_le_S : n ≤ S.card := by
    suffices hreal : (n : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hreal
    have hcoeff_eq : (2 * Real.pi / Real.sqrt 3) * (T / 2) ^ 2 = (n : ℝ) := by
      have h1 : (T / 2) ^ 2 = T ^ 2 / 4 := by ring
      rw [h1, hT_sq]; field_simp [Real.pi_pos.ne', hrt3_pos.ne']; ring
    have hcoeff_lt : 2 * Real.pi / Real.sqrt 3 < (3638 / 1000 : ℝ) := by
      rw [div_lt_iff₀ hrt3_pos]; linarith [hpi_lt, sqrt3_gt6]
    have hR2_diff : (2 * Real.pi / Real.sqrt 3) * R ^ 2 =
        (n : ℝ) - (2 * Real.pi / Real.sqrt 3) * (1 / 250) * (T / 2) +
          (2 * Real.pi / Real.sqrt 3) * (1 / 500) ^ 2 := by
      rw [← hcoeff_eq]; dsimp [R]; ring
    have hlin_ge : (2 * Real.pi / Real.sqrt 3) * (1 / 250) * (T / 2) ≤ (146 / 10000 : ℝ) * R := by
      dsimp [R]
      have h1 : (2 * Real.pi / Real.sqrt 3) * (1 / 250) < (1456 / 100000 : ℝ) := by linarith
      nlinarith [hT_ge]
    have hpos_sq : 0 ≤ (2 * Real.pi / Real.sqrt 3) * (1 / 500) ^ 2 := by positivity
    linarith
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hn_le_S
  have hAsep : IsSeparated' 1 (A : Set Plane) := hsep.mono (Finset.coe_subset.2 hAsub)
  have hAmem : A ∈ separatedSets n := ⟨hAcard, hAsep⟩
  have hAdiam : Metric.diam (A : Set Plane) ≤ 2 * R := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add (hnorm x (hAsub hx)) (hnorm y (hAsub hy))
      _ = 2 * R := by ring
  have hmin_le : minDiam n ≤ 2 * R := (minDiam_le_of_mem hAmem).trans hAdiam
  unfold secondOrderDefect
  dsimp [R, T] at hmin_le ⊢
  linarith

/-- **400× Boosted Unconditional Uniform `Ω(√n)` Off-Lattice Defect (`(3 / 500) * √n`):**
Combines `eventually_secondOrderDefect_ge_inv_250` with
`SharpOffLatticeAndStability.eventually_uniform_offLattice_ge_sqrt_of_defect_ge`: for all
sufficiently large `n` (uniformly across every unit-separated planar lattice including degenerate
`covolume = 0` bases, with zero `h n < ⊤` hypothesis), every `n`-point minimiser places at least
`(3 / 500) * √n` points outside every isometric copy of every unit-separated planar lattice. -/
theorem eventually_uniform_offLattice_ge_three_div_500_sqrt :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
      ∀ f : Plane ≃ᵢ Plane,
        (3 / 500 : ℝ) * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  have h := eventually_uniform_offLattice_ge_sqrt_of_defect_ge
    (δ := (1 / 250 : ℝ)) (by norm_num) eventually_secondOrderDefect_ge_inv_250
  filter_upwards [h] with n hn A hA v₁ v₂ hsep f
  have h1 := hn A hA v₁ v₂ hsep f
  have hconst : (3 / 2 : ℝ) * (1 / 250 : ℝ) = (3 / 500 : ℝ) := by norm_num
  rwa [hconst] at h1

end Erdos103

