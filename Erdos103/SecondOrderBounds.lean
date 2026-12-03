module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.Bridge
public import Erdos103.Lattice
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.HullDefectScaling
public import Erdos103.LatticeSecondOrder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Two-Sided Second-Order Diameter Defect Bounds & Unconditional Lattice Exclusion

Self-contained `sorry`-free Lean 4 formalization bracketing the second-order diameter defect
$$\mathrm{secondOrderDefect}(n) := \sqrt{\frac{2\sqrt{3}}{\pi} n} - \mathrm{minDiam}(n)$$
strictly away from $0$ and above by $1 + o(1)$, and deducing unconditional non-lattice structure
for all sufficiently large $n$-point diameter minimisers.

## Main Results & Scholarly Attribution
1. **Explicit Closed-Form Armchair Pocket-Doubling Lower Bound (`exists_armchair_pack_gt_thue`,
   `eventually_secondOrderDefect_ge`, `exists_pos_eventually_secondOrderDefect_ge`):**
   For every radius $R \ge 25000$, a completely closed-form period-4 (mod-4 doubling) armchair
   boundary modification of a shifted `A₂` disk produces a unit-separated finite set $S \subset B(0, R)$ with
   $$|S| \ge \frac{2\pi}{\sqrt{3}} R^2 + \frac{16}{100000\sqrt{3}} R,$$
   yielding
   $$\forall^{\infty} n,\quad \frac{1}{100000} \le \mathrm{secondOrderDefect}(n).$$
   *Attribution:* To our knowledge, an explicit uniform positive lower bound on the second-order
   defect $\sqrt{(2\sqrt{3}/\pi) n} - D(n)$ has not previously been stated. Thue / Fejes Tóth give
   the leading term, and Bondarenko–Hardin–Saff (2014, *Proc. Amer. Math. Soc.* 142(3),
   981–988) give $0 \le \mathrm{defect} \le 2$. The
   construction is an explicit non-lattice armchair boundary modification of `A₂`, in the spirit of
   Schürmann's rearrangements (2002, 2006).
2. **Unconditional All-Large-`n` Exclusion of All Planar Lattices
   (`eventually_not_isLatticeSubset_of_isMinimiser`, `eventually_not_isTriangularLatticeSubset_of_isMinimiser`):**
   Combining `eventually_secondOrderDefect_ge` with Cycle 16's universal lattice collapse
   `LatticeSecondOrder.not_lattice_minimiser_of_secondOrderDefect_ge` (plus a collinearity branch for
   degenerate `covolume = 0` bases), for **all** sufficiently large $n$ no $n$-point diameter
   minimiser is congruent to a subset of **any** unit-separated planar lattice $\Lambda$ (with **no**
   `h n < ⊤` hypothesis).
   *Attribution:* Non-lattice structure of minimal-diameter packings for large $n$ was proved by
   Achill Schürmann (*Discrete Comput. Geom.* 28 (2002), 389–403), answering a question of Erdős
   (see also Schürmann, *Doc. Math.* 11 (2006), 393–406). Here we give a self-contained
   machine-checked Lean 4 proof (covering every unit-separated planar lattice uniformly) via our
   quantitative defect floor and `LatticeSecondOrder`.
3. **General Upper Bounds on `secondOrderDefect n` (`secondOrderDefect_le_one_add_inv`,
   `secondOrderDefect_le_eleven_tenths`, `eventually_secondOrderDefect_lt_one_add`):**
   Combining `VoronoiPacking.card_le_voronoi_packing` with `HullDefectScaling`'s isodiametric area
   and perimeter bounds proves `secondOrderDefect n ≤ 1 + 1 / (16 * minDiam n)` for all `n ≥ 3`,
   `secondOrderDefect n ≤ 11 / 10` for all `n : ℕ`, and `∀ ε > 0, ∀ᶠ n, secondOrderDefect n < 1 + ε`.
   *Attribution:* This is a formal, weaker-constant (`limsup ≤ 1`) instance (cf. Bondarenko–Hardin–Saff
   2014, *Proc. Amer. Math. Soc.* 142(3), 981–988: `secondOrderDefect n ≤ 2`) of the classical
   Oler (1961) / Groemer (1960) / Folkman–Graham (1969) area–perimeter packing inequality, which
   together with the isodiametric and Barbier inequalities yields `limsup ≤ √3 / 2` (subsequently
   formalized in full in `Erdos103/SharpOler.lean`).
-/

open scoped BigOperators ENNReal Classical
open MeasureTheory Set Filter Erdos103.BezdekFodor8

@[expose] public section

namespace Erdos103

/-! ### 1. Numerical Constants & Pure-Algebraic Armchair Geometry -/

private noncomputable def dArm : ℝ := Real.sqrt 3 / 2
private noncomputable def hCut : ℝ := 505 / 1000
private noncomputable def tLo : ℝ := 509 / 1000
private noncomputable def tDbl : ℝ := 938 / 1000
private noncomputable def dxDbl : ℝ := 501 / 1000

private lemma int_abs_eq_one_of_ne_of_not_two {a b : ℤ} (hne : a ≠ b) (hnot : ¬ (2 ≤ |a - b|)) :
    |a - b| = 1 := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma int_parity_opp_of_abs_eq_one {a b : ℤ} (h : |a - b| = 1) :
    (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma int_not_both_mod4_of_abs_eq_two {a b : ℤ} (h : |a - b| = 2) :
    ¬ ((a % 4 = 0 ∨ a % 4 = 1) ∧ (b % 4 = 0 ∨ b % 4 = 1)) := by
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma int_abs_ge_three {a b : ℤ} (hne : a ≠ b) (h1 : |b - a| ≠ 1) (h2 : |b - a| ≠ 2) :
    3 ≤ |a - b| := by
  rcases abs_cases (b - a) with ⟨hba, _⟩ | ⟨hba, _⟩ <;>
    rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> omega

private lemma int_abs_ge_two {a b : ℤ} (hne : a ≠ b) (h1 : |b - a| ≠ 1) :
    2 ≤ |a - b| := by
  rcases abs_cases (b - a) with ⟨hba, _⟩ | ⟨hba, _⟩ <;>
    rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> omega

private lemma int_abs_comm (a b : ℤ) : |a - b| = |b - a| := abs_sub_comm a b

private lemma sqrt3_gt : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
  have h1 : ((173205 : ℝ) / 100000) ^ 2 < 3 := by norm_num
  have h2 : 0 ≤ (173205 : ℝ) / 100000 := by norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma sqrt3_lt : Real.sqrt 3 < (173206 : ℝ) / 100000 := by
  have h1 : (3 : ℝ) < ((173206 : ℝ) / 100000) ^ 2 := by norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma dArm_pos : 0 < dArm := by
  unfold dArm; positivity

private lemma dArm_sq : dArm ^ 2 = 3 / 4 := by
  unfold dArm
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma dArm_gt : (866025 : ℝ) / 1000000 < dArm := by
  unfold dArm; linarith [sqrt3_gt]

private lemma dArm_lt : dArm < (86603 : ℝ) / 100000 := by
  unfold dArm; linarith [sqrt3_lt]

private noncomputable def armF (R x : ℝ) : ℝ := Real.sqrt (R ^ 2 - x ^ 2)

private lemma armF_ge_of_abs_le {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R / 200) :
    (199 / 200 : ℝ) * R ≤ armF R x := by
  unfold armF
  have hx2 : x ^ 2 ≤ (R / 200) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hsub : ((199 / 200 : ℝ) * R) ^ 2 ≤ R ^ 2 - x ^ 2 := by nlinarith
  have hnn : 0 ≤ (199 / 200 : ℝ) * R := by positivity
  calc (199 / 200 : ℝ) * R
      = Real.sqrt (((199 / 200 : ℝ) * R) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (R ^ 2 - x ^ 2) := Real.sqrt_le_sqrt hsub

private lemma armF_lipschitz {R a b : ℝ} (hR : 0 < R)
    (ha : |a| ≤ R / 200) (hb : |b| ≤ R / 200) :
    |armF R a - armF R b| ≤ (1 / 199 : ℝ) * |a - b| := by
  have hfa : (199 / 200 : ℝ) * R ≤ armF R a := armF_ge_of_abs_le hR ha
  have hfb : (199 / 200 : ℝ) * R ≤ armF R b := armF_ge_of_abs_le hR hb
  have hsum_pos : 0 < armF R a + armF R b := by linarith
  have hfa2 : armF R a ^ 2 = R ^ 2 - a ^ 2 := by
    unfold armF
    refine Real.sq_sqrt ?_
    nlinarith [sq_abs a, abs_nonneg a]
  have hfb2 : armF R b ^ 2 = R ^ 2 - b ^ 2 := by
    unfold armF
    refine Real.sq_sqrt ?_
    nlinarith [sq_abs b, abs_nonneg b]
  have hdiff : (armF R a - armF R b) * (armF R a + armF R b) = (b - a) * (b + a) := by
    nlinarith
  have habs_mul : |armF R a - armF R b| * (armF R a + armF R b) = |a - b| * |a + b| := by
    have h1 := congrArg abs hdiff
    rw [abs_mul, abs_mul, abs_of_pos hsum_pos, abs_sub_comm b a, add_comm b a] at h1
    exact h1
  have hab_le : |a + b| ≤ R / 100 := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ R / 200 + R / 200 := add_le_add ha hb
      _ = R / 100 := by ring
  have hsum_ge : (199 / 100 : ℝ) * R ≤ armF R a + armF R b := by linarith
  have hprod_le : |a - b| * |a + b| ≤ (1 / 199 : ℝ) * |a - b| * (armF R a + armF R b) := by
    calc |a - b| * |a + b|
        ≤ |a - b| * (R / 100) := mul_le_mul_of_nonneg_left hab_le (abs_nonneg _)
      _ = (1 / 199 : ℝ) * |a - b| * ((199 / 100 : ℝ) * R) := by ring
      _ ≤ (1 / 199 : ℝ) * |a - b| * (armF R a + armF R b) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  rw [← habs_mul] at hprod_le
  exact le_of_mul_le_mul_right hprod_le hsum_pos

private noncomputable def armColX (s_x : ℝ) (k : ℤ) : ℝ := dArm * (k : ℝ) + s_x

private noncomputable def armParity (k : ℤ) : ℝ := ((k % 2 : ℤ) : ℝ) / 2

private lemma armParity_eq_zero_or_half (k : ℤ) : armParity k = 0 ∨ armParity k = 1 / 2 := by
  unfold armParity
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left; simp [h]
  · right; simp [h]

private lemma armParity_bounds (k : ℤ) : 0 ≤ armParity k ∧ armParity k ≤ 1 / 2 := by
  rcases armParity_eq_zero_or_half k with h | h <;> constructor <;> linarith

private noncomputable def armPt (s_x s_y : ℝ) (k j : ℤ) : Plane :=
  !₂[armColX s_x k, (j : ℝ) + armParity k + s_y]

private lemma armPt_injective (s_x s_y : ℝ) :
    Function.Injective (fun p : ℤ × ℤ => armPt s_x s_y p.1 p.2) := by
  intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hx := congrArg (fun v : Plane => v 0) h
  have hy := congrArg (fun v : Plane => v 1) h
  simp only [armPt, armColX, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hk_real : (k₁ : ℝ) = (k₂ : ℝ) := by
    have hd := dArm_pos.ne'
    have hmul : dArm * (k₁ : ℝ) = dArm * (k₂ : ℝ) := by linarith
    exact mul_left_cancel₀ hd hmul
  have hk : k₁ = k₂ := by exact_mod_cast hk_real
  subst hk
  have hj_real : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
  have hj : j₁ = j₂ := by exact_mod_cast hj_real
  exact Prod.ext rfl hj

private lemma armPt_dist_ge_one (s_x s_y : ℝ) {k₁ j₁ k₂ j₂ : ℤ}
    (hne : (k₁, j₁) ≠ (k₂, j₂)) :
    (1 : ℝ) ≤ dist (armPt s_x s_y k₁ j₁) (armPt s_x s_y k₂ j₂) := by
  have hsq : (1 : ℝ) ≤ dist (armPt s_x s_y k₁ j₁) (armPt s_x s_y k₂ j₂) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [armPt, armColX, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    by_cases hk : k₁ = k₂
    · subst hk
      have hjne : j₁ ≠ j₂ := fun h => hne (Prod.ext rfl h)
      have hdiff : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |j₁ - j₂| := Int.one_le_abs (sub_ne_zero.2 hjne)
        have h2 : (1 : ℝ) ≤ ((|j₁ - j₂| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs, Int.cast_sub] using h2
      have hsq_y : (1 : ℝ) ≤ ((j₁ : ℝ) + armParity k₁ + s_y - ((j₂ : ℝ) + armParity k₁ + s_y)) ^ 2 := by
        have : (j₁ : ℝ) + armParity k₁ + s_y - ((j₂ : ℝ) + armParity k₁ + s_y) = (j₁ : ℝ) - (j₂ : ℝ) := by ring
        rw [this, ← sq_abs]
        nlinarith [abs_nonneg ((j₁ : ℝ) - (j₂ : ℝ))]
      rw [sq_abs, sq_abs]
      nlinarith [sq_nonneg (dArm * (k₁ : ℝ) + s_x - (dArm * (k₁ : ℝ) + s_x))]
    · by_cases hk2 : 2 ≤ |k₁ - k₂|
      · have hdx : (2 : ℝ) * dArm ≤ |dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x)| := by
          have h1 : (2 : ℝ) ≤ ((|k₁ - k₂| : ℤ) : ℝ) := by exact_mod_cast hk2
          have h2 : (2 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by simpa [Int.cast_abs, Int.cast_sub] using h1
          have h3 : dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x) = dArm * ((k₁ : ℝ) - (k₂ : ℝ)) := by ring
          rw [h3, abs_mul, abs_of_pos dArm_pos]
          nlinarith [dArm_pos]
        have hdx2 : (3 : ℝ) ≤ (dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x)) ^ 2 := by
          rw [← sq_abs]
          nlinarith [dArm_sq, dArm_pos]
        rw [sq_abs, sq_abs]
        nlinarith [sq_nonneg ((j₁ : ℝ) + armParity k₁ + s_y - ((j₂ : ℝ) + armParity k₂ + s_y))]
      · have habs1 : |k₁ - k₂| = 1 := int_abs_eq_one_of_ne_of_not_two hk hk2
        have hdx_eq : (dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x)) ^ 2 = 3 / 4 := by
          have h1 : (k₁ - k₂) ^ 2 = 1 := by
            have := sq_abs (k₁ - k₂)
            rw [habs1] at this; linarith
          have h1r : ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 = 1 := by exact_mod_cast h1
          calc (dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x)) ^ 2
              = dArm ^ 2 * ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 := by ring
            _ = 3 / 4 := by rw [dArm_sq, h1r]; ring
        have hpar : armParity k₁ - armParity k₂ = 1 / 2 ∨ armParity k₁ - armParity k₂ = -(1 / 2) := by
          unfold armParity
          have hm : (k₁ % 2 = 0 ∧ k₂ % 2 = 1) ∨ (k₁ % 2 = 1 ∧ k₂ % 2 = 0) :=
            int_parity_opp_of_abs_eq_one habs1
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; simp [h1, h2]
          · left; simp [h1, h2]
        have hdy_ge : (1 / 2 : ℝ) ≤ |((j₁ : ℝ) + armParity k₁ + s_y) - ((j₂ : ℝ) + armParity k₂ + s_y)| := by
          have hrew : ((j₁ : ℝ) + armParity k₁ + s_y) - ((j₂ : ℝ) + armParity k₂ + s_y) =
              ((j₁ - j₂ : ℤ) : ℝ) + (armParity k₁ - armParity k₂) := by push_cast; ring
          rw [hrew]
          rcases hpar with hp | hp <;> rw [hp]
          · have h2z : (1 : ℤ) ≤ |2 * (j₁ - j₂) + 1| := by
              refine Int.one_le_abs ?_; omega
            have h2r : (1 : ℝ) ≤ |2 * ((j₁ - j₂ : ℤ) : ℝ) + 1| := by
              have : (1 : ℝ) ≤ ((|2 * (j₁ - j₂) + 1| : ℤ) : ℝ) := by exact_mod_cast h2z
              simpa [Int.cast_abs] using this
            have heq : 2 * (((j₁ - j₂ : ℤ) : ℝ) + 1 / 2) = 2 * ((j₁ - j₂ : ℤ) : ℝ) + 1 := by ring
            rw [← heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2r
            linarith
          · have h2z : (1 : ℤ) ≤ |2 * (j₁ - j₂) - 1| := by
              refine Int.one_le_abs ?_; omega
            have h2r : (1 : ℝ) ≤ |2 * ((j₁ - j₂ : ℤ) : ℝ) - 1| := by
              have : (1 : ℝ) ≤ ((|2 * (j₁ - j₂) - 1| : ℤ) : ℝ) := by exact_mod_cast h2z
              simpa [Int.cast_abs] using this
            have heq : 2 * (((j₁ - j₂ : ℤ) : ℝ) + -(1 / 2)) = 2 * ((j₁ - j₂ : ℤ) : ℝ) - 1 := by ring
            rw [← heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2r
            linarith
        have hdy2 : (1 / 4 : ℝ) ≤ (((j₁ : ℝ) + armParity k₁ + s_y) - ((j₂ : ℝ) + armParity k₂ + s_y)) ^ 2 := by
          rw [← sq_abs]; nlinarith
        rw [sq_abs, sq_abs]
        linarith
  nlinarith [dist_nonneg (x := armPt s_x s_y k₁ j₁) (y := armPt s_x s_y k₂ j₂)]

private noncomputable def armTopIdx (R s_x s_y : ℝ) (k : ℤ) : ℤ :=
  ⌊armF R (armColX s_x k) - hCut - armParity k - s_y⌋

private noncomputable def armTopY (R s_x s_y : ℝ) (k : ℤ) : ℝ :=
  (armTopIdx R s_x s_y k : ℝ) + armParity k + s_y

private noncomputable def armRecess (R s_x s_y : ℝ) (k : ℤ) : ℝ :=
  (armF R (armColX s_x k) - hCut) - armTopY R s_x s_y k

private lemma armRecess_bounds (R s_x s_y : ℝ) (k : ℤ) :
    0 ≤ armRecess R s_x s_y k ∧ armRecess R s_x s_y k < 1 := by
  unfold armRecess armTopY armTopIdx
  set β : ℝ := armF R (armColX s_x k) - hCut - armParity k - s_y
  have h1 : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
  have h2 : β < (⌊β⌋ : ℝ) + 1 := Int.lt_floor_add_one β
  constructor <;> linarith

/-- Key adjacent-column identity: when `t_k ≥ tLo` on an active column `|x_k| ≤ R/200 - 1`,
an adjacent column `k' = k ± 1` has exact top surviving height `armTopY k + 1/2` and recess
depth strictly in `(0, tLo)` (blocking any adjacent-column placement with zero wrap-around). -/
private lemma armTopY_and_armRecess_adj {R s_x s_y : ℝ} {k k' : ℤ}
    (hR : 1000 ≤ R) (hk_act : |armColX s_x k| ≤ R / 200 - 1)
    (hadj : |k' - k| = 1) (htk : tLo ≤ armRecess R s_x s_y k) :
    |armColX s_x k'| ≤ R / 200 ∧
    armTopY R s_x s_y k' = armTopY R s_x s_y k + 1 / 2 ∧
    0 < armRecess R s_x s_y k' ∧
    armRecess R s_x s_y k' < tLo := by
  have hRpos : 0 < R := by linarith
  have hdx_abs : |armColX s_x k' - armColX s_x k| = dArm := by
    unfold armColX
    have h1 : dArm * (k' : ℝ) + s_x - (dArm * (k : ℝ) + s_x) = dArm * ((k' - k : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, abs_mul, abs_of_pos dArm_pos]
    have h2 : |((k' - k : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, hadj]; simp
    rw [h2, mul_one]
  have hk_cap : |armColX s_x k| ≤ R / 200 := by linarith
  have hk'_cap : |armColX s_x k'| ≤ R / 200 := by
    have htri : |armColX s_x k'| ≤ |armColX s_x k| + |armColX s_x k' - armColX s_x k| := by
      have := abs_add_le (armColX s_x k) (armColX s_x k' - armColX s_x k)
      simpa using this
    linarith [dArm_lt]
  have hlip : |armF R (armColX s_x k') - armF R (armColX s_x k)| ≤ (1 / 199 : ℝ) * dArm := by
    rw [← hdx_abs]
    exact armF_lipschitz hRpos hk'_cap hk_cap
  have hlip_num : |armF R (armColX s_x k') - armF R (armColX s_x k)| < 436 / 100000 := by
    linarith [dArm_lt]
  have htk_lt1 : armRecess R s_x s_y k < 1 := (armRecess_bounds R s_x s_y k).2
  set δ : ℝ := armF R (armColX s_x k') - armF R (armColX s_x k)
  have hδ_lo : -(436 / 100000 : ℝ) < δ := (abs_lt.1 hlip_num).1
  have hδ_hi : δ < 436 / 100000 := (abs_lt.1 hlip_num).2
  have hΔ_lo : 0 < armRecess R s_x s_y k - 1 / 2 + δ := by
    unfold tLo at htk; linarith
  have hΔ_hi : armRecess R s_x s_y k - 1 / 2 + δ < tLo := by
    unfold tLo; linarith
  have hΔ_lt1 : armRecess R s_x s_y k - 1 / 2 + δ < 1 := by
    unfold tLo at hΔ_hi; linarith
  -- Compute `armTopIdx R s_x s_y k'` directly from opposite parity of `k` and `k'`
  have hpar_opp : (k % 2 = 0 ∧ k' % 2 = 1) ∨ (k % 2 = 1 ∧ k' % 2 = 0) :=
    int_parity_opp_of_abs_eq_one (by rw [int_abs_comm]; exact hadj)
  have htop_eq : armTopY R s_x s_y k' = armTopY R s_x s_y k + 1 / 2 := by
    rcases hpar_opp with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hp0 : armParity k = 0 := by unfold armParity; simp [h0]
      have hp1 : armParity k' = 1 / 2 := by unfold armParity; simp [h1]
      have hidx : armTopIdx R s_x s_y k' = armTopIdx R s_x s_y k := by
        change ⌊armF R (armColX s_x k') - hCut - armParity k' - s_y⌋ = armTopIdx R s_x s_y k
        rw [Int.floor_eq_iff]
        have hβ : armF R (armColX s_x k') - hCut - armParity k' - s_y =
            (armTopIdx R s_x s_y k : ℝ) + (armRecess R s_x s_y k - 1 / 2 + δ) := by
          unfold armRecess armTopY; rw [hp0, hp1]; dsimp only [δ]; ring
        rw [hβ]
        exact ⟨by linarith [hΔ_lo], by linarith [hΔ_lt1]⟩
      unfold armTopY; rw [hidx, hp0, hp1]; ring
    · have hp1 : armParity k = 1 / 2 := by unfold armParity; simp [h1]
      have hp0 : armParity k' = 0 := by unfold armParity; simp [h0]
      have hidx : armTopIdx R s_x s_y k' = armTopIdx R s_x s_y k + 1 := by
        change ⌊armF R (armColX s_x k') - hCut - armParity k' - s_y⌋ = armTopIdx R s_x s_y k + 1
        rw [Int.floor_eq_iff]
        have hβ : armF R (armColX s_x k') - hCut - armParity k' - s_y =
            ((armTopIdx R s_x s_y k + 1 : ℤ) : ℝ) + (armRecess R s_x s_y k - 1 / 2 + δ) := by
          unfold armRecess armTopY; rw [hp0, hp1]; push_cast; dsimp only [δ]; ring
        rw [hβ]
        exact ⟨by linarith [hΔ_lo], by linarith [hΔ_lt1]⟩
      unfold armTopY; rw [hidx, hp0, hp1]; push_cast; ring
  have hrec_eq : armRecess R s_x s_y k' = armRecess R s_x s_y k - 1 / 2 + δ := by
    unfold armRecess; rw [htop_eq]; dsimp only [δ]; ring
  exact ⟨hk'_cap, htop_eq, by rw [hrec_eq]; exact hΔ_lo, by rw [hrec_eq]; exact hΔ_hi⟩

/-! ### 2. Explicit `Finset Plane` Construction & Complete Separation Proof -/

private noncomputable def armKbox (R : ℝ) : ℕ := Nat.ceil (2 * R) + 5

private noncomputable def armColRange (R : ℝ) : Finset ℤ :=
  Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)

private lemma mem_armColRange_of_colX_le {R s_x : ℝ} {k : ℤ}
    (hR : 1000 ≤ R) (hsx0 : 0 ≤ s_x) (hsx1 : s_x < dArm) (hx : |armColX s_x k| ≤ R) :
    k ∈ armColRange R := by
  unfold armColRange armKbox
  rw [Finset.mem_Icc]
  have hkd : dArm * |(k : ℝ)| ≤ R + dArm := by
    unfold armColX at hx
    have h1 : |dArm * (k : ℝ)| ≤ |dArm * (k : ℝ) + s_x| + |s_x| := by
      have := abs_add_le (dArm * (k : ℝ) + s_x) (-s_x)
      simpa using this
    rw [abs_mul, abs_of_pos dArm_pos, abs_of_nonneg hsx0] at h1
    linarith
  have hk_abs : |(k : ℝ)| ≤ 2 * R + 2 := by
    have hd : (1 / 2 : ℝ) < dArm := by linarith [dArm_gt]
    nlinarith [abs_nonneg (k : ℝ), dArm_lt]
  have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
  have hlo : -((Nat.ceil (2 * R) + 5 : ℕ) : ℝ) ≤ (k : ℝ) := by
    have := (abs_le.1 hk_abs).1; push_cast; linarith
  have hhi : (k : ℝ) ≤ ((Nat.ceil (2 * R) + 5 : ℕ) : ℝ) := by
    have := (abs_le.1 hk_abs).2; push_cast; linarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma mem_armColRange_of_y_le {R s_y : ℝ} {k j : ℤ}
    (hR : 1000 ≤ R) (hsy0 : 0 ≤ s_y) (hsy1 : s_y < 1)
    (hy : |(j : ℝ) + armParity k + s_y| ≤ R) :
    j ∈ armColRange R := by
  unfold armColRange armKbox
  rw [Finset.mem_Icc]
  have hp := armParity_bounds k
  have hj_lo : -(R + 2) ≤ (j : ℝ) := by
    have := (abs_le.1 hy).1; linarith
  have hj_hi : (j : ℝ) ≤ R + 2 := by
    have := (abs_le.1 hy).2; linarith
  have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
  have hlo : -((Nat.ceil (2 * R) + 5 : ℕ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
  have hhi : (j : ℝ) ≤ ((Nat.ceil (2 * R) + 5 : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private noncomputable def baseIdxForCol (R s_x s_y : ℝ) (k : ℤ) : Finset ℤ :=
  (armColRange R).filter (fun j => ‖armPt s_x s_y k j‖ ≤ R)

private noncomputable def removedIdxForCol (R s_x s_y : ℝ) (k : ℤ) : Finset ℤ :=
  (baseIdxForCol R s_x s_y k).filter (fun j =>
    |armColX s_x k| ≤ R / 200 ∧ armF R (armColX s_x k) - hCut < (j : ℝ) + armParity k + s_y)

private noncomputable def coreIdxForCol (R s_x s_y : ℝ) (k : ℤ) : Finset ℤ :=
  baseIdxForCol R s_x s_y k \ removedIdxForCol R s_x s_y k

private noncomputable def basePts (R s_x s_y : ℝ) : Finset Plane :=
  (armColRange R).biUnion fun k => (baseIdxForCol R s_x s_y k).image (armPt s_x s_y k)

private noncomputable def removedPts (R s_x s_y : ℝ) : Finset Plane :=
  (armColRange R).biUnion fun k => (removedIdxForCol R s_x s_y k).image (armPt s_x s_y k)

private noncomputable def corePts (R s_x s_y : ℝ) : Finset Plane :=
  (armColRange R).biUnion fun k => (coreIdxForCol R s_x s_y k).image (armPt s_x s_y k)

private noncomputable def addedForCol (R s_x s_y : ℝ) (k : ℤ) : Finset Plane :=
  if |armColX s_x k| ≤ R / 200 - 1 then
    if tDbl ≤ armRecess R s_x s_y k ∧ (k % 4 = 0 ∨ k % 4 = 1) then
      {!₂[armColX s_x k - dxDbl, armF R (armColX s_x k - dxDbl)],
       !₂[armColX s_x k + dxDbl, armF R (armColX s_x k + dxDbl)]}
    else if tLo ≤ armRecess R s_x s_y k then
      {!₂[armColX s_x k, armF R (armColX s_x k)]}
    else ∅
  else ∅

private noncomputable def addedPts (R s_x s_y : ℝ) : Finset Plane :=
  (armColRange R).biUnion (addedForCol R s_x s_y)

private noncomputable def armchairPack (R s_x s_y : ℝ) : Finset Plane :=
  corePts R s_x s_y ∪ addedPts R s_x s_y

private lemma norm_plane_eq_of_armF {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    ‖(!₂[x, armF R x] : Plane)‖ = R := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hsq : ‖(!₂[x, armF R x] : Plane)‖ ^ 2 = R ^ 2 := by
    rw [norm_sq_plane_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, armF]
    rw [Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (!₂[x, armF R x] : Plane)]

private lemma addedForCol_mem_spec {R s_x s_y : ℝ} {k : ℤ} {p : Plane}
    (hp : p ∈ addedForCol R s_x s_y k) :
    |armColX s_x k| ≤ R / 200 - 1 ∧ tLo ≤ armRecess R s_x s_y k ∧
    ((tDbl ≤ armRecess R s_x s_y k ∧ (k % 4 = 0 ∨ k % 4 = 1) ∧
      (p = !₂[armColX s_x k - dxDbl, armF R (armColX s_x k - dxDbl)] ∨
       p = !₂[armColX s_x k + dxDbl, armF R (armColX s_x k + dxDbl)])) ∨
     (¬ (tDbl ≤ armRecess R s_x s_y k ∧ (k % 4 = 0 ∨ k % 4 = 1)) ∧
      p = !₂[armColX s_x k, armF R (armColX s_x k)])) := by
  unfold addedForCol at hp
  split_ifs at hp with hact hdbl hlo
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hlo' : tLo ≤ armRecess R s_x s_y k := by
      unfold tLo tDbl at *; linarith [hdbl.1]
    exact ⟨hact, hlo', Or.inl ⟨hdbl.1, hdbl.2, hp⟩⟩
  · simp only [Finset.mem_singleton] at hp
    exact ⟨hact, hlo, Or.inr ⟨hdbl, hp⟩⟩
  · simp at hp
  · simp at hp

private lemma armchairPack_norm_le {R s_x s_y : ℝ} (hR : 1000 ≤ R) {p : Plane}
    (hp : p ∈ armchairPack R s_x s_y) : ‖p‖ ≤ R := by
  rw [armchairPack, Finset.mem_union] at hp
  rcases hp with hcore | hadd
  · rw [corePts, Finset.mem_biUnion] at hcore
    rcases hcore with ⟨k, _, hkj⟩
    rw [Finset.mem_image] at hkj
    rcases hkj with ⟨j, hj, rfl⟩
    have hbase := (Finset.mem_sdiff.1 hj).1
    exact (Finset.mem_filter.1 hbase).2
  · rw [addedPts, Finset.mem_biUnion] at hadd
    rcases hadd with ⟨k, _, hkp⟩
    obtain ⟨hact, _, hcases⟩ := addedForCol_mem_spec hkp
    rcases hcases with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
    · have hle : |armColX s_x k - dxDbl| ≤ R := by
        have h1 : |armColX s_x k - dxDbl| ≤ |armColX s_x k| + |dxDbl| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (armColX s_x k) (-dxDbl)
        have hd : |dxDbl| = 501 / 1000 := by unfold dxDbl; norm_num
        linarith
      exact (norm_plane_eq_of_armF (by linarith) hle).le
    · have hle : |armColX s_x k + dxDbl| ≤ R := by
        have h1 : |armColX s_x k + dxDbl| ≤ |armColX s_x k| + |dxDbl| := abs_add_le _ _
        have hd : |dxDbl| = 501 / 1000 := by unfold dxDbl; norm_num
        linarith
      exact (norm_plane_eq_of_armF (by linarith) hle).le
    · have hle : |armColX s_x k| ≤ R := by linarith
      exact (norm_plane_eq_of_armF (by linarith) hle).le

private lemma dist_ge_one_of_x_diff_ge_one {p q : Plane} (h : (1 : ℝ) ≤ |p 0 - q 0|) :
    (1 : ℝ) ≤ dist p q := by
  have hsq : (1 : ℝ) ≤ dist p q ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq]
    rw [sq_abs]
    nlinarith [sq_abs (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- Separation between any added point and any core point (`R ≥ 1000`). -/
private lemma dist_added_core_ge_one {R s_x s_y : ℝ} (hR : 1000 ≤ R)
    {k j m : ℤ} {p : Plane}
    (hp : p ∈ addedForCol R s_x s_y k)
    (hm : m ∈ coreIdxForCol R s_x s_y j) :
    (1 : ℝ) ≤ dist p (armPt s_x s_y j m) := by
  obtain ⟨hact, htk_lo, hcases⟩ := addedForCol_mem_spec hp
  have hRpos : 0 < R := by linarith
  have hk_cap : |armColX s_x k| ≤ R / 200 := by linarith
  have hxm_cap : |armColX s_x k - dxDbl| ≤ R / 200 := by
    have h1 : |armColX s_x k - dxDbl| ≤ |armColX s_x k| + |dxDbl| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (armColX s_x k) (-dxDbl)
    have hd : |dxDbl| = 501 / 1000 := by unfold dxDbl; norm_num
    linarith
  have hxp_cap : |armColX s_x k + dxDbl| ≤ R / 200 := by
    have h1 := abs_add_le (armColX s_x k) dxDbl
    have hd : |dxDbl| = 501 / 1000 := by unfold dxDbl; norm_num
    linarith
  -- Split on `|j - k| = 0`, `|j - k| = 1`, or `2 ≤ |j - k|`
  by_cases hjk2 : 2 ≤ |j - k|
  · -- Horizontal distance ≥ √3 - dxDbl > 1.23 > 1 (covers all uncarved columns automatically!)
    have hxj_xk : 2 * dArm ≤ |armColX s_x j - armColX s_x k| := by
      unfold armColX
      have h1 : dArm * (j : ℝ) + s_x - (dArm * (k : ℝ) + s_x) = dArm * ((j - k : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, abs_mul, abs_of_pos dArm_pos]
      have h2 : (2 : ℝ) ≤ ((|j - k| : ℤ) : ℝ) := by exact_mod_cast hjk2
      have h3 : (2 : ℝ) ≤ |((j - k : ℤ) : ℝ)| := by simpa [Int.cast_abs] using h2
      nlinarith [dArm_pos]
    have hp0_close : |p 0 - armColX s_x k| ≤ dxDbl := by
      rcases hcases with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
      · simp [dxDbl]; norm_num
      · simp [dxDbl]; norm_num
      · simp [dxDbl]; norm_num
    have hdx_ge : (1 : ℝ) ≤ |p 0 - (armPt s_x s_y j m) 0| := by
      simp only [armPt, Matrix.cons_val_zero]
      have htri : |armColX s_x j - armColX s_x k| ≤
          |armColX s_x j - p 0| + |p 0 - armColX s_x k| := by
        have := abs_add_le (armColX s_x j - p 0) (p 0 - armColX s_x k)
        simpa using this
      rw [abs_sub_comm (p 0) (armColX s_x j)]
      unfold dxDbl at *; linarith [dArm_gt]
    exact dist_ge_one_of_x_diff_ge_one hdx_ge
  · -- Now `j = k` or `|j - k| = 1`: in BOTH cases `|armColX s_x j| ≤ R / 200`, so column `j` is carved!
    have hj_cap : |armColX s_x j| ≤ R / 200 := by
      by_cases hjk0 : j = k
      · subst hjk0; exact hk_cap
      · have hadj : |j - k| = 1 := int_abs_eq_one_of_ne_of_not_two hjk0 hjk2
        exact (armTopY_and_armRecess_adj hR hact hadj htk_lo).1
    have hbase := (Finset.mem_sdiff.1 hm).1
    have hnotrem := (Finset.mem_sdiff.1 hm).2
    have hy_le_cut : (m : ℝ) + armParity j + s_y ≤ armF R (armColX s_x j) - hCut := by
      by_contra hgt
      push Not at hgt
      exact hnotrem (Finset.mem_filter.2 ⟨hbase, hj_cap, hgt⟩)
    have hm_le_top : m ≤ armTopIdx R s_x s_y j := by
      unfold armTopIdx
      exact Int.le_floor.2 (by linarith)
    have hy_le_top : (m : ℝ) + armParity j + s_y ≤ armTopY R s_x s_y j := by
      unfold armTopY
      have : (m : ℝ) ≤ (armTopIdx R s_x s_y j : ℝ) := by exact_mod_cast hm_le_top
      linarith
    by_cases hjk0 : j = k
    · -- Same column `j = k`
      subst j
      have hdrop_k : armF R (armColX s_x k) - ((m : ℝ) + armParity k + s_y) ≥
          hCut + armRecess R s_x s_y k := by
        unfold armRecess; linarith
      have hdy_ge : (1 : ℝ) ≤ p 1 - (armPt s_x s_y k m) 1 := by
        rcases hcases with ⟨hdbl_t, _, rfl | rfl⟩ | ⟨_, rfl⟩
        · change (1 : ℝ) ≤ armF R (armColX s_x k - dxDbl) - ((m : ℝ) + armParity k + s_y)
          have hlip := armF_lipschitz hRpos hxm_cap hk_cap
          have hsub : |armColX s_x k - dxDbl - armColX s_x k| = dxDbl := by
            rw [show armColX s_x k - dxDbl - armColX s_x k = -dxDbl by ring, abs_neg,
                abs_of_pos (by unfold dxDbl; norm_num)]
          rw [hsub] at hlip
          have hfl : armF R (armColX s_x k) - (1 / 199 : ℝ) * dxDbl ≤
              armF R (armColX s_x k - dxDbl) := by linarith [(abs_le.1 hlip).1]
          unfold hCut tDbl dxDbl at *; linarith
        · change (1 : ℝ) ≤ armF R (armColX s_x k + dxDbl) - ((m : ℝ) + armParity k + s_y)
          have hlip := armF_lipschitz hRpos hxp_cap hk_cap
          have hsub : |armColX s_x k + dxDbl - armColX s_x k| = dxDbl := by
            rw [show armColX s_x k + dxDbl - armColX s_x k = dxDbl by ring,
                abs_of_pos (by unfold dxDbl; norm_num)]
          rw [hsub] at hlip
          have hfl : armF R (armColX s_x k) - (1 / 199 : ℝ) * dxDbl ≤
              armF R (armColX s_x k + dxDbl) := by linarith [(abs_le.1 hlip).1]
          unfold hCut tDbl dxDbl at *; linarith
        · change (1 : ℝ) ≤ armF R (armColX s_x k) - ((m : ℝ) + armParity k + s_y)
          unfold hCut tLo at *; linarith
      have hsq : (1 : ℝ) ≤ dist p (armPt s_x s_y k m) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq, sq_abs]
        nlinarith [sq_nonneg (p 0 - (armPt s_x s_y k m) 0)]
      nlinarith [dist_nonneg (x := p) (y := armPt s_x s_y k m)]
    · -- Adjacent column `|j - k| = 1`: exact `armTopY j = armTopY k + 1 / 2`!
      have hadj : |j - k| = 1 := int_abs_eq_one_of_ne_of_not_two hjk0 hjk2
      have htop_adj : armTopY R s_x s_y j = armTopY R s_x s_y k + 1 / 2 :=
        (armTopY_and_armRecess_adj hR hact hadj htk_lo).2.1
      have hxj_xk : |armColX s_x j - armColX s_x k| = dArm := by
        unfold armColX
        have h1 : dArm * (j : ℝ) + s_x - (dArm * (k : ℝ) + s_x) = dArm * ((j - k : ℤ) : ℝ) := by
          push_cast; ring
        rw [h1, abs_mul, abs_of_pos dArm_pos]
        have h2 : |((j - k : ℤ) : ℝ)| = 1 := by rw [← Int.cast_abs, hadj]; simp
        rw [h2, mul_one]
      have hsq : (1 : ℝ) ≤ dist p (armPt s_x s_y j m) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [armPt, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hcases with ⟨hdbl_t, _, rfl | rfl⟩ | ⟨_, rfl⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hdx_lo : dArm - dxDbl ≤ |armColX s_x k - dxDbl - armColX s_x j| := by
            have htri : |armColX s_x j - armColX s_x k| ≤
                |armColX s_x k - dxDbl - armColX s_x j| + dxDbl := by
              have h1 := abs_add_le (armColX s_x j - (armColX s_x k - dxDbl)) (-dxDbl)
              have hsum : armColX s_x j - (armColX s_x k - dxDbl) + -dxDbl =
                  armColX s_x j - armColX s_x k := by ring
              have hd : |-dxDbl| = dxDbl := by unfold dxDbl; norm_num
              rw [hsum, hd, abs_sub_comm (armColX s_x j) (armColX s_x k - dxDbl)] at h1
              exact h1
            linarith
          have hlip := armF_lipschitz hRpos hxm_cap hk_cap
          have hsub : |armColX s_x k - dxDbl - armColX s_x k| = dxDbl := by
            rw [show armColX s_x k - dxDbl - armColX s_x k = -dxDbl by ring, abs_neg,
                abs_of_pos (by unfold dxDbl; norm_num)]
          rw [hsub] at hlip
          have hdy_lo : (940 / 1000 : ℝ) ≤
              armF R (armColX s_x k - dxDbl) - ((m : ℝ) + armParity j + s_y) := by
            have hfl : armF R (armColX s_x k) - (1 / 199 : ℝ) * dxDbl ≤
                armF R (armColX s_x k - dxDbl) := by linarith [(abs_le.1 hlip).1]
            have hrec : armF R (armColX s_x k) - armTopY R s_x s_y k =
                hCut + armRecess R s_x s_y k := by unfold armRecess; ring
            unfold hCut tDbl dxDbl at *; linarith
          have hdx_num : (365 / 1000 : ℝ) ≤ |armColX s_x k - dxDbl - armColX s_x j| := by
            unfold dxDbl at *; linarith [dArm_gt]
          have hx2 : (365 / 1000 : ℝ) ^ 2 ≤ (armColX s_x k - dxDbl - armColX s_x j) ^ 2 := by
            nlinarith [sq_abs (armColX s_x k - dxDbl - armColX s_x j)]
          have hy2 : (940 / 1000 : ℝ) ^ 2 ≤
              (armF R (armColX s_x k - dxDbl) - ((m : ℝ) + armParity j + s_y)) ^ 2 := by nlinarith
          nlinarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hdx_lo : dArm - dxDbl ≤ |armColX s_x k + dxDbl - armColX s_x j| := by
            have htri : |armColX s_x j - armColX s_x k| ≤
                |armColX s_x k + dxDbl - armColX s_x j| + dxDbl := by
              have h1 := abs_add_le (armColX s_x j - (armColX s_x k + dxDbl)) dxDbl
              have hsum : armColX s_x j - (armColX s_x k + dxDbl) + dxDbl =
                  armColX s_x j - armColX s_x k := by ring
              have hd : |dxDbl| = dxDbl := by unfold dxDbl; norm_num
              rw [hsum, hd, abs_sub_comm (armColX s_x j) (armColX s_x k + dxDbl)] at h1
              exact h1
            linarith
          have hlip := armF_lipschitz hRpos hxp_cap hk_cap
          have hsub : |armColX s_x k + dxDbl - armColX s_x k| = dxDbl := by
            rw [show armColX s_x k + dxDbl - armColX s_x k = dxDbl by ring,
                abs_of_pos (by unfold dxDbl; norm_num)]
          rw [hsub] at hlip
          have hdy_lo : (940 / 1000 : ℝ) ≤
              armF R (armColX s_x k + dxDbl) - ((m : ℝ) + armParity j + s_y) := by
            have hfl : armF R (armColX s_x k) - (1 / 199 : ℝ) * dxDbl ≤
                armF R (armColX s_x k + dxDbl) := by linarith [(abs_le.1 hlip).1]
            have hrec : armF R (armColX s_x k) - armTopY R s_x s_y k =
                hCut + armRecess R s_x s_y k := by unfold armRecess; ring
            unfold hCut tDbl dxDbl at *; linarith
          have hdx_num : (365 / 1000 : ℝ) ≤ |armColX s_x k + dxDbl - armColX s_x j| := by
            unfold dxDbl at *; linarith [dArm_gt]
          have hx2 : (365 / 1000 : ℝ) ^ 2 ≤ (armColX s_x k + dxDbl - armColX s_x j) ^ 2 := by
            nlinarith [sq_abs (armColX s_x k + dxDbl - armColX s_x j)]
          have hy2 : (940 / 1000 : ℝ) ^ 2 ≤
              (armF R (armColX s_x k + dxDbl) - ((m : ℝ) + armParity j + s_y)) ^ 2 := by nlinarith
          nlinarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hx2 : (armColX s_x k - armColX s_x j) ^ 2 = 3 / 4 := by
            rw [← sq_abs, abs_sub_comm, hxj_xk, dArm_sq]
          have hdy_lo : (514 / 1000 : ℝ) ≤
              armF R (armColX s_x k) - ((m : ℝ) + armParity j + s_y) := by
            have hrec : armF R (armColX s_x k) - armTopY R s_x s_y k =
                hCut + armRecess R s_x s_y k := by unfold armRecess; ring
            unfold hCut tLo at *; linarith
          have hy2 : (514 / 1000 : ℝ) ^ 2 ≤
              (armF R (armColX s_x k) - ((m : ℝ) + armParity j + s_y)) ^ 2 := by nlinarith
          linarith
      nlinarith [dist_nonneg (x := p) (y := armPt s_x s_y j m)]

/-- Separation between any two distinct added points (`R ≥ 1000`). -/
private lemma dist_added_added_ge_one {R s_x s_y : ℝ} (hR : 1000 ≤ R)
    {k₁ k₂ : ℤ} {p₁ p₂ : Plane}
    (hp₁ : p₁ ∈ addedForCol R s_x s_y k₁)
    (hp₂ : p₂ ∈ addedForCol R s_x s_y k₂)
    (hne : p₁ ≠ p₂) :
    (1 : ℝ) ≤ dist p₁ p₂ := by
  obtain ⟨hact₁, htk₁, hcases₁⟩ := addedForCol_mem_spec hp₁
  obtain ⟨hact₂, htk₂, hcases₂⟩ := addedForCol_mem_spec hp₂
  by_cases hk : k₁ = k₂
  · subst hk
    rcases hcases₁ with ⟨hd₁, hm₁, rfl | rfl⟩ | ⟨hnot₁, rfl⟩ <;>
      rcases hcases₂ with ⟨hd₂, hm₂, rfl | rfl⟩ | ⟨hnot₂, rfl⟩
    · exact absurd rfl hne
    · refine dist_ge_one_of_x_diff_ge_one ?_
      simp only [Matrix.cons_val_zero]
      rw [show armColX s_x k₁ - dxDbl - (armColX s_x k₁ + dxDbl) = -(2 * dxDbl) by ring,
          abs_neg, abs_of_pos (by unfold dxDbl; norm_num)]
      unfold dxDbl; norm_num
    · exact absurd ⟨hd₁, hm₁⟩ hnot₂
    · refine dist_ge_one_of_x_diff_ge_one ?_
      simp only [Matrix.cons_val_zero]
      rw [show armColX s_x k₁ + dxDbl - (armColX s_x k₁ - dxDbl) = 2 * dxDbl by ring,
          abs_of_pos (by unfold dxDbl; norm_num)]
      unfold dxDbl; norm_num
    · exact absurd rfl hne
    · exact absurd ⟨hd₁, hm₁⟩ hnot₂
    · exact absurd ⟨hd₂, hm₂⟩ hnot₁
    · exact absurd ⟨hd₂, hm₂⟩ hnot₁
    · exact absurd rfl hne
  · -- Distinct columns `k₁ ≠ k₂`
    by_cases hadj : |k₂ - k₁| = 1
    · exfalso
      have hlt := (armTopY_and_armRecess_adj hR hact₁ hadj htk₁).2.2.2
      linarith
    · by_cases hdist2 : |k₂ - k₁| = 2
      · -- At most ONE of `k₁, k₂` has `k % 4 ∈ {0, 1}`, so `|p₁ 0 - p₂ 0| ≥ 2 dArm - dxDbl > 1.23`
        have hnotboth : ¬ ((k₁ % 4 = 0 ∨ k₁ % 4 = 1) ∧ (k₂ % 4 = 0 ∨ k₂ % 4 = 1)) :=
          int_not_both_mod4_of_abs_eq_two (by rw [int_abs_comm]; exact hdist2)
        have hcol_dist : 2 * dArm ≤ |armColX s_x k₁ - armColX s_x k₂| := by
          unfold armColX
          have h1 : dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x) = dArm * ((k₁ - k₂ : ℤ) : ℝ) := by
            push_cast; ring
          rw [h1, abs_mul, abs_of_pos dArm_pos]
          have h2 : |k₁ - k₂| = 2 := by rw [int_abs_comm]; exact hdist2
          have h3 : |((k₁ - k₂ : ℤ) : ℝ)| = 2 := by rw [← Int.cast_abs, h2]; simp
          rw [h3]; linarith
        have hsum_off : |p₁ 0 - armColX s_x k₁| + |p₂ 0 - armColX s_x k₂| ≤ dxDbl := by
          rcases hcases₁ with ⟨_, hmod₁, rfl | rfl⟩ | ⟨_, rfl⟩ <;>
            rcases hcases₂ with ⟨_, hmod₂, rfl | rfl⟩ | ⟨_, rfl⟩
          · exact absurd ⟨hmod₁, hmod₂⟩ hnotboth
          · exact absurd ⟨hmod₁, hmod₂⟩ hnotboth
          · simp [dxDbl]; norm_num
          · exact absurd ⟨hmod₁, hmod₂⟩ hnotboth
          · exact absurd ⟨hmod₁, hmod₂⟩ hnotboth
          · simp [dxDbl]; norm_num
          · simp [dxDbl]; norm_num
          · simp [dxDbl]; norm_num
          · simp [dxDbl]; norm_num
        refine dist_ge_one_of_x_diff_ge_one ?_
        have htri : |armColX s_x k₁ - armColX s_x k₂| ≤
            |p₁ 0 - p₂ 0| + |p₁ 0 - armColX s_x k₁| + |p₂ 0 - armColX s_x k₂| := by
          have h1 := abs_add_le (armColX s_x k₁ - p₁ 0) (p₁ 0 - armColX s_x k₂)
          have h2 := abs_add_le (p₁ 0 - p₂ 0) (p₂ 0 - armColX s_x k₂)
          rw [abs_sub_comm (armColX s_x k₁) (p₁ 0)] at h1
          have heq1 : armColX s_x k₁ - p₁ 0 + (p₁ 0 - armColX s_x k₂) =
              armColX s_x k₁ - armColX s_x k₂ := by ring
          have heq2 : p₁ 0 - p₂ 0 + (p₂ 0 - armColX s_x k₂) = p₁ 0 - armColX s_x k₂ := by ring
          rw [heq1] at h1; rw [heq2] at h2
          linarith
        unfold dxDbl at *; linarith [dArm_gt]
      · -- `|k₂ - k₁| ≥ 3`: horizontal distance ≥ `3 dArm - 2 dxDbl > 1.59 > 1`
        have hk3 : 3 ≤ |k₁ - k₂| := int_abs_ge_three hk hadj hdist2
        have hcol_dist : 3 * dArm ≤ |armColX s_x k₁ - armColX s_x k₂| := by
          unfold armColX
          have h1 : dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x) = dArm * ((k₁ - k₂ : ℤ) : ℝ) := by
            push_cast; ring
          rw [h1, abs_mul, abs_of_pos dArm_pos]
          have h2 : (3 : ℝ) ≤ ((|k₁ - k₂| : ℤ) : ℝ) := by exact_mod_cast hk3
          have h3 : (3 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by simpa [Int.cast_abs] using h2
          nlinarith [dArm_pos]
        have hoff₁ : |p₁ 0 - armColX s_x k₁| ≤ dxDbl := by
          rcases hcases₁ with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩ <;> (simp [dxDbl]; norm_num)
        have hoff₂ : |p₂ 0 - armColX s_x k₂| ≤ dxDbl := by
          rcases hcases₂ with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩ <;> (simp [dxDbl]; norm_num)
        refine dist_ge_one_of_x_diff_ge_one ?_
        have htri : |armColX s_x k₁ - armColX s_x k₂| ≤
            |p₁ 0 - p₂ 0| + |p₁ 0 - armColX s_x k₁| + |p₂ 0 - armColX s_x k₂| := by
          have h1 := abs_add_le (armColX s_x k₁ - p₁ 0) (p₁ 0 - armColX s_x k₂)
          have h2 := abs_add_le (p₁ 0 - p₂ 0) (p₂ 0 - armColX s_x k₂)
          rw [abs_sub_comm (armColX s_x k₁) (p₁ 0)] at h1
          have heq1 : armColX s_x k₁ - p₁ 0 + (p₁ 0 - armColX s_x k₂) =
              armColX s_x k₁ - armColX s_x k₂ := by ring
          have heq2 : p₁ 0 - p₂ 0 + (p₂ 0 - armColX s_x k₂) = p₁ 0 - armColX s_x k₂ := by ring
          rw [heq1] at h1; rw [heq2] at h2
          linarith
        unfold dxDbl at *; linarith [dArm_gt]

private lemma armchairPack_isSeparated {R s_x s_y : ℝ} (hR : 1000 ≤ R) :
    IsSeparated' 1 (armchairPack R s_x s_y : Set Plane) := by
  rw [isSeparated'_one_iff_dist]
  intro p hp q hq hpq
  rw [Finset.mem_coe, armchairPack, Finset.mem_union] at hp hq
  rcases hp with hp_c | hp_a <;> rcases hq with hq_c | hq_a
  · rw [corePts, Finset.mem_biUnion] at hp_c hq_c
    rcases hp_c with ⟨k₁, _, h1⟩; rw [Finset.mem_image] at h1; rcases h1 with ⟨j₁, _, rfl⟩
    rcases hq_c with ⟨k₂, _, h2⟩; rw [Finset.mem_image] at h2; rcases h2 with ⟨j₂, _, rfl⟩
    have hne : (k₁, j₁) ≠ (k₂, j₂) := fun h => hpq (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    exact armPt_dist_ge_one s_x s_y hne
  · rw [corePts, Finset.mem_biUnion] at hp_c
    rcases hp_c with ⟨j, _, hj⟩; rw [Finset.mem_image] at hj; rcases hj with ⟨m, hm, rfl⟩
    rw [addedPts, Finset.mem_biUnion] at hq_a
    rcases hq_a with ⟨k, _, hkq⟩
    rw [dist_comm]
    exact dist_added_core_ge_one hR hkq hm
  · rw [addedPts, Finset.mem_biUnion] at hp_a
    rcases hp_a with ⟨k, _, hkp⟩
    rw [corePts, Finset.mem_biUnion] at hq_c
    rcases hq_c with ⟨j, _, hj⟩; rw [Finset.mem_image] at hj; rcases hj with ⟨m, hm, rfl⟩
    exact dist_added_core_ge_one hR hkp hm
  · rw [addedPts, Finset.mem_biUnion] at hp_a hq_a
    rcases hp_a with ⟨k₁, _, h1⟩; rcases hq_a with ⟨k₂, _, h2⟩
    exact dist_added_added_ge_one hR h1 h2 hpq

private lemma armchairPack_card_eq {R s_x s_y : ℝ} (hR : 1000 ≤ R) :
    ((armchairPack R s_x s_y).card : ℝ) =
      ∑ k ∈ armColRange R,
        (((baseIdxForCol R s_x s_y k).card : ℝ) +
          ((addedForCol R s_x s_y k).card : ℝ) -
          ((removedIdxForCol R s_x s_y k).card : ℝ)) := by
  have hdisj_ca : Disjoint (corePts R s_x s_y) (addedPts R s_x s_y) := by
    rw [Finset.disjoint_left]
    intro p hp_c hp_a
    rw [corePts, Finset.mem_biUnion] at hp_c
    rcases hp_c with ⟨j, _, hj⟩; rw [Finset.mem_image] at hj; rcases hj with ⟨m, hm, rfl⟩
    rw [addedPts, Finset.mem_biUnion] at hp_a
    rcases hp_a with ⟨k, _, hkp⟩
    have hd := dist_added_core_ge_one hR hkp hm
    rw [dist_self] at hd; linarith
  have hcore_disj : Set.PairwiseDisjoint (armColRange R : Set ℤ)
      (fun k => (coreIdxForCol R s_x s_y k).image (armPt s_x s_y k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨j₁, _, rfl⟩; rcases h2 with ⟨j₂, _, heq⟩
    have := armPt_injective s_x s_y (show (fun p : ℤ × ℤ => armPt s_x s_y p.1 p.2) (k₁, j₁) =
        (fun p : ℤ × ℤ => armPt s_x s_y p.1 p.2) (k₂, j₂) from heq.symm)
    exact hne (Prod.mk.inj this).1
  have hadd_disj : Set.PairwiseDisjoint (armColRange R : Set ℤ) (addedForCol R s_x s_y) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨hact₁, htk₁, hcases₁⟩ := addedForCol_mem_spec h1
    obtain ⟨_, htk₂, hcases₂⟩ := addedForCol_mem_spec h2
    by_cases hadj : |k₂ - k₁| = 1
    · linarith [(armTopY_and_armRecess_adj hR hact₁ hadj htk₁).2.2.2]
    · have hk2 : 2 ≤ |k₁ - k₂| := int_abs_ge_two hne hadj
      have hcol : 2 * dArm ≤ |armColX s_x k₁ - armColX s_x k₂| := by
        unfold armColX
        have hrew : dArm * (k₁ : ℝ) + s_x - (dArm * (k₂ : ℝ) + s_x) = dArm * ((k₁ - k₂ : ℤ) : ℝ) := by
          push_cast; ring
        rw [hrew, abs_mul, abs_of_pos dArm_pos]
        have h2r : (2 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
          have : (2 : ℝ) ≤ ((|k₁ - k₂| : ℤ) : ℝ) := by exact_mod_cast hk2
          simpa [Int.cast_abs] using this
        nlinarith [dArm_pos]
      have ho1 : |p 0 - armColX s_x k₁| ≤ dxDbl := by
        rcases hcases₁ with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩ <;> (simp [dxDbl]; norm_num)
      have ho2 : |p 0 - armColX s_x k₂| ≤ dxDbl := by
        rcases hcases₂ with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩ <;> (simp [dxDbl]; norm_num)
      have htri : |armColX s_x k₁ - armColX s_x k₂| ≤
          |p 0 - armColX s_x k₁| + |p 0 - armColX s_x k₂| := by
        have := abs_add_le (armColX s_x k₁ - p 0) (p 0 - armColX s_x k₂)
        rw [abs_sub_comm (armColX s_x k₁) (p 0)] at this
        simpa [sub_eq_add_neg, add_assoc] using this
      unfold dxDbl at *; linarith [dArm_gt]
  have hcard_union : (armchairPack R s_x s_y).card =
      (corePts R s_x s_y).card + (addedPts R s_x s_y).card :=
    Finset.card_union_of_disjoint hdisj_ca
  have hcard_core : (corePts R s_x s_y).card =
      ∑ k ∈ armColRange R, (coreIdxForCol R s_x s_y k).card := by
    rw [corePts, Finset.card_biUnion hcore_disj]
    refine Finset.sum_congr rfl fun k _ => Finset.card_image_of_injective _ ?_
    intro j₁ j₂ h
    exact (Prod.mk.inj (armPt_injective s_x s_y h)).2
  have hcard_add : (addedPts R s_x s_y).card =
      ∑ k ∈ armColRange R, (addedForCol R s_x s_y k).card :=
    Finset.card_biUnion hadd_disj
  have hcore_sub : ∀ k, ((coreIdxForCol R s_x s_y k).card : ℝ) =
      ((baseIdxForCol R s_x s_y k).card : ℝ) - ((removedIdxForCol R s_x s_y k).card : ℝ) := by
    intro k
    have hsub : removedIdxForCol R s_x s_y k ⊆ baseIdxForCol R s_x s_y k := Finset.filter_subset _ _
    have hc : (coreIdxForCol R s_x s_y k).card =
        (baseIdxForCol R s_x s_y k).card - (removedIdxForCol R s_x s_y k).card :=
      Finset.card_sdiff_of_subset hsub
    rw [hc, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard_union, hcard_core, hcard_add]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcore_sub k]; ring

/-! ### 3. Zero-2D-Measurability 1-D Iterated Integration (`s_y ∈ [0, 1]`, `s_x ∈ [0, dArm]`) -/

private lemma exists_ge_of_integral_ge {a b c : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hint : IntervalIntegrable g volume a b)
    (hge : c * (b - a) ≤ ∫ x in a..b, g x) :
    ∃ x ∈ Set.Ico a b, c ≤ g x := by
  by_contra hall
  push Not at hall
  have hsub_int : IntervalIntegrable (fun x => c - g x) volume a b :=
    intervalIntegrable_const.sub hint
  have hsub_on_Ioc : IntegrableOn (fun x => c - g x) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hsub_int
  have hsub_on_Ioo : IntegrableOn (fun x => c - g x) (Set.Ioo a b) volume :=
    hsub_on_Ioc.mono_set Set.Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] (fun x => c - g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact sub_nonneg.2 (hall x ⟨hx.1.le, hx.2⟩).le
  have hsupp : Function.support (fun x => c - g x) ∩ Set.Ioo a b = Set.Ioo a b := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
    intro hx
    exact (sub_pos.2 (hall x ⟨hx.1.le, hx.2⟩)).ne'
  have hpos : 0 < ∫ x in Set.Ioo a b, (c - g x) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hsub_on_Ioo, hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  have heq_Ioc : ∫ x in Set.Ioo a b, (c - g x) = ∫ x in Set.Ioc a b, (c - g x) :=
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  have heq_int : ∫ x in Set.Ioc a b, (c - g x) = ∫ x in a..b, (c - g x) :=
    (intervalIntegral.integral_of_le hab.le).symm
  have hval : ∫ x in a..b, (c - g x) = c * (b - a) - ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]
  linarith

/-- Finite sum of interval-integrable functions is interval-integrable (`fun x => ∑ i ∈ s, f i x`). -/
private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq]
    exact h1.add h2

/-- Finite sum commutes with `intervalIntegral`. -/
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Clean 1D shift-sum identity for `Ioc a b`:
if `a ≤ b` and `-(N : ℝ) ≤ a` and `b ≤ (N : ℝ) + 1`, then
`∫ u in 0..1, #{j ∈ [-N, N] | a < j + u ≤ b} = b - a`. -/
private lemma integral_card_Ioc_shift {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hlo : -(N : ℝ) ≤ a) (hhi : b ≤ (N : ℝ) + 1) :
    IntervalIntegrable (fun u : ℝ => (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a < (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a < (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) = b - a := by
  let ind : ℝ → ℝ := Set.indicator (Set.Ioc a b) (fun _ => (1 : ℝ))
  have hind_int : ∀ c d : ℝ, IntervalIntegrable ind volume c d := fun c d => by
    have h1 : IntegrableOn ind (Set.uIoc c d) volume := by
      have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.uIoc c d) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact hc.indicator measurableSet_Ioc
    exact intervalIntegrable_iff.2 h1
  have hcard_eq : ∀ u : ℝ, (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a < (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ind ((j : ℝ) + u) := by
    intro u
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ind, Set.indicator, Set.mem_Ioc]
  simp_rw [hcard_eq]
  have hterm_int : ∀ j : ℤ, IntervalIntegrable (fun u : ℝ => ind ((j : ℝ) + u)) volume 0 1 := by
    intro j
    have h := (hind_int (0 + (j : ℝ)) (1 + (j : ℝ))).comp_add_right (j : ℝ)
    simpa [add_comm] using h
  refine ⟨intervalIntegrable_finset_sum _ fun j _ => hterm_int j, ?_⟩
  rw [intervalIntegral_finset_sum _ (fun j _ => hterm_int j)]
  have hterm_eq : ∀ j : ℤ,
      (∫ u in (0 : ℝ)..1, ind ((j : ℝ) + u)) = ∫ v in (j : ℝ)..((j : ℝ) + 1), ind v := by
    intro j
    have h := intervalIntegral.integral_comp_add_left ind (j : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [add_zero] at h
    exact h
  simp_rw [hterm_eq]
  -- Reindex `Finset.Icc (-N : ℤ) N` as `Finset.range (2 * N + 1)` via `m ↦ (m : ℤ) - N`
  have hsum_adj : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (∫ v in (j : ℝ)..((j : ℝ) + 1), ind v) =
      ∫ v in (-(N : ℝ))..((N : ℝ) + 1), ind v := by
    let f : ℕ → ℝ := fun m => -(N : ℝ) + (m : ℝ)
    have hbij : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (∫ v in (j : ℝ)..((j : ℝ) + 1), ind v) =
        ∑ m ∈ Finset.range (2 * N + 1), (∫ v in f m..f (m + 1), ind v) := by
      refine Finset.sum_nbij' (fun j => (j + (N : ℤ)).toNat) (fun m => (m : ℤ) - (N : ℤ))
        ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro m hm; rw [Finset.mem_range] at hm; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : f ((j + (N : ℤ)).toNat) = (j : ℝ) := by
          dsimp [f]
          have hz : (((j + (N : ℤ)).toNat : ℤ)) = j + (N : ℤ) := Int.toNat_of_nonneg (by omega)
          have hzn : (((j + (N : ℤ)).toNat : ℕ) : ℝ) = (j : ℝ) + (N : ℝ) := by exact_mod_cast hz
          linarith
        have h2 : f ((j + (N : ℤ)).toNat + 1) = (j : ℝ) + 1 := by
          dsimp [f] at h1 ⊢; push_cast; linarith
        rw [h1, h2]
    rw [hbij, intervalIntegral.sum_integral_adjacent_intervals (fun m _ => hind_int (f m) (f (m + 1)))]
    have hf0 : f 0 = -(N : ℝ) := by simp [f]
    have hf1 : f (2 * N + 1) = (N : ℝ) + 1 := by dsimp [f]; push_cast; ring
    rw [hf0, hf1]
  rw [hsum_adj]
  have hle_N : -(N : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [intervalIntegral.integral_of_le hle_N]
  have hsub : Set.Ioc a b ⊆ Set.Ioc (-(N : ℝ)) ((N : ℝ) + 1) :=
    fun x hx => ⟨lt_of_le_of_lt hlo hx.1, le_trans hx.2 hhi⟩
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]

/-- Same 1D shift-sum identity for closed intervals `Icc a b` (differs from `Ioc a b` at `{a}` only). -/
private lemma integral_card_Icc_shift {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hlo : -(N : ℝ) ≤ a) (hhi : b ≤ (N : ℝ) + 1) :
    IntervalIntegrable (fun u : ℝ => (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a ≤ (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a ≤ (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) = b - a := by
  have hIoc := integral_card_Ioc_shift hab hlo hhi
  have hae : (fun u : ℝ => (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a ≤ (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) =ᵐ[volume.restrict (Set.uIoc 0 1)]
      (fun u : ℝ => (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a < (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) := by
    let bad : Set ℝ := ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun j : ℤ => a - (j : ℝ)) : Set ℝ)
    have hbad_zero : volume bad = 0 := Set.Finite.measure_zero (Finset.finite_toSet _) volume
    have hbad_ae : ∀ᵐ u ∂volume, u ∉ bad := by
      rw [ae_iff]; simpa using hbad_zero
    filter_upwards [ae_restrict_of_ae hbad_ae] with u hu
    congr 2
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hle1, hle2⟩
      refine ⟨hj, lt_of_le_of_ne hle1 ?_, hle2⟩
      intro heq
      apply hu
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨j, hj, by linarith⟩
    · rintro ⟨hj, hlt1, hle2⟩
      exact ⟨hj, hlt1.le, hle2⟩
  have hint_cc : IntervalIntegrable (fun u : ℝ => (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun j : ℤ => a ≤ (j : ℝ) + u ∧ (j : ℝ) + u ≤ b)).card : ℝ)) volume 0 1 := by
    rw [intervalIntegrable_iff] at hIoc ⊢
    exact hIoc.1.congr hae.symm
  refine ⟨hint_cc, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict hae]
  exact hIoc.2

/-- Exact `s_y ∈ [0, 1]` integral of `baseIdxForCol`. -/
private lemma integral_baseIdxForCol {R s_x : ℝ} (hR : 1000 ≤ R)
    (_hsx0 : 0 ≤ s_x) (_hsx1 : s_x < dArm) (k : ℤ) :
    IntervalIntegrable (fun s_y : ℝ => ((baseIdxForCol R s_x s_y k).card : ℝ)) volume 0 1 ∧
    (∫ s_y in (0 : ℝ)..1, ((baseIdxForCol R s_x s_y k).card : ℝ)) =
      if |armColX s_x k| ≤ R then 2 * armF R (armColX s_x k) else 0 := by
  by_cases hx : |armColX s_x k| ≤ R
  · simp only [hx, ↓reduceIte]
    have hRnn : 0 ≤ R := by linarith
    have hx2 : armColX s_x k ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_abs (armColX s_x k), abs_nonneg (armColX s_x k)]
    have hf_nn : 0 ≤ armF R (armColX s_x k) := Real.sqrt_nonneg _
    have hf_sq : armF R (armColX s_x k) ^ 2 = R ^ 2 - armColX s_x k ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hf_le_R : armF R (armColX s_x k) ≤ R := by
      nlinarith [sq_nonneg (armColX s_x k)]
    have hp := armParity_bounds k
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have hshift := integral_card_Icc_shift (N := armKbox R)
      (a := -armF R (armColX s_x k) - armParity k)
      (b := armF R (armColX s_x k) - armParity k)
      (by linarith)
      (by unfold armKbox; push_cast; linarith)
      (by unfold armKbox; push_cast; linarith)
    have heq_fun : ∀ s_y : ℝ,
        baseIdxForCol R s_x s_y k =
          (Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)).filter
            (fun j : ℤ => -armF R (armColX s_x k) - armParity k ≤ (j : ℝ) + s_y ∧
              (j : ℝ) + s_y ≤ armF R (armColX s_x k) - armParity k) := by
      intro s_y
      ext j
      simp only [baseIdxForCol, armColRange, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hnorm_iff : ‖armPt s_x s_y k j‖ ≤ R ↔
          ((j : ℝ) + armParity k + s_y) ^ 2 ≤ armF R (armColX s_x k) ^ 2 := by
        have hnsq : ‖armPt s_x s_y k j‖ ^ 2 =
            armColX s_x k ^ 2 + ((j : ℝ) + armParity k + s_y) ^ 2 := by
          rw [norm_sq_plane_eq]; simp [armPt]
        constructor
        · intro h
          have : ‖armPt s_x s_y k j‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (armPt s_x s_y k j)]
          linarith
        · intro h
          have : ‖armPt s_x s_y k j‖ ^ 2 ≤ R ^ 2 := by linarith
          nlinarith [norm_nonneg (armPt s_x s_y k j)]
      rw [hnorm_iff]
      constructor
      · intro h
        have habs : |(j : ℝ) + armParity k + s_y| ≤ armF R (armColX s_x k) := by
          have := sq_le_sq.1 h; rwa [abs_of_nonneg hf_nn] at this
        have := abs_le.1 habs
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have habs : |(j : ℝ) + armParity k + s_y| ≤ armF R (armColX s_x k) :=
          abs_le.2 ⟨by linarith, by linarith⟩
        rw [← sq_abs ((j : ℝ) + armParity k + s_y)]
        nlinarith [abs_nonneg ((j : ℝ) + armParity k + s_y)]
    simp_rw [heq_fun]
    refine ⟨hshift.1, ?_⟩
    rw [hshift.2]; ring
  · simp only [hx, ↓reduceIte]
    have hemp : ∀ s_y : ℝ, baseIdxForCol R s_x s_y k = ∅ := by
      intro s_y
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hle := (Finset.mem_filter.1 hj).2
      have hnsq : ‖armPt s_x s_y k j‖ ^ 2 =
          armColX s_x k ^ 2 + ((j : ℝ) + armParity k + s_y) ^ 2 := by
        rw [norm_sq_plane_eq]; simp [armPt]
      have hx_gt : R < |armColX s_x k| := lt_of_not_ge hx
      have hx2_gt : R ^ 2 < armColX s_x k ^ 2 := by
        rw [← sq_abs (armColX s_x k)]; nlinarith
      nlinarith [norm_nonneg (armPt s_x s_y k j), sq_nonneg ((j : ℝ) + armParity k + s_y)]
    simp_rw [hemp]
    simp

/-- Exact `s_y ∈ [0, 1]` integral of `removedIdxForCol`. -/
private lemma integral_removedIdxForCol {R s_x : ℝ} (hR : 1000 ≤ R) (k : ℤ) :
    IntervalIntegrable (fun s_y : ℝ => ((removedIdxForCol R s_x s_y k).card : ℝ)) volume 0 1 ∧
    (∫ s_y in (0 : ℝ)..1, ((removedIdxForCol R s_x s_y k).card : ℝ)) =
      if |armColX s_x k| ≤ R / 200 then hCut else 0 := by
  by_cases hx : |armColX s_x k| ≤ R / 200
  · simp only [hx, ↓reduceIte]
    have hRpos : 0 < R := by linarith
    have hf_ge : (199 / 200 : ℝ) * R ≤ armF R (armColX s_x k) := armF_ge_of_abs_le hRpos hx
    have hf_le_R : armF R (armColX s_x k) ≤ R := by
      unfold armF
      have hsub : R ^ 2 - armColX s_x k ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (armColX s_x k)]
      calc Real.sqrt (R ^ 2 - armColX s_x k ^ 2)
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hsub
        _ = R := Real.sqrt_sq (by linarith)
    have hf_sq : armF R (armColX s_x k) ^ 2 = R ^ 2 - armColX s_x k ^ 2 := by
      unfold armF
      refine Real.sq_sqrt ?_
      have hxR : |armColX s_x k| ≤ R := by linarith
      nlinarith [sq_abs (armColX s_x k), abs_nonneg (armColX s_x k)]
    have hp := armParity_bounds k
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have hshift := integral_card_Ioc_shift (N := armKbox R)
      (a := armF R (armColX s_x k) - hCut - armParity k)
      (b := armF R (armColX s_x k) - armParity k)
      (by unfold hCut; norm_num)
      (by unfold armKbox hCut; push_cast; linarith)
      (by unfold armKbox; push_cast; linarith)
    have heq_fun : ∀ s_y : ℝ,
        removedIdxForCol R s_x s_y k =
          (Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)).filter
            (fun j : ℤ => armF R (armColX s_x k) - hCut - armParity k < (j : ℝ) + s_y ∧
              (j : ℝ) + s_y ≤ armF R (armColX s_x k) - armParity k) := by
      intro s_y
      ext j
      simp only [removedIdxForCol, baseIdxForCol, armColRange, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, hnorm⟩, _, hgt⟩
        have hnsq : ‖armPt s_x s_y k j‖ ^ 2 =
            armColX s_x k ^ 2 + ((j : ℝ) + armParity k + s_y) ^ 2 := by
          rw [norm_sq_plane_eq]; simp [armPt]
        have hy2 : ((j : ℝ) + armParity k + s_y) ^ 2 ≤ armF R (armColX s_x k) ^ 2 := by
          nlinarith [norm_nonneg (armPt s_x s_y k j)]
        have hy_le : (j : ℝ) + armParity k + s_y ≤ armF R (armColX s_x k) := by
          nlinarith
        exact ⟨hj, by linarith, by linarith⟩
      · rintro ⟨hj, hgt, hle⟩
        have hy_pos : 0 < (j : ℝ) + armParity k + s_y := by unfold hCut at hgt; linarith
        have hnsq : ‖armPt s_x s_y k j‖ ^ 2 =
            armColX s_x k ^ 2 + ((j : ℝ) + armParity k + s_y) ^ 2 := by
          rw [norm_sq_plane_eq]; simp [armPt]
        have hnorm : ‖armPt s_x s_y k j‖ ≤ R := by
          have : ‖armPt s_x s_y k j‖ ^ 2 ≤ R ^ 2 := by nlinarith
          nlinarith [norm_nonneg (armPt s_x s_y k j)]
        exact ⟨⟨hj, hnorm⟩, hx, by linarith⟩
    simp_rw [heq_fun]
    refine ⟨hshift.1, ?_⟩
    rw [hshift.2]; ring
  · simp only [hx, ↓reduceIte]
    have hemp : ∀ s_y : ℝ, removedIdxForCol R s_x s_y k = ∅ := by
      intro s_y
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      exact hx (Finset.mem_filter.1 hj).2.1
    simp_rw [hemp]; simp

/-- Helper: indicator of `τ ≤ armRecess R s_x s_y k` equals cardinality of an `Ioc` shift filter! -/
private lemma recess_ge_iff_card_Ioc {R s_x s_y τ : ℝ} (hR : 1000 ≤ R)
    (hsy0 : 0 ≤ s_y) (hsy1 : s_y ≤ 1) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    {k : ℤ} (hx : |armColX s_x k| ≤ R / 200) :
    (if τ ≤ armRecess R s_x s_y k then (1 : ℝ) else 0) =
      (((Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)).filter
        (fun j : ℤ => armF R (armColX s_x k) - hCut - 1 - armParity k < (j : ℝ) + s_y ∧
          (j : ℝ) + s_y ≤ armF R (armColX s_x k) - hCut - τ - armParity k)).card : ℝ) := by
  have hRpos : 0 < R := by linarith
  have hf_ge : (199 / 200 : ℝ) * R ≤ armF R (armColX s_x k) := armF_ge_of_abs_le hRpos hx
  have hf_le_R : armF R (armColX s_x k) ≤ R := by
    unfold armF
    calc Real.sqrt (R ^ 2 - armColX s_x k ^ 2)
        ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (armColX s_x k)])
      _ = R := Real.sqrt_sq (by linarith)
  have hp := armParity_bounds k
  have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
  set j₀ : ℤ := armTopIdx R s_x s_y k
  have hj₀_mem : j₀ ∈ Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ) := by
    rw [Finset.mem_Icc]
    have hrec := armRecess_bounds R s_x s_y k
    have hj_lo : armF R (armColX s_x k) - hCut - 1 - armParity k - s_y < (j₀ : ℝ) := by
      unfold armRecess armTopY at hrec; linarith
    have hj_hi : (j₀ : ℝ) ≤ armF R (armColX s_x k) - hCut - armParity k - s_y := by
      unfold armRecess armTopY at hrec; linarith
    have h1 : -((armKbox R : ℕ) : ℝ) ≤ (j₀ : ℝ) := by
      unfold armKbox; unfold hCut at hj_lo; push_cast; linarith
    have h2 : (j₀ : ℝ) ≤ ((armKbox R : ℕ) : ℝ) := by
      unfold armKbox; unfold hCut at hj_hi; push_cast; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hunique : ∀ j : ℤ,
      armF R (armColX s_x k) - hCut - 1 - armParity k < (j : ℝ) + s_y ∧
      (j : ℝ) + s_y ≤ armF R (armColX s_x k) - hCut - τ - armParity k → j = j₀ := by
    intro j ⟨h1, h2⟩
    exact (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
  by_cases hτ : τ ≤ armRecess R s_x s_y k
  · simp only [hτ, ↓reduceIte]
    have hfilt : (Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)).filter
        (fun j : ℤ => armF R (armColX s_x k) - hCut - 1 - armParity k < (j : ℝ) + s_y ∧
          (j : ℝ) + s_y ≤ armF R (armColX s_x k) - hCut - τ - armParity k) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun ⟨_, h⟩ => hunique j h
      · rintro rfl
        have hrec := armRecess_bounds R s_x s_y k
        unfold armRecess armTopY at hτ hrec
        exact ⟨hj₀_mem, by linarith, by linarith⟩
    rw [hfilt]; simp
  · simp only [hτ, ↓reduceIte]
    have hemp : (Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)).filter
        (fun j : ℤ => armF R (armColX s_x k) - hCut - 1 - armParity k < (j : ℝ) + s_y ∧
          (j : ℝ) + s_y ≤ armF R (armColX s_x k) - hCut - τ - armParity k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hj_eq := hunique j (Finset.mem_filter.1 hj).2
      subst hj_eq
      have h2 := (Finset.mem_filter.1 hj).2.2
      apply hτ
      unfold armRecess armTopY; linarith
    rw [hemp]; simp

/-- Exact `s_y ∈ [0, 1]` integral of `addedForCol`. -/
private lemma integral_addedForCol {R s_x : ℝ} (hR : 1000 ≤ R) (k : ℤ) :
    IntervalIntegrable (fun s_y : ℝ => ((addedForCol R s_x s_y k).card : ℝ)) volume 0 1 ∧
    (∫ s_y in (0 : ℝ)..1, ((addedForCol R s_x s_y k).card : ℝ)) =
      if |armColX s_x k| ≤ R / 200 - 1 then
        if k % 4 = 0 ∨ k % 4 = 1 then (1 - tLo) + (1 - tDbl) else 1 - tLo
      else 0 := by
  by_cases hact : |armColX s_x k| ≤ R / 200 - 1
  · simp only [hact, ↓reduceIte]
    have hx : |armColX s_x k| ≤ R / 200 := by linarith
    have hRpos : 0 < R := by linarith
    have hf_ge : (199 / 200 : ℝ) * R ≤ armF R (armColX s_x k) := armF_ge_of_abs_le hRpos hx
    have hf_le_R : armF R (armColX s_x k) ≤ R := by
      unfold armF
      calc Real.sqrt (R ^ 2 - armColX s_x k ^ 2)
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (armColX s_x k)])
        _ = R := Real.sqrt_sq (by linarith)
    have hp := armParity_bounds k
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have hne_pair : !₂[armColX s_x k - dxDbl, armF R (armColX s_x k - dxDbl)] ≠
        (!₂[armColX s_x k + dxDbl, armF R (armColX s_x k + dxDbl)] : Plane) := by
      intro h
      have hx0 := congrArg (fun v : Plane => v 0) h
      simp only [Matrix.cons_val_zero, dxDbl] at hx0; linarith
    have hcard_decomp : ∀ s_y : ℝ,
        ((addedForCol R s_x s_y k).card : ℝ) =
          (if tLo ≤ armRecess R s_x s_y k then (1 : ℝ) else 0) +
          (if k % 4 = 0 ∨ k % 4 = 1 then
            (if tDbl ≤ armRecess R s_x s_y k then (1 : ℝ) else 0) else 0) := by
      intro s_y
      unfold addedForCol
      simp only [hact, ↓reduceIte]
      by_cases hmod : k % 4 = 0 ∨ k % 4 = 1
      · simp only [hmod, ↓reduceIte]
        by_cases hd : tDbl ≤ armRecess R s_x s_y k
        · have hl : tLo ≤ armRecess R s_x s_y k := by unfold tLo tDbl at *; linarith
          simp only [hd, hl, and_self, ↓reduceIte, Finset.card_pair hne_pair]; norm_num
        · simp only [hd, false_and, ↓reduceIte]
          by_cases hl : tLo ≤ armRecess R s_x s_y k
          · simp only [hl, ↓reduceIte, Finset.card_singleton]; norm_num
          · simp only [hl, ↓reduceIte, Finset.card_empty]; norm_num
      · simp only [hmod, and_false, ↓reduceIte]
        by_cases hl : tLo ≤ armRecess R s_x s_y k
        · simp only [hl, ↓reduceIte, Finset.card_singleton]; norm_num
        · simp only [hl, ↓reduceIte, Finset.card_empty]; norm_num
    have hint_tau : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        IntervalIntegrable (fun s_y : ℝ => if τ ≤ armRecess R s_x s_y k then (1 : ℝ) else 0) volume 0 1 ∧
        (∫ s_y in (0 : ℝ)..1, (if τ ≤ armRecess R s_x s_y k then (1 : ℝ) else 0)) = 1 - τ := by
      intro τ hτ0 hτ1
      have hsh := integral_card_Ioc_shift (N := armKbox R)
        (a := armF R (armColX s_x k) - hCut - 1 - armParity k)
        (b := armF R (armColX s_x k) - hCut - τ - armParity k)
        (by linarith)
        (by unfold armKbox hCut; push_cast; linarith)
        (by unfold armKbox hCut; push_cast; linarith)
      have hae : (fun s_y : ℝ => if τ ≤ armRecess R s_x s_y k then (1 : ℝ) else 0) =ᵐ[volume.restrict (Set.uIoc 0 1)]
          (fun s_y : ℝ => (((Finset.Icc (-(armKbox R : ℤ)) (armKbox R : ℤ)).filter
            (fun j : ℤ => armF R (armColX s_x k) - hCut - 1 - armParity k < (j : ℝ) + s_y ∧
              (j : ℝ) + s_y ≤ armF R (armColX s_x k) - hCut - τ - armParity k)).card : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s_y hs_y
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs_y
        exact recess_ge_iff_card_Ioc hR hs_y.1.le hs_y.2 hτ0 hτ1 hx
      have hint_ind : IntervalIntegrable (fun s_y : ℝ => if τ ≤ armRecess R s_x s_y k then (1 : ℝ) else 0) volume 0 1 := by
        rw [intervalIntegrable_iff] at hsh ⊢
        exact hsh.1.congr hae.symm
      refine ⟨hint_ind, ?_⟩
      rw [intervalIntegral.integral_congr_ae_restrict hae, hsh.2]; ring
    have hlo_int := hint_tau tLo (by unfold tLo; norm_num) (by unfold tLo; norm_num)
    have hdbl_int := hint_tau tDbl (by unfold tDbl; norm_num) (by unfold tDbl; norm_num)
    simp_rw [hcard_decomp]
    by_cases hmod : k % 4 = 0 ∨ k % 4 = 1
    · simp only [hmod, ↓reduceIte]
      refine ⟨hlo_int.1.add hdbl_int.1, ?_⟩
      rw [intervalIntegral.integral_add hlo_int.1 hdbl_int.1, hlo_int.2, hdbl_int.2]
    · simp only [hmod, ↓reduceIte, add_zero]
      exact hlo_int
  · simp only [hact, ↓reduceIte]
    have hemp : ∀ s_y : ℝ, addedForCol R s_x s_y k = ∅ := by
      intro s_y; unfold addedForCol; simp only [hact, ↓reduceIte]
    simp_rw [hemp]; simp

/-- Exact per-column gain `F_delta(s_x)` lower bound POINTWISE for every `s_x ∈ [0, dArm)` (`R ≥ 25000`). -/
private noncomputable def colDelta (R s_x : ℝ) (k : ℤ) : ℝ :=
  (if |armColX s_x k| ≤ R / 200 - 1 then
    if k % 4 = 0 ∨ k % 4 = 1 then (1 - tLo) + (1 - tDbl) else 1 - tLo
  else 0) -
  (if |armColX s_x k| ≤ R / 200 then hCut else 0)

private lemma colDelta_four_block {R s_x : ℝ} {k₀ : ℤ}
    (h0 : |armColX s_x k₀| ≤ R / 200 - 1)
    (h1 : |armColX s_x (k₀ + 1)| ≤ R / 200 - 1)
    (h2 : |armColX s_x (k₀ + 2)| ≤ R / 200 - 1)
    (h3 : |armColX s_x (k₀ + 3)| ≤ R / 200 - 1) :
    colDelta R s_x k₀ + colDelta R s_x (k₀ + 1) + colDelta R s_x (k₀ + 2) + colDelta R s_x (k₀ + 3) =
      17 / 250 := by
  have h0' : |armColX s_x k₀| ≤ R / 200 := by linarith
  have h1' : |armColX s_x (k₀ + 1)| ≤ R / 200 := by linarith
  have h2' : |armColX s_x (k₀ + 2)| ≤ R / 200 := by linarith
  have h3' : |armColX s_x (k₀ + 3)| ≤ R / 200 := by linarith
  unfold colDelta
  simp only [h0, h0', h1, h1', h2, h2', h3, h3', ↓reduceIte]
  have hm : k₀ % 4 = 0 ∨ k₀ % 4 = 1 ∨ k₀ % 4 = 2 ∨ k₀ % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · have m1 : (k₀ + 1) % 4 = 1 := by omega
    have m2 : (k₀ + 2) % 4 = 2 := by omega
    have m3 : (k₀ + 3) % 4 = 3 := by omega
    simp [h, m1, m2, m3, hCut, tLo, tDbl]; norm_num
  · have m1 : (k₀ + 1) % 4 = 2 := by omega
    have m2 : (k₀ + 2) % 4 = 3 := by omega
    have m3 : (k₀ + 3) % 4 = 0 := by omega
    simp [h, m1, m2, m3, hCut, tLo, tDbl]; norm_num
  · have m1 : (k₀ + 1) % 4 = 3 := by omega
    have m2 : (k₀ + 2) % 4 = 0 := by omega
    have m3 : (k₀ + 3) % 4 = 1 := by omega
    simp [h, m1, m2, m3, hCut, tLo, tDbl]; norm_num
  · have m1 : (k₀ + 1) % 4 = 0 := by omega
    have m2 : (k₀ + 2) % 4 = 1 := by omega
    have m3 : (k₀ + 3) % 4 = 2 := by omega
    simp [h, m1, m2, m3, hCut, tLo, tDbl]; norm_num

private lemma sum_colDelta_ge {R s_x : ℝ} (hR : 25000 ≤ R)
    (hsx0 : 0 ≤ s_x) (hsx1 : s_x < dArm) :
    (16 / (100000 * Real.sqrt 3)) * R ≤ ∑ k ∈ armColRange R, colDelta R s_x k := by
  -- Partition `armColRange R` into active columns (`|x_k| ≤ R/200 - 1`), edge columns, and outer (`0`)
  let A_act : Finset ℤ := (armColRange R).filter (fun k => |armColX s_x k| ≤ R / 200 - 1)
  let A_edge : Finset ℤ := (armColRange R).filter (fun k => R / 200 - 1 < |armColX s_x k| ∧ |armColX s_x k| ≤ R / 200)
  have hdisj : Disjoint A_act A_edge := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have a1 := (Finset.mem_filter.1 h1).2
    have a2 := (Finset.mem_filter.1 h2).2.1
    linarith
  have hsum_split : ∑ k ∈ armColRange R, colDelta R s_x k =
      (∑ k ∈ A_act, colDelta R s_x k) + (∑ k ∈ A_edge, colDelta R s_x k) := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
    intro k hk hnot
    rw [Finset.mem_union] at hnot
    push Not at hnot
    have hgt : R / 200 < |armColX s_x k| := by
      by_contra hle; push Not at hle
      by_cases h1 : |armColX s_x k| ≤ R / 200 - 1
      · exact hnot.1 (Finset.mem_filter.2 ⟨hk, h1⟩)
      · exact hnot.2 (Finset.mem_filter.2 ⟨hk, lt_of_not_ge h1, hle⟩)
    unfold colDelta
    have hn1 : ¬ |armColX s_x k| ≤ R / 200 - 1 := by linarith
    have hn2 : ¬ |armColX s_x k| ≤ R / 200 := by linarith
    simp only [hn1, hn2, ↓reduceIte]; ring
  -- Bound edge columns: at most 4 edge columns total (≤ 2 on each side), each `colDelta = -hCut`
  have hedge_card : A_edge.card ≤ 4 := by
    let E_pos : Finset ℤ := A_edge.filter (fun k => 0 ≤ armColX s_x k)
    let E_neg : Finset ℤ := A_edge.filter (fun k => armColX s_x k < 0)
    have hcard_split : A_edge.card = E_pos.card + E_neg.card := by
      have h := Finset.card_filter_add_card_filter_not (s := A_edge) (p := fun k => 0 ≤ armColX s_x k)
      have hneg : {k ∈ A_edge | ¬ 0 ≤ armColX s_x k} = E_neg := by
        ext k; simp [E_neg]
      rw [hneg] at h
      change E_pos.card + E_neg.card = A_edge.card at h
      omega
    have hpos_le2 : E_pos.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hne : E_pos.Nonempty := Finset.card_pos.1 (by omega)
      let kmin := E_pos.min' hne
      let kmax := E_pos.max' hne
      have hspan : 2 ≤ kmax - kmin := by
        have hsub : E_pos ⊆ Finset.Icc kmin kmax := fun k hk =>
          Finset.mem_Icc.2 ⟨Finset.min'_le E_pos k hk, Finset.le_max' E_pos k hk⟩
        have hc := Finset.card_le_card hsub
        rw [Int.card_Icc] at hc
        omega
      have hm1 := Finset.mem_filter.1 (E_pos.min'_mem hne)
      have hm2 := Finset.mem_filter.1 (E_pos.max'_mem hne)
      have hlo : R / 200 - 1 < armColX s_x kmin := by
        have := (Finset.mem_filter.1 hm1.1).2.1
        rwa [abs_of_nonneg hm1.2] at this
      have hhi : armColX s_x kmax ≤ R / 200 := by
        have := (Finset.mem_filter.1 hm2.1).2.2
        rwa [abs_of_nonneg hm2.2] at this
      have hdiff : 2 * dArm ≤ armColX s_x kmax - armColX s_x kmin := by
        unfold armColX
        have h2r : (2 : ℝ) ≤ (kmax : ℝ) - (kmin : ℝ) := by exact_mod_cast hspan
        nlinarith [dArm_pos]
      linarith [dArm_gt]
    have hneg_le2 : E_neg.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hne : E_neg.Nonempty := Finset.card_pos.1 (by omega)
      let kmin := E_neg.min' hne
      let kmax := E_neg.max' hne
      have hspan : 2 ≤ kmax - kmin := by
        have hsub : E_neg ⊆ Finset.Icc kmin kmax := fun k hk =>
          Finset.mem_Icc.2 ⟨Finset.min'_le E_neg k hk, Finset.le_max' E_neg k hk⟩
        have hc := Finset.card_le_card hsub
        rw [Int.card_Icc] at hc
        omega
      have hm1 := Finset.mem_filter.1 (E_neg.min'_mem hne)
      have hm2 := Finset.mem_filter.1 (E_neg.max'_mem hne)
      have hlo : -(R / 200) ≤ armColX s_x kmin := by
        have := (Finset.mem_filter.1 hm1.1).2.2
        rw [abs_of_neg hm1.2] at this; linarith
      have hhi : armColX s_x kmax < -(R / 200 - 1) := by
        have := (Finset.mem_filter.1 hm2.1).2.1
        rw [abs_of_neg hm2.2] at this; linarith
      have hdiff : 2 * dArm ≤ armColX s_x kmax - armColX s_x kmin := by
        unfold armColX
        have h2r : (2 : ℝ) ≤ (kmax : ℝ) - (kmin : ℝ) := by exact_mod_cast hspan
        nlinarith [dArm_pos]
      linarith [dArm_gt]
    omega
  have hedge_sum : -(4 * hCut) ≤ ∑ k ∈ A_edge, colDelta R s_x k := by
    have hterm : ∀ k ∈ A_edge, colDelta R s_x k = -hCut := by
      intro k hk
      have h := (Finset.mem_filter.1 hk).2
      unfold colDelta
      have hn1 : ¬ |armColX s_x k| ≤ R / 200 - 1 := by linarith
      simp only [hn1, h.2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (A_edge.card : ℝ) ≤ 4 := by exact_mod_cast hedge_card
    unfold hCut at *; nlinarith
  -- Active columns form a contiguous interval `Icc k_lo k_hi`
  let k_lo : ℤ := Int.ceil ((-(R / 200 - 1) - s_x) / dArm)
  let k_hi : ℤ := Int.floor (((R / 200 - 1) - s_x) / dArm)
  have hact_eq : A_act = Finset.Icc k_lo k_hi := by
    ext k
    simp only [A_act, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hx⟩
      have habs := abs_le.1 hx
      unfold armColX at habs
      constructor
      · exact Int.ceil_le.2 ((div_le_iff₀ dArm_pos).2 (by linarith))
      · exact Int.le_floor.2 ((le_div_iff₀ dArm_pos).2 (by linarith))
    · rintro ⟨h1, h2⟩
      have hk_lo : (-(R / 200 - 1) - s_x) / dArm ≤ (k : ℝ) :=
        le_trans (Int.le_ceil _) (by exact_mod_cast h1)
      have hk_hi : (k : ℝ) ≤ ((R / 200 - 1) - s_x) / dArm :=
        le_trans (by exact_mod_cast h2) (Int.floor_le _)
      have hx : |armColX s_x k| ≤ R / 200 - 1 := by
        unfold armColX
        rw [abs_le]
        constructor
        · have := (div_le_iff₀ dArm_pos).1 hk_lo; linarith
        · have := (le_div_iff₀ dArm_pos).1 hk_hi; linarith
      exact ⟨mem_armColRange_of_colX_le (by linarith) hsx0 hsx1 (by linarith), hx⟩
  -- Lower bound `M := (k_hi - k_lo + 1).toNat`
  have hk_lo_lt : (k_lo : ℝ) < (-(R / 200 - 1) - s_x) / dArm + 1 := Int.ceil_lt_add_one _
  have hk_hi_gt : ((R / 200 - 1) - s_x) / dArm - 1 < (k_hi : ℝ) := Int.sub_one_lt_floor _
  have hM_real : (R / 100 - 2) / dArm - 1 ≤ (k_hi - k_lo + 1 : ℤ) := by
    push_cast
    have hdiff : ((R / 200 - 1) - s_x) / dArm - ((-(R / 200 - 1) - s_x) / dArm) =
        (R / 100 - 2) / dArm := by ring
    linarith
  have hk_le : k_lo ≤ k_hi := by
    have hpos : (1 : ℝ) < (k_hi - k_lo + 1 : ℤ) := by
      have : (200 : ℝ) < (R / 100 - 2) / dArm - 1 := by
        have hd : dArm < 1 := by linarith [dArm_lt]
        have : 248 ≤ R / 100 - 2 := by linarith
        have : 248 < (R / 100 - 2) / dArm := by
          rw [lt_div_iff₀ dArm_pos]; nlinarith
        linarith
      linarith
    have : (1 : ℤ) < k_hi - k_lo + 1 := by exact_mod_cast hpos
    omega
  set M : ℕ := (k_hi - k_lo + 1).toNat
  have hM_cast : (M : ℤ) = k_hi - k_lo + 1 := Int.toNat_of_nonneg (by omega)
  -- Group `Icc k_lo k_hi` into `q = M / 4` blocks of 4 plus `r = M % 4 ≤ 3` leftovers
  set q : ℕ := M / 4
  set rem : ℕ := M % 4
  have hM_eq : M = 4 * q + rem := (Nat.div_add_mod M 4).symm
  have hsum_Icc : ∑ k ∈ Finset.Icc k_lo k_hi, colDelta R s_x k =
      (∑ b ∈ Finset.range q,
        (colDelta R s_x (k_lo + 4 * (b : ℤ)) +
         colDelta R s_x (k_lo + 4 * (b : ℤ) + 1) +
         colDelta R s_x (k_lo + 4 * (b : ℤ) + 2) +
         colDelta R s_x (k_lo + 4 * (b : ℤ) + 3))) +
      (∑ i ∈ Finset.range rem, colDelta R s_x (k_lo + 4 * (q : ℤ) + (i : ℤ))) := by
    have h1 : ∑ k ∈ Finset.Icc k_lo k_hi, colDelta R s_x k =
        ∑ m ∈ Finset.range M, colDelta R s_x (k_lo + (m : ℤ)) := by
      refine Finset.sum_nbij' (fun k => (k - k_lo).toNat) (fun m => k_lo + (m : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro m hm; rw [Finset.mem_range] at hm; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
    rw [h1, hM_eq, Finset.sum_range_add]
    congr 1
    · induction q with
      | zero => simp
      | succ q' ih =>
        rw [show 4 * (q' + 1) = 4 * q' + 4 by omega, Finset.sum_range_add, ih,
            Finset.sum_range_succ]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        push_cast; ring_nf
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
  have hblocks : ∑ b ∈ Finset.range q,
      (colDelta R s_x (k_lo + 4 * (b : ℤ)) +
       colDelta R s_x (k_lo + 4 * (b : ℤ) + 1) +
       colDelta R s_x (k_lo + 4 * (b : ℤ) + 2) +
       colDelta R s_x (k_lo + 4 * (b : ℤ) + 3)) = (q : ℝ) * (17 / 250) := by
    have hmem : ∀ k ∈ Finset.Icc k_lo k_hi, |armColX s_x k| ≤ R / 200 - 1 := by
      intro k hk; rw [← hact_eq] at hk; exact (Finset.mem_filter.1 hk).2
    have hterm : ∀ b ∈ Finset.range q,
        colDelta R s_x (k_lo + 4 * (b : ℤ)) +
        colDelta R s_x (k_lo + 4 * (b : ℤ) + 1) +
        colDelta R s_x (k_lo + 4 * (b : ℤ) + 2) +
        colDelta R s_x (k_lo + 4 * (b : ℤ) + 3) = 17 / 250 := by
      intro b hb
      rw [Finset.mem_range] at hb
      exact colDelta_four_block
        (hmem _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
        (hmem _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
        (hmem _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
        (hmem _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrem_ge : -(21 / 500 : ℝ) ≤ ∑ i ∈ Finset.range rem, colDelta R s_x (k_lo + 4 * (q : ℤ) + (i : ℤ)) := by
    have hterm : ∀ i ∈ Finset.range rem, -(7 / 500 : ℝ) ≤ colDelta R s_x (k_lo + 4 * (q : ℤ) + (i : ℤ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hmem : k_lo + 4 * (q : ℤ) + (i : ℤ) ∈ A_act := by
        rw [hact_eq, Finset.mem_Icc]; omega
      have hact := (Finset.mem_filter.1 hmem).2
      unfold colDelta
      have hcap : |armColX s_x (k_lo + 4 * (q : ℤ) + (i : ℤ))| ≤ R / 200 := by linarith
      simp only [hact, hcap, ↓reduceIte]
      split_ifs <;> simp only [hCut, tLo, tDbl] <;> norm_num
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hrem3 : (rem : ℝ) ≤ 3 := by
      have : rem < 4 := Nat.mod_lt M (by omega)
      exact_mod_cast (by omega : rem ≤ 3)
    nlinarith
  have hq_real : ((M : ℝ) - 3) / 4 ≤ (q : ℝ) := by
    have hrem3 : (rem : ℝ) ≤ 3 := by
      have : rem < 4 := Nat.mod_lt M (by omega)
      exact_mod_cast (by omega : rem ≤ 3)
    have hMe : (M : ℝ) = 4 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hM_eq
    linarith
  have hM_r : (R / 100 - 2) / dArm - 1 ≤ (M : ℝ) := by
    have : ((M : ℤ) : ℝ) = ((k_hi - k_lo + 1 : ℤ) : ℝ) := by exact_mod_cast hM_cast
    simpa using hM_real.trans_eq this.symm
  -- Combine all bounds cleanly using `dArm = √3 / 2`
  have hfinal : (16 / (100000 * Real.sqrt 3)) * R ≤
      (q : ℝ) * (17 / 250) - 21 / 500 - 4 * hCut := by
    have hd_pos : 0 < dArm := dArm_pos
    have htarget : (16 / (100000 * Real.sqrt 3)) * R = (8 / (100000 * dArm)) * R := by
      unfold dArm; field_simp [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3) |>.ne']; ring
    rw [htarget]
    -- Multiply both sides by `dArm > 0`!
    suffices hmul : (8 / 100000 : ℝ) * R ≤ ((q : ℝ) * (17 / 250) - 21 / 500 - 4 * hCut) * dArm by
      have h1 : (8 / (100000 * dArm)) * R * dArm = (8 / 100000 : ℝ) * R := by
        field_simp [hd_pos.ne']
      exact le_of_mul_le_mul_right (by linarith) hd_pos
    have hMd : R / 100 - 2 - dArm ≤ (M : ℝ) * dArm := by
      have h1 := mul_le_mul_of_nonneg_right hM_r hd_pos.le
      have h2 : ((R / 100 - 2) / dArm - 1) * dArm = R / 100 - 2 - dArm := by
        field_simp [hd_pos.ne']
      linarith
    have hqd : (R / 100 - 2 - 4 * dArm) / 4 ≤ (q : ℝ) * dArm := by
      nlinarith [hq_real, hd_pos]
    unfold hCut
    nlinarith [dArm_lt, hR]
  rw [hsum_split, hact_eq, hsum_Icc, hblocks]
  linarith

/-- Exact 1D semicircle integral `∫ x in (-R)..R, 2 * √(R^2 - x^2) = π * R^2`. -/
private lemma integral_two_mul_armF {R : ℝ} (hR : 0 < R) :
    (∫ x in (-R)..R, 2 * armF R x) = Real.pi * R ^ 2 := by
  -- Change of variable `x = R * sin θ` on `[-π/2, π/2]`
  let g : ℝ → ℝ := fun θ => R * Real.sin θ
  have hg_deriv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt g (R * Real.cos θ) θ := fun θ _ =>
    (Real.hasDerivAt_sin θ).const_mul R
  have hg'_cont : ContinuousOn (fun θ => R * Real.cos θ) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hf_cont : Continuous (fun x : ℝ => 2 * armF R x) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hsub := intervalIntegral.integral_comp_mul_deriv hg_deriv hg'_cont hf_cont
  have hg_a : g (-(Real.pi / 2)) = -R := by simp [g]
  have hg_b : g (Real.pi / 2) = R := by simp [g]
  rw [hg_a, hg_b] at hsub
  rw [← hsub]
  have hintegrand : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      ((fun x : ℝ => 2 * armF R x) ∘ g) θ * (R * Real.cos θ) = 2 * R ^ 2 * Real.cos θ ^ 2 := by
    intro θ hθ
    dsimp only [Function.comp_apply]
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsq : R ^ 2 - (g θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      dsimp [g]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    unfold armF
    rw [hsq, Real.sqrt_sq (mul_nonneg hR.le hcos_nn)]
    ring
  rw [intervalIntegral.integral_congr hintegrand]
  -- Evaluate `∫_{-π/2}^{π/2} 2 R^2 cos^2 θ dθ = π R^2` via FTC (`F(θ) = R^2 (θ + sin θ cos θ)`)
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
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rwa [heq] at h2
  have hF_int : IntervalIntegrable (fun θ => 2 * R ^ 2 * Real.cos θ ^ 2) volume
      (-(Real.pi / 2)) (Real.pi / 2) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int]
  simp only [F, Real.cos_pi_div_two, Real.cos_neg, mul_zero, add_zero]
  ring

/-- Exact `s_x ∈ [0, dArm]` integral of the continuous base slice sum equals `π * R^2`. -/
private lemma integral_base_slice_sx {R : ℝ} (hR : 1000 ≤ R) :
    IntervalIntegrable (fun s_x : ℝ =>
      ∑ k ∈ armColRange R, (if |armColX s_x k| ≤ R then 2 * armF R (armColX s_x k) else 0))
      volume 0 dArm ∧
    (∫ s_x in (0 : ℝ)..dArm,
      ∑ k ∈ armColRange R, (if |armColX s_x k| ≤ R then 2 * armF R (armColX s_x k) else 0)) =
      Real.pi * R ^ 2 := by
  let h : ℝ → ℝ := fun x => if |x| ≤ R then 2 * armF R x else 0
  have hh_cont : Continuous h := by
    have h2 : Continuous (fun x : ℝ => 2 * armF R x) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    -- Note `armF R x = Real.sqrt (R^2 - x^2) = 0` when `|x| ≥ R`! So `h x = 2 * armF R x` everywhere!
    have heq : h = fun x => 2 * armF R x := by
      ext x
      dsimp [h, armF]
      split_ifs with hx
      · rfl
      · have hgt : R < |x| := lt_of_not_ge hx
        have hle0 : R ^ 2 - x ^ 2 ≤ 0 := by
          rw [← sq_abs x]; nlinarith [abs_nonneg x]
        rw [Real.sqrt_eq_zero_of_nonpos hle0, mul_zero]
    rw [heq]; exact h2
  have hterm_cont : ∀ k : ℤ, Continuous (fun s_x : ℝ => h (armColX s_x k)) := fun k =>
    hh_cont.comp (continuous_const.add continuous_id)
  have hterm_int : ∀ k : ℤ, IntervalIntegrable (fun s_x : ℝ => h (armColX s_x k)) volume 0 dArm :=
    fun k => (hterm_cont k).intervalIntegrable 0 dArm
  refine ⟨intervalIntegrable_finset_sum _ fun k _ => hterm_int k, ?_⟩
  rw [intervalIntegral_finset_sum _ (fun k _ => hterm_int k)]
  have hshift : ∀ k : ℤ,
      (∫ s_x in (0 : ℝ)..dArm, h (armColX s_x k)) =
        ∫ x in (dArm * (k : ℝ))..(dArm * ((k : ℝ) + 1)), h x := by
    intro k
    have hc := intervalIntegral.integral_comp_add_left h (dArm * (k : ℝ)) (a := (0 : ℝ)) (b := dArm)
    have heq : dArm * (k : ℝ) + dArm = dArm * ((k : ℝ) + 1) := by ring
    simp only [armColX, add_zero, heq] at hc ⊢
    exact hc
  simp_rw [hshift]
  set K : ℕ := armKbox R
  let f : ℕ → ℝ := fun m => dArm * (-(K : ℝ) + (m : ℝ))
  have hbij : ∑ k ∈ armColRange R, (∫ x in (dArm * (k : ℝ))..(dArm * ((k : ℝ) + 1)), h x) =
      ∑ m ∈ Finset.range (2 * K + 1), (∫ x in f m..f (m + 1), h x) := by
    refine Finset.sum_nbij' (fun k => (k + (K : ℤ)).toNat) (fun m => (m : ℤ) - (K : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro k hk; unfold armColRange at hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro m hm; rw [Finset.mem_range] at hm; unfold armColRange; rw [Finset.mem_Icc]; omega
    · intro k hk; unfold armColRange at hk; rw [Finset.mem_Icc] at hk; omega
    · intro m hm; rw [Finset.mem_range] at hm; omega
    · intro k hk
      unfold armColRange at hk; rw [Finset.mem_Icc] at hk
      have h1 : f ((k + (K : ℤ)).toNat) = dArm * (k : ℝ) := by
        dsimp [f]
        have hz : (((k + (K : ℤ)).toNat : ℤ)) = k + (K : ℤ) := Int.toNat_of_nonneg (by omega)
        have hzn : (((k + (K : ℤ)).toNat : ℕ) : ℝ) = (k : ℝ) + (K : ℝ) := by exact_mod_cast hz
        rw [hzn]; ring
      have h2 : f ((k + (K : ℤ)).toNat + 1) = dArm * ((k : ℝ) + 1) := by
        dsimp [f] at h1 ⊢; push_cast; linarith
      rw [h1, h2]
  rw [hbij, intervalIntegral.sum_integral_adjacent_intervals (fun m _ => hh_cont.intervalIntegrable _ _)]
  have hf0 : f 0 = -(dArm * (K : ℝ)) := by simp [f]
  have hf1 : f (2 * K + 1) = dArm * ((K : ℝ) + 1) := by dsimp [f]; push_cast; ring
  rw [hf0, hf1]
  have hK_ge : R ≤ dArm * (K : ℝ) := by
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have hK_r : 2 * R + 5 ≤ (K : ℝ) := by dsimp [K, armKbox]; push_cast; linarith
    nlinarith [dArm_gt]
  have h1 : (∫ x in (-(dArm * (K : ℝ)))..(dArm * ((K : ℝ) + 1)), h x) =
      (∫ x in (-(dArm * (K : ℝ)))..(-R), h x) +
      (∫ x in (-R)..R, h x) +
      (∫ x in R..(dArm * ((K : ℝ) + 1)), h x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)]
  have hleft0 : (∫ x in (-(dArm * (K : ℝ)))..(-R), h x) = 0 := by
    have hzero : ∀ x ∈ Set.uIcc (-(dArm * (K : ℝ))) (-R), h x = 0 := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp [h]
      by_cases habs : |x| ≤ R
      · have hx_eq : x = -R := by linarith [hx.2, (abs_le.1 habs).1]
        subst hx_eq; simp [armF]
      · simp only [habs, ↓reduceIte]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hright0 : (∫ x in R..(dArm * ((K : ℝ) + 1)), h x) = 0 := by
    have hzero : ∀ x ∈ Set.uIcc R (dArm * ((K : ℝ) + 1)), h x = 0 := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith [dArm_pos])] at hx
      dsimp [h]
      by_cases habs : |x| ≤ R
      · have hx_eq : x = R := by linarith [hx.1, (abs_le.1 habs).2]
        subst hx_eq; simp [armF]
      · simp only [habs, ↓reduceIte]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hmid : (∫ x in (-R)..R, h x) = ∫ x in (-R)..R, 2 * armF R x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    dsimp [h]
    have habs : |x| ≤ R := abs_le.2 hx
    simp only [habs, ↓reduceIte]
  rw [h1, hleft0, hright0, hmid, zero_add, add_zero]
  exact integral_two_mul_armF (by linarith)

/-! ### 4. Main Lower-Bound Theorems & Schürmann (2002) Unconditional Lattice Exclusion -/

/-- **Closed-Form Armchair Pocket-Doubling Packing Bound (`R ≥ 25000`):**
For every radius `R ≥ 25000`, there exists a unit-separated finite planar point set `S ⊂ B(0, R)`
exceeding the Thue / `A₂`-averaging area benchmark `(2π / √3) R²` by at least
`(16 / (100000 √3)) R` points. -/
theorem exists_armchair_pack_gt_thue {R : ℝ} (hR : 25000 ≤ R) :
    ∃ S : Finset Plane, IsSeparated' 1 (S : Set Plane) ∧
      (∀ p ∈ S, ‖p‖ ≤ R) ∧
      (2 * Real.pi / Real.sqrt 3) * R ^ 2 + (16 / (100000 * Real.sqrt 3)) * R ≤ (S.card : ℝ) := by
  have hR1000 : 1000 ≤ R := by linarith
  have hbase_sx := integral_base_slice_sx hR1000
  have hge_sx : ((2 * Real.pi / Real.sqrt 3) * R ^ 2) * (dArm - 0) ≤
      ∫ s_x in (0 : ℝ)..dArm,
        ∑ k ∈ armColRange R, (if |armColX s_x k| ≤ R then 2 * armF R (armColX s_x k) else 0) := by
    rw [hbase_sx.2, sub_zero]
    unfold dArm
    have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have heq : (2 * Real.pi / Real.sqrt 3) * R ^ 2 * (Real.sqrt 3 / 2) = Real.pi * R ^ 2 := by
      field_simp [hsqrt3]
    linarith
  obtain ⟨s_x, hsx_mem, hsx_ge⟩ := exists_ge_of_integral_ge dArm_pos hbase_sx.1 hge_sx
  have hsx0 : 0 ≤ s_x := hsx_mem.1
  have hsx1 : s_x < dArm := hsx_mem.2
  have hterm_int : ∀ k ∈ armColRange R,
      IntervalIntegrable (fun s_y : ℝ =>
        ((baseIdxForCol R s_x s_y k).card : ℝ) +
        ((addedForCol R s_x s_y k).card : ℝ) -
        ((removedIdxForCol R s_x s_y k).card : ℝ)) volume 0 1 := by
    intro k _
    exact ((integral_baseIdxForCol hR1000 hsx0 hsx1 k).1.add
      (integral_addedForCol hR1000 k).1).sub (integral_removedIdxForCol hR1000 k).1
  have hpack_int : IntervalIntegrable (fun s_y : ℝ => ((armchairPack R s_x s_y).card : ℝ)) volume 0 1 := by
    have heq : (fun s_y : ℝ => ((armchairPack R s_x s_y).card : ℝ)) =
        (fun s_y : ℝ => ∑ k ∈ armColRange R,
          (((baseIdxForCol R s_x s_y k).card : ℝ) +
            ((addedForCol R s_x s_y k).card : ℝ) -
            ((removedIdxForCol R s_x s_y k).card : ℝ))) :=
      funext fun s_y => armchairPack_card_eq hR1000
    rw [heq]
    exact intervalIntegrable_finset_sum _ hterm_int
  have hpack_val : (∫ s_y in (0 : ℝ)..1, ((armchairPack R s_x s_y).card : ℝ)) =
      (∑ k ∈ armColRange R, (if |armColX s_x k| ≤ R then 2 * armF R (armColX s_x k) else 0)) +
      (∑ k ∈ armColRange R, colDelta R s_x k) := by
    simp_rw [armchairPack_card_eq hR1000]
    rw [intervalIntegral_finset_sum _ hterm_int, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hb := integral_baseIdxForCol hR1000 hsx0 hsx1 k
    have ha := integral_addedForCol (s_x := s_x) hR1000 k
    have hr := integral_removedIdxForCol (s_x := s_x) hR1000 k
    rw [intervalIntegral.integral_sub (hb.1.add ha.1) hr.1,
        intervalIntegral.integral_add hb.1 ha.1, hb.2, ha.2, hr.2]
    unfold colDelta; ring
  have hdelta_ge := sum_colDelta_ge hR hsx0 hsx1
  have hge_sy : ((2 * Real.pi / Real.sqrt 3) * R ^ 2 + (16 / (100000 * Real.sqrt 3)) * R) * (1 - 0) ≤
      ∫ s_y in (0 : ℝ)..1, ((armchairPack R s_x s_y).card : ℝ) := by
    rw [hpack_val]; linarith
  obtain ⟨s_y, _, hsy_ge⟩ := exists_ge_of_integral_ge (by norm_num : (0 : ℝ) < 1) hpack_int hge_sy
  exact ⟨armchairPack R s_x s_y, armchairPack_isSeparated hR1000,
    fun p hp => armchairPack_norm_le hR1000 hp, hsy_ge⟩

/-- **Uniform Positive Lower Bound on the Second-Order Diameter Defect:**
For all sufficiently large `n`, `secondOrderDefect n ≥ 1 / 100000`.
*(To our knowledge, an explicit uniform positive lower bound on `√((2√3/π) n) - minDiam n`
has not previously been stated; see module docstring for attribution.)* -/
theorem eventually_secondOrderDefect_ge :
    ∀ᶠ n in Filter.atTop, (1 / 100000 : ℝ) ≤ secondOrderDefect n := by
  rw [Filter.eventually_atTop]
  refine ⟨3000000000, fun n hn => ?_⟩
  have hn_r : (3000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set T : ℝ := Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))
  have hT_sq : T ^ 2 = (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hT_ge : (50002 : ℝ) ≤ T := by
    have h1 : (50002 : ℝ) ^ 2 ≤ (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by
      have hcoef : (1 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
        rw [one_lt_div Real.pi_pos]; linarith [sqrt3_gt, hpi_lt]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))]
  set R : ℝ := T / 2 - 1 / 200000
  have hR_ge : (25000 : ℝ) ≤ R := by dsimp [R]; linarith
  obtain ⟨S, hsep, hnorm, hcard_ge⟩ := exists_armchair_pack_gt_thue hR_ge
  -- Show `(n : ℝ) ≤ (S.card : ℝ)`!
  have hn_le_S : n ≤ S.card := by
    suffices hreal : (n : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hreal
    have hcoeff_eq : (2 * Real.pi / Real.sqrt 3) * (T / 2) ^ 2 = (n : ℝ) := by
      have h1 : (T / 2) ^ 2 = T ^ 2 / 4 := by ring
      rw [h1, hT_sq]
      field_simp [Real.pi_pos.ne', hrt3_pos.ne']; ring
    have hdiff : (2 * Real.pi / Real.sqrt 3) * R ^ 2 + (16 / (100000 * Real.sqrt 3)) * R - (n : ℝ) =
        ((16 - 2 * Real.pi) * T / 2 - (16 - Real.pi) / 200000) / (100000 * Real.sqrt 3) := by
      rw [← hcoeff_eq]; dsimp [R]
      field_simp [hrt3_pos.ne']; ring
    have hnum_pos : 0 ≤ (16 - 2 * Real.pi) * T / 2 - (16 - Real.pi) / 200000 := by
      nlinarith [hpi_lt, hpi_gt, hT_ge]
    have hge0 : 0 ≤ (2 * Real.pi / Real.sqrt 3) * R ^ 2 + (16 / (100000 * Real.sqrt 3)) * R - (n : ℝ) := by
      rw [hdiff]
      exact div_nonneg hnum_pos (by positivity)
    linarith
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hn_le_S
  have hAsep : IsSeparated' 1 (A : Set Plane) :=
    hsep.mono (Finset.coe_subset.2 hAsub)
  have hAmem : A ∈ separatedSets n := ⟨hAcard, hAsep⟩
  have hAdiam : Metric.diam (A : Set Plane) ≤ 2 * R := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
    have hx' := hnorm x (hAsub hx)
    have hy' := hnorm y (hAsub hy)
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add hx' hy'
      _ = 2 * R := by ring
  have hmin_le : minDiam n ≤ 2 * R := (minDiam_le_of_mem hAmem).trans hAdiam
  unfold secondOrderDefect
  dsimp [R, T] at hmin_le ⊢
  linarith

/-- Existential form: `∃ δ > 0, ∀ᶠ n in Filter.atTop, δ ≤ secondOrderDefect n`. -/
theorem exists_pos_eventually_secondOrderDefect_ge :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Filter.atTop, δ ≤ secondOrderDefect n :=
  ⟨1 / 100000, by norm_num, eventually_secondOrderDefect_ge⟩

/-- Helper: a planar lattice with `covolume v₁ v₂ = 0` is collinear. -/
private lemma collinear_planarLattice_of_covolume_eq_zero {v₁ v₂ : Plane}
    (hcov : covolume v₁ v₂ = 0) :
    Collinear ℝ (planarLattice v₁ v₂) := by
  have hdet : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := abs_eq_zero.1 hcov
  by_cases hv1 : v₁ = 0
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, v₂, fun p hp => ?_⟩
    rcases hp with ⟨⟨a, b⟩, rfl⟩
    refine ⟨(b : ℝ), ?_⟩
    simp [hv1]
  · have hv1_ne : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
      by_contra h; push Not at h
      apply hv1; ext i; fin_cases i <;> simp [h.1, h.2]
    have hex_c : ∃ c : ℝ, v₂ = c • v₁ := by
      rcases hv1_ne with h0 | h1
      · refine ⟨v₂ 0 / v₁ 0, ?_⟩
        ext i; fin_cases i
        · simp [PiLp.smul_apply, div_mul_cancel₀ _ h0]
        · change v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1
          field_simp [h0]; linarith
      · refine ⟨v₂ 1 / v₁ 1, ?_⟩
        ext i; fin_cases i
        · change v₂ 0 = (v₂ 1 / v₁ 1) * v₁ 0
          field_simp [h1]; linarith
        · simp [PiLp.smul_apply, div_mul_cancel₀ _ h1]
    rcases hex_c with ⟨c, hc⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, v₁, fun p hp => ?_⟩
    rcases hp with ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a : ℝ) + (b : ℝ) * c, ?_⟩
    dsimp only
    rw [hc, vadd_eq_add, add_zero, smul_smul, ← add_smul]

/-- **Schürmann (2002) Unconditional Non-Lattice Theorem (Formalized in Lean 4):**
For all sufficiently large `n`, NO `n`-point diameter minimiser is congruent to a subset of ANY
unit-separated planar lattice `Λ = planarLattice v₁ v₂` (including `A₂` and degenerate bases),
with **no** `h n < ⊤` hypothesis required.
*(Non-lattice structure of minimal-diameter packings for large `n` was proved by Achill Schürmann,
Discrete Comput. Geom. 28 (2002), 389–403, answering a question of Erdős; here we give a
self-contained formal proof via `eventually_secondOrderDefect_ge` and `LatticeSecondOrder`.)* -/
theorem eventually_not_isLatticeSubset_of_isMinimiser :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
        ¬ IsLatticeSubset v₁ v₂ A := by
  set δ : ℝ := 1 / 100000
  have hδ : 0 < δ := by norm_num
  set N₁ : ℕ := max 3 (max 2 (Nat.ceil ((4500 / δ) ^ 6) + 1))
  filter_upwards [eventually_secondOrderDefect_ge, Filter.eventually_ge_atTop N₁] with n hdef hn
  intro A hA v₁ v₂ hlat_sep ⟨f, hf⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_lat : max 2 (Nat.ceil ((4500 / δ) ^ 6) + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hf_img : ((A.image f : Finset Plane) : Set Plane) ⊆ planarLattice v₁ v₂ := by
    rw [Finset.coe_image]; exact hf
  by_cases hcov : covolume v₁ v₂ = 0
  · -- Degenerate basis: `planarLattice v₁ v₂` is collinear, contradicting `not_collinear_of_isMinimiser_three`
    have hAf : IsMinimiser n (A.image f) := isMinimiser_image_isometry hA f
    have hncol : ¬ Collinear ℝ ((A.image f : Finset Plane) : Set Plane) :=
      not_collinear_of_isMinimiser_three hn3 hAf
    exact hncol ((collinear_planarLattice_of_covolume_eq_zero hcov).subset hf_img)
  · -- Nondegenerate basis: `IsSeparated' 1 (planarLattice v₁ v₂)` implies `hsep` directly!
    have hsep_ab : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖ := by
      intro a b hab
      have hne0 : (a : ℝ) • v₁ + (b : ℝ) • v₂ ≠ 0 := by
        intro h0
        have h0x : (a : ℝ) * v₁ 0 + (b : ℝ) * v₂ 0 = 0 := by
          have := congrArg (fun p : Plane => p 0) h0; simpa using this
        have h0y : (a : ℝ) * v₁ 1 + (b : ℝ) * v₂ 1 = 0 := by
          have := congrArg (fun p : Plane => p 1) h0; simpa using this
        have hdet_ne : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 ≠ 0 := fun hd =>
          hcov (by unfold covolume; rw [hd, abs_zero])
        have ha0 : (a : ℝ) = 0 := by
          have : (a : ℝ) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0 := by
            calc (a : ℝ) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1)
                = ((a : ℝ) * v₁ 0 + (b : ℝ) * v₂ 0) * v₂ 1 -
                  ((a : ℝ) * v₁ 1 + (b : ℝ) * v₂ 1) * v₂ 0 := by ring
              _ = 0 := by rw [h0x, h0y]; ring
          exact (mul_eq_zero.1 this).resolve_right hdet_ne
        have hb0 : (b : ℝ) = 0 := by
          have : (b : ℝ) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) = 0 := by
            calc (b : ℝ) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1)
                = v₁ 0 * ((a : ℝ) * v₁ 1 + (b : ℝ) * v₂ 1) -
                  v₁ 1 * ((a : ℝ) * v₁ 0 + (b : ℝ) * v₂ 0) := by ring
              _ = 0 := by rw [h0x, h0y]; ring
          exact (mul_eq_zero.1 this).resolve_right hdet_ne
        have ha : a = 0 := by exact_mod_cast ha0
        have hb : b = 0 := by exact_mod_cast hb0
        exact hab (Prod.ext ha hb)
      have hmem1 : (a : ℝ) • v₁ + (b : ℝ) • v₂ ∈ planarLattice v₁ v₂ := ⟨(a, b), rfl⟩
      have hmem0 : (0 : Plane) ∈ planarLattice v₁ v₂ := ⟨(0, 0), by simp⟩
      have hd := (isSeparated'_one_iff_dist (s := planarLattice v₁ v₂)).1 hlat_sep hmem1 hmem0 hne0
      simpa [dist_zero_right] using hd
    exact not_lattice_minimiser_of_secondOrderDefect_ge hδ hn_lat hdef v₁ v₂ hsep_ab hA f hf_img

/-- Specialization of `eventually_not_isLatticeSubset_of_isMinimiser` to the triangular lattice `A₂`. -/
theorem eventually_not_isTriangularLatticeSubset_of_isMinimiser :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ¬ IsTriangularLatticeSubset A := by
  let e₁ : Plane := !₂[1, 0]
  let e₂ : Plane := !₂[(1 : ℝ) / 2, Real.sqrt 3 / 2]
  have hlat_eq : planarLattice e₁ e₂ = a2Lattice := by
    ext p
    simp only [planarLattice, a2Lattice, Set.mem_range]
    refine exists_congr fun q => ?_
    suffices hq : (q.1 : ℝ) • e₁ + (q.2 : ℝ) • e₂ = a2Vec q by rw [hq]
    ext i; fin_cases i
    · simp [e₁, e₂, a2Vec]; ring
    · simp [e₁, e₂, a2Vec]
  have hsep : IsSeparated' 1 (planarLattice e₁ e₂) := by
    rw [hlat_eq, isSeparated'_one_iff_dist]
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
    exact one_le_dist_a2Vec (fun h => hne (congrArg a2Vec h))
  filter_upwards [eventually_not_isLatticeSubset_of_isMinimiser] with n hn A hA ⟨f, hf⟩
  exact hn A hA e₁ e₂ hsep ⟨f, by rwa [hlat_eq]⟩

/-! ### 5. General Upper Bounds on `secondOrderDefect n` (Formal Weak-Constant Oler–Groemer Bound) -/

/-- **Quantitative Upper Bound on `secondOrderDefect n` (`n ≥ 3`):**
Combining `VoronoiPacking.card_le_voronoi_packing` with `HullDefectScaling`'s isodiametric area and
perimeter bounds yields `secondOrderDefect n ≤ 1 + 1 / (16 * minDiam n)` for all `n ≥ 3`.
*(This is a formal, weaker-constant `limsup ≤ 1` instance (cf. Bondarenko–Hardin–Saff 2014,
*Proc. Amer. Math. Soc.* 142(3), 981–988: `secondOrderDefect n ≤ 2`) of the classical Oler 1961 /
Groemer 1960 / Folkman–Graham 1969 area–perimeter packing inequality, which together with the
isodiametric and Barbier inequalities yields `limsup ≤ √3 / 2`, subsequently formalized in
`Erdos103/SharpOler.lean`.)* -/
theorem secondOrderDefect_le_one_add_inv {n : ℕ} (hn : 3 ≤ n) :
    secondOrderDefect n ≤ 1 + 1 / (16 * minDiam n) := by
  obtain ⟨A, hA⟩ := exists_isMinimiser n
  have hD_eq : Metric.diam (A : Set Plane) = minDiam n := hA.diam_eq
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := by
    intro x hx y hy
    rw [← hD_eq]
    exact Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hpack := VoronoiPacking.card_le_voronoi_packing hA.1.2 P
  rw [hA.1.1] at hpack
  have harea : VoronoiPacking.polyArea P ≤ (Real.pi / 4) * minDiam n ^ 2 := by
    have h1 := polyArea_le_isodiametric_deficit P hD_pos.le hdiam_E
    have hpos_def : 0 ≤ Real.pi ^ 3 / (32 * ((extremePts A).card : ℝ) ^ 2) * minDiam n ^ 2 := by
      positivity
    linarith
  have hperim : VoronoiPacking.polyPerim P ≤ Real.pi * minDiam n := polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hn_bound : (n : ℝ) ≤
      (Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 +
      (Real.pi / Real.sqrt 3) * minDiam n + 1 := by
    have h1 : (2 / Real.sqrt 3) * VoronoiPacking.polyArea P ≤ (Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 := by
      have := mul_le_mul_of_nonneg_left harea (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
      have heq : (2 / Real.sqrt 3) * (Real.pi / 4 * minDiam n ^ 2) =
          (Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 := by ring
      linarith
    have h2 : (1 / Real.sqrt 3) * VoronoiPacking.polyPerim P ≤ (Real.pi / Real.sqrt 3) * minDiam n := by
      have := mul_le_mul_of_nonneg_left hperim (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)
      have heq : (1 / Real.sqrt 3) * (Real.pi * minDiam n) = (Real.pi / Real.sqrt 3) * minDiam n := by ring
      linarith
    linarith
  have hscaled : (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) ≤
      (minDiam n + 1) ^ 2 + (2 * Real.sqrt 3 / Real.pi - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hn_bound (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3 / Real.pi)
    have hrhs : (2 * Real.sqrt 3 / Real.pi) *
        ((Real.pi / (2 * Real.sqrt 3)) * minDiam n ^ 2 +
          (Real.pi / Real.sqrt 3) * minDiam n + 1) =
        (minDiam n + 1) ^ 2 + (2 * Real.sqrt 3 / Real.pi - 1) := by
      field_simp [Real.pi_pos.ne', hrt3_pos.ne']; ring
    linarith
  have hconst_lt : 2 * Real.sqrt 3 / Real.pi - 1 < 1 / 8 := by
    have h1 : 2 * Real.sqrt 3 < (9 / 8 : ℝ) * Real.pi := by
      linarith [sqrt3_lt, Real.pi_gt_d2]
    have h2 : 2 * Real.sqrt 3 / Real.pi < 9 / 8 := (div_lt_iff₀ Real.pi_pos).2 h1
    linarith
  have hsq_lt : (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) ≤ (minDiam n + 1 + 1 / (16 * minDiam n)) ^ 2 := by
    have hexp : (minDiam n + 1 + 1 / (16 * minDiam n)) ^ 2 - (minDiam n + 1) ^ 2 =
        1 / 8 + 1 / (8 * minDiam n) + 1 / (256 * minDiam n ^ 2) := by
      field_simp [hD_pos.ne']; ring
    have hpos1 : 0 < 1 / (8 * minDiam n) := by positivity
    have hpos2 : 0 < 1 / (256 * minDiam n ^ 2) := by positivity
    linarith
  have hsqrt_le : Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) ≤
      minDiam n + 1 + 1 / (16 * minDiam n) := by
    have hnn : 0 ≤ minDiam n + 1 + 1 / (16 * minDiam n) := by positivity
    calc Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))
        ≤ Real.sqrt ((minDiam n + 1 + 1 / (16 * minDiam n)) ^ 2) := Real.sqrt_le_sqrt hsq_lt
      _ = minDiam n + 1 + 1 / (16 * minDiam n) := Real.sqrt_sq hnn
  unfold secondOrderDefect
  linarith

/-- **Uniform All-`n` Upper Bound on `secondOrderDefect n`:**
For every `n : ℕ`, `secondOrderDefect n ≤ 11 / 10` (binding case: `n = 1`, `√(2√3/π) ≈ 1.0501`). -/
theorem secondOrderDefect_le_eleven_tenths (n : ℕ) :
    secondOrderDefect n ≤ 11 / 10 := by
  by_cases hn : 3 ≤ n
  · have h1 := secondOrderDefect_le_one_add_inv hn
    have hD_ge1 : 1 ≤ minDiam n := by
      have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
      rw [minDiam_two] at h2; exact h2
    have hinv : 1 / (16 * minDiam n) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · interval_cases n
    · unfold secondOrderDefect; rw [minDiam_zero]; simp; norm_num
    · unfold secondOrderDefect; rw [minDiam_one]; simp only [Nat.cast_one, mul_one, sub_zero]
      have hsq : 2 * Real.sqrt 3 / Real.pi ≤ (11 / 10 : ℝ) ^ 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [sqrt3_lt, Real.pi_gt_three]
      calc Real.sqrt (2 * Real.sqrt 3 / Real.pi)
          ≤ Real.sqrt ((11 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 11 / 10 := Real.sqrt_sq (by norm_num)
    · unfold secondOrderDefect; rw [minDiam_two]
      have hsq : (2 * Real.sqrt 3 / Real.pi) * (2 : ℝ) ≤ (21 / 10 : ℝ) ^ 2 := by
        have h1 : 4 * Real.sqrt 3 ≤ (21 / 10 : ℝ) ^ 2 * Real.pi := by
          linarith [sqrt3_lt, Real.pi_gt_three]
        have h2 : (2 * Real.sqrt 3 / Real.pi) * 2 = 4 * Real.sqrt 3 / Real.pi := by ring
        rw [h2, div_le_iff₀ Real.pi_pos]; exact h1
      have hrt : Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (2 : ℝ)) ≤ 21 / 10 := by
        calc Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (2 : ℝ))
            ≤ Real.sqrt ((21 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 21 / 10 := Real.sqrt_sq (by norm_num)
      push_cast; linarith

/-- **Asymptotic Upper Bound (`limsup secondOrderDefect n ≤ 1`):**
For every `ε > 0`, `secondOrderDefect n < 1 + ε` for all sufficiently large `n`. -/
theorem eventually_secondOrderDefect_lt_one_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, secondOrderDefect n < 1 + ε := by
  set D₀ : ℝ := 1 / (16 * ε) + 1
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  set N : ℕ := max 3 (Nat.ceil ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have h1 := secondOrderDefect_le_one_add_inv hn3
  have h2 := secondOrderDefect_le_eleven_tenths n
  have hn_gt : (D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3)) < (n : ℝ) := by
    have hceil := Nat.le_ceil ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3)))
    have hN : (Nat.ceil ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have hrt_gt : D₀ + 11 / 10 < Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsq : (D₀ + 11 / 10) ^ 2 < (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hn_gt (by positivity : (0 : ℝ) < 2 * Real.sqrt 3 / Real.pi)
      have heq : (2 * Real.sqrt 3 / Real.pi) * ((D₀ + 11 / 10) ^ 2 * (Real.pi / (2 * Real.sqrt 3))) =
          (D₀ + 11 / 10) ^ 2 := by
        field_simp [Real.pi_pos.ne', hrt3_pos.ne']
      linarith
    nlinarith [Real.sqrt_nonneg ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)),
      Real.sq_sqrt (show 0 ≤ (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) by positivity)]
  have hD_gt : D₀ < minDiam n := by
    unfold secondOrderDefect at h2; linarith
  have hinv_lt : 1 / (16 * minDiam n) < ε := by
    rw [div_lt_iff₀ (by linarith)]
    have h16 : 1 < 16 * ε * D₀ := by
      dsimp [D₀]
      have : 16 * ε * (1 / (16 * ε) + 1) = 1 + 16 * ε := by field_simp [hε.ne']
      linarith
    nlinarith
  linarith

end Erdos103

