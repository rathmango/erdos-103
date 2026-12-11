module

public import N101213Core.Lemma31Int

/-!
# `N12Cert`: exact arithmetic in `ℚ(√3)`

A pair `p = (a, b) : ℚ × ℚ` denotes the real number `q3 p = a + b √3`. Addition and
subtraction are the componentwise operations of `ℚ × ℚ`; multiplication is `q3mul`.

* `q3_add`, `q3_sub`, `q3_mul` — `q3` is compatible with the operations;
* `q3nonneg`, `q3_nonneg` — a decidable, exact sign test: `a + b √3 ≥ 0` holds if
  `a, b ≥ 0`, or `a ≥ 0` and `3 b² ≤ a²`, or `b ≥ 0` and `a² ≤ 3 b²` (only soundness of the
  test is proved and used);
* `q3le`, `q3_le` — the induced comparison;
* `pt3`, `dsq3`, `distSq_pt3` — points with coordinates in `ℚ(√3)` and their squared distance;
* `q3mem`, `q3inBox`, `inQBox_pt3` — exact membership of such a point in a rational box.

Everything decidable here is evaluated by the kernel on small rationals (`decide +kernel`).
-/

@[expose] public section

namespace N12Cert

open N101213Core

/-- The real number `a + b √3`. -/
noncomputable def q3 (p : ℚ × ℚ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3

/-- Multiplication in `ℚ(√3)`: `(a + b √3)(c + d √3) = (ac + 3bd) + (ad + bc) √3`. -/
def q3mul (p q : ℚ × ℚ) : ℚ × ℚ := (p.1 * q.1 + 3 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem q3_add (p q : ℚ × ℚ) : q3 (p + q) = q3 p + q3 q := by
  unfold q3; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem q3_sub (p q : ℚ × ℚ) : q3 (p - q) = q3 p - q3 q := by
  unfold q3; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem q3_mul (p q : ℚ × ℚ) : q3 (q3mul p q) = q3 p * q3 q := by
  unfold q3 q3mul
  push_cast
  linear_combination (-(p.2 : ℝ) * (q.2 : ℝ)) * sqrt3_mul_self

theorem q3_rat (a : ℚ) : q3 (a, 0) = (a : ℝ) := by unfold q3; simp

theorem q3_zero : q3 0 = 0 := by unfold q3; simp

/-- Exact decidable sign test for `a + b √3 ≥ 0`. -/
def q3nonneg (p : ℚ × ℚ) : Bool :=
  (decide (0 ≤ p.1) && decide (0 ≤ p.2)) ||
    (decide (0 ≤ p.1) && decide (3 * p.2 * p.2 ≤ p.1 * p.1)) ||
    (decide (0 ≤ p.2) && decide (p.1 * p.1 ≤ 3 * p.2 * p.2))

theorem q3_nonneg {p : ℚ × ℚ} (h : q3nonneg p = true) : 0 ≤ q3 p := by
  have hs : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hss := sqrt3_mul_self
  unfold q3nonneg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold q3
  rcases h with (⟨ha, hb⟩ | ⟨ha, hab⟩) | ⟨hb, hab⟩
  · have haR : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hb
    positivity
  · have haR : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast ha
    have habR : 3 * (p.2 : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) * (p.1 : ℝ) := by exact_mod_cast hab
    have hsq : ((p.2 : ℝ) * Real.sqrt 3) ^ 2 ≤ (p.1 : ℝ) ^ 2 := by nlinarith
    have := abs_le_of_sq_le_sq' hsq haR
    linarith [this.1]
  · have hbR : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hb
    have habR : (p.1 : ℝ) * (p.1 : ℝ) ≤ 3 * (p.2 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hab
    have hsq : (p.1 : ℝ) ^ 2 ≤ ((p.2 : ℝ) * Real.sqrt 3) ^ 2 := by nlinarith
    have := abs_le_of_sq_le_sq' hsq (mul_nonneg hbR hs)
    linarith [this.1]

/-- Exact decidable comparison `q3 p ≤ q3 q`. -/
def q3le (p q : ℚ × ℚ) : Bool := q3nonneg (q - p)

theorem q3_le {p q : ℚ × ℚ} (h : q3le p q = true) : q3 p ≤ q3 q := by
  have := q3_nonneg h
  rw [q3_sub] at this
  linarith

/-! ### Points and squared distances -/

/-- The point `(a + b √3, c + d √3)` for `c = ((a, b), (c, d))`. -/
noncomputable def pt3 (c : (ℚ × ℚ) × (ℚ × ℚ)) : ℝ × ℝ := (q3 c.1, q3 c.2)

/-- Squared distance of two points, as an element of `ℚ(√3)`. -/
def dsq3 (c d : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ × ℚ :=
  q3mul (c.1 - d.1) (c.1 - d.1) + q3mul (c.2 - d.2) (c.2 - d.2)

theorem distSq_pt3 (c d : (ℚ × ℚ) × (ℚ × ℚ)) : distSq (pt3 c) (pt3 d) = q3 (dsq3 c d) := by
  unfold distSq pt3 dsq3
  rw [q3_add, q3_mul, q3_mul, q3_sub, q3_sub]
  ring

theorem pt3_zero : pt3 ((0, 0), (0, 0)) = (0, 0) := by unfold pt3 q3; simp

theorem pt3_one_zero : pt3 ((1, 0), (0, 0)) = (1, 0) := by unfold pt3 q3; simp

/-! ### Exact membership in rational boxes -/

/-- Exact decidable test `I.lo ≤ a + b √3 ≤ I.hi`. -/
def q3mem (I : QIv) (p : ℚ × ℚ) : Bool := q3le (I.lo, 0) p && q3le p (I.hi, 0)

theorem q3_mem {I : QIv} {p : ℚ × ℚ} (h : q3mem I p = true) : I.Mem (q3 p) := by
  unfold q3mem at h
  rw [Bool.and_eq_true] at h
  have h1 := q3_le h.1
  have h2 := q3_le h.2
  rw [q3_rat] at h1 h2
  exact ⟨h1, h2⟩

/-- Exact decidable test for a point of `ℚ(√3)²` to lie in a rational box. -/
def q3inBox (Q : QIv × QIv) (c : (ℚ × ℚ) × (ℚ × ℚ)) : Bool := q3mem Q.1 c.1 && q3mem Q.2 c.2

theorem inQBox_pt3 {Q : QIv × QIv} {c : (ℚ × ℚ) × (ℚ × ℚ)} (h : q3inBox Q c = true) :
    InQBox Q (pt3 c) := by
  unfold q3inBox at h
  rw [Bool.and_eq_true] at h
  exact ⟨q3_mem h.1, q3_mem h.2⟩

/-- The reference enclosure `a + b · [s_lo, s_hi]` of `a + b √3` (`Q3.to_ratbox`). -/
def q3Iv (sLo sHi : ℚ) (p : ℚ × ℚ) : QIv :=
  ⟨p.1 + min (p.2 * sLo) (p.2 * sHi), p.1 + max (p.2 * sLo) (p.2 * sHi)⟩

/-- The reference enclosure of a point. -/
def q3Box (sLo sHi : ℚ) (c : (ℚ × ℚ) × (ℚ × ℚ)) : QIv × QIv := (q3Iv sLo sHi c.1, q3Iv sLo sHi c.2)

end N12Cert
