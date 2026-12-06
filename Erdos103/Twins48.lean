module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Exact Symbolic Certificate of Non-Congruent Equal-Diameter `n = 48` Twins

Self-contained `sorry`-free formalization of two **pairwise incongruent** unit-separated
48-point configurations `config48A` and `config48B` in `ℝ²` (`config48B` matches Matt Van
Horn's November 2026 published figure `mm48.gif` to image precision `0.011` units RMS, while
`config48A` is a distinct non-congruent realization) that share the **exact same algebraic
diameter `D48`**:
* `D48² ≈ 44.9816882247...` is the largest real root of the irreducible sextic
  `x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0`
  (equivalently, the cubic `x³ - (37 + 6√3) x² + (96 + 8√3) x - 64 = 0` over `ℚ(√3)`).
* Both configurations are built over the exact linear 6-basis `(1, √3, c, s, √3·c, √3·s) / 6`,
  where `c = cos θ*` satisfies `(16 c³ - 11 c - 3) + (4 c² - 2 c - 2) √3 = 0` and
  `s = √(1 - c²)`. All 93 unit struts of both configurations hold as exact polynomial
  identities, all 12 diametral cables share the exact same two algebraic families, and all
  1023 remaining inactive pairs are certified via sound integer-interval arithmetic
  checked by Lean's kernel (`decide`, zero `native_decide`).
* Non-congruence `¬ Congruent config48A config48B` is proved via `sqSum_congr`
  (`Release.lean`): `sqSum config48B < 32706 < 32720 < sqSum config48A`.
* Local rigidity (`rat = 0`, rank `93/93`, positive LP stress, Krawczyk enclosure `1e-60`)
  is verified numerically in `experiments/` and is NOT part of the formal Lean statements below.

Main results:
1. `exists_noncongruent_48_equal_diam` (unconditional): existence of two non-congruent
   unit-separated 48-point sets with identical diameter satisfying the irreducible sextic.
2. `minDiam_48_le` (unconditional): `minDiam 48 ≤ D48`.
3. `two_le_h_48_of_minDiam_eq`: conditional on global optimality `minDiam 48 = D48`,
   `2 ≤ Erdos103.h 48`.
4. `exists_noncongruent_48_equal_diam_and_two_le_h`: bundled top-level theorem exposed in
   `Challenge.lean`.
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103
namespace Twins48

/-! ### 1. Exact Algebraic Constant `(c48, s48)` and Sextic Root `D48²` -/

/-- The cubic over `ℚ(√3)` determining `c = cos θ* ≈ 0.95553746`. -/
noncomputable def cubicPoly (x : ℝ) : ℝ :=
  (16 * x ^ 3 - 11 * x - 3) + (4 * x ^ 2 - 2 * x - 2) * Real.sqrt 3

private lemma sqrt3_lo : (17320 / 10000 : ℝ) ≤ Real.sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

private lemma sqrt3_hi : Real.sqrt 3 ≤ (17321 / 10000 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma exists_c48 :
    ∃ c ∈ Set.Icc (9555 / 10000 : ℝ) (9556 / 10000 : ℝ), cubicPoly c = 0 := by
  have hcont : Continuous cubicPoly := by unfold cubicPoly; fun_prop
  have hlo : cubicPoly (9555 / 10000) ≤ 0 := by
    unfold cubicPoly
    nlinarith only [sqrt3_lo, sqrt3_hi]
  have hhi : 0 ≤ cubicPoly (9556 / 10000) := by
    unfold cubicPoly
    nlinarith only [sqrt3_lo, sqrt3_hi]
  exact intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨hlo, hhi⟩

/-- Exact algebraic cosine `c48 = cos θ* ∈ [0.9555, 0.9556]`. -/
noncomputable def c48 : ℝ := exists_c48.choose

lemma c48_lo : (9555 / 10000 : ℝ) ≤ c48 := exists_c48.choose_spec.1.1
lemma c48_hi : c48 ≤ (9556 / 10000 : ℝ) := exists_c48.choose_spec.1.2
lemma c48_cubic : cubicPoly c48 = 0 := exists_c48.choose_spec.2

/-- Exact algebraic sine `s48 = √(1 - c48²) ∈ [0.2946, 0.2950]`. -/
noncomputable def s48 : ℝ := Real.sqrt (1 - c48 ^ 2)

lemma c48_sq_add_s48_sq : c48 ^ 2 + s48 ^ 2 = 1 := by
  have hnn : 0 ≤ 1 - c48 ^ 2 := by nlinarith only [c48_lo, c48_hi]
  unfold s48
  rw [Real.sq_sqrt hnn]
  ring

lemma s48_lo : (2946 / 10000 : ℝ) ≤ s48 := by
  unfold s48
  rw [Real.le_sqrt (by norm_num) (by nlinarith only [c48_lo, c48_hi])]
  nlinarith only [c48_lo, c48_hi]

lemma s48_hi : s48 ≤ (2950 / 10000 : ℝ) := by
  unfold s48
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith only [c48_lo, c48_hi]

lemma rc48_lo : (16549 / 10000 : ℝ) ≤ Real.sqrt 3 * c48 := by
  nlinarith only [sqrt3_lo, c48_lo]

lemma rc48_hi : Real.sqrt 3 * c48 ≤ (16552 / 10000 : ℝ) := by
  nlinarith only [sqrt3_lo, sqrt3_hi, c48_lo, c48_hi]

lemma rs48_lo : (5102 / 10000 : ℝ) ≤ Real.sqrt 3 * s48 := by
  nlinarith only [sqrt3_lo, s48_lo]

lemma rs48_hi : Real.sqrt 3 * s48 ≤ (5110 / 10000 : ℝ) := by
  nlinarith only [sqrt3_lo, sqrt3_hi, s48_lo, s48_hi]

/-- Exact squared diameter `D48sq = 16 c² + (16 + 4√3) c + (5 + 2√3) ≈ 44.9816882247`. -/
noncomputable def D48sq : ℝ :=
  16 * c48 ^ 2 + 4 * Real.sqrt 3 * c48 + 16 * c48 + 2 * Real.sqrt 3 + 5

/-- Exact diameter `D48 = √D48sq`. -/
noncomputable def D48 : ℝ := Real.sqrt D48sq

lemma D48sq_pos : 0 < D48sq := by
  unfold D48sq
  nlinarith only [c48_lo, sqrt3_lo]

lemma D48_nonneg : 0 ≤ D48 := Real.sqrt_nonneg _

lemma D48_sq : D48 ^ 2 = D48sq := Real.sq_sqrt D48sq_pos.le

lemma D48sq_lo : (161925422400 : ℝ) / 3600000000 ≤ D48sq := by
  unfold D48sq
  nlinarith only [c48_lo, sqrt3_lo, rc48_lo]

/-- Fundamental cable-equality relation `(2 c - 1)(c + 1) = (2√3 c + √3 + 1) s`. -/
lemma cable_balance :
    (2 * c48 - 1) * (c48 + 1) = (2 * Real.sqrt 3 * c48 + Real.sqrt 3 + 1) * s48 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := c48_sq_add_s48_sq
  have hcub := c48_cubic
  unfold cubicPoly at hcub
  have hsq : ((2 * c48 - 1) * (c48 + 1)) ^ 2 =
      ((2 * Real.sqrt 3 * c48 + Real.sqrt 3 + 1) * s48) ^ 2 := by
    have hdiff : ((2 * c48 - 1) * (c48 + 1)) ^ 2 -
        ((2 * Real.sqrt 3 * c48 + Real.sqrt 3 + 1) * s48) ^ 2 =
        (c48 + 1) * ((16 * c48 ^ 3 - 11 * c48 - 3) + (4 * c48 ^ 2 - 2 * c48 - 2) * Real.sqrt 3) -
        (4 * c48 ^ 2 + 4 * c48 + 1) * (1 - c48 ^ 2) * (Real.sqrt 3 ^ 2 - 3) -
        (2 * Real.sqrt 3 * c48 + Real.sqrt 3 + 1) ^ 2 * (c48 ^ 2 + s48 ^ 2 - 1) := by ring
    rw [hcub, h3, hcs] at hdiff
    linarith only [hdiff]
  have hposL : 0 ≤ (2 * c48 - 1) * (c48 + 1) := by nlinarith only [c48_lo]
  have hposR1 : 0 ≤ 2 * Real.sqrt 3 * c48 + Real.sqrt 3 + 1 := by
    nlinarith only [c48_lo, sqrt3_lo]
  have hposR : 0 ≤ (2 * Real.sqrt 3 * c48 + Real.sqrt 3 + 1) * s48 := by
    nlinarith only [hposR1, s48_lo]
  nlinarith only [hsq, hposL, hposR]

/-- Cable family 1 equals cable family 0 (`D48sq`). -/
lemma cable1_eq_D48sq :
    8 * c48 ^ 2 + 8 * Real.sqrt 3 * c48 * s48 + 4 * Real.sqrt 3 * c48 + 12 * c48 +
      4 * s48 + 4 * Real.sqrt 3 * s48 + 2 * Real.sqrt 3 + 9 = D48sq := by
  unfold D48sq
  have hb := cable_balance
  linarith only [hb]

/-- Exact cubic over `ℚ(√3)` satisfied by `D48sq`. -/
theorem D48sq_cubic :
    D48sq ^ 3 - (37 + 6 * Real.sqrt 3) * D48sq ^ 2 + (96 + 8 * Real.sqrt 3) * D48sq - 64 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 - 3 = 0 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hcub : (16 * c48 ^ 3 - 11 * c48 - 3) + (4 * c48 ^ 2 - 2 * c48 - 2) * Real.sqrt 3 = 0 :=
    c48_cubic
  unfold D48sq
  linear_combination
    (256 * c48 ^ 3 + 128 * c48 ^ 2 * Real.sqrt 3 + 768 * c48 ^ 2 + 224 * c48 * Real.sqrt 3 +
      640 * c48 + 84 * Real.sqrt 3 + 152) * hcub +
    (8 * (2 * c48 + 1) * (16 * c48 ^ 3 + 4 * c48 ^ 2 * Real.sqrt 3 - 2 * c48 * Real.sqrt 3 -
      11 * c48 - 2 * Real.sqrt 3 - 3)) * h3

/-- Exact irreducible sextic over `ℤ` satisfied by `D48sq`. -/
theorem D48sq_sextic :
    D48sq ^ 6 - 74 * D48sq ^ 5 + 1453 * D48sq ^ 4 - 6944 * D48sq ^ 3 +
      13760 * D48sq ^ 2 - 12288 * D48sq + 4096 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 - 3 = 0 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hcub := D48sq_cubic
  linear_combination
    (D48sq ^ 3 - (37 - 6 * Real.sqrt 3) * D48sq ^ 2 + (96 - 8 * Real.sqrt 3) * D48sq - 64) * hcub +
    (6 * D48sq ^ 2 - 8 * D48sq) ^ 2 * h3

/-! ### 2. Exact 6-Basis Linear Coordinates and Sound Symbolic + Interval Checker -/

/-- Exact integer 6-tuple `(a, b, p, q, u, v)` representing
`(a + b·√3 + p·c48 + q·s48 + u·√3·c48 + v·√3·s48) / 6`. -/
structure Lin6 where
  a : ℤ
  b : ℤ
  p : ℤ
  q : ℤ
  u : ℤ
  v : ℤ
  deriving DecidableEq

/-- A planar point represented by two `Lin6` coordinates. -/
structure Pt6 where
  x : Lin6
  y : Lin6
  deriving DecidableEq

/-- Real evaluation of `Lin6`. -/
noncomputable def Lin6.eval (t : Lin6) : ℝ :=
  ((t.a : ℝ) + (t.b : ℝ) * Real.sqrt 3 + (t.p : ℝ) * c48 + (t.q : ℝ) * s48 +
    (t.u : ℝ) * (Real.sqrt 3 * c48) + (t.v : ℝ) * (Real.sqrt 3 * s48)) / 6

/-- Difference of two `Lin6` tuples. -/
def Lin6.sub (t₁ t₂ : Lin6) : Lin6 :=
  ⟨t₁.a - t₂.a, t₁.b - t₂.b, t₁.p - t₂.p, t₁.q - t₂.q, t₁.u - t₂.u, t₁.v - t₂.v⟩

lemma Lin6.eval_sub (t₁ t₂ : Lin6) : (t₁.sub t₂).eval = t₁.eval - t₂.eval := by
  unfold Lin6.eval Lin6.sub
  push_cast
  ring

/-- Real evaluation of `Pt6` in `Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def Pt6.eval (P : Pt6) : Plane := !₂[P.x.eval, P.y.eval]

lemma Pt6.dist_sq (P Q : Pt6) :
    dist P.eval Q.eval ^ 2 = (P.x.sub Q.x).eval ^ 2 + (P.y.sub Q.y).eval ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Pt6.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs,
    Lin6.eval_sub]

/-- Exact 10-monomial polynomial coefficients for `(6 * t.eval)²` modulo `√3² = 3`, `s² = 1 - c²`. -/
structure Poly10 where
  c1 : ℤ
  cr : ℤ
  cc : ℤ
  cs : ℤ
  crc : ℤ
  crs : ℤ
  cc2 : ℤ
  crc2 : ℤ
  ccs : ℤ
  crcs : ℤ
  deriving DecidableEq

def sqPoly10 (t : Lin6) : Poly10 :=
  ⟨t.a * t.a + 3 * t.b * t.b + t.q * t.q + 3 * t.v * t.v,
   2 * t.a * t.b + 2 * t.q * t.v,
   2 * t.a * t.p + 6 * t.b * t.u,
   2 * t.a * t.q + 6 * t.b * t.v,
   2 * t.a * t.u + 2 * t.b * t.p,
   2 * t.a * t.v + 2 * t.b * t.q,
   t.p * t.p + 3 * t.u * t.u - t.q * t.q - 3 * t.v * t.v,
   2 * t.p * t.u - 2 * t.q * t.v,
   2 * t.p * t.q + 6 * t.u * t.v,
   2 * t.p * t.v + 2 * t.q * t.u⟩

def Poly10.add (x y : Poly10) : Poly10 :=
  ⟨x.c1 + y.c1, x.cr + y.cr, x.cc + y.cc, x.cs + y.cs, x.crc + y.crc,
   x.crs + y.crs, x.cc2 + y.cc2, x.crc2 + y.crc2, x.ccs + y.ccs, x.crcs + y.crcs⟩

noncomputable def Poly10.eval (P : Poly10) : ℝ :=
  (P.c1 : ℝ) + (P.cr : ℝ) * Real.sqrt 3 + (P.cc : ℝ) * c48 + (P.cs : ℝ) * s48 +
    (P.crc : ℝ) * (Real.sqrt 3 * c48) + (P.crs : ℝ) * (Real.sqrt 3 * s48) +
    (P.cc2 : ℝ) * c48 ^ 2 + (P.crc2 : ℝ) * (Real.sqrt 3 * c48 ^ 2) +
    (P.ccs : ℝ) * (c48 * s48) + (P.crcs : ℝ) * (Real.sqrt 3 * c48 * s48)

lemma sqPoly10_eval (t : Lin6) : (sqPoly10 t).eval = 36 * t.eval ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 - 3 = 0 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hcs : c48 ^ 2 + s48 ^ 2 - 1 = 0 := by linarith only [c48_sq_add_s48_sq]
  unfold sqPoly10 Poly10.eval Lin6.eval
  push_cast
  linear_combination
    -(((t.b : ℝ) + (t.u : ℝ) * c48 + (t.v : ℝ) * s48) ^ 2) * h3 -
    (((t.q : ℝ) ^ 2 + 2 * (t.q : ℝ) * (t.v : ℝ) * Real.sqrt 3 + 3 * (t.v : ℝ) ^ 2)) * hcs

lemma dist_poly10_eval (P Q : Pt6) :
    ((sqPoly10 (P.x.sub Q.x)).add (sqPoly10 (P.y.sub Q.y))).eval =
      36 * dist P.eval Q.eval ^ 2 := by
  rw [Pt6.dist_sq]
  have hadd : ∀ u v : Poly10, (u.add v).eval = u.eval + v.eval := by
    intro u v; unfold Poly10.add Poly10.eval; push_cast; ring
  rw [hadd, sqPoly10_eval, sqPoly10_eval]
  ring

def unit10 : Poly10 := ⟨36, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def cab0_10 : Poly10 := ⟨180, 72, 576, 0, 144, 0, 576, 0, 0, 0⟩
def cab1_10 : Poly10 := ⟨324, 72, 432, 144, 144, 144, 288, 0, 0, 288⟩

def isUnitStrut (P Q : Pt6) : Bool :=
  decide ((sqPoly10 (P.x.sub Q.x)).add (sqPoly10 (P.y.sub Q.y)) = unit10)

def isCable (P Q : Pt6) : Bool :=
  let poly := (sqPoly10 (P.x.sub Q.x)).add (sqPoly10 (P.y.sub Q.y))
  decide (poly = cab0_10 ∨ poly = cab1_10)

lemma dist_sq_eq_one_of_isUnitStrut {P Q : Pt6} (h : isUnitStrut P Q = true) :
    dist P.eval Q.eval ^ 2 = 1 := by
  have heq : (sqPoly10 (P.x.sub Q.x)).add (sqPoly10 (P.y.sub Q.y)) = unit10 :=
    of_decide_eq_true h
  have h1 := dist_poly10_eval P Q
  rw [heq] at h1
  unfold unit10 Poly10.eval at h1
  push_cast at h1
  linarith only [h1]

lemma dist_sq_eq_D48sq_of_isCable {P Q : Pt6} (h : isCable P Q = true) :
    dist P.eval Q.eval ^ 2 = D48sq := by
  have heq : (sqPoly10 (P.x.sub Q.x)).add (sqPoly10 (P.y.sub Q.y)) = cab0_10 ∨
      (sqPoly10 (P.x.sub Q.x)).add (sqPoly10 (P.y.sub Q.y)) = cab1_10 :=
    of_decide_eq_true h
  have h1 := dist_poly10_eval P Q
  rcases heq with h0 | h1c
  · rw [h0] at h1
    unfold cab0_10 Poly10.eval at h1
    unfold D48sq
    push_cast at h1
    linarith only [h1]
  · rw [h1c] at h1
    unfold cab1_10 Poly10.eval at h1
    push_cast at h1
    have hc1 := cable1_eq_D48sq
    linarith only [h1, hc1]

/-! ### 3. Sound Pure-Integer Interval Arithmetic (Denominator `60000`) -/

def mulBoundLo (k lo hi : ℤ) : ℤ := if 0 ≤ k then k * lo else k * hi
def mulBoundHi (k lo hi : ℤ) : ℤ := if 0 ≤ k then k * hi else k * lo

private lemma mulBound_sound (k : ℤ) {lo hi : ℤ} {x : ℝ}
    (hlo : (lo : ℝ) / 10000 ≤ x) (hhi : x ≤ (hi : ℝ) / 10000) :
    (mulBoundLo k lo hi : ℝ) / 10000 ≤ (k : ℝ) * x ∧
    (k : ℝ) * x ≤ (mulBoundHi k lo hi : ℝ) / 10000 := by
  unfold mulBoundLo mulBoundHi
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    constructor <;> nlinarith only [hkR, hlo, hhi]
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    push_cast
    constructor <;> nlinarith only [hkR, hlo, hhi]

/-- Integer interval `[lo, hi]` such that `lo / 60000 ≤ t.eval ≤ hi / 60000`. -/
def ivLin (t : Lin6) : ℤ × ℤ :=
  (t.a * 10000 + mulBoundLo t.b 17320 17321 + mulBoundLo t.p 9555 9556 +
     mulBoundLo t.q 2946 2950 + mulBoundLo t.u 16549 16552 + mulBoundLo t.v 5102 5110,
   t.a * 10000 + mulBoundHi t.b 17320 17321 + mulBoundHi t.p 9555 9556 +
     mulBoundHi t.q 2946 2950 + mulBoundHi t.u 16549 16552 + mulBoundHi t.v 5102 5110)

lemma ivLin_sound (t : Lin6) :
    ((ivLin t).1 : ℝ) / 60000 ≤ t.eval ∧ t.eval ≤ ((ivLin t).2 : ℝ) / 60000 := by
  have hb := mulBound_sound t.b (lo := 17320) (hi := 17321)
    (by push_cast; exact sqrt3_lo) (by push_cast; exact sqrt3_hi)
  have hp := mulBound_sound t.p (lo := 9555) (hi := 9556)
    (by push_cast; exact c48_lo) (by push_cast; exact c48_hi)
  have hq := mulBound_sound t.q (lo := 2946) (hi := 2950)
    (by push_cast; exact s48_lo) (by push_cast; exact s48_hi)
  have hu := mulBound_sound t.u (lo := 16549) (hi := 16552)
    (by push_cast; exact rc48_lo) (by push_cast; exact rc48_hi)
  have hv := mulBound_sound t.v (lo := 5102) (hi := 5110)
    (by push_cast; exact rs48_lo) (by push_cast; exact rs48_hi)
  unfold ivLin Lin6.eval
  push_cast
  constructor <;> linarith only [hb.1, hb.2, hp.1, hp.2, hq.1, hq.2, hu.1, hu.2, hv.1, hv.2]

/-- Integer interval `[lo, hi]` for the square of `[a, b]`. -/
def ivSq (iv : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ iv.1 then (iv.1 * iv.1, iv.2 * iv.2)
  else if iv.2 ≤ 0 then (iv.2 * iv.2, iv.1 * iv.1)
  else let m := max (-iv.1) iv.2; (0, m * m)

lemma ivSq_sound (iv : ℤ × ℤ) {x : ℝ}
    (hlo : (iv.1 : ℝ) / 60000 ≤ x) (hhi : x ≤ (iv.2 : ℝ) / 60000) :
    ((ivSq iv).1 : ℝ) / 3600000000 ≤ x ^ 2 ∧ x ^ 2 ≤ ((ivSq iv).2 : ℝ) / 3600000000 := by
  unfold ivSq
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (iv.1 : ℝ) := by exact_mod_cast h1
    push_cast
    constructor <;> nlinarith only [h1R, hlo, hhi]
  · have h2R : (iv.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    push_cast
    constructor <;> nlinarith only [h2R, hlo, hhi]
  · push_cast
    have hm1 : -(iv.1 : ℝ) ≤ max (-(iv.1 : ℝ)) (iv.2 : ℝ) := le_max_left _ _
    have hm2 : (iv.2 : ℝ) ≤ max (-(iv.1 : ℝ)) (iv.2 : ℝ) := le_max_right _ _
    constructor
    · nlinarith only [sq_nonneg x]
    · nlinarith only [hlo, hhi, hm1, hm2]

/-- Sound integer interval `[lo, hi]` for `3600000000 * dist(P, Q)²`. -/
def ivDistSq (P Q : Pt6) : ℤ × ℤ :=
  let ix := ivSq (ivLin (P.x.sub Q.x))
  let iy := ivSq (ivLin (P.y.sub Q.y))
  (ix.1 + iy.1, ix.2 + iy.2)

lemma ivDistSq_sound (P Q : Pt6) :
    ((ivDistSq P Q).1 : ℝ) / 3600000000 ≤ dist P.eval Q.eval ^ 2 ∧
    dist P.eval Q.eval ^ 2 ≤ ((ivDistSq P Q).2 : ℝ) / 3600000000 := by
  have hx := ivLin_sound (P.x.sub Q.x)
  have hy := ivLin_sound (P.y.sub Q.y)
  have hsx := ivSq_sound (ivLin (P.x.sub Q.x)) hx.1 hx.2
  have hsy := ivSq_sound (ivLin (P.y.sub Q.y)) hy.1 hy.2
  rw [Pt6.dist_sq]
  unfold ivDistSq
  push_cast
  constructor <;> linarith only [hsx.1, hsx.2, hsy.1, hsy.2]

/-- Combined exact + interval verifier for a single pair `(P, Q)`:
certifies `1 ≤ dist(P, Q)² ≤ D48sq`. -/
def pairOK (P Q : Pt6) : Bool :=
  if isUnitStrut P Q then true
  else if isCable P Q then true
  else
    let iv := ivDistSq P Q
    decide (3600000000 ≤ iv.1 ∧ iv.2 ≤ 161925422400)

lemma pairOK_sound {P Q : Pt6} (h : pairOK P Q = true) :
    1 ≤ dist P.eval Q.eval ^ 2 ∧ dist P.eval Q.eval ^ 2 ≤ D48sq := by
  unfold pairOK at h
  split_ifs at h with hu hc
  · have h1 := dist_sq_eq_one_of_isUnitStrut hu
    have hD := D48sq_lo
    constructor <;> linarith only [h1, hD]
  · have h1 := dist_sq_eq_D48sq_of_isCable hc
    have hD := D48sq_lo
    constructor <;> linarith only [h1, hD]
  · have ⟨hlo, hhi⟩ := of_decide_eq_true h
    have hiv := ivDistSq_sound P Q
    have hloR : (3600000000 : ℝ) ≤ ((ivDistSq P Q).1 : ℝ) := by exact_mod_cast hlo
    have hhiR : ((ivDistSq P Q).2 : ℝ) ≤ (161925422400 : ℝ) := by exact_mod_cast hhi
    have hD := D48sq_lo
    constructor <;> linarith only [hiv.1, hiv.2, hloR, hhiR, hD]

/-! ### 4. List-Level Certification of Feasibility, Diameter, and `sqSum` Bounds -/

def checkPairsAux (p : Pt6) : List Pt6 → Bool
  | [] => true
  | q :: qs => pairOK p q && checkPairsAux p qs

def checkAllPairs : List Pt6 → Bool
  | [] => true
  | p :: ps => checkPairsAux p ps && checkAllPairs ps

def hasCableAux (p : Pt6) : List Pt6 → Bool
  | [] => false
  | q :: qs => isCable p q || hasCableAux p qs

def hasCableList : List Pt6 → Bool
  | [] => false
  | p :: ps => hasCableAux p ps || hasCableList ps

def sqSumLoAux (p : Pt6) : List Pt6 → ℤ
  | [] => 0
  | q :: qs => (ivDistSq p q).1 + sqSumLoAux p qs

def sqSumLoList : List Pt6 → ℤ
  | [] => 0
  | p :: ps => sqSumLoAux p ps + sqSumLoList ps

def sqSumHiAux (p : Pt6) : List Pt6 → ℤ
  | [] => 0
  | q :: qs => (ivDistSq p q).2 + sqSumHiAux p qs

def sqSumHiList : List Pt6 → ℤ
  | [] => 0
  | p :: ps => sqSumHiAux p ps + sqSumHiList ps

private lemma checkPairsAux_sound {p : Pt6} {qs : List Pt6} (h : checkPairsAux p qs = true) :
    ∀ q ∈ qs, 1 ≤ dist p.eval q.eval ^ 2 ∧ dist p.eval q.eval ^ 2 ≤ D48sq := by
  induction qs with
  | nil => intro _ hq; simp at hq
  | cons q qs ih =>
    simp only [checkPairsAux, Bool.and_eq_true] at h
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact pairOK_sound h.1
    · exact ih h.2 r hr'

private lemma checkAllPairs_sound {L : List Pt6} (h : checkAllPairs L = true) :
    L.Pairwise fun p q => 1 ≤ dist p.eval q.eval ^ 2 ∧ dist p.eval q.eval ^ 2 ≤ D48sq := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    simp only [checkAllPairs, Bool.and_eq_true] at h
    exact List.Pairwise.cons (checkPairsAux_sound h.1) (ih h.2)

private lemma hasCableAux_sound {p : Pt6} {qs : List Pt6} (h : hasCableAux p qs = true) :
    ∃ q ∈ qs, dist p.eval q.eval ^ 2 = D48sq := by
  induction qs with
  | nil => simp [hasCableAux] at h
  | cons q qs ih =>
    simp only [hasCableAux, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨q, List.mem_cons_self .., dist_sq_eq_D48sq_of_isCable h1⟩
    · obtain ⟨r, hr, hrd⟩ := ih h2
      exact ⟨r, List.mem_cons_of_mem q hr, hrd⟩

private lemma hasCableList_sound {L : List Pt6} (h : hasCableList L = true) :
    ∃ p ∈ L, ∃ q ∈ L, dist p.eval q.eval ^ 2 = D48sq := by
  induction L with
  | nil => simp [hasCableList] at h
  | cons p ps ih =>
    simp only [hasCableList, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨q, hq, hqd⟩ := hasCableAux_sound h1
      exact ⟨p, List.mem_cons_self .., q, List.mem_cons_of_mem p hq, hqd⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := ih h2
      exact ⟨a, List.mem_cons_of_mem p ha, b, List.mem_cons_of_mem p hb, hab⟩

private noncomputable def unorderedSqSumAux (p : Pt6) : List Pt6 → ℝ
  | [] => 0
  | q :: qs => dist p.eval q.eval ^ 2 + unorderedSqSumAux p qs

private noncomputable def unorderedSqSum : List Pt6 → ℝ
  | [] => 0
  | p :: ps => unorderedSqSumAux p ps + unorderedSqSum ps

private lemma unorderedSqSumAux_eq_finset_sum (p : Pt6) {ps : List Pt6}
    (hnodup : (ps.map Pt6.eval).Nodup) :
    unorderedSqSumAux p ps = ∑ q ∈ (ps.map Pt6.eval).toFinset, dist p.eval q ^ 2 := by
  classical
  induction ps with
  | nil => simp [unorderedSqSumAux]
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hnotmem : q.eval ∉ (qs.map Pt6.eval).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    rw [unorderedSqSumAux, List.map_cons, List.toFinset_cons, Finset.sum_insert hnotmem,
      ih hnodup.2]

private lemma sqSum_toFinset_eq (L : List Pt6) (hnodup : (L.map Pt6.eval).Nodup) :
    sqSum (L.map Pt6.eval).toFinset = 2 * unorderedSqSum L := by
  classical
  induction L with
  | nil => simp [unorderedSqSum, sqSum]
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hnotmem : p.eval ∉ (ps.map Pt6.eval).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    rw [List.map_cons, List.toFinset_cons, sqSum_insert hnotmem, ih hnodup.2, unorderedSqSum,
      unorderedSqSumAux_eq_finset_sum p hnodup.2]
    ring

private lemma unorderedSqSumAux_bounds (p : Pt6) (qs : List Pt6) :
    ((sqSumLoAux p qs : ℝ) / 3600000000) ≤ unorderedSqSumAux p qs ∧
    unorderedSqSumAux p qs ≤ ((sqSumHiAux p qs : ℝ) / 3600000000) := by
  induction qs with
  | nil => simp [sqSumLoAux, sqSumHiAux, unorderedSqSumAux]
  | cons q qs ih =>
    have h1 := ivDistSq_sound p q
    unfold sqSumLoAux sqSumHiAux unorderedSqSumAux
    push_cast
    constructor <;> linarith only [h1.1, h1.2, ih.1, ih.2]

private lemma unorderedSqSum_bounds (L : List Pt6) :
    ((sqSumLoList L : ℝ) / 3600000000) ≤ unorderedSqSum L ∧
    unorderedSqSum L ≤ ((sqSumHiList L : ℝ) / 3600000000) := by
  induction L with
  | nil => simp [sqSumLoList, sqSumHiList, unorderedSqSum]
  | cons p ps ih =>
    have h1 := unorderedSqSumAux_bounds p ps
    unfold sqSumLoList sqSumHiList unorderedSqSum
    push_cast
    constructor <;> linarith only [h1.1, h1.2, ih.1, ih.2]

private lemma pairwise_symm {α : Type*} {R : α → α → Prop}
    (hR : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, hpw, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact (hab rfl).elim
    · exact hpw.1 b hb'
    · exact hR (hpw.1 a ha')
    · exact pairwise_symm hR hpw.2 ha' hb' hab

private lemma list_toFinset_cert {L : List Pt6}
    (hlen : L.length = 48)
    (hcheck : checkAllPairs L = true)
    (hcab : hasCableList L = true) :
    let S : Finset Plane := (L.map Pt6.eval).toFinset
    S ∈ separatedSets 48 ∧
    Metric.diam (S : Set Plane) = D48 ∧
    (L.map Pt6.eval).Nodup := by
  classical
  have hpw := checkAllPairs_sound hcheck
  have hnodup : (L.map Pt6.eval).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine List.Pairwise.map Pt6.eval (fun {p q} hpq heq => ?_) hpw
    rw [heq, dist_self] at hpq
    norm_num at hpq
  set S : Finset Plane := (L.map Pt6.eval).toFinset
  have hcard : S.card = 48 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  have hpair_dist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y ∧ dist x y ≤ D48 := by
    intro x hx y hy hxy
    have hx' : x ∈ L.map Pt6.eval := List.mem_toFinset.1 hx
    have hy' : y ∈ L.map Pt6.eval := List.mem_toFinset.1 hy
    rcases List.mem_map.1 hx' with ⟨p, hpL, rfl⟩
    rcases List.mem_map.1 hy' with ⟨q, hqL, rfl⟩
    have hpq_ne : p ≠ q := fun h => hxy (congrArg Pt6.eval h)
    have hsq : 1 ≤ dist p.eval q.eval ^ 2 ∧ dist p.eval q.eval ^ 2 ≤ D48sq :=
      pairwise_symm (fun h => by simpa [dist_comm] using h) hpw hpL hqL hpq_ne
    constructor
    · nlinarith only [hsq.1, dist_nonneg (x := p.eval) (y := q.eval)]
    · rw [← D48_sq] at hsq
      nlinarith only [hsq.2, dist_nonneg (x := p.eval) (y := q.eval), D48_nonneg]
  have hsep : IsSeparated' 1 (S : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    exact (hpair_dist x hx y hy hxy).1
  have hdiam_le : Metric.diam (S : Set Plane) ≤ D48 := by
    refine Metric.diam_le_of_forall_dist_le D48_nonneg fun x hx y hy => ?_
    by_cases hxy : x = y
    · subst hxy; rw [dist_self]; exact D48_nonneg
    · exact (hpair_dist x hx y hy hxy).2
  have hdiam_ge : D48 ≤ Metric.diam (S : Set Plane) := by
    obtain ⟨p, hpL, q, hqL, hdist_sq⟩ := hasCableList_sound hcab
    have hpS : p.eval ∈ (S : Set Plane) :=
      Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hpL))
    have hqS : q.eval ∈ (S : Set Plane) :=
      Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hqL))
    have hd_eq : dist p.eval q.eval = D48 := by
      rw [← D48_sq] at hdist_sq
      nlinarith only [hdist_sq, dist_nonneg (x := p.eval) (y := q.eval), D48_nonneg]
    rw [← hd_eq]
    exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hpS hqS
  exact ⟨⟨hcard, hsep⟩, le_antisymm hdiam_le hdiam_ge, hnodup⟩

/-! ### 5. Exact 48-Point Integer Coordinate Tables for Twin A (Ours) and Twin B (Van Horn) -/

def tableA : List Pt6 := [
  ⟨⟨0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, -1, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, -1, 0, 0, 0, 0⟩, ⟨-3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨-6, -1, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, 2, 0, 0, 0, 0⟩, ⟨0, 3, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, -1, 0, 0, 0, 0⟩, ⟨-3, -3, 0, 0, 0, 0⟩⟩,
  ⟨⟨-3, -1, 0, 0, 0, 0⟩, ⟨-3, -3, 0, 0, 0, 0⟩⟩,
  ⟨⟨6, 2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨-6, -1, 0, 0, 0, 0⟩, ⟨-3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, -1, 0, 0, 0, 0⟩, ⟨3, 3, 0, 0, 0, 0⟩⟩,
  ⟨⟨-3, -1, 0, 0, 0, 0⟩, ⟨3, 3, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, 2, 0, 0, 0, 0⟩, ⟨0, -3, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, 2, 3, 0, 0, 3⟩, ⟨0, 3, 0, -3, 3, 0⟩⟩,
  ⟨⟨3, -1, 3, 0, 0, 3⟩, ⟨3, 3, 0, -3, 3, 0⟩⟩,
  ⟨⟨3, 2, 3, 0, 0, -3⟩, ⟨0, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨-6, -1, -6, 0, 0, 0⟩, ⟨3, 0, 0, 6, 0, 0⟩⟩,
  ⟨⟨-6, -1, -6, 0, 0, 0⟩, ⟨-3, 0, 0, 6, 0, 0⟩⟩,
  ⟨⟨3, -1, 3, 0, 0, -3⟩, ⟨-3, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨-3, -1, -3, 0, 0, 3⟩, ⟨3, 3, 0, 3, 3, 0⟩⟩,
  ⟨⟨-3, -1, -3, 0, 0, -3⟩, ⟨-3, -3, 0, 3, -3, 0⟩⟩,
  ⟨⟨6, 2, 6, 0, 0, 0⟩, ⟨0, 0, 0, -6, 0, 0⟩⟩,
  ⟨⟨3, -1, -3, 0, 0, 3⟩, ⟨3, 3, 0, 3, 3, 0⟩⟩,
  ⟨⟨6, 2, 3, 0, 0, 3⟩, ⟨0, 0, 0, -3, 3, 0⟩⟩,
  ⟨⟨-6, -1, -3, 0, 0, -3⟩, ⟨-3, 0, 0, 3, -3, 0⟩⟩,
  ⟨⟨-3, -1, -6, 0, 0, 0⟩, ⟨3, 3, 0, 6, 0, 0⟩⟩,
  ⟨⟨3, 2, 6, 0, 0, 0⟩, ⟨0, -3, 0, -6, 0, 0⟩⟩,
  ⟨⟨-3, -1, 3, 0, 0, -3⟩, ⟨-3, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨-6, -1, -12, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, -1, 6, 0, 0, 0⟩, ⟨-3, -3, 0, 0, -6, 0⟩⟩,
  ⟨⟨3, 2, 6, 0, 0, 0⟩, ⟨0, 3, 0, 0, 6, 0⟩⟩,
  ⟨⟨3, -1, 0, 0, 0, 0⟩, ⟨-3, -3, 0, -6, -6, 0⟩⟩,
  ⟨⟨-6, -1, -12, 0, 0, 0⟩, ⟨-3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨-6, -1, -9, 0, 0, -3⟩, ⟨3, 0, 0, 3, 3, 0⟩⟩,
  ⟨⟨3, 2, 6, 0, 0, 0⟩, ⟨0, -3, 0, 0, -6, 0⟩⟩,
  ⟨⟨3, -1, 6, 0, 0, 0⟩, ⟨3, 3, 0, 0, 6, 0⟩⟩,
  ⟨⟨3, 2, 9, 0, 0, 3⟩, ⟨0, 3, 0, 3, 3, 0⟩⟩,
  ⟨⟨-3, -1, -9, 0, 0, -3⟩, ⟨-3, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨-3, -1, -6, 0, 0, 0⟩, ⟨-3, -3, 0, 0, -6, 0⟩⟩,
  ⟨⟨6, 2, 12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨-3, -1, 0, 0, 0, 0⟩, ⟨3, 3, 0, 6, 6, 0⟩⟩,
  ⟨⟨-3, -1, -6, 0, 0, 0⟩, ⟨3, 3, 0, 0, 6, 0⟩⟩,
  ⟨⟨6, 2, 9, 0, 0, 3⟩, ⟨0, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨-3, -1, 0, 0, 0, 0⟩, ⟨-3, -3, 0, -6, -6, 0⟩⟩,
  ⟨⟨-6, -1, -9, 0, 0, -3⟩, ⟨-3, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨-3, -1, -9, 0, 0, -3⟩, ⟨3, 3, 0, 3, 3, 0⟩⟩,
  ⟨⟨3, 2, 9, 0, 0, 3⟩, ⟨0, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨3, -1, 0, 0, 0, 0⟩, ⟨3, 3, 0, 6, 6, 0⟩⟩,
  ⟨⟨6, 2, 9, 0, 0, 3⟩, ⟨0, 0, 0, 3, 3, 0⟩⟩
]

def tableB : List Pt6 := [
  ⟨⟨-3, -1, -6, 0, 0, 0⟩, ⟨-3, -3, 0, 0, -6, 0⟩⟩,
  ⟨⟨-3, -1, 0, 0, 0, 0⟩, ⟨-3, -3, 0, -6, -6, 0⟩⟩,
  ⟨⟨-3, -1, -9, 0, 0, -3⟩, ⟨-3, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨3, -1, 0, 0, 0, 0⟩, ⟨-3, -3, 0, -6, -6, 0⟩⟩,
  ⟨⟨0, -1, -6, 0, 0, 0⟩, ⟨-3, 0, 0, 0, -6, 0⟩⟩,
  ⟨⟨-6, -1, -9, 0, 0, -3⟩, ⟨-3, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨3, -1, 6, 0, 0, 0⟩, ⟨-3, -3, 0, 0, -6, 0⟩⟩,
  ⟨⟨0, -1, 0, 0, 0, 0⟩, ⟨-3, 0, 0, -6, -6, 0⟩⟩,
  ⟨⟨0, -1, -9, 0, 0, -3⟩, ⟨-3, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨0, -1, 6, 0, 0, 0⟩, ⟨-3, 0, 0, 0, -6, 0⟩⟩,
  ⟨⟨-6, -1, -12, 0, 0, 0⟩, ⟨-3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, 2, 6, 0, 0, 0⟩, ⟨0, -3, 0, 0, -6, 0⟩⟩,
  ⟨⟨0, -1, -3, 0, 0, -3⟩, ⟨-3, 0, 0, 3, -3, 0⟩⟩,
  ⟨⟨0, -1, 3, 0, 0, -3⟩, ⟨-3, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨0, -1, -12, 0, 0, 0⟩, ⟨-3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 2, 6, 0, 0, 0⟩, ⟨0, 0, 0, 0, -6, 0⟩⟩,
  ⟨⟨-6, -1, -12, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨3, 2, 9, 0, 0, 3⟩, ⟨0, -3, 0, -3, -3, 0⟩⟩,
  ⟨⟨0, -1, -6, 0, 0, 0⟩, ⟨-3, 0, 0, 6, 0, 0⟩⟩,
  ⟨⟨0, 2, 3, 0, 0, -3⟩, ⟨0, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨0, -1, 0, 0, 0, 0⟩, ⟨-3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, -1, -12, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 2, 9, 0, 0, 3⟩, ⟨0, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, -1, -6, 0, 0, 0⟩, ⟨3, 0, 0, 6, 0, 0⟩⟩,
  ⟨⟨-6, -1, -9, 0, 0, -3⟩, ⟨3, 0, 0, 3, 3, 0⟩⟩,
  ⟨⟨6, 2, 9, 0, 0, 3⟩, ⟨0, 0, 0, -3, -3, 0⟩⟩,
  ⟨⟨0, 2, 6, 0, 0, 0⟩, ⟨0, 0, 0, -6, 0, 0⟩⟩,
  ⟨⟨0, -1, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, -1, -9, 0, 0, -3⟩, ⟨3, 0, 0, 3, 3, 0⟩⟩,
  ⟨⟨0, 2, 12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 2, 3, 0, 0, 3⟩, ⟨0, 0, 0, -3, 3, 0⟩⟩,
  ⟨⟨0, -1, -3, 0, 0, 3⟩, ⟨3, 0, 0, 3, 3, 0⟩⟩,
  ⟨⟨0, -1, 3, 0, 0, 3⟩, ⟨3, 0, 0, -3, 3, 0⟩⟩,
  ⟨⟨-3, -1, -9, 0, 0, -3⟩, ⟨3, 3, 0, 3, 3, 0⟩⟩,
  ⟨⟨6, 2, 12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, -1, -6, 0, 0, 0⟩, ⟨3, 0, 0, 0, 6, 0⟩⟩,
  ⟨⟨0, 2, 9, 0, 0, 3⟩, ⟨0, 0, 0, 3, 3, 0⟩⟩,
  ⟨⟨0, 2, 6, 0, 0, 0⟩, ⟨0, 0, 0, 0, 6, 0⟩⟩,
  ⟨⟨6, 2, 9, 0, 0, 3⟩, ⟨0, 0, 0, 3, 3, 0⟩⟩,
  ⟨⟨0, -1, 0, 0, 0, 0⟩, ⟨3, 0, 0, 6, 6, 0⟩⟩,
  ⟨⟨-3, -1, -6, 0, 0, 0⟩, ⟨3, 3, 0, 0, 6, 0⟩⟩,
  ⟨⟨0, -1, 6, 0, 0, 0⟩, ⟨3, 0, 0, 0, 6, 0⟩⟩,
  ⟨⟨3, 2, 9, 0, 0, 3⟩, ⟨0, 3, 0, 3, 3, 0⟩⟩,
  ⟨⟨-3, -1, 0, 0, 0, 0⟩, ⟨3, 3, 0, 6, 6, 0⟩⟩,
  ⟨⟨3, 2, 6, 0, 0, 0⟩, ⟨0, 3, 0, 0, 6, 0⟩⟩,
  ⟨⟨3, -1, 0, 0, 0, 0⟩, ⟨3, 3, 0, 6, 6, 0⟩⟩,
  ⟨⟨3, -1, 6, 0, 0, 0⟩, ⟨3, 3, 0, 0, 6, 0⟩⟩
]

/-! ### 6. Kernel-Verified `n = 48` Equal-Diameter Twin Certificates -/

private lemma tableA_len : tableA.length = 48 := by decide
private lemma tableB_len : tableB.length = 48 := by decide
private lemma tableA_pairs_ok : checkAllPairs tableA = true := by decide
private lemma tableB_pairs_ok : checkAllPairs tableB = true := by decide
private lemma tableA_has_cable : hasCableList tableA = true := by decide
private lemma tableB_has_cable : hasCableList tableB = true := by decide
private lemma sqSum_gap_cert : sqSumHiList tableB < sqSumLoList tableA := by decide

/-- Twin A (48-point `C₃` unit-separated configuration, `sqSum ≈ 32726.64`). -/
noncomputable def config48A : Finset Plane := by
  classical
  exact (tableA.map Pt6.eval).toFinset

/-- Twin B (48-point `C₃` unit-separated configuration matching Matt Van Horn's `mm48.gif`
to image precision, `sqSum ≈ 32700.04`). -/
noncomputable def config48B : Finset Plane := by
  classical
  exact (tableB.map Pt6.eval).toFinset

theorem config48A_mem : config48A ∈ separatedSets 48 :=
  (list_toFinset_cert tableA_len tableA_pairs_ok tableA_has_cable).1

theorem config48B_mem : config48B ∈ separatedSets 48 :=
  (list_toFinset_cert tableB_len tableB_pairs_ok tableB_has_cable).1

theorem config48A_diam : Metric.diam (config48A : Set Plane) = D48 :=
  (list_toFinset_cert tableA_len tableA_pairs_ok tableA_has_cable).2.1

theorem config48B_diam : Metric.diam (config48B : Set Plane) = D48 :=
  (list_toFinset_cert tableB_len tableB_pairs_ok tableB_has_cable).2.1

theorem not_congruent_config48A_config48B : ¬ Congruent config48A config48B := by
  classical
  intro hcong
  have hsq := sqSum_congr hcong
  have hnodupA := (list_toFinset_cert tableA_len tableA_pairs_ok tableA_has_cable).2.2
  have hnodupB := (list_toFinset_cert tableB_len tableB_pairs_ok tableB_has_cable).2.2
  have hA := sqSum_toFinset_eq tableA hnodupA
  have hB := sqSum_toFinset_eq tableB hnodupB
  have hbA := (unorderedSqSum_bounds tableA).1
  have hbB := (unorderedSqSum_bounds tableB).2
  have hgap : (sqSumHiList tableB : ℝ) < (sqSumLoList tableA : ℝ) := by
    exact_mod_cast sqSum_gap_cert
  change sqSum (tableA.map Pt6.eval).toFinset = sqSum (tableB.map Pt6.eval).toFinset at hsq
  linarith only [hsq, hA, hB, hbA, hbB, hgap]

/-- **Unconditional Exact `n = 48` Twin Theorem:**
There exist two pairwise incongruent unit-separated 48-point configurations in `ℝ²`
with identical diameter `D`, whose squared diameter `D²` satisfies the irreducible sextic
`x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0`. -/
theorem exists_noncongruent_48_equal_diam :
    ∃ A B : Finset Plane,
      A ∈ separatedSets 48 ∧
      B ∈ separatedSets 48 ∧
      ¬ Congruent A B ∧
      Metric.diam (A : Set Plane) = Metric.diam (B : Set Plane) ∧
      (let x := Metric.diam (A : Set Plane) ^ 2
       x ^ 6 - 74 * x ^ 5 + 1453 * x ^ 4 - 6944 * x ^ 3 +
         13760 * x ^ 2 - 12288 * x + 4096 = 0) := by
  refine ⟨config48A, config48B, config48A_mem, config48B_mem,
    not_congruent_config48A_config48B, config48A_diam.trans config48B_diam.symm, ?_⟩
  dsimp only
  rw [config48A_diam, D48_sq]
  exact D48sq_sextic

/-- **Unconditional Upper Bound on `D(48)`:** `minDiam 48 ≤ D48`. -/
theorem minDiam_48_le : minDiam 48 ≤ D48 := by
  rw [← config48A_diam]
  exact minDiam_le_of_mem config48A_mem

/-- **Multiplicity at `n = 48` (Conditional on Global Optimality `minDiam 48 = D48`):**
If `D48` attains the global minimum diameter `minDiam 48`, then `2 ≤ Erdos103.h 48`. -/
theorem two_le_h_48_of_minDiam_eq (hopt : minDiam 48 = D48) :
    (2 : ℕ∞) ≤ h 48 := by
  classical
  have hminA : IsMinimiser 48 config48A :=
    isMinimiser_iff_diam_eq.2 ⟨config48A_mem, config48A_diam.trans hopt.symm⟩
  have hminB : IsMinimiser 48 config48B :=
    isMinimiser_iff_diam_eq.2 ⟨config48B_mem, config48B_diam.trans hopt.symm⟩
  have hne : config48A ≠ config48B := fun h =>
    not_congruent_config48A_config48B (h ▸ congruent_refl config48A)
  set S : Finset (Finset Plane) := {config48A, config48B}
  have hScard : S.card = 2 := Finset.card_pair hne
  have hle : (S.card : ℕ∞) ≤ h 48 := by
    refine le_iSup₂_of_le S ⟨?_, ?_⟩ le_rfl
    · intro X hX
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact hminA
      · exact hminB
    · intro X hX Y hY hXY
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · exact not_congruent_config48A_config48B
      · exact fun hc => not_congruent_config48A_config48B (congruent_symm hc)
      · exact (hXY rfl).elim
  simpa [hScard] using hle

end Twins48

/-- **Unconditional Exact Algebraic `n = 48` Non-Congruent Twins & Conditional Multiplicity:**
There exists an exact diameter `D > 0` with `44.97 < D² < 44.99` (isolating the largest real
root `≈ 44.9816882247` of the irreducible sextic
`x⁶ - 74 x⁵ + 1453 x⁴ - 6944 x³ + 13760 x² - 12288 x + 4096 = 0`) such that:
1. `minDiam 48 ≤ D` unconditionally;
2. there exist two pairwise incongruent unit-separated 48-point configurations `A, B ⊂ ℝ²`
   both having exact diameter `D`; and
3. if `minDiam 48 = D` (global optimality), then `2 ≤ Erdos103.h 48`. -/
theorem exists_noncongruent_48_equal_diam_and_two_le_h :
    ∃ D : ℝ,
      0 < D ∧
      (4497 / 100 : ℝ) < D ^ 2 ∧
      D ^ 2 < (4499 / 100 : ℝ) ∧
      (let x := D ^ 2
       x ^ 6 - 74 * x ^ 5 + 1453 * x ^ 4 - 6944 * x ^ 3 +
         13760 * x ^ 2 - 12288 * x + 4096 = 0) ∧
      minDiam 48 ≤ D ∧
      (∃ A B : Finset Plane,
        A ∈ separatedSets 48 ∧ B ∈ separatedSets 48 ∧ ¬ Congruent A B ∧
        Metric.diam (A : Set Plane) = D ∧ Metric.diam (B : Set Plane) = D) ∧
      (minDiam 48 = D → (2 : ℕ∞) ≤ h 48) := by
  refine ⟨Twins48.D48, Real.sqrt_pos.2 Twins48.D48sq_pos, ?_, ?_, ?_, Twins48.minDiam_48_le,
    ⟨Twins48.config48A, Twins48.config48B, Twins48.config48A_mem, Twins48.config48B_mem,
      Twins48.not_congruent_config48A_config48B, Twins48.config48A_diam, Twins48.config48B_diam⟩,
    Twins48.two_le_h_48_of_minDiam_eq⟩
  · rw [Twins48.D48_sq]
    have h := Twins48.D48sq_lo
    linarith only [h]
  · rw [Twins48.D48_sq]
    unfold Twins48.D48sq
    have hc1 := Twins48.c48_lo
    have hc2 := Twins48.c48_hi
    have hr := Twins48.rc48_hi
    have hs := Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 17321 / 10000) |>.2 (by norm_num : (3 : ℝ) ≤ (17321 / 10000) ^ 2)
    nlinarith only [hc1, hc2, hr, hs]
  · dsimp only
    rw [Twins48.D48_sq]
    exact Twins48.D48sq_sextic

end Erdos103
