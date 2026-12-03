module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Exact Cyclotomic `n = 61` Non-Congruent Equal-Diameter Triplet

Self-contained `sorry`-free formalization of three pairwise incongruent (modulo the full planar
isometry group `E(2)`, including reflections) unit-separated 61-point configurations
`config61A`, `config61B`, `config61C ⊂ ℝ²` sharing the exact regular 24-gon diameter
`D61 = 1 / Real.sin (Real.pi / 24)` (`D61² = 16 + 10√2 + 8√3 + 6√6`, unique largest real root of
the irreducible quartic `x⁴ - 64x³ + 320x² - 512x + 256 = 0`).

Every vertex of all three configurations is an exact `{-1, 0, +1}⁸` integer combination of the
8 consecutive odd 48th roots of unity `e48 j = (cos ((2j+1)π/24), sin ((2j+1)π/24))` (`j = 0..7`,
i.e. `ζ₄₈ · ζ₂₄ʲ`), so `4 * dist²(u, v)` lies in `ℤ[√2, √3]` (`ℤ⁴` over `(1, √2, √3, √6)`).

Main results:
1. `csc_pi_div_24_sq`: `(1 / Real.sin (Real.pi / 24))² = 16 + 10√2 + 8√3 + 6√6`.
2. `q4_toReal_injective`: `ℚ`-linear independence of `(1, √2, √3, √6)` via elementary mod-3
   descent and `irrational_sqrt_two`.
3. `config61A_sqSum_eq_config61C` & `config61A_sqSum_ne_config61B`: formal proof that `config61A`
   and `config61C` are `sqSum`-degenerate (identical `∑ d²`, indeed identical `∑ d^{2k}` for
   `k ≤ 5`, though not homometric because their distance multisets differ), while
   `pairCountSq_congr` at `d² = 3 + √3` separates all three (`0` vs `72` vs `24` ordered pairs).
4. `exists_three_noncongruent_61_equal_diam` & `minDiam_61_le` (unconditional): existence of
   three pairwise incongruent unit-separated 61-point configurations of exact diameter
   `1 / Real.sin (Real.pi / 24)`, hence `minDiam 61 ≤ 1 / Real.sin (Real.pi / 24)`.
5. `three_le_h_61_of_minDiam_eq`: conditional on global optimality
   `minDiam 61 = 1 / Real.sin (Real.pi / 24)`, `3 ≤ Erdos103.h 61`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103
namespace Triplet61

/-! ### 1. Exact Trigonometric & `ℚ(√2, √3)` Arithmetic -/

/-- Exact closed-form diameter `D61 = csc(π / 24) = 1 / sin(π / 24)`. -/
noncomputable def D61 : ℝ := 1 / Real.sin (Real.pi / 24)

lemma sin_pi_div_24_pos : 0 < Real.sin (Real.pi / 24) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma D61_pos : 0 < D61 := div_pos zero_lt_one sin_pi_div_24_pos

private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]

lemma cos_pi_div_12 : Real.cos (Real.pi / 12) = (Real.sqrt 2 + Real.sqrt 6) / 4 := by
  have harg : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [harg, Real.cos_sub, Real.cos_pi_div_three, Real.cos_pi_div_four,
    Real.sin_pi_div_three, Real.sin_pi_div_four, sqrt6_eq]
  ring

lemma cos_five_pi_div_12 : Real.cos (5 * Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  have harg : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  rw [harg, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_four, Real.sin_pi_div_six, sqrt6_eq]
  ring

lemma cos_seven_pi_div_12 : Real.cos (7 * Real.pi / 12) = (Real.sqrt 2 - Real.sqrt 6) / 4 := by
  have harg : 7 * Real.pi / 12 = Real.pi - 5 * Real.pi / 12 := by ring
  rw [harg, Real.cos_pi_sub, cos_five_pi_div_12]
  ring

/-- Exact closed form `csc²(π / 24) = 16 + 10√2 + 8√3 + 6√6`. -/
theorem csc_pi_div_24_sq :
    D61 ^ 2 = 16 + 10 * Real.sqrt 2 + 8 * Real.sqrt 3 + 6 * Real.sqrt 6 := by
  have hcos : Real.cos (Real.pi / 12) = 1 - 2 * Real.sin (Real.pi / 24) ^ 2 := by
    have h2 : Real.pi / 12 = 2 * (Real.pi / 24) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 24)]
  have hsin2 : Real.sin (Real.pi / 24) ^ 2 = (4 - Real.sqrt 2 - Real.sqrt 6) / 8 := by
    rw [cos_pi_div_12] at hcos; linarith
  have hprod : ((4 - Real.sqrt 2 - Real.sqrt 6) / 8) *
      (16 + 10 * Real.sqrt 2 + 8 * Real.sqrt 3 + 6 * Real.sqrt 6) = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [sqrt6_eq]
    ring_nf
    rw [h2, h3]
    ring
  have hne : Real.sin (Real.pi / 24) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt sin_pi_div_24_pos)
  unfold D61
  rw [div_pow, one_pow, div_eq_iff hne]
  rw [hsin2]; linarith

/-- Exact integer 4-tuple representing `a + b√2 + c√3 + d√6`. -/
structure Q4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def Q4.add (x y : Q4) : Q4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def Q4.sub (x y : Q4) : Q4 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def Q4.scale (k : ℤ) (x : Q4) : Q4 := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

noncomputable def Q4.toReal (q : Q4) : ℝ :=
  (q.a : ℝ) + (q.b : ℝ) * Real.sqrt 2 + (q.c : ℝ) * Real.sqrt 3 + (q.d : ℝ) * Real.sqrt 6

lemma Q4.toReal_add (x y : Q4) : (x.add y).toReal = x.toReal + y.toReal := by
  simp only [Q4.toReal, Q4.add, Int.cast_add]; ring

lemma Q4.toReal_sub (x y : Q4) : (x.sub y).toReal = x.toReal - y.toReal := by
  simp only [Q4.toReal, Q4.sub, Int.cast_sub]; ring

private lemma z_add_sqrt2_zero (x y : ℤ) (h : (x : ℝ) + (y : ℝ) * Real.sqrt 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    have hq : Real.sqrt 2 = ((-x : ℚ) / (y : ℚ) : ℚ) := by
      push_cast
      exact eq_div_of_mul_eq hyR (by linarith)
    exact irrational_sqrt_two ⟨(-x : ℚ) / (y : ℚ), hq.symm⟩

private lemma dvd_three_of_sq {x : ℤ} (h : (3 : ℤ) ∣ x ^ 2) : (3 : ℤ) ∣ x := by
  rcases h with ⟨k, hk⟩
  have hx : x = 3 * (x / 3) + x % 3 := by omega
  have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact ⟨x / 3, by omega⟩
  · have hsq : (3 * (x / 3) + 1) ^ 2 = 3 * k := by rw [← h1, ← hx]; exact hk
    have : 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) - k) = -1 := by linarith
    omega
  · have hsq : (3 * (x / 3) + 2) ^ 2 = 3 * k := by rw [← h2, ← hx]; exact hk
    have : 3 * (3 * (x / 3) ^ 2 + 4 * (x / 3) + 1 - k) = -1 := by linarith
    omega

private lemma dvd_three_or_of_mul {a b : ℤ} (h : (3 : ℤ) ∣ a * b) :
    (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b := by
  rcases h with ⟨k, hk⟩
  have hma : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hmb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hma with ha0 | ha1 | ha2
  · exact Or.inl ⟨a / 3, by omega⟩
  · rcases hmb with hb0 | hb1 | hb2
    · exact Or.inr ⟨b / 3, by omega⟩
    · have ha' : a = 3 * (a / 3) + 1 := by omega
      have hb' : b = 3 * (b / 3) + 1 := by omega
      rw [ha', hb'] at hk
      have : 3 * (3 * (a / 3) * (b / 3) + (a / 3) + (b / 3) - k) = -1 := by linarith
      omega
    · have ha' : a = 3 * (a / 3) + 1 := by omega
      have hb' : b = 3 * (b / 3) + 2 := by omega
      rw [ha', hb'] at hk
      have : 3 * (3 * (a / 3) * (b / 3) + 2 * (a / 3) + (b / 3) - k) = -2 := by linarith
      omega
  · rcases hmb with hb0 | hb1 | hb2
    · exact Or.inr ⟨b / 3, by omega⟩
    · have ha' : a = 3 * (a / 3) + 2 := by omega
      have hb' : b = 3 * (b / 3) + 1 := by omega
      rw [ha', hb'] at hk
      have : 3 * (3 * (a / 3) * (b / 3) + (a / 3) + 2 * (b / 3) - k) = -2 := by linarith
      omega
    · have ha' : a = 3 * (a / 3) + 2 := by omega
      have hb' : b = 3 * (b / 3) + 2 := by omega
      rw [ha', hb'] at hk
      have : 3 * (3 * (a / 3) * (b / 3) + 2 * (a / 3) + 2 * (b / 3) + 1 - k) = -1 := by linarith
      omega

private lemma mod3_descent_step {a b c d : ℤ}
    (h1 : a ^ 2 + 2 * b ^ 2 = 3 * (c ^ 2 + 2 * d ^ 2)) (h2 : a * b = 3 * (c * d)) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  rcases dvd_three_or_of_mul ⟨c * d, h2⟩ with ⟨qa, rfl⟩ | ⟨qb, rfl⟩
  · refine ⟨⟨qa, rfl⟩, ?_⟩
    have h2b : (3 : ℤ) ∣ 2 * b ^ 2 := ⟨c ^ 2 + 2 * d ^ 2 - 3 * qa ^ 2, by linarith⟩
    have hb2 : (3 : ℤ) ∣ b ^ 2 := (dvd_three_or_of_mul h2b).resolve_left (by omega)
    exact dvd_three_of_sq hb2
  · refine ⟨?_, ⟨qb, rfl⟩⟩
    have ha2 : (3 : ℤ) ∣ a ^ 2 := ⟨c ^ 2 + 2 * d ^ 2 - 6 * qb ^ 2, by linarith⟩
    exact dvd_three_of_sq ha2

/-- `ℚ`-linear independence of `(1, √2, √3, √6)` over `ℤ`: `Q4.toReal` is injective. -/
theorem q4_toReal_injective : Function.Injective Q4.toReal := by
  suffices hzero : ∀ q : Q4, q.toReal = 0 → q = ⟨0, 0, 0, 0⟩ by
    intro x y hxy
    have h0 : (x.sub y).toReal = 0 := by rw [Q4.toReal_sub, hxy, sub_self]
    have hsub := hzero (x.sub y) h0
    rcases x with ⟨xa, xb, xc, xd⟩
    rcases y with ⟨ya, yb, yc, yd⟩
    simp only [Q4.sub, Q4.mk.injEq] at hsub
    congr <;> omega
  have hmain : ∀ N : ℕ, ∀ a b c d : ℤ,
      a.natAbs + b.natAbs + c.natAbs + d.natAbs ≤ N →
      (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b c d hN hsum
      have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 =
          (-(((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3)) ^ 2 := by
        rw [sqrt6_eq] at hsum
        have : (a : ℝ) + (b : ℝ) * Real.sqrt 2 =
            -(((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) := by linarith
        rw [this]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hlin : (((a ^ 2 + 2 * b ^ 2 - 3 * (c ^ 2 + 2 * d ^ 2) : ℤ) : ℝ)) +
          (((2 * (a * b - 3 * (c * d)) : ℤ) : ℝ)) * Real.sqrt 2 = 0 := by
        ring_nf at hsq
        rw [h2, h3] at hsq
        push_cast
        linarith
      obtain ⟨heq1, heq2⟩ := z_add_sqrt2_zero _ _ hlin
      have h1 : a ^ 2 + 2 * b ^ 2 = 3 * (c ^ 2 + 2 * d ^ 2) := by omega
      have h2' : a * b = 3 * (c * d) := by omega
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := mod3_descent_step h1 h2'
      have h1' : c ^ 2 + 2 * d ^ 2 = 3 * (a' ^ 2 + 2 * b' ^ 2) := by
        rw [ha', hb'] at h1; nlinarith
      have h2'' : c * d = 3 * (a' * b') := by
        rw [ha', hb'] at h2'; nlinarith
      obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ := mod3_descent_step h1' h2''
      by_cases hall0 : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0
      · rcases hall0 with ⟨rfl, rfl, rfl, rfl⟩
        simp only [mul_zero] at ha' hb' hc' hd'
        exact ⟨ha', hb', hc', hd'⟩
      · have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs := by omega
        have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < N := by
          have ha_abs : a.natAbs = 3 * a'.natAbs := by rw [ha', Int.natAbs_mul]; rfl
          have hb_abs : b.natAbs = 3 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
          have hc_abs : c.natAbs = 3 * c'.natAbs := by rw [hc', Int.natAbs_mul]; rfl
          have hd_abs : d.natAbs = 3 * d'.natAbs := by rw [hd', Int.natAbs_mul]; rfl
          omega
        have hsum' : (a' : ℝ) + (b' : ℝ) * Real.sqrt 2 + (c' : ℝ) * Real.sqrt 3 +
            (d' : ℝ) * Real.sqrt 6 = 0 := by
          rw [ha', hb', hc', hd'] at hsum
          push_cast at hsum
          linarith
        exact (hall0 (ih _ hlt a' b' c' d' le_rfl hsum')).elim
  intro ⟨a, b, c, d⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmain (a.natAbs + b.natAbs + c.natAbs + d.natAbs) a b c d le_rfl h
  rfl

/-- Sound integer lower bound on `1000 * q.toReal`. -/
def Q4.lo1000 (q : Q4) : ℤ :=
  1000 * q.a
    + (if 0 ≤ q.b then 1414 * q.b else 1415 * q.b)
    + (if 0 ≤ q.c then 1732 * q.c else 1733 * q.c)
    + (if 0 ≤ q.d then 2449 * q.d else 2450 * q.d)

private lemma sqrt2_lo : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
private lemma sqrt2_hi : Real.sqrt 2 ≤ (1415 / 1000 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
private lemma sqrt3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
private lemma sqrt3_hi : Real.sqrt 3 ≤ (1733 / 1000 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
private lemma sqrt6_lo : (2449 / 1000 : ℝ) ≤ Real.sqrt 6 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
private lemma sqrt6_hi : Real.sqrt 6 ≤ (2450 / 1000 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma Q4.lo1000_le (q : Q4) : (q.lo1000 : ℝ) ≤ 1000 * q.toReal := by
  unfold Q4.lo1000 Q4.toReal
  have hb : ((if 0 ≤ q.b then 1414 * q.b else 1415 * q.b : ℤ) : ℝ) ≤
      1000 * ((q.b : ℝ) * Real.sqrt 2) := by
    split_ifs with h
    · have hR : (0 : ℝ) ≤ (q.b : ℝ) := by exact_mod_cast h
      push_cast; nlinarith only [sqrt2_lo, hR]
    · have hR : (q.b : ℝ) ≤ 0 := by exact_mod_cast (by omega : q.b ≤ 0)
      push_cast; nlinarith only [sqrt2_hi, hR]
  have hc : ((if 0 ≤ q.c then 1732 * q.c else 1733 * q.c : ℤ) : ℝ) ≤
      1000 * ((q.c : ℝ) * Real.sqrt 3) := by
    split_ifs with h
    · have hR : (0 : ℝ) ≤ (q.c : ℝ) := by exact_mod_cast h
      push_cast; nlinarith only [sqrt3_lo, hR]
    · have hR : (q.c : ℝ) ≤ 0 := by exact_mod_cast (by omega : q.c ≤ 0)
      push_cast; nlinarith only [sqrt3_hi, hR]
  have hd : ((if 0 ≤ q.d then 2449 * q.d else 2450 * q.d : ℤ) : ℝ) ≤
      1000 * ((q.d : ℝ) * Real.sqrt 6) := by
    split_ifs with h
    · have hR : (0 : ℝ) ≤ (q.d : ℝ) := by exact_mod_cast h
      push_cast; nlinarith only [sqrt6_lo, hR]
    · have hR : (q.d : ℝ) ≤ 0 := by exact_mod_cast (by omega : q.d ≤ 0)
      push_cast; nlinarith only [sqrt6_hi, hR]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linarith

/-! ### 2. 8-Generator Cyclotomic Basis & Exact Gram Form -/

/-- Exact 8-tuple of integer coefficients in `ℤ⁸`. -/
structure Vec8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq, Repr

def Vec8.get (v : Vec8) : Fin 8 → ℤ
  | ⟨0, _⟩ => v.c0
  | ⟨1, _⟩ => v.c1
  | ⟨2, _⟩ => v.c2
  | ⟨3, _⟩ => v.c3
  | ⟨4, _⟩ => v.c4
  | ⟨5, _⟩ => v.c5
  | ⟨6, _⟩ => v.c6
  | ⟨7, _⟩ => v.c7

def Vec8.add (u v : Vec8) : Vec8 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3,
   u.c4 + v.c4, u.c5 + v.c5, u.c6 + v.c6, u.c7 + v.c7⟩

def Vec8.sub (u v : Vec8) : Vec8 :=
  ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3,
   u.c4 - v.c4, u.c5 - v.c5, u.c6 - v.c6, u.c7 - v.c7⟩

/-- The 8 consecutive odd 48th-root unit vectors `e_j = (cos((2j+1)π/24), sin((2j+1)π/24))` (`ζ₄₈ · ζ₂₄ʲ`). -/
noncomputable def e48 (j : Fin 8) : Plane :=
  !₂[Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / 24),
     Real.sin ((2 * (j.1 : ℝ) + 1) * Real.pi / 24)]

/-- Planar realization of a `Vec8` coordinate vector. -/
noncomputable def evalPt (v : Vec8) : Plane :=
  ∑ j : Fin 8, (v.get j : ℝ) • e48 j

/-- Exact `4 * cos(m * π / 12)` for `m ∈ {0..7}`. -/
def gram4Step : ℕ → Q4
  | 0 => ⟨4, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 1⟩
  | 2 => ⟨0, 0, 2, 0⟩
  | 3 => ⟨0, 2, 0, 0⟩
  | 4 => ⟨2, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, 1⟩
  | 6 => ⟨0, 0, 0, 0⟩
  | _ => ⟨0, 1, 0, -1⟩

/-- Exact `4 * ⟨e48 j, e48 k⟩` as a `Q4` tuple depending only on `|j - k|`. -/
def gram4 (j k : Fin 8) : Q4 :=
  gram4Step (if j.1 ≤ k.1 then k.1 - j.1 else j.1 - k.1)

private lemma four_mul_cos_step (m : Fin 8) :
    4 * Real.cos ((m.1 : ℝ) * Real.pi / 12) = (gram4Step m.1).toReal := by
  fin_cases m <;> simp only [gram4Step, Q4.toReal]
  · simp
  · rw [show ((1 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 12 by ring, cos_pi_div_12]; push_cast; ring
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 6 by ring, Real.cos_pi_div_six]; push_cast; ring
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 4 by ring, Real.cos_pi_div_four]; push_cast; ring
  · rw [show ((4 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 3 by ring, Real.cos_pi_div_three]; push_cast; ring
  · rw [show ((5 : ℕ) : ℝ) * Real.pi / 12 = 5 * Real.pi / 12 by norm_num, cos_five_pi_div_12]; push_cast; ring
  · rw [show ((6 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 2 by ring, Real.cos_pi_div_two]; simp
  · rw [show ((7 : ℕ) : ℝ) * Real.pi / 12 = 7 * Real.pi / 12 by norm_num, cos_seven_pi_div_12]; push_cast; ring

lemma four_mul_inner_e48 (j k : Fin 8) :
    4 * inner ℝ (e48 j) (e48 k) = (gram4 j k).toReal := by
  have hinner : inner ℝ (e48 j) (e48 k) =
      Real.cos (((j.1 : ℝ) - (k.1 : ℝ)) * Real.pi / 12) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [e48, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    have harg : ((2 * (j.1 : ℝ) + 1) * Real.pi / 24) -
        ((2 * (k.1 : ℝ) + 1) * Real.pi / 24) = ((j.1 : ℝ) - (k.1 : ℝ)) * Real.pi / 12 := by ring
    rw [← harg, Real.cos_sub]
    ring
  rw [hinner]
  unfold gram4
  by_cases hjk : j.1 ≤ k.1
  · simp only [hjk, ↓reduceIte]
    have hlt : k.1 - j.1 < 8 := by omega
    have hsub : ((j.1 : ℝ) - (k.1 : ℝ)) * Real.pi / 12 = -(((k.1 - j.1 : ℕ) : ℝ) * Real.pi / 12) := by
      rw [Nat.cast_sub hjk]; ring
    rw [hsub, Real.cos_neg]
    exact four_mul_cos_step ⟨k.1 - j.1, hlt⟩
  · simp only [hjk, ↓reduceIte]
    have hkj : k.1 ≤ j.1 := by omega
    have hlt : j.1 - k.1 < 8 := by omega
    have hsub : ((j.1 : ℝ) - (k.1 : ℝ)) * Real.pi / 12 = ((j.1 - k.1 : ℕ) : ℝ) * Real.pi / 12 := by
      rw [Nat.cast_sub hkj]
    rw [hsub]
    exact four_mul_cos_step ⟨j.1 - k.1, hlt⟩

/-- Exact `4 * ‖evalPt v‖²` as a `Q4` integer 4-tuple (expanded explicitly for fast kernel `decide`). -/
def norm4 (v : Vec8) : Q4 :=
  let s0 := v.c0*v.c0 + v.c1*v.c1 + v.c2*v.c2 + v.c3*v.c3 +
            v.c4*v.c4 + v.c5*v.c5 + v.c6*v.c6 + v.c7*v.c7
  let s1 := v.c0*v.c1 + v.c1*v.c2 + v.c2*v.c3 + v.c3*v.c4 +
            v.c4*v.c5 + v.c5*v.c6 + v.c6*v.c7
  let s2 := v.c0*v.c2 + v.c1*v.c3 + v.c2*v.c4 + v.c3*v.c5 +
            v.c4*v.c6 + v.c5*v.c7
  let s3 := v.c0*v.c3 + v.c1*v.c4 + v.c2*v.c5 + v.c3*v.c6 + v.c4*v.c7
  let s4 := v.c0*v.c4 + v.c1*v.c5 + v.c2*v.c6 + v.c3*v.c7
  let s5 := v.c0*v.c5 + v.c1*v.c6 + v.c2*v.c7
  let s7 := v.c0*v.c7
  ⟨4 * s0 + 4 * s4, 2 * s1 + 4 * s3 - 2 * s5 + 2 * s7, 4 * s2, 2 * s1 + 2 * s5 - 2 * s7⟩

/-- Exact `4 * dist²(evalPt u, evalPt v)` as a `Q4` integer 4-tuple. -/
def quad4 (u v : Vec8) : Q4 := norm4 (u.sub v)

private lemma norm4_a_eq (v : Vec8) :
    ∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).a = (norm4 v).a := by
  rcases v with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  simp only [Fin.sum_univ_eight]
  norm_num [Vec8.get, gram4, gram4Step, norm4]
  ring

private lemma norm4_b_eq (v : Vec8) :
    ∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).b = (norm4 v).b := by
  rcases v with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  simp only [Fin.sum_univ_eight]
  norm_num [Vec8.get, gram4, gram4Step, norm4]
  ring

private lemma norm4_c_eq (v : Vec8) :
    ∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).c = (norm4 v).c := by
  rcases v with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  simp only [Fin.sum_univ_eight]
  norm_num [Vec8.get, gram4, gram4Step, norm4]
  ring

private lemma norm4_d_eq (v : Vec8) :
    ∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).d = (norm4 v).d := by
  rcases v with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  simp only [Fin.sum_univ_eight]
  norm_num [Vec8.get, gram4, gram4Step, norm4]
  ring

lemma four_mul_norm_sq_evalPt (v : Vec8) :
    4 * ‖evalPt v‖ ^ 2 = (norm4 v).toReal := by
  have h1 : 4 * ‖evalPt v‖ ^ 2 =
      ∑ j : Fin 8, ∑ k : Fin 8, (v.get j : ℝ) * (v.get k : ℝ) * (gram4 j k).toReal := by
    rw [← real_inner_self_eq_norm_sq, evalPt, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← four_mul_inner_e48]
    ring
  rw [h1]
  have hexp :
      ∑ j : Fin 8, ∑ k : Fin 8, (v.get j : ℝ) * (v.get k : ℝ) * (gram4 j k).toReal =
      ((∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).a : ℤ) : ℝ) +
      ((∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).b : ℤ) : ℝ) * Real.sqrt 2 +
      ((∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).c : ℤ) : ℝ) * Real.sqrt 3 +
      ((∑ j : Fin 8, ∑ k : Fin 8, v.get j * v.get k * (gram4 j k).d : ℤ) : ℝ) * Real.sqrt 6 := by
    push_cast
    simp only [Finset.sum_mul, Q4.toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, norm4_a_eq, norm4_b_eq, norm4_c_eq, norm4_d_eq]
  rfl

lemma evalPt_sub (u v : Vec8) : evalPt u - evalPt v = evalPt (u.sub v) := by
  simp only [evalPt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_smul]
  congr 1
  fin_cases j <;> simp [Vec8.get, Vec8.sub]

lemma four_mul_dist_sq_eq (u v : Vec8) :
    4 * dist (evalPt u) (evalPt v) ^ 2 = (quad4 u v).toReal := by
  rw [dist_eq_norm, evalPt_sub]
  exact four_mul_norm_sq_evalPt (u.sub v)

/-! ### 3. The Three Exact `{-1, 0, +1}⁸` Coordinate Tables (`n = 61`) -/

def table61A : List Vec8 := [
  ⟨-1, -1, -1, -1,  0,  0,  0,  0⟩,
  ⟨-1, -1, -1, -1,  0,  0,  0,  1⟩,
  ⟨-1, -1, -1, -1,  0,  0,  1,  1⟩,
  ⟨-1, -1, -1, -1,  0,  1,  1,  1⟩,
  ⟨-1, -1, -1, -1,  1,  1,  1,  1⟩,
  ⟨-1, -1, -1,  0,  1,  1,  1,  1⟩,
  ⟨-1, -1,  0,  0,  1,  1,  1,  1⟩,
  ⟨-1,  0,  0,  0,  1,  1,  1,  1⟩,
  ⟨ 0, -1, -1, -1, -1,  0,  0,  0⟩,
  ⟨ 0, -1, -1, -1,  0,  0,  0,  0⟩,
  ⟨ 0, -1, -1, -1,  0,  0,  0,  1⟩,
  ⟨ 0, -1, -1, -1,  0,  0,  1,  1⟩,
  ⟨ 0, -1, -1, -1,  0,  1,  1,  1⟩,
  ⟨ 0, -1, -1,  0,  0,  0,  0,  0⟩,
  ⟨ 0, -1, -1,  0,  0,  0,  1,  0⟩,
  ⟨ 0, -1, -1,  0,  0,  1,  1,  0⟩,
  ⟨ 0, -1, -1,  0,  0,  1,  1,  1⟩,
  ⟨ 0, -1,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 0, -1,  0,  0,  0,  1,  0,  0⟩,
  ⟨ 0, -1,  0,  0,  0,  1,  1,  0⟩,
  ⟨ 0, -1,  0,  0,  0,  1,  1,  1⟩,
  ⟨ 0,  0, -1, -1, -1, -1,  0,  0⟩,
  ⟨ 0,  0, -1, -1,  0, -1,  0,  0⟩,
  ⟨ 0,  0, -1,  0,  0, -1,  0,  0⟩,
  ⟨ 0,  0,  0, -1, -1, -1, -1,  0⟩,
  ⟨ 0,  0,  0, -1,  0, -1, -1,  0⟩,
  ⟨ 0,  0,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 0,  0,  0,  0,  0, -1, -1, -1⟩,
  ⟨ 0,  0,  0,  0,  0, -1, -1,  0⟩,
  ⟨ 0,  0,  0,  0,  0, -1,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  1,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  1,  1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  1,  1,  1⟩,
  ⟨ 0,  0,  0,  0,  1,  1,  1,  1⟩,
  ⟨ 0,  0,  0,  1,  0,  1,  1,  0⟩,
  ⟨ 0,  0,  0,  1,  1,  1,  1,  0⟩,
  ⟨ 0,  0,  1,  0,  0,  1,  0,  0⟩,
  ⟨ 0,  0,  1,  1,  0,  1,  0,  0⟩,
  ⟨ 0,  0,  1,  1,  1,  1,  0,  0⟩,
  ⟨ 0,  1,  0,  0,  0, -1, -1, -1⟩,
  ⟨ 0,  1,  0,  0,  0, -1, -1,  0⟩,
  ⟨ 0,  1,  0,  0,  0, -1,  0,  0⟩,
  ⟨ 0,  1,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  1,  1,  0,  0, -1, -1, -1⟩,
  ⟨ 0,  1,  1,  0,  0, -1, -1,  0⟩,
  ⟨ 0,  1,  1,  0,  0,  0, -1,  0⟩,
  ⟨ 0,  1,  1,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  1,  1,  1,  0, -1, -1, -1⟩,
  ⟨ 0,  1,  1,  1,  0,  0, -1, -1⟩,
  ⟨ 0,  1,  1,  1,  0,  0,  0, -1⟩,
  ⟨ 0,  1,  1,  1,  0,  0,  0,  0⟩,
  ⟨ 0,  1,  1,  1,  1,  0,  0,  0⟩,
  ⟨ 1,  0,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0,  0, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0,  0,  0⟩
]

def table61B : List Vec8 := [
  ⟨-1, -1, -1, -1,  0,  0,  0,  0⟩,
  ⟨-1, -1, -1, -1,  0,  0,  0,  1⟩,
  ⟨-1, -1, -1, -1,  0,  0,  1,  1⟩,
  ⟨-1, -1, -1, -1,  0,  1,  1,  1⟩,
  ⟨-1, -1, -1, -1,  1,  1,  1,  1⟩,
  ⟨-1, -1, -1,  0,  1,  1,  1,  1⟩,
  ⟨-1, -1,  0,  0,  1,  1,  1,  1⟩,
  ⟨-1,  0, -1, -1,  0,  0,  0,  0⟩,
  ⟨-1,  0, -1, -1,  0,  0,  0,  1⟩,
  ⟨-1,  0, -1, -1,  0,  0,  1,  1⟩,
  ⟨-1,  0, -1, -1,  1,  0,  1,  1⟩,
  ⟨-1,  0, -1,  0,  0,  0,  0,  0⟩,
  ⟨-1,  0, -1,  0,  0,  0,  1,  0⟩,
  ⟨-1,  0, -1,  0,  1,  0,  1,  0⟩,
  ⟨-1,  0, -1,  0,  1,  0,  1,  1⟩,
  ⟨-1,  0,  0,  0,  1,  0,  1,  0⟩,
  ⟨-1,  0,  0,  0,  1,  0,  1,  1⟩,
  ⟨-1,  0,  0,  0,  1,  1,  1,  1⟩,
  ⟨ 0, -1, -1, -1, -1,  0,  0,  0⟩,
  ⟨ 0,  0, -1, -1, -1, -1,  0,  0⟩,
  ⟨ 0,  0, -1, -1, -1,  0,  0,  0⟩,
  ⟨ 0,  0, -1,  0, -1,  0,  0,  0⟩,
  ⟨ 0,  0, -1,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0, -1,  0,  0,  0,  1,  0⟩,
  ⟨ 0,  0,  0, -1, -1, -1, -1,  0⟩,
  ⟨ 0,  0,  0, -1, -1,  0, -1,  0⟩,
  ⟨ 0,  0,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 0,  0,  0,  0, -1,  0, -1, -1⟩,
  ⟨ 0,  0,  0,  0, -1,  0, -1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0, -1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0,  1,  0⟩,
  ⟨ 0,  0,  0,  0,  1,  0,  1,  0⟩,
  ⟨ 0,  0,  0,  0,  1,  0,  1,  1⟩,
  ⟨ 0,  0,  0,  0,  1,  1,  1,  1⟩,
  ⟨ 0,  0,  0,  1,  1,  0,  1,  0⟩,
  ⟨ 0,  0,  0,  1,  1,  1,  1,  0⟩,
  ⟨ 0,  0,  1,  0,  0,  0, -1,  0⟩,
  ⟨ 0,  0,  1,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0,  1,  0,  1,  0,  0,  0⟩,
  ⟨ 0,  0,  1,  1,  1,  0,  0,  0⟩,
  ⟨ 0,  0,  1,  1,  1,  1,  0,  0⟩,
  ⟨ 0,  1,  1,  1,  1,  0,  0,  0⟩,
  ⟨ 1,  0,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  0,  0,  0, -1,  0, -1, -1⟩,
  ⟨ 1,  0,  0,  0, -1,  0, -1,  0⟩,
  ⟨ 1,  0,  1,  0, -1,  0, -1, -1⟩,
  ⟨ 1,  0,  1,  0, -1,  0, -1,  0⟩,
  ⟨ 1,  0,  1,  0,  0,  0, -1,  0⟩,
  ⟨ 1,  0,  1,  0,  0,  0,  0,  0⟩,
  ⟨ 1,  0,  1,  1, -1,  0, -1, -1⟩,
  ⟨ 1,  0,  1,  1,  0,  0, -1, -1⟩,
  ⟨ 1,  0,  1,  1,  0,  0,  0, -1⟩,
  ⟨ 1,  0,  1,  1,  0,  0,  0,  0⟩,
  ⟨ 1,  1,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0,  0, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0,  0,  0⟩
]

def table61C : List Vec8 := [
  ⟨-1, -1, -1, -1,  0,  0,  0,  0⟩,
  ⟨-1, -1, -1, -1,  0,  0,  0,  1⟩,
  ⟨-1, -1, -1, -1,  0,  0,  1,  1⟩,
  ⟨-1, -1, -1, -1,  0,  1,  1,  1⟩,
  ⟨-1, -1, -1, -1,  1,  1,  1,  1⟩,
  ⟨-1, -1, -1,  0,  1,  1,  1,  1⟩,
  ⟨-1, -1,  0,  0,  1,  1,  1,  1⟩,
  ⟨-1,  0,  0,  0,  1,  1,  1,  1⟩,
  ⟨ 0, -1, -1, -1, -1,  0,  0,  0⟩,
  ⟨ 0, -1, -1, -1,  0,  0,  0,  0⟩,
  ⟨ 0, -1, -1, -1,  0,  0,  0,  1⟩,
  ⟨ 0, -1, -1, -1,  0,  0,  1,  1⟩,
  ⟨ 0, -1, -1, -1,  0,  1,  1,  1⟩,
  ⟨ 0, -1, -1,  0,  0,  0,  0,  0⟩,
  ⟨ 0, -1, -1,  0,  0,  0,  1,  0⟩,
  ⟨ 0, -1, -1,  0,  0,  1,  1,  0⟩,
  ⟨ 0, -1, -1,  0,  0,  1,  1,  1⟩,
  ⟨ 0, -1,  0,  0,  0,  1,  1,  0⟩,
  ⟨ 0, -1,  0,  0,  0,  1,  1,  1⟩,
  ⟨ 0,  0, -1, -1, -1, -1,  0,  0⟩,
  ⟨ 0,  0, -1, -1,  0, -1,  0,  0⟩,
  ⟨ 0,  0, -1,  0,  0, -1,  0,  0⟩,
  ⟨ 0,  0, -1,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0, -1,  0,  0,  0,  1,  0⟩,
  ⟨ 0,  0,  0, -1, -1, -1, -1,  0⟩,
  ⟨ 0,  0,  0, -1,  0, -1, -1,  0⟩,
  ⟨ 0,  0,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 0,  0,  0,  0,  0, -1, -1, -1⟩,
  ⟨ 0,  0,  0,  0,  0, -1, -1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0, -1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  0,  1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  1,  1,  0⟩,
  ⟨ 0,  0,  0,  0,  0,  1,  1,  1⟩,
  ⟨ 0,  0,  0,  0,  1,  1,  1,  1⟩,
  ⟨ 0,  0,  0,  1,  0,  1,  1,  0⟩,
  ⟨ 0,  0,  0,  1,  1,  1,  1,  0⟩,
  ⟨ 0,  0,  1,  0,  0,  0, -1,  0⟩,
  ⟨ 0,  0,  1,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  0,  1,  0,  0,  1,  0,  0⟩,
  ⟨ 0,  0,  1,  1,  0,  1,  0,  0⟩,
  ⟨ 0,  0,  1,  1,  1,  1,  0,  0⟩,
  ⟨ 0,  1,  0,  0,  0, -1, -1, -1⟩,
  ⟨ 0,  1,  0,  0,  0, -1, -1,  0⟩,
  ⟨ 0,  1,  1,  0,  0, -1, -1, -1⟩,
  ⟨ 0,  1,  1,  0,  0, -1, -1,  0⟩,
  ⟨ 0,  1,  1,  0,  0,  0, -1,  0⟩,
  ⟨ 0,  1,  1,  0,  0,  0,  0,  0⟩,
  ⟨ 0,  1,  1,  1,  0, -1, -1, -1⟩,
  ⟨ 0,  1,  1,  1,  0,  0, -1, -1⟩,
  ⟨ 0,  1,  1,  1,  0,  0,  0, -1⟩,
  ⟨ 0,  1,  1,  1,  0,  0,  0,  0⟩,
  ⟨ 0,  1,  1,  1,  1,  0,  0,  0⟩,
  ⟨ 1,  0,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  0,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  0, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1, -1, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0, -1, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0, -1, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0,  0, -1⟩,
  ⟨ 1,  1,  1,  1,  0,  0,  0,  0⟩
]

/-! ### 4. Kernel-Checked Pairwise Verification & Invariants -/

def checkStrut (u v : Vec8) : Bool :=
  let q := quad4 u v
  (q == ⟨4, 0, 0, 0⟩) || (0 < (q.sub ⟨4, 0, 0, 0⟩).lo1000)

def checkCable (u v : Vec8) : Bool :=
  let q := quad4 u v
  (q == ⟨64, 40, 32, 24⟩) || (0 < ((Q4.mk 64 40 32 24).sub q).lo1000)

def checkAllPairs (L : List Vec8) : Bool :=
  match L with
  | [] => true
  | u :: rest =>
      rest.all (fun v => checkStrut u v && checkCable u v) && checkAllPairs rest

def existsCable (L : List Vec8) : Bool :=
  L.any fun u => L.any fun v => quad4 u v == ⟨64, 40, 32, 24⟩

/-- Linear sum of `Q4` tuples (base case for `treeSumQ4`, keeping `treeSumQ4` structurally recursive on `k`). -/
def sumListQ4 : List Q4 → Q4
  | [] => ⟨0, 0, 0, 0⟩
  | x :: xs => x.add (sumListQ4 xs)

/-- Balanced binary sum of `Q4` tuples (structurally recursive on fuel `k`, depth `≤ k`). -/
def treeSumQ4 : ℕ → List Q4 → Q4
  | 0, L => sumListQ4 L
  | _ + 1, [] => ⟨0, 0, 0, 0⟩
  | _ + 1, [x] => x
  | k + 1, L =>
      let h := L.length / 2
      (treeSumQ4 k (L.take h)).add (treeSumQ4 k (L.drop h))

/-- Balanced binary sum of `ℕ` (structurally recursive on fuel `k`, depth `≤ k`). -/
def treeSumNat : ℕ → List ℕ → ℕ
  | 0, L => L.sum
  | _ + 1, [] => 0
  | _ + 1, [x] => x
  | k + 1, L =>
      let h := L.length / 2
      treeSumNat k (L.take h) + treeSumNat k (L.drop h)

/-- Linear sum of `Vec8` tuples (base case for `treeSumVec8`). -/
def sumListVec8 : List Vec8 → Vec8
  | [] => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | x :: xs => x.add (sumListVec8 xs)

/-- Balanced binary sum of `Vec8` tuples (structurally recursive on fuel `k`). -/
def treeSumVec8 : ℕ → List Vec8 → Vec8
  | 0, L => sumListVec8 L
  | _ + 1, [] => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | _ + 1, [x] => x
  | k + 1, L =>
      let h := L.length / 2
      (treeSumVec8 k (L.take h)).add (treeSumVec8 k (L.drop h))

/-- `O(n)` exact `4 * sqSum` via the polarization identity `∑_{u,v} ‖u - v‖² = 2 n ∑ ‖u‖² - 2 ‖∑ u‖²`. -/
def sumQ4 (L : List Vec8) : Q4 :=
  (Q4.scale (2 * (L.length : ℤ)) (treeSumQ4 7 (L.map norm4))).sub
    (Q4.scale 2 (norm4 (treeSumVec8 7 L)))

def countQ4 (target : Q4) (L : List Vec8) : ℕ :=
  treeSumNat 7 (L.map fun u => treeSumNat 7 (L.map fun v => if quad4 u v == target then 1 else 0))

theorem table61A_len : table61A.length = 61 := by decide
theorem table61B_len : table61B.length = 61 := by decide
theorem table61C_len : table61C.length = 61 := by decide

theorem table61A_pairs_ok : checkAllPairs table61A = true := by decide
theorem table61B_pairs_ok : checkAllPairs table61B = true := by decide
theorem table61C_pairs_ok : checkAllPairs table61C = true := by decide

theorem table61A_cable_ok : existsCable table61A = true := by decide
theorem table61B_cable_ok : existsCable table61B = true := by decide
theorem table61C_cable_ok : existsCable table61C = true := by decide

theorem table61A_sumQ4 : sumQ4 table61A = ⟨87840, 45384, 32208, 24888⟩ := by decide
theorem table61B_sumQ4 : sumQ4 table61B = ⟨87840, 40992, 38064, 23424⟩ := by decide
theorem table61C_sumQ4 : sumQ4 table61C = ⟨87840, 45384, 32208, 24888⟩ := by decide

theorem table61A_count_3s3 : countQ4 ⟨12, 0, 4, 0⟩ table61A = 0 := by decide
theorem table61B_count_3s3 : countQ4 ⟨12, 0, 4, 0⟩ table61B = 72 := by decide
theorem table61C_count_3s3 : countQ4 ⟨12, 0, 4, 0⟩ table61C = 24 := by decide

/-! ### 5. Lifting Kernel Certificates to `Finset Plane` -/

lemma dist_ge_one_of_checkStrut {u v : Vec8} (h : checkStrut u v = true) :
    (1 : ℝ) ≤ dist (evalPt u) (evalPt v) := by
  have hsq : (4 : ℝ) ≤ (quad4 u v).toReal := by
    unfold checkStrut at h
    rcases Bool.or_eq_true_iff.1 h with heq | hpos
    · have hq : quad4 u v = ⟨4, 0, 0, 0⟩ := beq_iff_eq.1 heq
      rw [hq]; simp [Q4.toReal]
    · have hgt : (0 : ℤ) < ((quad4 u v).sub ⟨4, 0, 0, 0⟩).lo1000 := of_decide_eq_true hpos
      have hlo := Q4.lo1000_le ((quad4 u v).sub ⟨4, 0, 0, 0⟩)
      rw [Q4.toReal_sub] at hlo
      have hgtR : (0 : ℝ) < (((quad4 u v).sub ⟨4, 0, 0, 0⟩).lo1000 : ℝ) := by exact_mod_cast hgt
      have h4 : (Q4.mk 4 0 0 0).toReal = 4 := by simp [Q4.toReal]
      linarith
  rw [← four_mul_dist_sq_eq] at hsq
  nlinarith only [hsq, dist_nonneg (x := evalPt u) (y := evalPt v)]

lemma dist_le_D61_of_checkCable {u v : Vec8} (h : checkCable u v = true) :
    dist (evalPt u) (evalPt v) ≤ D61 := by
  have hD4 : (Q4.mk 64 40 32 24).toReal = 4 * D61 ^ 2 := by
    rw [csc_pi_div_24_sq]; simp only [Q4.toReal]; push_cast; ring
  have hsq : (quad4 u v).toReal ≤ 4 * D61 ^ 2 := by
    unfold checkCable at h
    rcases Bool.or_eq_true_iff.1 h with heq | hpos
    · have hq : quad4 u v = ⟨64, 40, 32, 24⟩ := beq_iff_eq.1 heq
      rw [hq, hD4]
    · have hgt : (0 : ℤ) < ((Q4.mk 64 40 32 24).sub (quad4 u v)).lo1000 :=
        of_decide_eq_true hpos
      have hlo := Q4.lo1000_le ((Q4.mk 64 40 32 24).sub (quad4 u v))
      rw [Q4.toReal_sub, hD4] at hlo
      have hgtR : (0 : ℝ) < (((Q4.mk 64 40 32 24).sub (quad4 u v)).lo1000 : ℝ) := by
        exact_mod_cast hgt
      linarith
  rw [← four_mul_dist_sq_eq] at hsq
  nlinarith only [hsq, dist_nonneg (x := evalPt u) (y := evalPt v), D61_pos]

private lemma checkAllPairs_pairwise :
    ∀ L : List Vec8, checkAllPairs L = true →
      L.Pairwise fun u v => checkStrut u v = true ∧ checkCable u v = true
  | [], _ => List.Pairwise.nil
  | u :: rest, h => by
      simp only [checkAllPairs, Bool.and_eq_true, List.all_eq_true] at h
      refine List.Pairwise.cons (fun v hv => h.1 v hv) (checkAllPairs_pairwise rest h.2)

private lemma pairwise_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, hp, a, ha, b, hb, hab => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hp.1 b hb'
      · exact hsym b a (hp.1 a ha')
      · exact pairwise_symm hsym hp.2 a ha' b hb' hab

/-- Finset realization of a `List Vec8` table. -/
noncomputable def tableToFinset (L : List Vec8) : Finset Plane :=
  (L.map evalPt).toFinset

/-- The three exact 61-point cyclotomic polytypes (`#0`, `#1`, `#2`). -/
noncomputable def config61A : Finset Plane := tableToFinset table61A
noncomputable def config61B : Finset Plane := tableToFinset table61B
noncomputable def config61C : Finset Plane := tableToFinset table61C

private lemma map_evalPt_nodup {L : List Vec8} (h : checkAllPairs L = true) :
    (L.map evalPt).Nodup := by
  have hp := checkAllPairs_pairwise L h
  have hnd : L.Nodup := hp.imp fun hne h0 => by
    have hge1 := dist_ge_one_of_checkStrut hne.1
    rw [h0, dist_self] at hge1
    linarith
  rw [List.nodup_map_iff_inj_on hnd]
  intro u hu v hv heq
  by_contra hne
  have hrel := pairwise_symm (R := fun a b => (1 : ℝ) ≤ dist (evalPt a) (evalPt b))
    (fun a b hab => by rwa [dist_comm])
    (hp.imp fun p => dist_ge_one_of_checkStrut p.1) u hu v hv hne
  rw [heq, dist_self] at hrel
  linarith

lemma tableToFinset_card {L : List Vec8} (h : checkAllPairs L = true) :
    (tableToFinset L).card = L.length := by
  rw [tableToFinset, List.toFinset_card_of_nodup (map_evalPt_nodup h), List.length_map]

lemma tableToFinset_sep {L : List Vec8} (h : checkAllPairs L = true) :
    IsSeparated' 1 (tableToFinset L : Set Plane) := by
  rw [isSeparated'_one_iff_dist]
  intro x hx y hy hxy
  rcases List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hx)) with ⟨u, hu, rfl⟩
  rcases List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hy)) with ⟨v, hv, rfl⟩
  have huv : u ≠ v := fun h0 => hxy (congrArg evalPt h0)
  exact pairwise_symm (R := fun a b => (1 : ℝ) ≤ dist (evalPt a) (evalPt b))
    (fun a b hab => by rwa [dist_comm])
    ((checkAllPairs_pairwise L h).imp fun p => dist_ge_one_of_checkStrut p.1) u hu v hv huv

lemma tableToFinset_diam {L : List Vec8} (h : checkAllPairs L = true)
    (hc : existsCable L = true) :
    Metric.diam (tableToFinset L : Set Plane) = D61 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le D61_pos.le fun x hx y hy => ?_
    by_cases hxy : x = y
    · subst hxy; rw [dist_self]; exact D61_pos.le
    · rcases List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hx)) with ⟨u, hu, rfl⟩
      rcases List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hy)) with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h0 => hxy (congrArg evalPt h0)
      exact pairwise_symm (R := fun a b => dist (evalPt a) (evalPt b) ≤ D61)
        (fun a b hab => by rwa [dist_comm])
        ((checkAllPairs_pairwise L h).imp fun p => dist_le_D61_of_checkCable p.2) u hu v hv huv
  · simp only [existsCable, List.any_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨u, hu, v, hv, hq⟩
    have hD4 : (Q4.mk 64 40 32 24).toReal = 4 * D61 ^ 2 := by
      rw [csc_pi_div_24_sq]; simp only [Q4.toReal]; push_cast; ring
    have hdist_sq : dist (evalPt u) (evalPt v) ^ 2 = D61 ^ 2 := by
      have h1 := four_mul_dist_sq_eq u v
      rw [hq, hD4] at h1
      linarith
    have hdist : dist (evalPt u) (evalPt v) = D61 := by
      nlinarith only [hdist_sq, dist_nonneg (x := evalPt u) (y := evalPt v), D61_pos]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (tableToFinset L).finite_toSet.isBounded
      (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hu)))
      (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hv)))

/-! ### 6. Exact `sqSum` Identity & `pairCountSq` Isometry Invariant -/

private lemma sumListQ4_toReal (L : List Q4) :
    (sumListQ4 L).toReal = (L.map Q4.toReal).sum := by
  induction L with
  | nil => simp [sumListQ4, Q4.toReal]
  | cons x xs ih => simp [sumListQ4, Q4.toReal_add, ih]

private lemma treeSumQ4_toReal (k : ℕ) (L : List Q4) :
    (treeSumQ4 k L).toReal = (L.map Q4.toReal).sum := by
  induction k generalizing L with
  | zero => exact sumListQ4_toReal L
  | succ k ih =>
      match L with
      | [] => simp [treeSumQ4, Q4.toReal]
      | [x] => simp [treeSumQ4]
      | x :: y :: rest =>
          simp only [treeSumQ4, Q4.toReal_add]
          rw [ih, ih, ← List.sum_append, ← List.map_append, List.take_append_drop]

private lemma list_mul_sum (c : ℝ) (L : List ℝ) :
    c * L.sum = (L.map fun x => c * x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma q4_toReal_scale (k : ℤ) (x : Q4) :
    (Q4.scale k x).toReal = (k : ℝ) * x.toReal := by
  simp only [Q4.scale, Q4.toReal, Int.cast_mul]
  ring

private lemma evalPt_zero : evalPt ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = 0 := by
  simp only [evalPt]
  refine Finset.sum_eq_zero fun j _ => ?_
  fin_cases j <;> simp [Vec8.get]

private lemma evalPt_add (u v : Vec8) : evalPt (u.add v) = evalPt u + evalPt v := by
  simp only [evalPt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul]
  congr 1
  fin_cases j <;> simp [Vec8.get, Vec8.add]

private lemma sumListVec8_evalPt (L : List Vec8) :
    evalPt (sumListVec8 L) = (L.map evalPt).sum := by
  induction L with
  | nil => simp [sumListVec8, evalPt_zero]
  | cons x xs ih => simp [sumListVec8, evalPt_add, ih]

private lemma treeSumVec8_evalPt (k : ℕ) (L : List Vec8) :
    evalPt (treeSumVec8 k L) = (L.map evalPt).sum := by
  induction k generalizing L with
  | zero => exact sumListVec8_evalPt L
  | succ k ih =>
      match L with
      | [] => simp [treeSumVec8, evalPt_zero]
      | [x] => simp [treeSumVec8]
      | x :: y :: rest =>
          simp only [treeSumVec8, evalPt_add]
          rw [ih, ih, ← List.sum_append, ← List.map_append, List.take_append_drop]

private lemma sqSum_eq_polarization (A : Finset Plane) :
    sqSum A = 2 * (A.card : ℝ) * (∑ u ∈ A, ‖u‖ ^ 2) - 2 * ‖∑ u ∈ A, u‖ ^ 2 := by
  unfold sqSum
  have h1 : ∀ u v : Plane, dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := fun u v => by
    rw [dist_eq_norm, norm_sub_sq_real]; ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, ← Finset.mul_sum]
  ring

private lemma sum_tableToFinset {β : Type*} [AddCommMonoid β]
    {L : List Vec8} (h : checkAllPairs L = true) (g : Plane → β) :
    ∑ x ∈ tableToFinset L, g x = (L.map fun u => g (evalPt u)).sum := by
  unfold tableToFinset
  rw [List.sum_toFinset g (map_evalPt_nodup h), List.map_map]
  rfl

lemma four_mul_sqSum_tableToFinset {L : List Vec8} (h : checkAllPairs L = true) :
    4 * sqSum (tableToFinset L) = (sumQ4 L).toReal := by
  rw [sqSum_eq_polarization, tableToFinset_card h, sumQ4, Q4.toReal_sub,
    q4_toReal_scale, q4_toReal_scale, treeSumQ4_toReal, List.map_map]
  have hsum_norm :
      (L.map (Q4.toReal ∘ norm4)).sum = 4 * ∑ u ∈ tableToFinset L, ‖u‖ ^ 2 := by
    rw [sum_tableToFinset h, list_mul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    exact (four_mul_norm_sq_evalPt u).symm
  have hsum_vec : evalPt (treeSumVec8 7 L) = ∑ u ∈ tableToFinset L, u := by
    rw [treeSumVec8_evalPt, sum_tableToFinset h]
  have hnorm_sum : (norm4 (treeSumVec8 7 L)).toReal = 4 * ‖∑ u ∈ tableToFinset L, u‖ ^ 2 := by
    rw [← four_mul_norm_sq_evalPt, hsum_vec]
  rw [hsum_norm, hnorm_sum]
  push_cast
  ring

/-- Ordered pair count at squared distance `r` (an exact `E(2)` isometry invariant). -/
noncomputable def pairCountSq (r : ℝ) (A : Finset Plane) : ℕ :=
  ((A ×ˢ A).filter fun pq => dist pq.1 pq.2 ^ 2 = r).card

lemma pairCountSq_congr {A B : Finset Plane} (r : ℝ) (h : Congruent A B) :
    pairCountSq r A = pairCountSq r B := by
  rcases h with ⟨f, hf⟩
  have hB : A.image f = B := Finset.coe_injective (by simpa [Finset.coe_image] using hf)
  subst hB
  unfold pairCountSq
  let g : Plane × Plane → Plane × Plane := fun pq => (f pq.1, f pq.2)
  have hginj : Function.Injective g := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    simp only [g, Prod.mk.injEq] at heq
    exact Prod.ext (f.injective heq.1) (f.injective heq.2)
  have himg : ((A.image f ×ˢ A.image f).filter fun pq => dist pq.1 pq.2 ^ 2 = r) =
      ((A ×ˢ A).filter fun pq => dist pq.1 pq.2 ^ 2 = r).image g := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, g]
    constructor
    · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hd⟩
      refine ⟨(a, b), ⟨⟨ha, hb⟩, ?_⟩, rfl⟩
      rwa [f.dist_eq] at hd
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hd⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by rw [f.dist_eq]; exact hd⟩
  rw [himg, Finset.card_image_of_injective _ hginj]

private lemma treeSumNat_eq_sum (k : ℕ) (L : List ℕ) :
    treeSumNat k L = L.sum := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
      match L with
      | [] => simp [treeSumNat]
      | [x] => simp [treeSumNat]
      | x :: y :: rest =>
          simp only [treeSumNat]
          rw [ih, ih, ← List.sum_append, List.take_append_drop]

lemma pairCountSq_tableToFinset {L : List Vec8} (h : checkAllPairs L = true) (target : Q4) :
    pairCountSq (target.toReal / 4) (tableToFinset L) = countQ4 target L := by
  rw [countQ4, treeSumNat_eq_sum]
  unfold pairCountSq
  rw [Finset.card_filter, Finset.sum_product, sum_tableToFinset h]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [treeSumNat_eq_sum, sum_tableToFinset h]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  have hiff : dist (evalPt u) (evalPt v) ^ 2 = target.toReal / 4 ↔ quad4 u v = target := by
    constructor
    · intro hd
      apply q4_toReal_injective
      rw [← four_mul_dist_sq_eq, hd]; ring
    · intro hq
      have h1 := four_mul_dist_sq_eq u v
      rw [hq] at h1; linarith
  by_cases hq : quad4 u v = target
  · simp [hq, hiff.2 hq]
  · simp [hq, mt hiff.1 hq]

/-! ### 7. Main Theorems (`n = 61` `sqSum`-Degenerate Polytypes & `3 ≤ h 61`) -/

theorem config61A_mem : config61A ∈ separatedSets 61 :=
  ⟨(tableToFinset_card table61A_pairs_ok).trans table61A_len, tableToFinset_sep table61A_pairs_ok⟩

theorem config61B_mem : config61B ∈ separatedSets 61 :=
  ⟨(tableToFinset_card table61B_pairs_ok).trans table61B_len, tableToFinset_sep table61B_pairs_ok⟩

theorem config61C_mem : config61C ∈ separatedSets 61 :=
  ⟨(tableToFinset_card table61C_pairs_ok).trans table61C_len, tableToFinset_sep table61C_pairs_ok⟩

theorem config61A_diam : Metric.diam (config61A : Set Plane) = D61 :=
  tableToFinset_diam table61A_pairs_ok table61A_cable_ok

theorem config61B_diam : Metric.diam (config61B : Set Plane) = D61 :=
  tableToFinset_diam table61B_pairs_ok table61B_cable_ok

theorem config61C_diam : Metric.diam (config61C : Set Plane) = D61 :=
  tableToFinset_diam table61C_pairs_ok table61C_cable_ok

/-- Exact `sqSum` degeneracy: `config61A` and `config61C` have identical `sqSum` (though distinct distance multisets). -/
theorem config61A_sqSum_eq_config61C : sqSum config61A = sqSum config61C := by
  have hA := four_mul_sqSum_tableToFinset table61A_pairs_ok
  have hC := four_mul_sqSum_tableToFinset table61C_pairs_ok
  rw [table61A_sumQ4] at hA
  rw [table61C_sumQ4] at hC
  change 4 * sqSum config61A = _ at hA
  change 4 * sqSum config61C = _ at hC
  linarith

/-- `config61A` and `config61B` have strictly distinct `sqSum` (via `q4_toReal_injective`). -/
theorem config61A_sqSum_ne_config61B : sqSum config61A ≠ sqSum config61B := by
  intro heq
  have hA := four_mul_sqSum_tableToFinset table61A_pairs_ok
  have hB := four_mul_sqSum_tableToFinset table61B_pairs_ok
  rw [table61A_sumQ4] at hA
  rw [table61B_sumQ4] at hB
  change 4 * sqSum config61A = _ at hA
  change 4 * sqSum config61B = _ at hB
  have hreal : (Q4.mk 87840 45384 32208 24888).toReal = (Q4.mk 87840 40992 38064 23424).toReal := by
    linarith
  have hq := q4_toReal_injective hreal
  exact (by decide : Q4.mk 87840 45384 32208 24888 ≠ Q4.mk 87840 40992 38064 23424) hq

theorem config61A_not_congruent_B : ¬ Congruent config61A config61B := by
  intro hc
  exact config61A_sqSum_ne_config61B (sqSum_congr hc)

theorem config61A_not_congruent_C : ¬ Congruent config61A config61C := by
  intro hc
  have hEq := pairCountSq_congr ((Q4.mk 12 0 4 0).toReal / 4) hc
  have hA := pairCountSq_tableToFinset table61A_pairs_ok ⟨12, 0, 4, 0⟩
  have hC := pairCountSq_tableToFinset table61C_pairs_ok ⟨12, 0, 4, 0⟩
  rw [table61A_count_3s3] at hA
  rw [table61C_count_3s3] at hC
  change pairCountSq _ config61A = 0 at hA
  change pairCountSq _ config61C = 24 at hC
  omega

theorem config61B_not_congruent_C : ¬ Congruent config61B config61C := by
  intro hc
  have hEq := pairCountSq_congr ((Q4.mk 12 0 4 0).toReal / 4) hc
  have hB := pairCountSq_tableToFinset table61B_pairs_ok ⟨12, 0, 4, 0⟩
  have hC := pairCountSq_tableToFinset table61C_pairs_ok ⟨12, 0, 4, 0⟩
  rw [table61B_count_3s3] at hB
  rw [table61C_count_3s3] at hC
  change pairCountSq _ config61B = 72 at hB
  change pairCountSq _ config61C = 24 at hC
  omega

end Triplet61

/-- **Unconditional Diameter Upper Bound at `n = 61`:** `minDiam 61 ≤ 1 / sin(π / 24)`. -/
theorem minDiam_61_le : minDiam 61 ≤ 1 / Real.sin (Real.pi / 24) := by
  change minDiam 61 ≤ Triplet61.D61
  rw [← Triplet61.config61A_diam]
  exact minDiam_le_of_mem Triplet61.config61A_mem

/-- **Unconditional Existence of Three Non-Congruent Equal-Diameter `n = 61` Configurations:**
There exist three pairwise incongruent (modulo full `E(2)`) unit-separated 61-point sets in `ℝ²`
all attaining the exact regular 24-gon diameter `D = 1 / sin(π / 24)`, with `A` and `C`
`sqSum`-degenerate (`sqSum A = sqSum C ≠ sqSum B`, with distinct distance multisets). -/
theorem exists_three_noncongruent_61_equal_diam :
    ∃ A B C : Finset Plane,
      A ∈ separatedSets 61 ∧ B ∈ separatedSets 61 ∧ C ∈ separatedSets 61 ∧
      Metric.diam (A : Set Plane) = 1 / Real.sin (Real.pi / 24) ∧
      Metric.diam (B : Set Plane) = 1 / Real.sin (Real.pi / 24) ∧
      Metric.diam (C : Set Plane) = 1 / Real.sin (Real.pi / 24) ∧
      sqSum A = sqSum C ∧ sqSum A ≠ sqSum B ∧
      ¬ Congruent A B ∧ ¬ Congruent A C ∧ ¬ Congruent B C :=
  ⟨Triplet61.config61A, Triplet61.config61B, Triplet61.config61C,
   Triplet61.config61A_mem, Triplet61.config61B_mem, Triplet61.config61C_mem,
   Triplet61.config61A_diam, Triplet61.config61B_diam, Triplet61.config61C_diam,
   Triplet61.config61A_sqSum_eq_config61C, Triplet61.config61A_sqSum_ne_config61B,
   Triplet61.config61A_not_congruent_B, Triplet61.config61A_not_congruent_C,
   Triplet61.config61B_not_congruent_C⟩

/-- **Conditional Rigid Multiplicity `3 ≤ h(61)`:**
If `minDiam 61 = 1 / sin(π / 24)`, then `3 ≤ Erdos103.h 61`. -/
theorem three_le_h_61_of_minDiam_eq (hopt : minDiam 61 = 1 / Real.sin (Real.pi / 24)) :
    (3 : ℕ∞) ≤ h 61 := by
  have hminA : IsMinimiser 61 Triplet61.config61A :=
    isMinimiser_iff_diam_eq.2 ⟨Triplet61.config61A_mem, Triplet61.config61A_diam.trans hopt.symm⟩
  have hminB : IsMinimiser 61 Triplet61.config61B :=
    isMinimiser_iff_diam_eq.2 ⟨Triplet61.config61B_mem, Triplet61.config61B_diam.trans hopt.symm⟩
  have hminC : IsMinimiser 61 Triplet61.config61C :=
    isMinimiser_iff_diam_eq.2 ⟨Triplet61.config61C_mem, Triplet61.config61C_diam.trans hopt.symm⟩
  have hAB : Triplet61.config61A ≠ Triplet61.config61B := fun heq =>
    Triplet61.config61A_not_congruent_B (heq ▸ congruent_refl _)
  have hAC : Triplet61.config61A ≠ Triplet61.config61C := fun heq =>
    Triplet61.config61A_not_congruent_C (heq ▸ congruent_refl _)
  have hBC : Triplet61.config61B ≠ Triplet61.config61C := fun heq =>
    Triplet61.config61B_not_congruent_C (heq ▸ congruent_refl _)
  set S : Finset (Finset Plane) :=
    {Triplet61.config61A, Triplet61.config61B, Triplet61.config61C}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hBC]
    simp [hAB, hAC]
  have hle : (S.card : ℕ∞) ≤ h 61 := by
    refine le_iSup₂_of_le S ⟨?_, ?_⟩ le_rfl
    · intro X hX
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact hminA
      · exact hminB
      · exact hminC
    · intro X hX Y hY hXY
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact Triplet61.config61A_not_congruent_B
      · exact Triplet61.config61A_not_congruent_C
      · exact fun hc => Triplet61.config61A_not_congruent_B (congruent_symm hc)
      · exact (hXY rfl).elim
      · exact Triplet61.config61B_not_congruent_C
      · exact fun hc => Triplet61.config61A_not_congruent_C (congruent_symm hc)
      · exact fun hc => Triplet61.config61B_not_congruent_C (congruent_symm hc)
      · exact (hXY rfl).elim
  simpa [hScard] using hle

end Erdos103
