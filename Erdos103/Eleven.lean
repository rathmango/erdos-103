module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Caging
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.BatemanErdos
public import Erdos103.UnifiedCaging
public import Erdos103.VoronoiPacking
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Erdős Problem 103 — Cycle 13 Unconditional `n = 11` Foundation

Completely unconditional, `sorry`-free geometric foundation for the open `n = 11` problem
(`Erdos103.h 11 = ⊤` itself remains an open research target):

1. **Exact Rational Upper Bound (`minDiam_eleven_le`):**
   `minDiam 11 ≤ 1147 / 400` (`2.8675`), certified by an explicit 11-point raw rational witness
   over denominator `Q = 500000` (kernel-verified via `decide`, zero `native_decide`; raw diam
   `≈ 2.867463`, unit-normalized `≈ 2.867458`, strictly shrinkable since `s > Q²`), a slightly
   weaker bound alongside the tighter numerical benchmark of David Cantrell (2009, Erich Friedman's
   Packing Center) and Audet–Fournier–Hansen–Messine (2010, *Optim. Lett.* 4(4), `D ≤ 2.8674545...`).
2. **Exact Algebraic Trigonometric Bounds (Zero Taylor Series):**
   * `sin_pi_div_18_lt : Real.sin (Real.pi / 18) < 200 / 1147` (exact cubic `Real.sin_three_mul` at `π/6`)
   * `sin_pi_div_24_lt : Real.sin (Real.pi / 24) < 150 / 1147` (exact half-angle from `cos (π/6) = √3 / 2`)
3. **Unconditional Hull Cardinality Reduction (`5 ≤ |extremePts A| ≤ 8`):**
   * `card_extremePts_le_eight_of_diam_le`: Reinhardt (1922) perimeter bound eliminates `|E| ≥ 9`.
   * `dist_le_diam_sub_two_div_of_extreme`: Universal inner-hull shrinking `dist p₁ p₂ ≤ D - 2 / D`
     valid for ALL `D ≥ √2` (dropping the `D < 9 / 4` restriction of `BezdekFodor8`, Bezdek–Fodor 1999).
   * `four_le_card_extremePts_of_diam_le`: Combined with `BezdekFodor8.diam_ge_heptagonDiam`,
     eliminates `|E| ≤ 3` unconditionally.
   * `five_le_card_extremePts_of_diam_le`: Combined with `VoronoiPacking.card_le_voronoi_packing`
     (Groemer–Oler-type packing inequality with perimeter coefficient `1 / √3`, avoiding a
     triangulation of the full packing point set and using only a hull fan-triangle area
     decomposition), eliminates `|E| = 4` unconditionally (`(2/√3)(D²/2) + (1/√3)(8 D sin(π/8)) + 1 < 10.82 < 11`).
4. **Universal Crossing-Chords Angle Theorem (`abs_inner_crossing_diam_chords_le`):**
   Pure 20-line algebraic proof (sharp to equality `θ = 4 arcsin(1 / (2 D))`, zero trig) that any
   two crossing diametral chords `dist a b = D`, `dist c d = D` (`1 ≤ D`) with cross-distances in
   `[1, D]` satisfy `|⟪b - a, d - c⟫| ≤ D ^ 2 - 2 + 1 / (2 * D ^ 2)`.
5. **Exact Telescoping Lens-Jensen Chain Bound (`lens_chain_perim_le`) & `m = 8` Step-1/2 Filter:**
   Any convex `k`-edge chain in the upper Reuleaux lens `B(w₀, D) ∩ B(w_k, D) ∩ {y ≥ 0}` satisfies
   `∑_{j=0}^{k-1} dist (w j) (w (j+1)) ≤ 2 * (k + 2) * D * Real.sin (Real.pi / (3 * (k + 2)))`.
   For `k = 6` and `D ≤ 1147 / 400`, `16 * D * sin (π / 24) < 6`, unconditionally eliminating all
   step-1 and step-2 diametral chords on any 8-vertex hull of an 11-minimiser.
6. **Universal Planar Diametral Thrackle Theorem (`no_disjoint_noncrossing_diam_chords`,
   `diam_chords_alternate_of_disjoint`):**
   Classical Hopf–Pannwitz (1934) / Sutherland (1935) / Erdős (1946) crossing theorem on any
   `CyclicPoly E m`: two vertex-disjoint diametral chords must strictly alternate in cyclic order
   around the hull.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103.Eleven

open Erdos103 Erdos103.BezdekFodor8

/-! ### 1. Exact Rational Witness & `minDiam 11 ≤ 1147 / 400` -/

/-- Exact integer numerators over `Q = 500000` for an 11-point unit-separated planar witness
with raw diameter `≤ 2.867464 < 1147 / 400 = 2.8675` (a slightly weaker kernel-checked bound
alongside Cantrell 2009 / Audet–Fournier–Hansen–Messine 2010, `≤ 2.8674545...`). -/
def elevenWitnessInt : Fin 11 → ℤ × ℤ
  | 0  => (-236641, -147390)
  | 1  => ( 263361, -147390)
  | 2  => (  13360,  285624)
  | 3  => ( 517177,  367987)
  | 4  => (-134112, -636767)
  | 5  => (-639429,  148858)
  | 6  => ( 115889,  775000)
  | 7  => (-639429, -443639)
  | 8  => ( 365890, -636767)
  | 9  => (-389428,  581872)
  | 10 => ( 763362, -147390)

private def sqDistInt11 (i j : Fin 11) : ℤ :=
  let p := elevenWitnessInt i
  let q := elevenWitnessInt j
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private lemma elevenWitnessInt_sep :
    ∀ i j : Fin 11, i ≠ j → (500000 : ℤ) ^ 2 ≤ sqDistInt11 i j := by
  decide

private lemma elevenWitnessInt_diam :
    ∀ i j : Fin 11, (400 : ℤ) ^ 2 * sqDistInt11 i j ≤ (1147 : ℤ) ^ 2 * (500000 : ℤ) ^ 2 := by
  decide

/-- The 11-point rational witness in `Plane`. -/
noncomputable def elevenWitnessPt (i : Fin 11) : Plane :=
  !₂[(elevenWitnessInt i).1 / (500000 : ℝ), (elevenWitnessInt i).2 / (500000 : ℝ)]

private lemma elevenWitnessPt_dist_sq (i j : Fin 11) :
    dist (elevenWitnessPt i) (elevenWitnessPt j) ^ 2 =
      ((sqDistInt11 i j : ℤ) : ℝ) / ((500000 : ℝ) ^ 2) := by
  rw [dist_sq_plane]
  simp only [elevenWitnessPt, sqDistInt11, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

private lemma elevenWitnessPt_inj : Function.Injective elevenWitnessPt := by
  intro i j hij
  by_contra hne
  have h0 : dist (elevenWitnessPt i) (elevenWitnessPt j) ^ 2 = 0 := by rw [hij, dist_self]; norm_num
  rw [elevenWitnessPt_dist_sq] at h0
  have hsep : ((500000 : ℤ) ^ 2 : ℝ) ≤ (sqDistInt11 i j : ℝ) := by
    exact_mod_cast elevenWitnessInt_sep i j hne
  have hpos : (0 : ℝ) < ((sqDistInt11 i j : ℤ) : ℝ) / ((500000 : ℝ) ^ 2) := by
    apply div_pos _ (by positivity)
    linarith [show (0 : ℝ) < ((500000 : ℤ) ^ 2 : ℝ) by norm_num]
  linarith

/-- The 11-point witness as a `Finset Plane`. -/
noncomputable def elevenWitness : Finset Plane :=
  Finset.univ.image elevenWitnessPt

lemma elevenWitness_mem_separatedSets : elevenWitness ∈ separatedSets 11 := by
  refine ⟨?_, ?_⟩
  · rw [elevenWitness, Finset.card_image_of_injective _ elevenWitnessPt_inj, Finset.card_fin]
  · rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    simp only [elevenWitness, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (congrArg elevenWitnessPt h)
    have hsep : ((500000 : ℤ) ^ 2 : ℝ) ≤ (sqDistInt11 i j : ℝ) := by
      exact_mod_cast elevenWitnessInt_sep i j hij
    have hsq : 1 ≤ dist (elevenWitnessPt i) (elevenWitnessPt j) ^ 2 := by
      rw [elevenWitnessPt_dist_sq, le_div_iff₀ (by positivity)]
      linarith [show ((500000 : ℤ) ^ 2 : ℝ) = (500000 : ℝ) ^ 2 by norm_num]
    nlinarith only [hsq, dist_nonneg (x := elevenWitnessPt i) (y := elevenWitnessPt j)]

lemma elevenWitness_diam_le : Metric.diam (elevenWitness : Set Plane) ≤ (1147 : ℝ) / 400 := by
  refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy => ?_
  simp only [elevenWitness, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hd : ((400 : ℤ) ^ 2 * sqDistInt11 i j : ℝ) ≤ ((1147 : ℤ) ^ 2 * (500000 : ℤ) ^ 2 : ℝ) := by
    exact_mod_cast elevenWitnessInt_diam i j
  have hsq : dist (elevenWitnessPt i) (elevenWitnessPt j) ^ 2 ≤ ((1147 : ℝ) / 400) ^ 2 := by
    rw [elevenWitnessPt_dist_sq, div_le_iff₀ (by positivity)]
    push_cast at hd
    linarith
  nlinarith only [hsq, dist_nonneg (x := elevenWitnessPt i) (y := elevenWitnessPt j)]

/-- **Exact Unconditional Upper Bound for `n = 11`:** `minDiam 11 ≤ 1147 / 400` (`= 2.8675`),
a slightly weaker kernel-checked rational upper bound alongside the numerical benchmark
(`≤ 2.8674545...`) of Cantrell (2009) and Audet–Fournier–Hansen–Messine (2010). -/
theorem minDiam_eleven_le : minDiam 11 ≤ (1147 : ℝ) / 400 :=
  (minDiam_le_of_mem elevenWitness_mem_separatedSets).trans elevenWitness_diam_le

/-! ### 2. Exact Algebraic Trigonometric Bounds (Zero Taylor Series) -/

/-- Exact cubic bound via `sin (3 * (π / 18)) = sin (π / 6) = 1 / 2`:
`sin (π / 18) < 200 / 1147`. -/
lemma sin_pi_div_18_lt : Real.sin (Real.pi / 18) < (200 : ℝ) / 1147 := by
  set s : ℝ := Real.sin (Real.pi / 18)
  have hs_pos : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs_le : s ≤ 1 / 2 := by
    have hlt : Real.pi / 18 ≤ Real.pi / 6 := by linarith [Real.pi_pos]
    have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hlt
    rwa [Real.sin_pi_div_six] at hm
  have hcub : 3 * s - 4 * s ^ 3 = 1 / 2 := by
    have h3 : Real.sin (3 * (Real.pi / 18)) = 3 * s - 4 * s ^ 3 := Real.sin_three_mul (Real.pi / 18)
    have harg : (3 : ℝ) * (Real.pi / 18) = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_div_six] at h3
    linarith
  by_contra hge
  push Not at hge
  -- `f(x) = 3 x - 4 x³` is strictly increasing on `[0, 1/2]`, and `f(200/1147) > 1/2`.
  have hdiff : (3 * s - 4 * s ^ 3) - (3 * ((200 : ℝ) / 1147) - 4 * ((200 : ℝ) / 1147) ^ 3) =
      (s - (200 : ℝ) / 1147) * (3 - 4 * (s ^ 2 + s * ((200 : ℝ) / 1147) + ((200 : ℝ) / 1147) ^ 2)) := by ring
  have hfac : 0 < 3 - 4 * (s ^ 2 + s * ((200 : ℝ) / 1147) + ((200 : ℝ) / 1147) ^ 2) := by
    nlinarith only [hs_pos, hs_le]
  have hfa : (1 : ℝ) / 2 < 3 * ((200 : ℝ) / 1147) - 4 * ((200 : ℝ) / 1147) ^ 3 := by norm_num
  have hnonneg : 0 ≤ (s - (200 : ℝ) / 1147) * (3 - 4 * (s ^ 2 + s * ((200 : ℝ) / 1147) + ((200 : ℝ) / 1147) ^ 2)) :=
    mul_nonneg (by linarith) hfac.le
  rw [hcub] at hdiff
  rw [← hdiff] at hnonneg
  linarith only [hfa, hnonneg]

/-- `1147 / 400 < 1 / (2 * sin (π / 18))` (`2.8675 < 2.879385...`). -/
lemma eleven_cap_lt_nonagonDiam :
    (1147 : ℝ) / 400 < 1 / (2 * Real.sin (Real.pi / 18)) := by
  have hsin_pos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [lt_div_iff₀ (by positivity)]
  linarith [sin_pi_div_18_lt]

/-- Exact half-angle bound from `cos (π / 6) = √3 / 2`: `sin (π / 24) < 150 / 1147`. -/
lemma sin_pi_div_24_lt : Real.sin (Real.pi / 24) < (150 : ℝ) / 1147 := by
  have hsqrt3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, Real.sqrt_nonneg 3]
  have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hcos12_sq : Real.cos (Real.pi / 12) ^ 2 = (1 + Real.cos (Real.pi / 6)) / 2 := by
    have h := Real.cos_two_mul (Real.pi / 12)
    have harg : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
    rw [harg] at h; linarith
  have hcos12_pos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos12_gt : (9659 : ℝ) / 10000 < Real.cos (Real.pi / 12) := by
    have hsq : ((9659 : ℝ) / 10000) ^ 2 < Real.cos (Real.pi / 12) ^ 2 := by
      rw [hcos12_sq, hcos6]; linarith
    nlinarith only [hsq, hcos12_pos]
  have hsin24_sq : Real.sin (Real.pi / 24) ^ 2 = (1 - Real.cos (Real.pi / 12)) / 2 := by
    have h := Real.cos_two_mul' (Real.pi / 24)
    have harg : 2 * (Real.pi / 24) = Real.pi / 12 := by ring
    have hcs := Real.sin_sq_add_cos_sq (Real.pi / 24)
    rw [harg] at h; linarith
  have hsin24_pos : 0 < Real.sin (Real.pi / 24) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq_lt : Real.sin (Real.pi / 24) ^ 2 < ((150 : ℝ) / 1147) ^ 2 := by
    rw [hsin24_sq]; linarith
  nlinarith only [hsq_lt, hsin24_pos]

/-! ### 3. Unconditional Elimination of `|extremePts A| ≥ 9` -/

/-- Any unit-separated finite set `A` with diameter `≤ 1147 / 400` has at most `8` extreme points. -/
theorem card_extremePts_le_eight_of_diam_le {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hdiam : Metric.diam (A : Set Plane) ≤ (1147 : ℝ) / 400) :
    (extremePts A).card ≤ 8 := by
  by_contra hgt
  push Not at hgt
  set m : ℕ := (extremePts A).card
  have hm9 : 9 ≤ m := hgt
  have hm3 : 3 ≤ m := by omega
  obtain ⟨P⟩ := exists_cyclicPoly hm3 (rfl : (extremePts A).card = m)
    (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hperim_ge : (m : ℝ) ≤ ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by omega) i)) := by
    calc (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by omega) i)) :=
        Finset.sum_le_sum fun i _ =>
          hsepA (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
            (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ Metric.diam (A : Set Plane) :=
    fun x hx y hy => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim_le := P.perim_le (Metric.diam (A : Set Plane)) Metric.diam_nonneg hdiam_E
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have harg_le : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 18 := by
    have hm9R : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hsin_le : Real.sin (Real.pi / (2 * (m : ℝ))) ≤ Real.sin (Real.pi / 18) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))])
      (by linarith [Real.pi_pos]) harg_le
  have hsin_lt : Real.sin (Real.pi / (2 * (m : ℝ))) < (200 : ℝ) / 1147 :=
    lt_of_le_of_lt hsin_le sin_pi_div_18_lt
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      (lt_of_le_of_lt harg_le (by linarith [Real.pi_pos]))
  have hD_ge : 1 ≤ 2 * Metric.diam (A : Set Plane) * Real.sin (Real.pi / (2 * (m : ℝ))) := by
    nlinarith only [hperim_ge, hperim_le, hm_pos]
  have hD_lt : 2 * Metric.diam (A : Set Plane) * Real.sin (Real.pi / (2 * (m : ℝ))) < 1 := by
    have h1 : 2 * Metric.diam (A : Set Plane) * Real.sin (Real.pi / (2 * (m : ℝ))) ≤
        2 * ((1147 : ℝ) / 400) * Real.sin (Real.pi / (2 * (m : ℝ))) := by
      nlinarith only [hdiam, hsin_pos]
    nlinarith only [h1, hsin_lt]
  linarith

/-- Every `11`-point diameter minimiser has at most `8` extreme points. -/
theorem card_extremePts_le_eight_of_minimiser {A : Finset Plane} (hA : IsMinimiser 11 A) :
    (extremePts A).card ≤ 8 := by
  have hdiam_le : Metric.diam (A : Set Plane) ≤ (1147 : ℝ) / 400 :=
    (hA.2 elevenWitness_mem_separatedSets).trans elevenWitness_diam_le
  exact card_extremePts_le_eight_of_diam_le hA.1.2 hdiam_le

/-! ### 4. Universal Inner-Hull Shrinking Theorem (`∀ D ≥ √2`, Dropping `D < 9 / 4`) -/

private lemma sum_plane_apply {ι : Type*} (s : Finset ι) (f : ι → Plane) (k : Fin 2) :
    (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_mem_le_linear {S : Finset Plane} {p : Plane}
    (hp : p ∈ convexHull ℝ (S : Set Plane)) (f : Plane →ₗ[ℝ] ℝ) :
    ∃ v ∈ S, f p ≤ f v := by
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp
  by_contra h
  push Not at h
  have hSne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty] at hlam1
    linarith
  have hfp : f p = ∑ v ∈ S, lam v * f v := by
    rw [← hlamp, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, smul_eq_mul]
  have hstrict : ∑ v ∈ S, lam v * f v < ∑ v ∈ S, lam v * f p := by
    obtain ⟨v₀, hv₀S, hv₀_pos⟩ : ∃ v₀ ∈ S, 0 < lam v₀ := by
      by_contra hall; push Not at hall
      have hzero : ∑ v ∈ S, lam v = 0 :=
        Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hlam0 v hv)
      linarith
    refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀S, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (h v hv)) (hlam0 v hv)
    · exact mul_lt_mul_of_pos_left (h v₀ hv₀S) hv₀_pos
  have hrhs : ∑ v ∈ S, lam v * f p = f p := by rw [← Finset.sum_mul, hlam1, one_mul]
  linarith

/-- If `v ∈ E` is strictly between `p₁, p₂ ∈ convexHull ℝ E` (`p₁ ≠ v`, `p₂ ≠ v`), then
`v ∈ convexHull ℝ (E.erase v)`, contradicting strict extremality of `v`. -/
private lemma not_between_of_extreme {E : Finset Plane} {v p₁ p₂ : Plane} {t : ℝ}
    (hvE : v ∈ E)
    (hext : v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane))
    (hp₁ : p₁ ∈ convexHull ℝ (E : Set Plane))
    (hp₂ : p₂ ∈ convexHull ℝ (E : Set Plane))
    (hp₁_ne : p₁ ≠ v) (hp₂_ne : p₂ ≠ v)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hv_eq : v = (1 - t) • p₁ + t • p₂) : False := by
  classical
  obtain ⟨a, ha0, ha1, hap⟩ := mem_convexHull_finset_iff.1 hp₁
  obtain ⟨b, hb0, hb1, hbp⟩ := mem_convexHull_finset_iff.1 hp₂
  have hav_lt1 : a v < 1 := by
    refine lt_of_le_of_ne (by calc a v ≤ ∑ x ∈ E, a x := Finset.single_le_sum (fun x hx => ha0 x hx) hvE
        _ = 1 := ha1) ?_
    intro hav1
    have hzero : ∀ x ∈ E, x ≠ v → a x = 0 := fun x hx hne => by
      have hsum_er : ∑ y ∈ E.erase v, a y = 0 := by
        have := Finset.add_sum_erase E a hvE; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => ha0 y (Finset.mem_of_mem_erase hy))).1
        hsum_er x (Finset.mem_erase.2 ⟨hne, hx⟩)
    have hp1v : p₁ = v := by
      rw [← hap, Finset.sum_eq_single v (fun x hx hne => by rw [hzero x hx hne, zero_smul])
        (fun h => (h hvE).elim), hav1, one_smul]
    exact hp₁_ne hp1v
  have hbv_lt1 : b v < 1 := by
    refine lt_of_le_of_ne (by calc b v ≤ ∑ x ∈ E, b x := Finset.single_le_sum (fun x hx => hb0 x hx) hvE
        _ = 1 := hb1) ?_
    intro hbv1
    have hzero : ∀ x ∈ E, x ≠ v → b x = 0 := fun x hx hne => by
      have hsum_er : ∑ y ∈ E.erase v, b y = 0 := by
        have := Finset.add_sum_erase E b hvE; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hb0 y (Finset.mem_of_mem_erase hy))).1
        hsum_er x (Finset.mem_erase.2 ⟨hne, hx⟩)
    have hp2v : p₂ = v := by
      rw [← hbp, Finset.sum_eq_single v (fun x hx hne => by rw [hzero x hx hne, zero_smul])
        (fun h => (h hvE).elim), hbv1, one_smul]
    exact hp₂_ne hp2v
  set c : Plane → ℝ := fun x => (1 - t) * a x + t * b x
  have hc_lt1 : c v < 1 := by dsimp [c]; nlinarith only [ht0, ht1, hav_lt1, hbv_lt1]
  have hdenom : 0 < 1 - c v := by linarith
  have hcv_sum : ∑ x ∈ E, c x • x = v := by
    rw [hv_eq, ← hap, ← hbp, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [c]; rw [smul_smul, smul_smul, ← add_smul]
  have hmem_erase : v ∈ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane) := by
    rw [mem_convexHull_finset_iff]
    refine ⟨fun x => c x / (1 - c v), ?_, ?_, ?_⟩
    · intro x hx
      have hxE := Finset.mem_of_mem_erase hx
      exact div_nonneg (by dsimp [c]; nlinarith only [ht0, ht1, ha0 x hxE, hb0 x hxE]) hdenom.le
    · rw [← Finset.sum_div]
      have hcsum1 : ∑ x ∈ E, c x = 1 := by
        simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hb1]; ring
      have hsplit := Finset.add_sum_erase E c hvE
      rw [hcsum1] at hsplit
      have hnum : ∑ x ∈ E.erase v, c x = 1 - c v := by linarith
      rw [hnum, div_self hdenom.ne']
    · have hsplit := Finset.add_sum_erase E (fun x => c x • x) hvE
      rw [hcv_sum] at hsplit
      have hvec : ∑ x ∈ E.erase v, c x • x = (1 - c v) • v := by
        rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' hsplit
      have hrew : ∑ x ∈ E.erase v, (c x / (1 - c v)) • x =
          (1 - c v)⁻¹ • ∑ x ∈ E.erase v, c x • x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, div_eq_inv_mul]
      rw [hrew, hvec, smul_smul, inv_mul_cancel₀ hdenom.ne', one_smul]
  exact hext hmem_erase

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
    dsimp only; rw [axisFlip_invol hsx hsy]; exact hlam0 x hxE
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simpa [axisFlip_invol hsx hsy] using hlam1
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    apply plane_ext
    · rw [sum_plane_apply]
      simp only [axisFlip_invol hsx hsy]
      simp only [axisFlip, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [← hlamp, sum_plane_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · rw [sum_plane_apply]
      simp only [axisFlip_invol hsx hsy]
      simp only [axisFlip, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hlamp, sum_plane_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma extreme_image_axisFlip {E : Finset Plane} {sx sy : ℝ}
    (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hext : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane)) :
    ∀ v ∈ E.image (axisFlip sx sy),
      v ∉ convexHull ℝ (((E.image (axisFlip sx sy)).erase v : Finset Plane) : Set Plane) := by
  classical
  have hinj : Function.Injective (axisFlip sx sy) :=
    Function.LeftInverse.injective (axisFlip_invol hsx hsy)
  intro y hy hmem
  obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hy
  have her : (E.image (axisFlip sx sy)).erase (axisFlip sx sy x) = (E.erase x).image (axisFlip sx sy) := by
    ext z; simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, w, hw, rfl⟩; exact ⟨w, ⟨fun h => hne (congrArg _ h), hw⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩; exact ⟨fun h => hne (hinj h), w, hw, rfl⟩
  rw [her] at hmem
  have hback := mem_convexHull_image_axisFlip hsx hsy hmem
  rw [axisFlip_invol hsx hsy] at hback
  have himg : ((E.erase x).image (axisFlip sx sy)).image (axisFlip sx sy) = E.erase x := by
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [axisFlip_invol hsx hsy]
    · intro hz; exact ⟨axisFlip sx sy z, ⟨z, hz, rfl⟩, axisFlip_invol hsx hsy z⟩
  rw [himg] at hback
  exact hext x hxE hback

/-- Normalized core contradiction for `dist_le_diam_sub_two_div_of_extreme` (NO `d < 2` needed!). -/
private lemma dist_le_diam_sub_two_div_core_extreme {E' : Finset Plane} {d D : ℝ}
    (hd0 : 0 < d) (hdD : d ≤ D) (hD2 : 2 < D ^ 2)
    (hgt : D - 2 / D < d)
    (hext : ∀ v ∈ E', v ∉ convexHull ℝ ((E'.erase v : Finset Plane) : Set Plane))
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
    have h2 : 1 ≤ dist (!₂[d / 2, 0] : Plane) v ^ 2 := by have := hsep₂ v hv; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h2d : 2 * d * v 0 ≤ D ^ 2 - 2 := by nlinarith only [h1, h2]
    rw [hs_def, le_div_iff₀ (by positivity)]; nlinarith only [h2d]
  have hboundL : ∀ v ∈ E', -v 0 - d / 2 ≤ s := by
    intro v hv
    have h1 := dist_sq_le_diam_sq_sub_one hp₂ hv hsep₂ hdiam
    have h2 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) v ^ 2 := by have := hsep₁ v hv; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h2d : -2 * d * v 0 ≤ D ^ 2 - 2 := by nlinarith only [h1, h2]
    rw [hs_def, le_div_iff₀ (by positivity)]; nlinarith only [h2d]
  have hs_lt_invD : s < 1 / D := by
    rw [hs_def, div_lt_div_iff₀ (by positivity) hD_pos]
    have hDd : D ^ 2 - 2 < D * d := by
      have h2 := mul_lt_mul_of_pos_left hgt hD_pos
      have h3 : D * (D - 2 / D) = D ^ 2 - 2 := by field_simp
      linarith only [h2, h3]
    have hfac : 2 * d - D * (D ^ 2 - d ^ 2 - 2) = (D * d - (D ^ 2 - 2)) * (d + D) := by ring
    nlinarith only [hDd, hfac, hd0, hD_pos]
  have hs_lt1 : s < 1 := lt_trans hs_lt_invD (by rw [div_lt_one hD_pos]; exact hD_gt1)
  have huR_ge : d / 2 ≤ uR 0 := by
    let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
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
    rwa [mul_one_div_cancel hD_pos.ne'] at h1
  have hdiag_gt : D ^ 2 < d ^ 2 + 4 * c₂ ^ 2 := by
    have hd_sq : (D - 2 / D) ^ 2 < d ^ 2 := by
      have hpos : 0 < D - 2 / D := by rw [sub_pos, div_lt_iff₀ hD_pos]; linarith only [hD2]
      nlinarith only [hpos, hgt]
    have hinv_sq : t₂ ^ 2 < (1 / D) ^ 2 := by nlinarith only [ht₂_nn, ht₂_lt_invD]
    have hD_id : (D - 2 / D) ^ 2 + 4 * (1 - (1 / D) ^ 2) = D ^ 2 := by field_simp; ring
    linarith only [hd_sq, hinv_sq, hD_id, hc₂_sq]
  have hwL_y : wL 1 ≤ -c₂ := by
    have h1 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) wL ^ 2 := by have := hsep₁ wL hwL; nlinarith only [this]
    rw [dist_sq_plane] at h1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hw_sq : c₂ ^ 2 ≤ wL 1 ^ 2 := by
      have : (-d / 2 - wL 0) ^ 2 = t₂ ^ 2 := by rw [ht₂_def]; ring
      nlinarith only [h1, this, hc₂_sq]
    nlinarith only [hw_sq, hwL_neg, hc₂_pos]
  -- Key upgrade over `BezdekFodor8`: extremality kills `v 1 = 0` for ALL `d > 0` (no `d < 2` needed)!
  have hy_ne_zero : ∀ v ∈ E', v 1 ≠ 0 := by
    intro v hv hy0
    have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) v ^ 2 := by have := hsep₂ v hv; nlinarith only [this]
    have h2 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) v ^ 2 := by have := hsep₁ v hv; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy0, sub_zero] at h1 h2
    have hR : v 0 - d / 2 < 1 := lt_of_le_of_lt (hboundR v hv) hs_lt1
    have hL : -v 0 - d / 2 < 1 := lt_of_le_of_lt (hboundL v hv) hs_lt1
    have hR2 : v 0 - d / 2 ≤ -1 := by nlinarith only [h1, hR]
    have hL2 : 1 ≤ v 0 + d / 2 := by nlinarith only [h2, hL]
    set t : ℝ := (v 0 + d / 2) / d
    have ht0 : 0 < t := div_pos (by linarith) hd0
    have ht1 : t < 1 := (div_lt_one hd0).2 (by linarith)
    have hv_eq : v = (1 - t) • (!₂[-d / 2, 0] : Plane) + t • (!₂[d / 2, 0] : Plane) := by
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, t]
        field_simp [hd0.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, hy0]; ring
    have hne1 : (!₂[-d / 2, 0] : Plane) ≠ v := fun h => by
      have := hsep₁ v hv; rw [h, dist_self] at this; linarith
    have hne2 : (!₂[d / 2, 0] : Plane) ≠ v := fun h => by
      have := hsep₂ v hv; rw [h, dist_self] at this; linarith
    exact not_between_of_extreme hv (hext v hv) hp₁ hp₂ hne1 hne2 ht0 ht1 hv_eq
  have hneg_half : ∀ v ∈ E', v 1 ≤ 0 → c₁ * (v 0 - d / 2) + t₁ * v 1 ≤ 0 := by
    intro v hv hvy
    by_cases hvx : v 0 - d / 2 ≤ 0
    · nlinarith only [hvx, hvy, hc₁_pos, ht₁_nn]
    · push Not at hvx
      have hvx_le : v 0 - d / 2 ≤ t₁ := by linarith only [huR_max v hv, ht₁_def]
      have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) v ^ 2 := by have := hsep₂ v hv; nlinarith only [this]
      rw [dist_sq_plane] at h1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have hvy_sq : c₁ ^ 2 ≤ v 1 ^ 2 := by nlinarith only [h1, hvx, hvx_le, hc₁_sq]
      have hvy_le : v 1 ≤ -c₁ := by nlinarith only [hvy_sq, hvy, hc₁_pos]
      nlinarith only [hvx_le, hvy_le, hc₁_pos, ht₁_nn]
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp₂
  have hex_pos_y : ∃ v ∈ E', 0 < lam v ∧ 0 < v 1 := by
    by_contra hall; push Not at hall
    have hsum_y : ∑ v ∈ E', lam v * v 1 = 0 := by
      have hy := congrArg (fun z : Plane => z 1) hlamp
      simpa [sum_plane_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] using hy
    have hex_lam : ∃ v ∈ E', 0 < lam v := by
      by_contra h0; push Not at h0
      have : ∑ v ∈ E', lam v = 0 := Finset.sum_eq_zero fun v hv => le_antisymm (h0 v hv) (hlam0 v hv)
      linarith only [this, hlam1]
    obtain ⟨v₀, hv₀E, hv₀_lam⟩ := hex_lam
    have hstrict : ∑ v ∈ E', lam v * v 1 < ∑ _v ∈ E', (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀E, ?_⟩
      · by_cases hl : 0 < lam v
        · exact mul_nonpos_of_nonneg_of_nonpos hl.le (hall v hv hl)
        · rw [le_antisymm (le_of_not_gt hl) (hlam0 v hv), zero_mul]
      · have hv₀_lt : v₀ 1 < 0 := lt_of_le_of_ne (hall v₀ hv₀E hv₀_lam) (hy_ne_zero v₀ hv₀E)
        nlinarith only [hv₀_lam, hv₀_lt]
    simp only [Finset.sum_const_zero] at hstrict; linarith only [hsum_y, hstrict]
  obtain ⟨v₀, hv₀E, hv₀_lam, hv₀_y⟩ := hex_pos_y
  have hex_vplus : ∃ v ∈ E', 0 < v 1 ∧ 0 ≤ c₁ * (v 0 - d / 2) + t₁ * v 1 := by
    by_contra hall; push Not at hall
    have hsum_L : ∑ v ∈ E', lam v * (c₁ * (v 0 - d / 2) + t₁ * v 1) = 0 := by
      have hx := congrArg (fun z : Plane => z 0) hlamp
      have hy := congrArg (fun z : Plane => z 1) hlamp
      simp only [sum_plane_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      have hre : ∑ v ∈ E', lam v * (c₁ * (v 0 - d / 2) + t₁ * v 1) =
          c₁ * (∑ v ∈ E', lam v * v 0) - c₁ * (d / 2) * (∑ v ∈ E', lam v) + t₁ * (∑ v ∈ E', lam v * v 1) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hre, hx, hlam1, hy]; ring
    have hstrict : ∑ v ∈ E', lam v * (c₁ * (v 0 - d / 2) + t₁ * v 1) < ∑ _v ∈ E', (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨v₀, hv₀E, ?_⟩
      · by_cases hvy : 0 < v 1
        · exact mul_nonpos_of_nonneg_of_nonpos (hlam0 v hv) (le_of_lt (hall v hv hvy))
        · exact mul_nonpos_of_nonneg_of_nonpos (hlam0 v hv) (hneg_half v hv (le_of_not_gt hvy))
      · exact mul_neg_of_pos_of_neg hv₀_lam (hall v₀ hv₀E hv₀_y)
    simp only [Finset.sum_const_zero] at hstrict; linarith only [hsum_L, hstrict]
  obtain ⟨vp, hvpE, hvp_y, hvp_L⟩ := hex_vplus
  set a : ℝ := d / 2 - vp 0 with ha_def
  have hca : c₁ * a ≤ t₁ * vp 1 := by
    have hmul : c₁ * (vp 0 - d / 2) = -(c₁ * a) := by rw [ha_def]; ring
    linarith only [hvp_L, hmul]
  have hdist_le : dist vp wL ^ 2 ≤ D ^ 2 := by
    have h1 := hdiam vp hvpE wL hwL; nlinarith only [h1, dist_nonneg (x := vp) (y := wL)]
  rw [dist_sq_plane] at hdist_le
  by_cases hat₂ : a ≤ t₂
  · have hdx : d ≤ vp 0 - wL 0 := by linarith only [ha_def, ht₂_def, hat₂]
    have hvp_c₁ : c₁ ≤ vp 1 := by
      by_cases hat₁ : a ≤ t₁
      · have ha_ge : -t₁ ≤ a := by linarith only [ha_def, ht₁_def, huR_max vp hvpE]
        have ha_sq : a ^ 2 ≤ t₁ ^ 2 := by nlinarith only [ha_ge, hat₁]
        have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) vp ^ 2 := by have := hsep₂ vp hvpE; nlinarith only [this]
        rw [dist_sq_plane] at h1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have ha2 : (d / 2 - vp 0) ^ 2 = a ^ 2 := rfl
        nlinarith only [h1, ha2, ha_sq, hc₁_sq, hc₁_pos, hvp_y]
      · push Not at hat₁
        have ht₁_pos : 0 < t₁ := by
          by_contra ht10
          have ht1e : t₁ = 0 := le_antisymm (le_of_not_gt ht10) ht₁_nn
          rw [ht1e] at hca hat₁; nlinarith only [hca, hat₁, hc₁_pos]
        nlinarith only [hca, hat₁, hc₁_pos, ht₁_pos]
    have hdy : 2 * c₂ ≤ vp 1 - wL 1 := by linarith only [hvp_c₁, hc₂_le_c₁, hwL_y]
    nlinarith only [hdist_le, hdx, hd0, hdy, hc₂_pos, hdiag_gt]
  · push Not at hat₂
    have ht₁_pos : 0 < t₁ := by
      by_contra ht10
      have ht1e : t₁ = 0 := le_antisymm (le_of_not_gt ht10) ht₁_nn
      rw [ht1e] at hca ht_le; nlinarith only [hca, ht_le, hat₂, hc₁_pos]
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
      have hsq_y : (2 * t₂ * c₂ + c₂ * δ) ^ 2 ≤ (t₂ * (vp 1 - wL 1)) ^ 2 := by nlinarith only [hdy_mul, hdy_pos]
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

/-- **Universal Inner-Hull Shrinking Theorem (All `D ≥ √2`):**
For ANY strictly extreme finite set `E` (`∀ v ∈ E, v ∉ conv(E \ {v})`) of diameter `≤ D` (`√2 ≤ D`),
any two points `p₁, p₂ ∈ conv E` at distance `≥ 1` from every vertex of `E` satisfy
`dist p₁ p₂ ≤ D - 2 / D` (dropping the `D < 9 / 4` restriction of `BezdekFodor8`). -/
theorem dist_le_diam_sub_two_div_of_extreme {E : Finset Plane} {p₁ p₂ : Plane} {D : ℝ}
    (hext : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane))
    (hp₁ : p₁ ∈ convexHull ℝ (E : Set Plane))
    (hp₂ : p₂ ∈ convexHull ℝ (E : Set Plane))
    (hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v)
    (hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v)
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D)
    (hd_le : dist p₁ p₂ ≤ D)
    (hD_lo : Real.sqrt 2 ≤ D) :
    dist p₁ p₂ ≤ D - 2 / D := by
  classical
  by_contra hnot
  push Not at hnot
  set d : ℝ := dist p₁ p₂ with hd_def
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hD_lo
  have hD_sq_ge2 : 2 ≤ D ^ 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hD_sub_nn : 0 ≤ D - 2 / D := by rw [sub_nonneg, div_le_iff₀ hD_pos]; linarith
  have hd0 : 0 < d := lt_of_le_of_lt hD_sub_nn hnot
  let M : Plane := ((1 : ℝ) / 2) • (p₁ + p₂)
  let e₁ : Plane := (1 / d) • (p₂ - p₁)
  let e₂ : Plane := !₂[-e₁ 1, e₁ 0]
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm : ‖p₂ - p₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    rw [hnorm]; field_simp
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := norm_sq_plane e₁; rw [he₁, one_pow] at h; linarith
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [norm_sq_plane]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith
    nlinarith [norm_nonneg e₂]
  have horth : inner ℝ e₁ e₂ = 0 := by
    rw [inner_plane_eq]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let iso := orthoFrameIsometry M e₁ e₂ he₁ he₂ horth
  have hiso_p₁ : iso !₂[-d / 2, 0] = p₁ := by
    rw [orthoFrameIsometry_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    apply plane_ext <;>
    · simp only [M, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd0.ne']; ring
  have hiso_p₂ : iso !₂[d / 2, 0] = p₂ := by
    rw [orthoFrameIsometry_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    apply plane_ext <;>
    · simp only [M, e₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hd0.ne']; ring
  let E' : Finset Plane := E.image iso.symm
  have hmem_hull : ∀ {S : Finset Plane} {p : Plane}, p ∈ convexHull ℝ (S : Set Plane) →
      iso.symm p ∈ convexHull ℝ ((S.image iso.symm : Finset Plane) : Set Plane) := by
    intro S p hp
    obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp
    rw [mem_convexHull_finset_iff]
    refine ⟨fun y => lam (iso y), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hy
      dsimp only; rw [iso.apply_symm_apply]; exact hlam0 x hxS
    · rw [Finset.sum_image (fun _ _ _ _ h => iso.symm.injective h)]
      simpa [iso.apply_symm_apply] using hlam1
    · rw [Finset.sum_image (fun _ _ _ _ h => iso.symm.injective h)]
      apply iso.injective; rw [iso.apply_symm_apply]
      have hlhs : iso (∑ x ∈ S, lam (iso (iso.symm x)) • iso.symm x) = ∑ x ∈ S, lam x • x := by
        rw [orthoFrameIsometry_apply]
        have hstep : ∀ x ∈ S, M + (iso.symm x 0) • e₁ + (iso.symm x 1) • e₂ = x := fun x _ => by
          rw [← orthoFrameIsometry_apply M e₁ e₂ he₁ he₂ horth, iso.apply_symm_apply]
        simp only [iso.apply_symm_apply, sum_plane_apply, PiLp.smul_apply, smul_eq_mul]
        calc M + (∑ x ∈ S, lam x * iso.symm x 0) • e₁ + (∑ x ∈ S, lam x * iso.symm x 1) • e₂
            = (∑ x ∈ S, lam x) • M + (∑ x ∈ S, (lam x * iso.symm x 0) • e₁) +
              (∑ x ∈ S, (lam x * iso.symm x 1) • e₂) := by
              rw [hlam1, one_smul, Finset.sum_smul, Finset.sum_smul]
          _ = ∑ x ∈ S, (lam x • M + (lam x * iso.symm x 0) • e₁ + (lam x * iso.symm x 1) • e₂) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          _ = ∑ x ∈ S, lam x • (M + (iso.symm x 0) • e₁ + (iso.symm x 1) • e₂) := by
              refine Finset.sum_congr rfl fun x _ => by rw [smul_add, smul_add, mul_smul, mul_smul]
          _ = ∑ x ∈ S, lam x • x := Finset.sum_congr rfl fun x hx => by rw [hstep x hx]
      rw [hlhs, hlamp]
  have hmem_hull_fwd : ∀ {S : Finset Plane} {p : Plane}, p ∈ convexHull ℝ (S : Set Plane) →
      iso p ∈ convexHull ℝ ((S.image iso : Finset Plane) : Set Plane) := by
    intro S p hp
    obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp
    rw [mem_convexHull_finset_iff]
    refine ⟨fun y => lam (iso.symm y), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hy
      dsimp only; rw [iso.symm_apply_apply]; exact hlam0 x hxS
    · rw [Finset.sum_image (fun _ _ _ _ h => iso.injective h)]
      simpa [iso.symm_apply_apply] using hlam1
    · rw [Finset.sum_image (fun _ _ _ _ h => iso.injective h)]
      simp only [iso.symm_apply_apply]
      rw [← hlamp, orthoFrameIsometry_apply]
      have hstep : ∀ x ∈ S, M + (x 0) • e₁ + (x 1) • e₂ = iso x := fun x _ => by
        rw [orthoFrameIsometry_apply]
      simp only [sum_plane_apply, PiLp.smul_apply, smul_eq_mul]
      calc ∑ x ∈ S, lam x • iso x
          = ∑ x ∈ S, lam x • (M + (x 0) • e₁ + (x 1) • e₂) :=
            Finset.sum_congr rfl fun x hx => by rw [hstep x hx]
        _ = ∑ x ∈ S, (lam x • M + (lam x * x 0) • e₁ + (lam x * x 1) • e₂) :=
            Finset.sum_congr rfl fun x _ => by rw [smul_add, smul_add, mul_smul, mul_smul]
        _ = (∑ x ∈ S, lam x) • M + (∑ x ∈ S, lam x * x 0) • e₁ + (∑ x ∈ S, lam x * x 1) • e₂ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul, Finset.sum_smul]
        _ = M + (∑ x ∈ S, lam x * x 0) • e₁ + (∑ x ∈ S, lam x * x 1) • e₂ := by rw [hlam1, one_smul]
  have hext' : ∀ v ∈ E', v ∉ convexHull ℝ ((E'.erase v : Finset Plane) : Set Plane) := by
    intro y hy hmem
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hy
    have her : E'.erase (iso.symm x) = (E.erase x).image iso.symm := by
      ext z; simp only [E', Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, w, hw, rfl⟩; exact ⟨w, ⟨fun h => hne (congrArg _ h), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hne, hw⟩, rfl⟩; exact ⟨fun h => hne (iso.symm.injective h), w, hw, rfl⟩
    rw [her] at hmem
    have hback := hmem_hull_fwd hmem
    rw [iso.apply_symm_apply] at hback
    have himg : ((E.erase x).image iso.symm).image iso = E.erase x := by
      ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [iso.apply_symm_apply]
      · intro hz; exact ⟨iso.symm z, ⟨z, hz, rfl⟩, iso.apply_symm_apply z⟩
    rw [himg] at hback
    exact hext x hxE hback
  have hp₁' : (!₂[-d / 2, 0] : Plane) ∈ convexHull ℝ (E' : Set Plane) := by
    have := hmem_hull hp₁; rwa [← hiso_p₁, iso.symm_apply_apply] at this
  have hp₂' : (!₂[d / 2, 0] : Plane) ∈ convexHull ℝ (E' : Set Plane) := by
    have := hmem_hull hp₂; rwa [← hiso_p₂, iso.symm_apply_apply] at this
  have hsep₁' : ∀ v ∈ E', 1 ≤ dist (!₂[-d / 2, 0] : Plane) v := by
    intro v hv; obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hv
    have := iso.dist_eq !₂[-d / 2, 0] (iso.symm x); rw [hiso_p₁, iso.apply_symm_apply] at this
    rw [← this]; exact hsep₁ x hxE
  have hsep₂' : ∀ v ∈ E', 1 ≤ dist (!₂[d / 2, 0] : Plane) v := by
    intro v hv; obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hv
    have := iso.dist_eq !₂[d / 2, 0] (iso.symm x); rw [hiso_p₂, iso.apply_symm_apply] at this
    rw [← this]; exact hsep₂ x hxE
  have hdiam' : ∀ u ∈ E', ∀ v ∈ E', dist u v ≤ D := by
    intro u hu v hv
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hyE, rfl⟩ := Finset.mem_image.1 hv
    rw [iso.symm.dist_eq]; exact hdiam x hxE y hyE
  have hE'_ne : E'.Nonempty := by
    obtain ⟨lam, _, hlam1, _⟩ := mem_convexHull_finset_iff.1 hp₁'
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty] at hlam1; linarith
  obtain ⟨uR, huR, huR_max⟩ := Finset.exists_max_image E' (fun v : Plane => v 0) hE'_ne
  obtain ⟨wL, hwL, hwL_min⟩ := Finset.exists_min_image E' (fun v : Plane => v 0) hE'_ne
  have huR_ge : d / 2 ≤ uR 0 := by
    let fx : Plane →ₗ[ℝ] ℝ := { toFun := fun v => v 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    obtain ⟨v, hv, hfv⟩ := exists_mem_le_linear hp₂' fx
    change d / 2 ≤ v 0 at hfv; exact hfv.trans (huR_max v hv)
  have hwL_le : wL 0 ≤ -d / 2 := by
    let fnx : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun v => -v 0, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp }
    obtain ⟨v, hv, hfv⟩ := exists_mem_le_linear hp₁' fnx
    change -(-d / 2) ≤ -v 0 at hfv; linarith [hwL_min v hv]
  have h2d_uR : 2 * d * uR 0 ≤ D ^ 2 - 2 := by
    have h1 := dist_sq_le_diam_sq_sub_one hp₁' huR hsep₁' hdiam'
    have h2 : 1 ≤ dist (!₂[d / 2, 0] : Plane) uR ^ 2 := by have := hsep₂' uR huR; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    nlinarith only [h1, h2]
  have hd_sq_le : d ^ 2 ≤ D ^ 2 - 2 := by nlinarith only [hd0, huR_ge, h2d_uR]
  have hD2 : 2 < D ^ 2 := by nlinarith only [hd0, hd_sq_le]
  set s : ℝ := (D ^ 2 - d ^ 2 - 2) / (2 * d) with hs_def
  have hs_lt_invD : s < 1 / D := by
    rw [hs_def, div_lt_div_iff₀ (by positivity) hD_pos]
    have hDd : D ^ 2 - 2 < D * d := by
      have h2 := mul_lt_mul_of_pos_left hnot hD_pos
      have h3 : D * (D - 2 / D) = D ^ 2 - 2 := by field_simp
      linarith only [h2, h3]
    have hfac : 2 * d - D * (D ^ 2 - d ^ 2 - 2) = (D * d - (D ^ 2 - 2)) * (d + D) := by ring
    nlinarith only [hDd, hfac, hd0, hD_pos]
  have huR_le_s : uR 0 - d / 2 ≤ s := by rw [hs_def, le_div_iff₀ (by positivity)]; nlinarith only [h2d_uR]
  have hwL_le_s : -wL 0 - d / 2 ≤ s := by
    have h1 := dist_sq_le_diam_sq_sub_one hp₂' hwL hsep₂' hdiam'
    have h2 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) wL ^ 2 := by have := hsep₁' wL hwL; nlinarith only [this]
    rw [dist_sq_plane] at h1 h2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    rw [hs_def, le_div_iff₀ (by positivity)]; nlinarith only [h1, h2]
  have hs_nn : 0 ≤ s := by linarith only [huR_ge, huR_le_s]
  have hs_lt1 : s < 1 := lt_trans hs_lt_invD (by rw [div_lt_one hD_pos]; nlinarith only [hD2, hD_pos])
  set y0 : ℝ := Real.sqrt (1 - s ^ 2) with hy0_def
  have hy0_sq : y0 ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith only [hs_nn, hs_lt1])
  have hy0_pos : 0 < y0 := Real.sqrt_pos.2 (by nlinarith only [hs_nn, hs_lt1])
  have huR_abs : y0 ≤ |uR 1| := by
    have h1 : 1 ≤ dist (!₂[d / 2, 0] : Plane) uR ^ 2 := by have := hsep₂' uR huR; nlinarith only [this]
    rw [dist_sq_plane] at h1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hsq : y0 ^ 2 ≤ uR 1 ^ 2 := by nlinarith only [h1, huR_ge, huR_le_s, hy0_sq]
    nlinarith only [hsq, hy0_pos, abs_nonneg (uR 1), sq_abs (uR 1)]
  have hwL_abs : y0 ≤ |wL 1| := by
    have h1 : 1 ≤ dist (!₂[-d / 2, 0] : Plane) wL ^ 2 := by have := hsep₁' wL hwL; nlinarith only [this]
    rw [dist_sq_plane] at h1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hsq : y0 ^ 2 ≤ wL 1 ^ 2 := by nlinarith only [h1, hwL_le, hwL_le_s, hy0_sq]
    nlinarith only [hsq, hy0_pos, abs_nonneg (wL 1), sq_abs (wL 1)]
  have hdiag_y0 : D ^ 2 < d ^ 2 + 4 * y0 ^ 2 := by
    have hd_sq : (D - 2 / D) ^ 2 < d ^ 2 := by
      have hpos : 0 < D - 2 / D := by rw [sub_pos, div_lt_iff₀ hD_pos]; linarith only [hD2]
      nlinarith only [hpos, hnot]
    have hinv_sq : s ^ 2 < (1 / D) ^ 2 := by nlinarith only [hs_nn, hs_lt_invD]
    have hD_id : (D - 2 / D) ^ 2 + 4 * (1 - (1 / D) ^ 2) = D ^ 2 := by field_simp; ring
    linarith only [hd_sq, hinv_sq, hD_id, hy0_sq]
  by_cases hopp : uR 1 * wL 1 ≤ 0
  · have hdist : dist uR wL ^ 2 ≤ D ^ 2 := by
      have := hdiam' uR huR wL hwL; nlinarith only [this, dist_nonneg (x := uR) (y := wL)]
    rw [dist_sq_plane] at hdist
    have hdx : d ≤ uR 0 - wL 0 := by linarith only [huR_ge, hwL_le]
    have hdy_sq : 4 * y0 ^ 2 ≤ (uR 1 - wL 1) ^ 2 := by
      have hsum_sq : (|uR 1| + |wL 1|) ^ 2 ≤ (uR 1 - wL 1) ^ 2 := by
        have hmul : |uR 1| * |wL 1| = -(uR 1 * wL 1) := by rw [← abs_mul, abs_of_nonpos hopp]
        nlinarith only [hmul, sq_abs (uR 1), sq_abs (wL 1)]
      nlinarith only [hsum_sq, huR_abs, hwL_abs, hy0_pos]
    nlinarith only [hdist, hdx, hd0, hdy_sq, hdiag_y0]
  · push Not at hopp
    let sy : ℝ := if uR 1 < 0 then 1 else -1
    let sx : ℝ := if uR 0 - d / 2 ≤ -wL 0 - d / 2 then 1 else -1
    have hsy_sq : sy ^ 2 = 1 := by dsimp [sy]; split_ifs <;> norm_num
    have hsx_sq : sx ^ 2 = 1 := by dsimp [sx]; split_ifs <;> norm_num
    let f : Plane → Plane := axisFlip sx sy
    let E'' : Finset Plane := E'.image f
    have hext'' : ∀ v ∈ E'', v ∉ convexHull ℝ ((E''.erase v : Finset Plane) : Set Plane) :=
      extreme_image_axisFlip hsx_sq hsy_sq hext'
    have hf_p₁ : f !₂[-d / 2, 0] = if sx = 1 then !₂[-d / 2, 0] else !₂[d / 2, 0] := by
      rcases sq_eq_one_iff.1 hsx_sq with h1 | hm1
      · simp only [h1, ↓reduceIte]; dsimp [f, axisFlip]; rw [h1]; apply plane_ext <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · have hne : sx ≠ 1 := by linarith
        simp only [hne, ↓reduceIte]; dsimp [f, axisFlip]; rw [hm1]; apply plane_ext <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    have hf_p₂ : f !₂[d / 2, 0] = if sx = 1 then !₂[d / 2, 0] else !₂[-d / 2, 0] := by
      rcases sq_eq_one_iff.1 hsx_sq with h1 | hm1
      · simp only [h1, ↓reduceIte]; dsimp [f, axisFlip]; rw [h1]; apply plane_ext <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · have hne : sx ≠ 1 := by linarith
        simp only [hne, ↓reduceIte]; dsimp [f, axisFlip]; rw [hm1]; apply plane_ext <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    have hp₁'' : (!₂[-d / 2, 0] : Plane) ∈ convexHull ℝ (E'' : Set Plane) := by
      by_cases hs1 : sx = 1
      · have h := mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₁'
        have h1 : f !₂[-d / 2, 0] = !₂[-d / 2, 0] := by simp only [hf_p₁, hs1, ↓reduceIte]
        change f !₂[-d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) at h
        rwa [h1] at h
      · have h := mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₂'
        have h2 : f !₂[d / 2, 0] = !₂[-d / 2, 0] := by simp only [hf_p₂, hs1, ↓reduceIte]
        change f !₂[d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) at h
        rwa [h2] at h
    have hp₂'' : (!₂[d / 2, 0] : Plane) ∈ convexHull ℝ (E'' : Set Plane) := by
      by_cases hs1 : sx = 1
      · have h := mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₂'
        have h2 : f !₂[d / 2, 0] = !₂[d / 2, 0] := by simp only [hf_p₂, hs1, ↓reduceIte]
        change f !₂[d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) at h
        rwa [h2] at h
      · have h := mem_convexHull_image_axisFlip hsx_sq hsy_sq hp₁'
        have h1 : f !₂[-d / 2, 0] = !₂[d / 2, 0] := by simp only [hf_p₁, hs1, ↓reduceIte]
        change f !₂[-d / 2, 0] ∈ convexHull ℝ (E'' : Set Plane) at h
        rwa [h1] at h
    have hsep₁'' : ∀ v ∈ E'', 1 ≤ dist (!₂[-d / 2, 0] : Plane) v := by
      intro v hv; obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
      by_cases hs1 : sx = 1
      · have h := axisFlip_dist hsx_sq hsy_sq !₂[-d / 2, 0] x
        have h1 : f !₂[-d / 2, 0] = !₂[-d / 2, 0] := by simp only [hf_p₁, hs1, ↓reduceIte]
        rw [← h1]; change 1 ≤ dist (f !₂[-d / 2, 0]) (f x); rw [h]; exact hsep₁' x hxE'
      · have h := axisFlip_dist hsx_sq hsy_sq !₂[d / 2, 0] x
        have h2 : f !₂[d / 2, 0] = !₂[-d / 2, 0] := by simp only [hf_p₂, hs1, ↓reduceIte]
        rw [← h2]; change 1 ≤ dist (f !₂[d / 2, 0]) (f x); rw [h]; exact hsep₂' x hxE'
    have hsep₂'' : ∀ v ∈ E'', 1 ≤ dist (!₂[d / 2, 0] : Plane) v := by
      intro v hv; obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
      by_cases hs1 : sx = 1
      · have h := axisFlip_dist hsx_sq hsy_sq !₂[d / 2, 0] x
        have h2 : f !₂[d / 2, 0] = !₂[d / 2, 0] := by simp only [hf_p₂, hs1, ↓reduceIte]
        rw [← h2]; change 1 ≤ dist (f !₂[d / 2, 0]) (f x); rw [h]; exact hsep₂' x hxE'
      · have h := axisFlip_dist hsx_sq hsy_sq !₂[-d / 2, 0] x
        have h1 : f !₂[-d / 2, 0] = !₂[d / 2, 0] := by simp only [hf_p₁, hs1, ↓reduceIte]
        rw [← h1]; change 1 ≤ dist (f !₂[-d / 2, 0]) (f x); rw [h]; exact hsep₁' x hxE'
    have hdiam'' : ∀ u ∈ E'', ∀ v ∈ E'', dist u v ≤ D := by
      intro u hu v hv
      obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, hyE', rfl⟩ := Finset.mem_image.1 hv
      change dist (axisFlip sx sy x) (axisFlip sx sy y) ≤ D
      rw [axisFlip_dist hsx_sq hsy_sq]; exact hdiam' x hxE' y hyE'
    have hsy_uR : (f uR) 1 < 0 := by
      change sy * uR 1 < 0
      dsimp [sy]; split_ifs with h
      · linarith
      · have huR_pos : 0 < uR 1 := by
          have : uR 1 ≠ 0 := fun hz => by rw [hz, zero_mul] at hopp; linarith
          exact lt_of_le_of_ne (le_of_not_gt h) this.symm
        linarith
    have hsy_wL : (f wL) 1 < 0 := by
      change sy * wL 1 < 0
      dsimp [sy]; split_ifs with h
      · have : wL 1 < 0 := by nlinarith only [hopp, h]
        linarith
      · have huR_pos : 0 < uR 1 := by
          have : uR 1 ≠ 0 := fun hz => by rw [hz, zero_mul] at hopp; linarith
          exact lt_of_le_of_ne (le_of_not_gt h) this.symm
        have : 0 < wL 1 := by nlinarith only [hopp, huR_pos]
        linarith
    by_cases horder : uR 0 - d / 2 ≤ -wL 0 - d / 2
    · have hsx1 : sx = 1 := by simp only [sx, horder, ↓reduceIte]
      refine dist_le_diam_sub_two_div_core_extreme hd0 hd_le hD2 hnot hext''
        hp₁'' hp₂'' hsep₁'' hsep₂'' hdiam''
        (uR := f uR) (wL := f wL) ?_ (Finset.mem_image_of_mem f hwL) hsy_wL ?_
      · intro v hv; obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
        change sx * x 0 ≤ sx * uR 0; rw [hsx1, one_mul, one_mul]; exact huR_max x hxE'
      · change sx * uR 0 - d / 2 ≤ -(sx * wL 0) - d / 2; rw [hsx1, one_mul, one_mul]; exact horder
    · have hsxm1 : sx = -1 := by simp only [sx, horder, ↓reduceIte]
      refine dist_le_diam_sub_two_div_core_extreme hd0 hd_le hD2 hnot hext''
        hp₁'' hp₂'' hsep₁'' hsep₂'' hdiam''
        (uR := f wL) (wL := f uR) ?_ (Finset.mem_image_of_mem f huR) hsy_uR ?_
      · intro v hv; obtain ⟨x, hxE', rfl⟩ := Finset.mem_image.1 hv
        change sx * x 0 ≤ sx * wL 0; rw [hsxm1]; linarith [hwL_min x hxE']
      · change sx * wL 0 - d / 2 ≤ -(sx * uR 0) - d / 2; rw [hsxm1]; linarith

/-! ### 5. Unconditional Elimination of `|extremePts A| ≤ 3` for `n = 11` -/

/-- Any `11`-point unit-separated planar set of diameter `≤ 1147 / 400` has at least `4` extreme points. -/
theorem four_le_card_extremePts_of_diam_le {A : Finset Plane}
    (hA : A ∈ separatedSets 11)
    (hdiam : Metric.diam (A : Set Plane) ≤ (1147 : ℝ) / 400) :
    4 ≤ (extremePts A).card := by
  classical
  by_contra hlt
  push Not at hlt
  set E : Finset Plane := extremePts A
  set I : Finset Plane := A \ E
  have hI_card : 8 ≤ I.card := by
    have hsub : E ⊆ A := extremePts_subset A
    have hcard : I.card = A.card - E.card := Finset.card_sdiff_of_subset hsub
    rw [hA.1] at hcard; omega
  obtain ⟨B, hBI, hB8⟩ := Finset.exists_subset_card_eq hI_card
  have hBA : B ⊆ A := hBI.trans Finset.sdiff_subset
  have hB_mem : B ∈ separatedSets 8 := ⟨hB8, hA.2.mono (Finset.coe_subset.2 hBA)⟩
  have hB_ge : 1 / (2 * Real.sin (Real.pi / 14)) ≤ Metric.diam (B : Set Plane) :=
    diam_ge_heptagonDiam hB_mem
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_ge_rt2 : Real.sqrt 2 ≤ D := by
    obtain ⟨B4, hB4A, hB4c⟩ := Finset.exists_subset_card_eq (by rw [hA.1]; omega : 4 ≤ A.card)
    rw [← minDiam_four]
    exact (minDiam_le_of_mem ⟨hB4c, hA.2.mono (Finset.coe_subset.2 hB4A)⟩).trans
      (Metric.diam_mono (Finset.coe_subset.2 hB4A) A.finite_toSet.isBounded)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hD_ge_rt2
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hdiam_E : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D := fun u hu v hv =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hu) (extremePts_subset A hv)
  have hhext : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane) :=
    fun v hv => notMem_convexHull_erase_of_mem_extremePts hv
  have hB_le : Metric.diam (B : Set Plane) ≤ D - 2 / D := by
    have hD_sub_nn : 0 ≤ D - 2 / D := by
      have h2 : 2 ≤ D ^ 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [hD_ge_rt2, Real.sqrt_nonneg 2]
      rw [sub_nonneg, div_le_iff₀ hD_pos]; linarith
    refine Metric.diam_le_of_forall_dist_le hD_sub_nn fun p₁ hp₁ p₂ hp₂ => ?_
    have hp₁I : p₁ ∈ I := hBI hp₁
    have hp₂I : p₂ ∈ I := hBI hp₂
    have hp₁A : p₁ ∈ A := (Finset.mem_sdiff.1 hp₁I).1
    have hp₂A : p₂ ∈ A := (Finset.mem_sdiff.1 hp₂I).1
    have hp₁E : p₁ ∉ E := (Finset.mem_sdiff.1 hp₁I).2
    have hp₂E : p₂ ∉ E := (Finset.mem_sdiff.1 hp₂I).2
    have hp₁_hull : p₁ ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]; exact subset_convexHull ℝ (A : Set Plane) hp₁A
    have hp₂_hull : p₂ ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]; exact subset_convexHull ℝ (A : Set Plane) hp₂A
    have hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v := fun v hv =>
      hsepA hp₁A (extremePts_subset A hv) (fun h => hp₁E (h ▸ hv))
    have hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v := fun v hv =>
      hsepA hp₂A (extremePts_subset A hv) (fun h => hp₂E (h ▸ hv))
    exact dist_le_diam_sub_two_div_of_extreme hhext hp₁_hull hp₂_hull hsep₁ hsep₂ hdiam_E
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp₁A hp₂A) hD_ge_rt2
  -- `D - 2 / D ≤ 1147/400 - 800/1147 < 20/9 < 1 / (2 sin(π/14))` (using only `sin x ≤ x` and `π < 3.15`!).
  have hD_sub_le : D - 2 / D ≤ (1147 : ℝ) / 400 - 2 / ((1147 : ℝ) / 400) := by
    have h1 : 2 / ((1147 : ℝ) / 400) ≤ 2 / D :=
      div_le_div_of_nonneg_left (by norm_num) hD_pos hdiam
    linarith
  have hsin14_pos : 0 < Real.sin (Real.pi / 14) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin14_lt : Real.sin (Real.pi / 14) < (225 : ℝ) / 1000 := by
    have hlt : Real.sin (Real.pi / 14) < Real.pi / 14 := Real.sin_lt (by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hD8_gt : (20 : ℝ) / 9 < 1 / (2 * Real.sin (Real.pi / 14)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hgap : (1147 : ℝ) / 400 - 2 / ((1147 : ℝ) / 400) < (20 : ℝ) / 9 := by norm_num
  linarith

/-- Exact algebraic bound `sin (π / 8) < 383 / 1000` (from `cos (π / 4) = √2 / 2`, zero Taylor series). -/
lemma sin_pi_div_eight_lt : Real.sin (Real.pi / 8) < (383 : ℝ) / 1000 := by
  have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
    rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  rw [Real.cos_pi_div_four] at hcos
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by nlinarith only [hrt2_sq, hrt2_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith only [hcos, hrt2_gt, hsin_nn]

/-- For any convex quadrilateral `P : CyclicPoly E 4` of diameter `≤ D`, `polyArea P ≤ D ^ 2 / 2`. -/
lemma polyArea_four_le_half_diam_sq {E : Finset Plane} (P : CyclicPoly E 4) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    VoronoiPacking.polyArea P ≤ D ^ 2 / 2 := by
  have hsum : VoronoiPacking.polyArea P =
      det2 (P.v 2 - P.v 0) (P.v 3 - P.v 1) / 2 := by
    rw [VoronoiPacking.polyArea]
    change ∑ k : Fin 2,
      det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, by omega⟩)
           (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, by omega⟩) / 2 =
      det2 (P.v 2 - P.v 0) (P.v 3 - P.v 1) / 2
    rw [Fin.sum_univ_two]
    change det2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) / 2 + det2 (P.v 2 - P.v 0) (P.v 3 - P.v 0) / 2 =
      det2 (P.v 2 - P.v 0) (P.v 3 - P.v 1) / 2
    simp only [det2, PiLp.sub_apply]; ring
  rw [hsum]
  have hcs := inner_sq_add_det2_sq (P.v 2 - P.v 0) (P.v 3 - P.v 1)
  have hdet_le : det2 (P.v 2 - P.v 0) (P.v 3 - P.v 1) ≤ ‖P.v 2 - P.v 0‖ * ‖P.v 3 - P.v 1‖ := by
    have hsq : det2 (P.v 2 - P.v 0) (P.v 3 - P.v 1) ^ 2 ≤ (‖P.v 2 - P.v 0‖ * ‖P.v 3 - P.v 1‖) ^ 2 := by
      rw [mul_pow]; linarith [sq_nonneg (inner ℝ (P.v 2 - P.v 0) (P.v 3 - P.v 1))]
    have hnn : 0 ≤ ‖P.v 2 - P.v 0‖ * ‖P.v 3 - P.v 1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith only [hsq, hnn]
  have hd1 : ‖P.v 2 - P.v 0‖ ≤ D := by
    rw [← dist_eq_norm]; exact hdiam _ (P.v_mem 2) _ (P.v_mem 0)
  have hd2 : ‖P.v 3 - P.v 1‖ ≤ D := by
    rw [← dist_eq_norm]; exact hdiam _ (P.v_mem 3) _ (P.v_mem 1)
  have hprod : ‖P.v 2 - P.v 0‖ * ‖P.v 3 - P.v 1‖ ≤ D ^ 2 := by
    nlinarith only [hd1, hd2, hD, norm_nonneg (P.v 2 - P.v 0), norm_nonneg (P.v 3 - P.v 1)]
  linarith

/-- **Unconditional `m = 4` Elimination for `n = 11`:**
Every `11`-point unit-separated set with `diam A ≤ 1147 / 400` has at least `5` extreme points
(using the Voronoi–Cap packing inequality `card_le_voronoi_packing`, which avoids triangulating
the full packing point set and uses only a hull fan-triangle area decomposition). -/
theorem five_le_card_extremePts_of_diam_le {A : Finset Plane}
    (hA : A ∈ separatedSets 11) (hdiam : Metric.diam (A : Set Plane) ≤ (1147 : ℝ) / 400) :
    5 ≤ (extremePts A).card := by
  have hge4 : 4 ≤ (extremePts A).card := four_le_card_extremePts_of_diam_le hA hdiam
  by_contra hlt; push Not at hlt
  have hcard4 : (extremePts A).card = 4 := by omega
  obtain ⟨P⟩ := BezdekFodor8.exists_cyclicPoly (E := extremePts A) (m := 4)
    (by decide) hcard4 (fun v hv => BezdekFodor8.notMem_convexHull_erase_of_mem_extremePts hv)
  have hpack := VoronoiPacking.card_le_voronoi_packing hA.2 P
  rw [hA.1] at hpack
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ (1147 : ℝ) / 400 :=
    fun x hx y hy =>
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (extremePts_subset A hx) (extremePts_subset A hy)).trans hdiam
  have harea : VoronoiPacking.polyArea P ≤ ((1147 : ℝ) / 400) ^ 2 / 2 :=
    polyArea_four_le_half_diam_sq P (by norm_num) hdiam_E
  have hperim : VoronoiPacking.polyPerim P ≤ 8 * ((1147 : ℝ) / 400) * Real.sin (Real.pi / 8) := by
    have hp := P.perim_le ((1147 : ℝ) / 400) (by norm_num) hdiam_E
    change VoronoiPacking.polyPerim P ≤ _ at hp
    have h24 : (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 := by norm_num
    rwa [h24] at hp
  have hsin8 := sin_pi_div_eight_lt
  have hperim_num : VoronoiPacking.polyPerim P < 8 * ((1147 : ℝ) / 400) * ((383 : ℝ) / 1000) := by
    nlinarith only [hperim, hsin8]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcomb : 2 * VoronoiPacking.polyArea P + VoronoiPacking.polyPerim P < (1701 : ℝ) / 100 := by
    nlinarith only [harea, hperim_num]
  have hscaled : 10 * Real.sqrt 3 ≤ 2 * VoronoiPacking.polyArea P + VoronoiPacking.polyPerim P := by
    have hmul := mul_le_mul_of_nonneg_left hpack hrt3_pos.le
    have hrhs : Real.sqrt 3 * ((2 / Real.sqrt 3) * VoronoiPacking.polyArea P +
        (1 / Real.sqrt 3) * VoronoiPacking.polyPerim P + 1) =
        2 * VoronoiPacking.polyArea P + VoronoiPacking.polyPerim P + Real.sqrt 3 := by
      field_simp [hrt3_pos.ne']
    rw [hrhs] at hmul
    norm_num at hmul; linarith
  have hrt3_bound : (1701 : ℝ) / 100 < 10 * Real.sqrt 3 := by
    have hsq : ((1701 : ℝ) / 100) ^ 2 < (10 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, hrt3_sq]; norm_num
    nlinarith only [hsq, hrt3_pos]
  linarith

/-- Every `11`-point diameter minimiser satisfies `5 ≤ (extremePts A).card ≤ 8`. -/
theorem card_extremePts_mem_Icc_of_minimiser {A : Finset Plane} (hA : IsMinimiser 11 A) :
    5 ≤ (extremePts A).card ∧ (extremePts A).card ≤ 8 := by
  have hdiam_le : Metric.diam (A : Set Plane) ≤ (1147 : ℝ) / 400 :=
    (hA.2 elevenWitness_mem_separatedSets).trans elevenWitness_diam_le
  exact ⟨five_le_card_extremePts_of_diam_le hA.1 hdiam_le,
         card_extremePts_le_eight_of_diam_le hA.1.2 hdiam_le⟩

/-! ### 6. Universal Crossing-Chords Angle Theorem (`|⟪b - a, d - c⟫| ≤ D² - 2 + 1/(2 D²)`) -/

private lemma inner_crossing_diam_chords_le {a b c d : Plane} {D : ℝ} (hD : 1 ≤ D)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hac : 1 ≤ dist a c) (hbd : 1 ≤ dist b d)
    (had : dist a d ≤ D) (hbc : dist b c ≤ D)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (hcross : (1 - t₁) • a + t₁ • b = (1 - t₂) • c + t₂ • d) :
    inner ℝ (b - a) (d - c) ≤ D ^ 2 - 2 + 1 / (2 * D ^ 2) := by
  have hD_pos : 0 < D := by linarith
  set x : Plane := (1 - t₁) • a + t₁ • b
  set u : Plane := (1 / D) • (b - a)
  set v : Plane := (1 / D) • (d - c)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD_pos),
      ← dist_eq_norm, dist_comm, hab]; field_simp [hD_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD_pos),
      ← dist_eq_norm, dist_comm, hcd]; field_simp [hD_pos.ne']
  set p : ℝ := t₁ * D
  set q : ℝ := (1 - t₁) * D
  set r : ℝ := t₂ * D
  set s : ℝ := (1 - t₂) * D
  have hpq : p + q = D := by dsimp [p, q]; ring
  have hrs : r + s = D := by dsimp [r, s]; ring
  have hp0 : 0 ≤ p := mul_nonneg ht₁0 hD_pos.le
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) hD_pos.le
  have hr0 : 0 ≤ r := mul_nonneg ht₂0 hD_pos.le
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) hD_pos.le
  have hba : b - a = D • u := by dsimp [u]; rw [smul_smul]; field_simp [hD_pos.ne']; simp
  have hdc : d - c = D • v := by dsimp [v]; rw [smul_smul]; field_simp [hD_pos.ne']; simp
  have ha_x : a - x = -(p • u) := by
    dsimp [x, p]; rw [← neg_smul, show a - ((1 - t₁) • a + t₁ • b) = (-t₁) • (b - a) by module,
      hba, smul_smul]; congr 1; ring
  have hb_x : b - x = q • u := by
    dsimp [x, q]; rw [show b - ((1 - t₁) • a + t₁ • b) = (1 - t₁) • (b - a) by module,
      hba, smul_smul]
  have hc_x : c - x = -(r • v) := by
    have hx' : x = (1 - t₂) • c + t₂ • d := hcross
    rw [hx']; dsimp [r]
    rw [← neg_smul, show c - ((1 - t₂) • c + t₂ • d) = (-t₂) • (d - c) by module,
      hdc, smul_smul]; congr 1; ring
  have hd_x : d - x = s • v := by
    have hx' : x = (1 - t₂) • c + t₂ • d := hcross
    rw [hx']; dsimp [s]
    rw [show d - ((1 - t₂) • c + t₂ • d) = (1 - t₂) • (d - c) by module, hdc, smul_smul]
  set γ : ℝ := inner ℝ u v
  have hγ_le1 : |γ| ≤ 1 := by
    have h := abs_real_inner_le_norm u v; rwa [hu_norm, hv_norm, mul_one] at h
  have hγ_lo : -1 ≤ γ := (abs_le.1 hγ_le1).1
  have hγ_hi : γ ≤ 1 := (abs_le.1 hγ_le1).2
  have hinner_ba_dc : inner ℝ (b - a) (d - c) = D ^ 2 * γ := by
    rw [hba, hdc, real_inner_smul_left, real_inner_smul_right]; ring
  set cs : ℝ := Real.sqrt ((1 + γ) / 2)
  have hcs_nn : 0 ≤ cs := Real.sqrt_nonneg _
  have hcs_sq : cs ^ 2 = (1 + γ) / 2 := Real.sq_sqrt (by linarith)
  have hcs_le1 : cs ≤ 1 := by nlinarith only [hcs_sq, hγ_hi, hcs_nn]
  -- Exact squared distances via `u, v, γ`:
  have hdist_sq : ∀ (α β : ℝ), ‖α • u - β • v‖ ^ 2 = α ^ 2 + β ^ 2 - 2 * α * β * γ := fun α β => by
    have hn1 : ‖α • u‖ = |α| := by rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    have hn2 : ‖β • v‖ = |β| := by rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    rw [norm_sub_sq_real, hn1, hn2, inner_smul_left, inner_smul_right]
    simp only [sq_abs]; change α ^ 2 - 2 * (α * (β * γ)) + β ^ 2 = _; ring
  have had_sq : p ^ 2 + s ^ 2 + 2 * p * s * γ ≤ D ^ 2 := by
    have h1 : dist a d ^ 2 ≤ D ^ 2 := by nlinarith only [had, dist_nonneg (x := a) (y := d), hD_pos]
    have h2 : a - d = (-p) • u - s • v := by
      rw [show a - d = (a - x) - (d - x) by abel, ha_x, hd_x, neg_smul]
    rw [dist_eq_norm, h2, hdist_sq] at h1; linarith
  have hbc_sq : q ^ 2 + r ^ 2 + 2 * q * r * γ ≤ D ^ 2 := by
    have h1 : dist b c ^ 2 ≤ D ^ 2 := by nlinarith only [hbc, dist_nonneg (x := b) (y := c), hD_pos]
    have h2 : b - c = q • u - (-r) • v := by
      rw [show b - c = (b - x) - (c - x) by abel, hb_x, hc_x, neg_smul, sub_neg_eq_add]
    rw [dist_eq_norm, h2, hdist_sq] at h1; linarith
  have hac_sq : 1 ≤ p ^ 2 + r ^ 2 - 2 * p * r * γ := by
    have h1 : 1 ≤ dist a c ^ 2 := by nlinarith only [hac]
    have h2 : a - c = (-p) • u - (-r) • v := by
      rw [show a - c = (a - x) - (c - x) by abel, ha_x, hc_x, neg_smul, neg_smul]
    rw [dist_eq_norm, h2, hdist_sq] at h1; linarith
  have hbd_sq : 1 ≤ q ^ 2 + s ^ 2 - 2 * q * s * γ := by
    have h1 : 1 ≤ dist b d ^ 2 := by nlinarith only [hbd]
    have h2 : b - d = q • u - s • v := by
      rw [show b - d = (b - x) - (d - x) by abel, hb_x, hd_x]
    rw [dist_eq_norm, h2, hdist_sq] at h1; linarith
  -- Algebraic core: `(p + s) cs ≤ D` and `(q + r) cs ≤ D`, giving `|p - r| cs ≤ D (1 - cs)`.
  have hps_cs : (p + s) * cs ≤ D := by
    have hid : p ^ 2 + s ^ 2 + 2 * p * s * γ =
        (p + s) ^ 2 * cs ^ 2 + (p - s) ^ 2 * (1 - cs ^ 2) := by
      have : γ = 2 * cs ^ 2 - 1 := by linarith [hcs_sq]
      rw [this]; ring
    have h1 : ((p + s) * cs) ^ 2 ≤ D ^ 2 := by
      have hnn : 0 ≤ (p - s) ^ 2 * (1 - cs ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith only [hcs_sq, hγ_hi])
      nlinarith only [had_sq, hid, hnn]
    nlinarith only [h1, hD_pos, hp0, hs0, hcs_nn]
  have hqr_cs : (q + r) * cs ≤ D := by
    have hid : q ^ 2 + r ^ 2 + 2 * q * r * γ =
        (q + r) ^ 2 * cs ^ 2 + (q - r) ^ 2 * (1 - cs ^ 2) := by
      have : γ = 2 * cs ^ 2 - 1 := by linarith [hcs_sq]
      rw [this]; ring
    have h1 : ((q + r) * cs) ^ 2 ≤ D ^ 2 := by
      have hnn : 0 ≤ (q - r) ^ 2 * (1 - cs ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith only [hcs_sq, hγ_hi])
      nlinarith only [hbc_sq, hid, hnn]
    nlinarith only [h1, hD_pos, hq0, hr0, hcs_nn]
  set Δ : ℝ := p - r
  have hΔ_sq : Δ ^ 2 * cs ^ 2 ≤ D ^ 2 * (1 - cs) ^ 2 := by
    have h1 : p + s = D + Δ := by dsimp [Δ]; linarith [hpq, hrs]
    have h2 : q + r = D - Δ := by dsimp [Δ]; linarith [hpq, hrs]
    rw [h1] at hps_cs; rw [h2] at hqr_cs
    have hhi : Δ * cs ≤ D * (1 - cs) := by linarith
    have hlo : -(D * (1 - cs)) ≤ Δ * cs := by linarith
    have hnn : 0 ≤ D * (1 - cs) := mul_nonneg hD_pos.le (by linarith)
    nlinarith only [hhi, hlo, hnn]
  have h2D2 : 1 ≤ 2 * D ^ 2 * (1 - cs) := by
    have hsum : (p + r) + (q + s) = 2 * D := by linarith [hpq, hrs]
    rcases le_total (p + r) (q + s) with hle | hle
    · have hpr_le : p + r ≤ D := by linarith
      have hid : p ^ 2 + r ^ 2 - 2 * p * r * γ =
          (p + r) ^ 2 * (1 - cs ^ 2) + Δ ^ 2 * cs ^ 2 := by
        have : γ = 2 * cs ^ 2 - 1 := by linarith [hcs_sq]
        dsimp [Δ]; rw [this]; ring
      have hpr_sq : (p + r) ^ 2 ≤ D ^ 2 := by nlinarith only [hp0, hr0, hpr_le]
      have h1mcs : 0 ≤ 1 - cs ^ 2 := by nlinarith only [hcs_sq, hγ_hi]
      nlinarith only [hac_sq, hid, hpr_sq, h1mcs, hΔ_sq]
    · have hqs_le : q + s ≤ D := by linarith
      have hqs_diff : q - s = -Δ := by dsimp [Δ]; linarith [hpq, hrs]
      have hid : q ^ 2 + s ^ 2 - 2 * q * s * γ =
          (q + s) ^ 2 * (1 - cs ^ 2) + Δ ^ 2 * cs ^ 2 := by
        have : γ = 2 * cs ^ 2 - 1 := by linarith [hcs_sq]
        rw [this, show Δ = s - q by dsimp [Δ]; linarith [hpq, hrs]]; ring
      have hqs_sq : (q + s) ^ 2 ≤ D ^ 2 := by nlinarith only [hq0, hs0, hqs_le]
      have h1mcs : 0 ≤ 1 - cs ^ 2 := by nlinarith only [hcs_sq, hγ_hi]
      nlinarith only [hbd_sq, hid, hqs_sq, h1mcs, hΔ_sq]
  -- Convert `2 D² (1 - cs) ≥ 1` into `D² γ ≤ D² - 2 + 1 / (2 D²)`.
  have hcs_ub : cs ≤ 1 - 1 / (2 * D ^ 2) := by
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith
  have hrhs_nn : 0 ≤ 1 - 1 / (2 * D ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [hD]
  have hcs_sq_ub : cs ^ 2 ≤ (1 - 1 / (2 * D ^ 2)) ^ 2 := by nlinarith only [hcs_nn, hcs_ub, hrhs_nn]
  rw [hinner_ba_dc]
  have hγ_ub : γ ≤ 1 - 2 / D ^ 2 + 1 / (2 * D ^ 4) := by
    have h1 : (1 + γ) / 2 ≤ 1 - 1 / D ^ 2 + 1 / (4 * D ^ 4) := by
      have heq : (1 - 1 / (2 * D ^ 2)) ^ 2 = 1 - 1 / D ^ 2 + 1 / (4 * D ^ 4) := by
        field_simp [hD_pos.ne']; ring
      linarith [hcs_sq, hcs_sq_ub, heq]
    have h2 : 2 * (1 - 1 / D ^ 2 + 1 / (4 * D ^ 4)) - 1 = 1 - 2 / D ^ 2 + 1 / (2 * D ^ 4) := by ring
    linarith
  have hmul : D ^ 2 * (1 - 2 / D ^ 2 + 1 / (2 * D ^ 4)) = D ^ 2 - 2 + 1 / (2 * D ^ 2) := by
    field_simp [hD_pos.ne']
  nlinarith only [hγ_ub, hmul, sq_nonneg D]

/-- **Universal Crossing-Chords Angle Theorem (`∀ D ≥ 1`):**
Any two crossing diametral chords `dist a b = D`, `dist c d = D` whose four cross-distances lie in
`[1, D]` satisfy `|⟪b - a, d - c⟫| ≤ D ^ 2 - 2 + 1 / (2 * D ^ 2)` (sharp to `θ = 4 arcsin(1/(2D))`). -/
theorem abs_inner_crossing_diam_chords_le {a b c d : Plane} {D : ℝ} (hD : 1 ≤ D)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hac : 1 ≤ dist a c) (hbd : 1 ≤ dist b d)
    (had_lo : 1 ≤ dist a d) (hbc_lo : 1 ≤ dist b c)
    (hac_hi : dist a c ≤ D) (hbd_hi : dist b d ≤ D)
    (had_hi : dist a d ≤ D) (hbc_hi : dist b c ≤ D)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (hcross : (1 - t₁) • a + t₁ • b = (1 - t₂) • c + t₂ • d) :
    |inner ℝ (b - a) (d - c)| ≤ D ^ 2 - 2 + 1 / (2 * D ^ 2) := by
  rw [abs_le]
  refine ⟨?_, inner_crossing_diam_chords_le hD hab hcd hac hbd had_hi hbc_hi ht₁0 ht₁1 ht₂0 ht₂1 hcross⟩
  have hswap := inner_crossing_diam_chords_le hD hab (by rwa [dist_comm]) had_lo hbc_lo hac_hi hbd_hi
    ht₁0 ht₁1 (by linarith : 0 ≤ 1 - t₂) (by linarith : 1 - t₂ ≤ 1)
    (by rw [hcross]; module)
  have hneg : inner ℝ (b - a) (c - d) = -inner ℝ (b - a) (d - c) := by
    rw [show c - d = -(d - c) by abel, inner_neg_right]
  linarith

/-! ### 7. Exact Telescoping Lens-Jensen Chain Bound & `m = 8` Step-1/2 Filter -/

/-- Unit direction vector `(cos θ, sin θ)` in `Plane`. -/
noncomputable def uDir (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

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

private lemma norm_uDir_sub {a b : ℝ} (hab : a ≤ b) (hpi : b - a ≤ 2 * Real.pi) :
    ‖uDir a - uDir b‖ = 2 * Real.sin ((b - a) / 2) := by
  have hsq : ‖uDir a - uDir b‖ ^ 2 = (2 * Real.sin ((b - a) / 2)) ^ 2 := by
    rw [norm_sq_plane]
    simp only [uDir, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcos_sub := Real.cos_sub b a
    have hsc1 := Real.sin_sq_add_cos_sq a
    have hsc2 := Real.sin_sq_add_cos_sq b
    have hhalf := Real.cos_two_mul' ((b - a) / 2)
    have hsc3 := Real.sin_sq_add_cos_sq ((b - a) / 2)
    have harg : 2 * ((b - a) / 2) = b - a := by ring
    rw [harg] at hhalf
    nlinarith only [hcos_sub, hsc1, hsc2, hhalf, hsc3]
  have hsin_nn : 0 ≤ Real.sin ((b - a) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith only [hsq, norm_nonneg (uDir a - uDir b), hsin_nn]

/-- Helper: Jensen's inequality for `sin (g / 2)` over a list of `M` non-negative angles summing to
`S ≤ 2 π` padded up to `N ≥ M` slots. -/
private lemma sum_sin_half_le_jensen {M N : ℕ} (hMN : M ≤ N) (hN : 0 < N)
    (g : Fin M → ℝ) (hg0 : ∀ r, 0 ≤ g r) (hg_pi : ∀ r, g r ≤ 2 * Real.pi)
    (hsum : ∑ r : Fin M, g r = 2 * Real.pi / 3) :
    ∑ r : Fin M, Real.sin (g r / 2) ≤ (N : ℝ) * Real.sin (Real.pi / (3 * (N : ℝ))) := by
  let g' : Fin N → ℝ := fun r => if h : r.1 < M then g ⟨r.1, h⟩ / 2 else 0
  have hsum_eq : ∑ r : Fin N, g' r = Real.pi / 3 := by
    have hsplit : ∑ r : Fin N, g' r = ∑ r : Fin M, (g r / 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hMN)))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [g', Fin.castLEEmb_apply, Fin.val_castLE, r.2, ↓reduceDIte]
      · intro r _ hr
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Fin.ext_iff,
          Fin.val_castLE, not_exists] at hr
        have hge : ¬ (r.1 < M) := fun hlt => hr ⟨r.1, hlt⟩ rfl
        simp only [g', hge, ↓reduceDIte]
    rw [hsplit, ← Finset.sum_div, hsum]; ring
  have hsin_eq : ∑ r : Fin N, Real.sin (g' r) = ∑ r : Fin M, Real.sin (g r / 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hMN)))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [g', Fin.castLEEmb_apply, Fin.val_castLE, r.2, ↓reduceDIte]
    · intro r _ hr
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Fin.ext_iff,
        Fin.val_castLE, not_exists] at hr
      have hge : ¬ (r.1 < M) := fun hlt => hr ⟨r.1, hlt⟩ rfl
      simp only [g', hge, ↓reduceDIte, Real.sin_zero]
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hj := concaveOn_sin_Icc.le_map_sum
    (t := (Finset.univ : Finset (Fin N)))
    (w := fun _ => (1 : ℝ) / (N : ℝ))
    (p := g')
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hNR_pos.ne'])
    (fun r _ => by
      dsimp [g']; split_ifs with h
      · exact ⟨by linarith [hg0 ⟨r.1, h⟩], by linarith [hg_pi ⟨r.1, h⟩]⟩
      · exact ⟨le_rfl, Real.pi_pos.le⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsin_eq, hsum_eq] at hj
  have harg : (1 : ℝ) / (N : ℝ) * (Real.pi / 3) = Real.pi / (3 * (N : ℝ)) := by ring
  rw [harg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hNR_pos.le
  rw [← mul_assoc, mul_one_div_cancel hNR_pos.ne', one_mul] at hmul
  exact hmul

/-- **Exact Telescoping Lens-Jensen Chain Bound:**
Let `w : Fin (k + 1) → Plane` (`1 ≤ k`) be a counterclockwise convex chain in the upper Reuleaux
lens `B((0, 0), D) ∩ B((D, 0), D)` from `w 0 = (D, 0)` to `w (Fin.last k) = (0, 0)` with monotone
edge-direction angles `α : Fin k → ℝ` in `[π / 2, 3 π / 2]`. Then
`∑ j : Fin k, dist (w j.castSucc) (w j.succ) ≤ 2 * (k + 2) * D * Real.sin (Real.pi / (3 * (k + 2)))`. -/
theorem lens_chain_perim_le {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 < D)
    (w : Fin (k + 1) → Plane)
    (hw0 : w 0 = !₂[D, 0])
    (hwk : w (Fin.last k) = !₂[0, 0])
    (hball0 : ∀ i : Fin (k + 1), dist (w i) !₂[0, 0] ≤ D)
    (hballD : ∀ i : Fin (k + 1), dist (w i) !₂[D, 0] ≤ D)
    (α : Fin k → ℝ)
    (hα_mono : Monotone α)
    (hα_lo : ∀ j : Fin k, Real.pi / 2 ≤ α j)
    (hα_hi : ∀ j : Fin k, α j ≤ 3 * Real.pi / 2)
    (hdir : ∀ j : Fin k,
      w j.succ - w j.castSucc = dist (w j.castSucc) (w j.succ) • uDir (α j)) :
    ∑ j : Fin k, dist (w j.castSucc) (w j.succ) ≤
      2 * ((k + 2 : ℕ) : ℝ) * D * Real.sin (Real.pi / (3 * ((k + 2 : ℕ) : ℝ))) := by
  classical
  set aL : ℝ := 5 * Real.pi / 6
  set aR : ℝ := 7 * Real.pi / 6
  -- Split indices into right (`α j < 5π/6`), middle (`5π/6 ≤ α j ≤ 7π/6`), left (`7π/6 < α j`).
  set s : ℕ := (Finset.univ.filter (fun j : Fin k => α j < aL)).card
  set t : ℕ := (Finset.univ.filter (fun j : Fin k => α j ≤ aR)).card
  have hs_le_t : s ≤ t := Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp [aL, aR] at *; linarith [Real.pi_pos]
  have ht_le_k : t ≤ k := by
    have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin k => α j ≤ aR))
    simpa using this
  -- Monotonicity gives exact prefix characterization of `s` and `t`.
  have hlt_aL_iff : ∀ j : Fin k, α j < aL ↔ j.1 < s := by
    have hprefix : ∀ j₁ j₂ : Fin k, j₁.1 ≤ j₂.1 → α j₂ < aL → α j₁ < aL :=
      fun j₁ j₂ hle h2 => lt_of_le_of_lt (hα_mono hle) h2
    -- Every downward-closed subset `S` of `Fin k` equals `{j | j.1 < S.card}`.
    let S := Finset.univ.filter (fun j : Fin k => α j < aL)
    have hSeq : S = Finset.univ.filter (fun j : Fin k => j.1 < s) := by
      by_contra hne
      have hcard_eq : S.card = (Finset.univ.filter (fun j : Fin k => j.1 < s)).card := by
        have hc : (Finset.univ.filter (fun j : Fin k => j.1 < s)).card = s := by
          have : (Finset.univ.filter (fun j : Fin k => j.1 < s)).image Fin.val = Finset.range s := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        exact hc.symm
      have hnot_sub : ¬ (S ⊆ Finset.univ.filter (fun j : Fin k => j.1 < s)) := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
      obtain ⟨j₀, hj₀S, hj₀not⟩ := Finset.not_subset.1 hnot_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀not
      have hαj₀ : α j₀ < aL := (Finset.mem_filter.1 hj₀S).2
      have hsub_all : Finset.univ.filter (fun j : Fin k => j.1 ≤ j₀.1) ⊆ S := fun j hj => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hprefix j j₀ hj hαj₀
      have hcard_ge : j₀.1 + 1 ≤ S.card := by
        have h1 := Finset.card_le_card hsub_all
        have h2 : (Finset.univ.filter (fun j : Fin k => j.1 ≤ j₀.1)).card = j₀.1 + 1 := by
          have : (Finset.univ.filter (fun j : Fin k => j.1 ≤ j₀.1)).image Fin.val = Finset.range (j₀.1 + 1) := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, hx⟩ => by omega, fun hx => ⟨⟨x, by have := j₀.2; omega⟩, by simp; omega, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        omega
      have hs_eq : s = S.card := rfl
      omega
    intro j
    have := Finset.ext_iff.1 hSeq j
    simpa [S] using this
  have hle_aR_iff : ∀ j : Fin k, α j ≤ aR ↔ j.1 < t := by
    let T := Finset.univ.filter (fun j : Fin k => α j ≤ aR)
    have hTeq : T = Finset.univ.filter (fun j : Fin k => j.1 < t) := by
      by_contra hne
      have hcard_eq : T.card = (Finset.univ.filter (fun j : Fin k => j.1 < t)).card := by
        have hc : (Finset.univ.filter (fun j : Fin k => j.1 < t)).card = t := by
          have : (Finset.univ.filter (fun j : Fin k => j.1 < t)).image Fin.val = Finset.range t := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        exact hc.symm
      have hnot_sub : ¬ (T ⊆ Finset.univ.filter (fun j : Fin k => j.1 < t)) := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
      obtain ⟨j₀, hj₀T, hj₀not⟩ := Finset.not_subset.1 hnot_sub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀not
      have hαj₀ : α j₀ ≤ aR := (Finset.mem_filter.1 hj₀T).2
      have hsub_all : Finset.univ.filter (fun j : Fin k => j.1 ≤ j₀.1) ⊆ T := fun j hj => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hα_mono hj).trans hαj₀
      have hcard_ge : j₀.1 + 1 ≤ T.card := by
        have h1 := Finset.card_le_card hsub_all
        have h2 : (Finset.univ.filter (fun j : Fin k => j.1 ≤ j₀.1)).card = j₀.1 + 1 := by
          have : (Finset.univ.filter (fun j : Fin k => j.1 ≤ j₀.1)).image Fin.val = Finset.range (j₀.1 + 1) := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, hx⟩ => by omega, fun hx => ⟨⟨x, by have := j₀.2; omega⟩, by simp; omega, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        omega
      have ht_eq : t = T.card := rfl
      omega
    intro j
    have := Finset.ext_iff.1 hTeq j
    simpa [T] using this
  -- Rewrite each edge length as `⟪w(j+1) - w(j), uDir (α j)⟫`.
  have hlen_eq : ∀ j : Fin k, dist (w j.castSucc) (w j.succ) =
      inner ℝ (w j.succ - w j.castSucc) (uDir (α j)) := fun j => by
    have hu1 : ‖uDir (α j)‖ = 1 := by
      have hsq : ‖uDir (α j)‖ ^ 2 = 1 := by
        rw [norm_sq_plane]; simp only [uDir, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [Real.sin_sq_add_cos_sq (α j)]
      nlinarith only [hsq, norm_nonneg (uDir (α j))]
    rw [hdir j, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1]; ring
  -- Split `∑ j : Fin k` into Right (`j < s`), Middle (`s ≤ j < t`), Left (`t ≤ j < k`).
  let Rset := Finset.univ.filter (fun j : Fin k => j.1 < s)
  let Mset := Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < t)
  let Lset := Finset.univ.filter (fun j : Fin k => t ≤ j.1)
  have hsplit_all : ∑ j : Fin k, dist (w j.castSucc) (w j.succ) =
      (∑ j ∈ Rset, dist (w j.castSucc) (w j.succ)) +
      (∑ j ∈ Mset, dist (w j.castSucc) (w j.succ)) +
      (∑ j ∈ Lset, dist (w j.castSucc) (w j.succ)) := by
    have hdisj1 : Disjoint Rset Mset := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hdisj2 : Disjoint (Rset ∪ Mset) Lset := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega,
             Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega⟩
    have hunion : (Rset ∪ Mset) ∪ Lset = Finset.univ := by
      ext j; simp only [Rset, Mset, Lset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Build right angle nodes `ρ : Fin (s + 2) → ℝ` (`[π/2, α₀, ..., α_{s-1}, 5π/6]`)
  -- and left angle nodes `λ_ang : Fin (k - t + 2) → ℝ` (`[7π/6, α_t, ..., α_{k-1}, 3π/2]`).
  let ρ : Fin (s + 2) → ℝ := fun r =>
    if h0 : r.1 = 0 then Real.pi / 2
    else if h1 : r.1 ≤ s then α ⟨r.1 - 1, by omega⟩
    else aL
  let la : Fin (k - t + 2) → ℝ := fun r =>
    if h0 : r.1 = 0 then aR
    else if h1 : r.1 ≤ k - t then α ⟨t + r.1 - 1, by omega⟩
    else 3 * Real.pi / 2
  have hρ_mono : Monotone ρ := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    simp only [ρ]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
    all_goals try exact le_rfl
    all_goals try omega
    · exact hα_lo _
    · dsimp [aL]; linarith [Real.pi_pos]
    · exact hα_mono (Fin.mk_le_mk.2 (by omega))
    · exact ((hlt_aL_iff _).2 (by simp; omega)).le
  have hla_mono : Monotone la := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    simp only [la]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
    all_goals try exact le_rfl
    all_goals try omega
    · have hnot : ¬ (α ⟨t + b.1 - 1, by omega⟩ ≤ aR) := fun h => by
        have := (hle_aR_iff ⟨t + b.1 - 1, by omega⟩).1 h; simp at this; omega
      linarith
    · dsimp [aR]; linarith [Real.pi_pos]
    · exact hα_mono (Fin.mk_le_mk.2 (by omega))
    · exact hα_hi _
  -- Right telescoping identity: `∑_{j < s} dist = ⟨w s, uDir aL⟩ + ∑_{r : Fin (s+1)} ⟨w r, uDir (ρ r) - uDir (ρ (r+1))⟩`.
  have hRight : ∑ j ∈ Rset, dist (w j.castSucc) (w j.succ) =
      inner ℝ (w ⟨s, by omega⟩) (uDir aL) +
      ∑ r : Fin (s + 1), inner ℝ (w ⟨r.1, by omega⟩) (uDir (ρ r.castSucc) - uDir (ρ r.succ)) := by
    -- General induction on `m ≤ s`:
    have htele : ∀ m : ℕ, (hm : m ≤ s) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin (s + 1) => r.1 < m + 1),
          inner ℝ (w ⟨r.1, by omega⟩) (uDir (ρ r.castSucc) - uDir (ρ r.succ)) =
        inner ℝ (w 0) (uDir (ρ 0)) -
        inner ℝ (w ⟨m, by omega⟩) (uDir (ρ ⟨m + 1, by omega⟩)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m),
          inner ℝ (w j.succ - w j.castSucc) (uDir (α j)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hf1 : Finset.univ.filter (fun r : Fin (s + 1) => r.1 < 1) = {0} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_zero]; omega
        have hf2 : Finset.univ.filter (fun j : Fin k => j.1 < 0) = ∅ := by
          ext j; simp
        rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, add_zero, inner_sub_right]
        rfl
      | succ m ih =>
        intro hm
        have hf1 : Finset.univ.filter (fun r : Fin (s + 1) => r.1 < m + 2) =
            insert ⟨m + 1, by omega⟩ (Finset.univ.filter (fun r : Fin (s + 1) => r.1 < m + 1)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hf2 : Finset.univ.filter (fun j : Fin k => j.1 < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin k => j.1 < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot1 : (⟨m + 1, by omega⟩ : Fin (s + 1)) ∉
            Finset.univ.filter (fun r : Fin (s + 1) => r.1 < m + 1) := by simp
        have hnot2 : (⟨m, by omega⟩ : Fin k) ∉
            Finset.univ.filter (fun j : Fin k => j.1 < m) := by simp
        rw [hf1, hf2, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih (by omega)]
        have hρ_mid : ρ ⟨m + 1, by omega⟩ = α ⟨m, by omega⟩ := by
          simp only [ρ, show ¬ (m + 1 = 0) by omega, show m + 1 ≤ s by omega, ↓reduceDIte]
          congr 1
        have hc1 : (⟨m + 1, by omega⟩ : Fin (s + 1)).castSucc = ⟨m + 1, by omega⟩ := rfl
        have hc2 : (⟨m + 1, by omega⟩ : Fin (s + 1)).succ = ⟨m + 2, by omega⟩ := rfl
        have hw1 : (⟨m, by omega⟩ : Fin k).castSucc = ⟨m, by omega⟩ := rfl
        have hw2 : (⟨m, by omega⟩ : Fin k).succ = ⟨m + 1, by omega⟩ := rfl
        rw [hc1, hc2, hw1, hw2, hρ_mid, inner_sub_right, inner_sub_left]; ring
    have hall : Finset.univ.filter (fun r : Fin (s + 1) => r.1 < s + 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.2
    have h0eq := htele s le_rfl
    rw [hall] at h0eq
    have hρ0 : inner ℝ (w 0) (uDir (ρ 0)) = 0 := by
      have hρ0' : ρ 0 = Real.pi / 2 := by simp [ρ]
      rw [hρ0', hw0, inner_plane_eq]
      simp only [uDir, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two]; ring
    have hρL : ρ ⟨s + 1, by omega⟩ = aL := by
      simp only [ρ, show ¬ (s + 1 = 0) by omega, show ¬ (s + 1 ≤ s) by omega, ↓reduceDIte]
    rw [hρ0, hρL] at h0eq
    have hRlen : ∑ j ∈ Rset, dist (w j.castSucc) (w j.succ) =
        ∑ j ∈ Rset, inner ℝ (w j.succ - w j.castSucc) (uDir (α j)) :=
      Finset.sum_congr rfl fun j _ => hlen_eq j
    rw [hRlen]; linarith
  -- Left telescoping identity (shifted by `w 0 = (D, 0)`):
  have hLeft : ∑ j ∈ Lset, dist (w j.castSucc) (w j.succ) =
      -inner ℝ (w ⟨t, by omega⟩ - w 0) (uDir aR) +
      ∑ r : Fin (k - t + 1),
        inner ℝ (w ⟨t + r.1, by omega⟩ - w 0) (uDir (la r.castSucc) - uDir (la r.succ)) := by
    have htele : ∀ m : ℕ, (hm : m ≤ k - t) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < m + 1),
          inner ℝ (w ⟨t + r.1, by omega⟩ - w 0) (uDir (la r.castSucc) - uDir (la r.succ)) =
        inner ℝ (w ⟨t, by omega⟩ - w 0) (uDir (la 0)) -
        inner ℝ (w ⟨t + m, by omega⟩ - w 0) (uDir (la ⟨m + 1, by omega⟩)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => t ≤ j.1 ∧ j.1 < t + m),
          inner ℝ (w j.succ - w j.castSucc) (uDir (α j)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hf1 : Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < 1) = {0} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_zero]; omega
        have hf2 : Finset.univ.filter (fun j : Fin k => t ≤ j.1 ∧ j.1 < t + 0) = ∅ := by
          ext j; simp
        rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, add_zero, inner_sub_right]
        rfl
      | succ m ih =>
        intro hm
        have hf1 : Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < m + 2) =
            insert ⟨m + 1, by omega⟩ (Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < m + 1)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hf2 : Finset.univ.filter (fun j : Fin k => t ≤ j.1 ∧ j.1 < t + (m + 1)) =
            insert ⟨t + m, by omega⟩ (Finset.univ.filter (fun j : Fin k => t ≤ j.1 ∧ j.1 < t + m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot1 : (⟨m + 1, by omega⟩ : Fin (k - t + 1)) ∉
            Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < m + 1) := by simp
        have hnot2 : (⟨t + m, by omega⟩ : Fin k) ∉
            Finset.univ.filter (fun j : Fin k => t ≤ j.1 ∧ j.1 < t + m) := by simp
        rw [hf1, hf2, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih (by omega)]
        have hla_mid : la ⟨m + 1, by omega⟩ = α ⟨t + m, by omega⟩ := by
          simp only [la, show ¬ (m + 1 = 0) by omega, show m + 1 ≤ k - t by omega, ↓reduceDIte]
          congr 1
        have hc1 : (⟨m + 1, by omega⟩ : Fin (k - t + 1)).castSucc = ⟨m + 1, by omega⟩ := rfl
        have hc2 : (⟨m + 1, by omega⟩ : Fin (k - t + 1)).succ = ⟨m + 2, by omega⟩ := rfl
        have hw1 : (⟨t + m, by omega⟩ : Fin k).castSucc = ⟨t + m, by omega⟩ := rfl
        have hw2 : (⟨t + m, by omega⟩ : Fin k).succ = ⟨t + (m + 1), by omega⟩ := Fin.ext (by simp; omega)
        have hsub : w ⟨t + (m + 1), by omega⟩ - w ⟨t + m, by omega⟩ =
            (w ⟨t + (m + 1), by omega⟩ - w 0) - (w ⟨t + m, by omega⟩ - w 0) := by abel
        have hstep_in : inner ℝ (w ⟨t + (m + 1), by omega⟩ - w ⟨t + m, by omega⟩) (uDir (α ⟨t + m, by omega⟩)) =
            inner ℝ (w ⟨t + (m + 1), by omega⟩ - w 0) (uDir (α ⟨t + m, by omega⟩)) -
            inner ℝ (w ⟨t + m, by omega⟩ - w 0) (uDir (α ⟨t + m, by omega⟩)) := by
          rw [hsub, inner_sub_left]
        rw [hc1, hc2, hw1, hw2, hla_mid, hstep_in, inner_sub_right]; ring
    have hall : Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < k - t + 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.2
    have hLset : Finset.univ.filter (fun j : Fin k => t ≤ j.1 ∧ j.1 < t + (k - t)) = Lset := by
      ext j; simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
    have h0eq := htele (k - t) le_rfl
    rw [hall, hLset] at h0eq
    have hla0 : la 0 = aR := by simp [la]
    have hlaL : la ⟨k - t + 1, by omega⟩ = 3 * Real.pi / 2 := by
      simp only [la, show ¬ (k - t + 1 = 0) by omega, show ¬ (k - t + 1 ≤ k - t) by omega, ↓reduceDIte]
    have hlast_eq : (⟨t + (k - t), by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
    have hlast_inner : inner ℝ (w ⟨t + (k - t), by omega⟩ - w 0) (uDir (3 * Real.pi / 2)) = 0 := by
      rw [hlast_eq, hwk, hw0, inner_plane_eq]
      simp only [uDir, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rw [hcos]; ring
    rw [hla0, hlaL, hlast_inner] at h0eq
    have hLlen : ∑ j ∈ Lset, dist (w j.castSucc) (w j.succ) =
        ∑ j ∈ Lset, inner ℝ (w j.succ - w j.castSucc) (uDir (α j)) :=
      Finset.sum_congr rfl fun j _ => hlen_eq j
    rw [hLlen]; linarith
  -- Middle excess cancellation: `⟪w s, uDir(5π/6)⟫ - ⟪w t - w 0, uDir(7π/6)⟫ + ∑_{s ≤ j < t} dist ≤ 0`!
  have hMid_le : inner ℝ (w ⟨s, by omega⟩) (uDir aL) -
      inner ℝ (w ⟨t, by omega⟩ - w 0) (uDir aR) +
      ∑ j ∈ Mset, dist (w j.castSucc) (w j.succ) ≤ 0 := by
    have hcos56 : Real.cos aL = -(Real.sqrt 3 / 2) := by
      dsimp [aL]; rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_six]
    have hsin56 : Real.sin aL = 1 / 2 := by
      dsimp [aL]; rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_six]
    have hcos76 : Real.cos aR = -(Real.sqrt 3 / 2) := by
      dsimp [aR]; rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_six]
    have hsin76 : Real.sin aR = -(1 / 2) := by
      dsimp [aR]; rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_six]
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    -- Tangent inequalities at apex `(D/2, √3 D/2)` from `‖w s‖ ≤ D` and `‖w t - (D,0)‖ ≤ D`:
    have htan_s : (1 / 2) * (w ⟨s, by omega⟩ 0) + (Real.sqrt 3 / 2) * (w ⟨s, by omega⟩ 1) ≤ D := by
      have hcs := real_inner_le_norm (w ⟨s, by omega⟩) !₂[1 / 2, Real.sqrt 3 / 2]
      have hn1 : ‖w ⟨s, by omega⟩‖ ≤ D := by
        have := hball0 ⟨s, by omega⟩; rw [dist_eq_norm] at this
        simpa [show w ⟨s, by omega⟩ - !₂[0, 0] = w ⟨s, by omega⟩ by apply plane_ext <;> simp] using this
      have hn2 : ‖(!₂[1 / 2, Real.sqrt 3 / 2] : Plane)‖ = 1 := by
        have hsq : ‖(!₂[1 / 2, Real.sqrt 3 / 2] : Plane)‖ ^ 2 = 1 := by
          rw [norm_sq_plane]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith only [hrt3_sq]
        nlinarith only [hsq, norm_nonneg (!₂[1 / 2, Real.sqrt 3 / 2] : Plane)]
      rw [hn2, mul_one, inner_plane_eq] at hcs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
      linarith
    have htan_t : -(1 / 2) * (w ⟨t, by omega⟩ 0 - D) + (Real.sqrt 3 / 2) * (w ⟨t, by omega⟩ 1) ≤ D := by
      have hcs := real_inner_le_norm (w ⟨t, by omega⟩ - !₂[D, 0]) !₂[-(1 / 2), Real.sqrt 3 / 2]
      have hn1 : ‖w ⟨t, by omega⟩ - !₂[D, 0]‖ ≤ D := by rw [← dist_eq_norm]; exact hballD ⟨t, by omega⟩
      have hn2 : ‖(!₂[-(1 / 2), Real.sqrt 3 / 2] : Plane)‖ = 1 := by
        have hsq : ‖(!₂[-(1 / 2), Real.sqrt 3 / 2] : Plane)‖ ^ 2 = 1 := by
          rw [norm_sq_plane]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith only [hrt3_sq]
        nlinarith only [hsq, norm_nonneg (!₂[-(1 / 2), Real.sqrt 3 / 2] : Plane)]
      rw [hn2, mul_one, inner_plane_eq] at hcs
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hcs
      linarith
    -- Every middle segment `j ∈ Mset` has `α j ∈ [5π/6, 7π/6]`, so `cos (α j) ≤ -√3/2`,
    -- giving `dist (w j) (w (j+1)) ≤ (2 / √3) * (w j 0 - w (j+1) 0)`.
    have hmid_seg : ∀ j ∈ Mset,
        dist (w j.castSucc) (w j.succ) ≤ (2 / Real.sqrt 3) * (w j.castSucc 0 - w j.succ 0) := by
      intro j hj
      have hj_s : s ≤ j.1 := (Finset.mem_filter.1 hj).2.1
      have hj_t : j.1 < t := (Finset.mem_filter.1 hj).2.2
      have hge_aL : aL ≤ α j := by
        by_contra hlt; push Not at hlt
        have := (hlt_aL_iff j).1 hlt; omega
      have hle_aR : α j ≤ aR := (hle_aR_iff j).2 hj_t
      have hcos_le : Real.cos (α j) ≤ -(Real.sqrt 3 / 2) := by
        by_cases hpi : α j ≤ Real.pi
        · have hdec := Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [aL]; linarith [Real.pi_pos]) hpi hge_aL
          rwa [hcos56] at hdec
        · push Not at hpi
          have h1 : Real.cos (2 * Real.pi - α j) = Real.cos (α j) := by
            rw [Real.cos_two_pi_sub]
          have h2 : aL ≤ 2 * Real.pi - α j := by dsimp [aL, aR] at *; linarith
          have h3 : 2 * Real.pi - α j ≤ Real.pi := by linarith
          have hdec := Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [aL]; linarith [Real.pi_pos]) h3 h2
          rw [h1, hcos56] at hdec; exact hdec
      have hdx : w j.succ 0 - w j.castSucc 0 = dist (w j.castSucc) (w j.succ) * Real.cos (α j) := by
        have h := congrArg (fun z : Plane => z 0) (hdir j)
        simpa [uDir, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] using h
      have hmul : (Real.sqrt 3 / 2) * dist (w j.castSucc) (w j.succ) ≤ w j.castSucc 0 - w j.succ 0 := by
        nlinarith only [hdx, hcos_le, dist_nonneg (x := w j.castSucc) (y := w j.succ)]
      have hdiv : (2 / Real.sqrt 3) * ((Real.sqrt 3 / 2) * dist (w j.castSucc) (w j.succ)) =
          dist (w j.castSucc) (w j.succ) := by field_simp [hrt3_pos.ne']
      nlinarith only [hmul, hdiv, show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]
    have hsum_dx : ∑ j ∈ Mset, (w j.castSucc 0 - w j.succ 0) =
        w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0 := by
      have htele_x : ∀ m : ℕ, (hm : s + m ≤ k) →
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < s + m),
            (w j.castSucc 0 - w j.succ 0) = w ⟨s, by omega⟩ 0 - w ⟨s + m, by omega⟩ 0 := by
        intro m
        induction m with
        | zero =>
          intro _
          have hf : Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < s + 0) = ∅ := by
            ext j; simp
          rw [hf, Finset.sum_empty]
          have h0 : (⟨s + 0, by omega⟩ : Fin (k + 1)) = ⟨s, by omega⟩ := Fin.ext (by simp)
          rw [h0, sub_self]
        | succ m ih =>
          intro hm
          have hf : Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < s + (m + 1)) =
              insert ⟨s + m, by omega⟩ (Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < s + m)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨s + m, by omega⟩ : Fin k) ∉
              Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < s + m) := by simp
          rw [hf, Finset.sum_insert hnot, ih (by omega)]
          have hc1 : (⟨s + m, by omega⟩ : Fin k).castSucc = ⟨s + m, by omega⟩ := rfl
          have hc2 : (⟨s + m, by omega⟩ : Fin k).succ = ⟨s + (m + 1), by omega⟩ := Fin.ext (by simp; omega)
          rw [hc1, hc2]; ring
      have hM : Mset = Finset.univ.filter (fun j : Fin k => s ≤ j.1 ∧ j.1 < s + (t - s)) := by
        ext j; simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hst : (⟨s + (t - s), by omega⟩ : Fin (k + 1)) = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
      rw [hM, htele_x (t - s) (by omega), hst]
    have hMsum_le : ∑ j ∈ Mset, dist (w j.castSucc) (w j.succ) ≤
        (2 / Real.sqrt 3) * (w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0) := by
      calc ∑ j ∈ Mset, dist (w j.castSucc) (w j.succ)
          ≤ ∑ j ∈ Mset, (2 / Real.sqrt 3) * (w j.castSucc 0 - w j.succ 0) :=
            Finset.sum_le_sum hmid_seg
        _ = (2 / Real.sqrt 3) * ∑ j ∈ Mset, (w j.castSucc 0 - w j.succ 0) := by rw [← Finset.mul_sum]
        _ = (2 / Real.sqrt 3) * (w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0) := by rw [hsum_dx]
    have hws_inner : inner ℝ (w ⟨s, by omega⟩) (uDir aL) =
        -(Real.sqrt 3 / 2) * w ⟨s, by omega⟩ 0 + (1 / 2) * w ⟨s, by omega⟩ 1 := by
      rw [inner_plane_eq]; simp only [uDir, Matrix.cons_val_zero, Matrix.cons_val_one, hcos56, hsin56]; ring
    have hwt_inner : inner ℝ (w ⟨t, by omega⟩ - w 0) (uDir aR) =
        -(Real.sqrt 3 / 2) * (w ⟨t, by omega⟩ 0 - D) - (1 / 2) * w ⟨t, by omega⟩ 1 := by
      rw [inner_plane_eq, hw0]
      simp only [uDir, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hcos76, hsin76]; ring
    rw [hws_inner, hwt_inner]
    -- Exact algebraic cancellation multiplied by `√3`:
    have hcancel : Real.sqrt 3 * (-(Real.sqrt 3 / 2) * w ⟨s, by omega⟩ 0 + (1 / 2) * w ⟨s, by omega⟩ 1 -
        (-(Real.sqrt 3 / 2) * (w ⟨t, by omega⟩ 0 - D) - (1 / 2) * w ⟨t, by omega⟩ 1) +
        (2 / Real.sqrt 3) * (w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0)) =
        ((1 / 2) * w ⟨s, by omega⟩ 0 + (Real.sqrt 3 / 2) * w ⟨s, by omega⟩ 1 - D) +
        (-(1 / 2) * (w ⟨t, by omega⟩ 0 - D) + (Real.sqrt 3 / 2) * w ⟨t, by omega⟩ 1 - D) := by
      field_simp [hrt3_pos.ne']
      linear_combination -(w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0 + D) * hrt3_sq
    have hprod_le : Real.sqrt 3 * (-(Real.sqrt 3 / 2) * w ⟨s, by omega⟩ 0 + (1 / 2) * w ⟨s, by omega⟩ 1 -
        (-(Real.sqrt 3 / 2) * (w ⟨t, by omega⟩ 0 - D) - (1 / 2) * w ⟨t, by omega⟩ 1) +
        (2 / Real.sqrt 3) * (w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0)) ≤ 0 := by
      rw [hcancel]; linarith [htan_s, htan_t]
    have hbound_zero : -(Real.sqrt 3 / 2) * w ⟨s, by omega⟩ 0 + (1 / 2) * w ⟨s, by omega⟩ 1 -
        (-(Real.sqrt 3 / 2) * (w ⟨t, by omega⟩ 0 - D) - (1 / 2) * w ⟨t, by omega⟩ 1) +
        (2 / Real.sqrt 3) * (w ⟨s, by omega⟩ 0 - w ⟨t, by omega⟩ 0) ≤ 0 := by
      nlinarith only [hprod_le, hrt3_pos]
    linarith
  -- Cauchy–Schwarz on each of the `(s + 1) + (k - t + 1)` gaps:
  have hCS_R : ∑ r : Fin (s + 1),
        inner ℝ (w ⟨r.1, by omega⟩) (uDir (ρ r.castSucc) - uDir (ρ r.succ)) ≤
      2 * D * ∑ r : Fin (s + 1), Real.sin ((ρ r.succ - ρ r.castSucc) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 := real_inner_le_norm (w ⟨r.1, by omega⟩) (uDir (ρ r.castSucc) - uDir (ρ r.succ))
    have h2 : ‖w ⟨r.1, by omega⟩‖ ≤ D := by
      have := hball0 ⟨r.1, by omega⟩; rw [dist_eq_norm] at this
      simpa [show w ⟨r.1, by omega⟩ - !₂[0, 0] = w ⟨r.1, by omega⟩ by apply plane_ext <;> simp] using this
    have hg0 : ρ r.castSucc ≤ ρ r.succ := hρ_mono (Fin.castSucc_lt_succ (i := r)).le
    have hg_pi : ρ r.succ - ρ r.castSucc ≤ 2 * Real.pi := by
      have hlo : Real.pi / 2 ≤ ρ r.castSucc := by rw [show Real.pi / 2 = ρ 0 by simp [ρ]]; exact hρ_mono (Fin.zero_le _)
      have hhi : ρ r.succ ≤ aL := by
        rw [show aL = ρ ⟨s + 1, by omega⟩ by simp [ρ]]
        exact hρ_mono (Fin.mk_le_mk.2 (by have := r.2; omega))
      dsimp [aL] at hhi; linarith [Real.pi_pos]
    have h3 := norm_uDir_sub hg0 hg_pi
    have hsin0 : 0 ≤ Real.sin ((ρ r.succ - ρ r.castSucc) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [h3] at h1; nlinarith only [h1, h2, hsin0]
  have hCS_L : ∑ r : Fin (k - t + 1),
        inner ℝ (w ⟨t + r.1, by omega⟩ - w 0) (uDir (la r.castSucc) - uDir (la r.succ)) ≤
      2 * D * ∑ r : Fin (k - t + 1), Real.sin ((la r.succ - la r.castSucc) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 := real_inner_le_norm (w ⟨t + r.1, by omega⟩ - w 0) (uDir (la r.castSucc) - uDir (la r.succ))
    have h2 : ‖w ⟨t + r.1, by omega⟩ - w 0‖ ≤ D := by
      rw [hw0, ← dist_eq_norm]; exact hballD ⟨t + r.1, by omega⟩
    have hg0 : la r.castSucc ≤ la r.succ := hla_mono (Fin.castSucc_lt_succ (i := r)).le
    have hg_pi : la r.succ - la r.castSucc ≤ 2 * Real.pi := by
      have hlo : aR ≤ la r.castSucc := by rw [show aR = la 0 by simp [la]]; exact hla_mono (Fin.zero_le _)
      have hhi : la r.succ ≤ 3 * Real.pi / 2 := by
        rw [show 3 * Real.pi / 2 = la ⟨k - t + 1, by omega⟩ by simp [la]]
        exact hla_mono (Fin.mk_le_mk.2 (by have := r.2; omega))
      dsimp [aR] at hlo; linarith [Real.pi_pos]
    have h3 := norm_uDir_sub hg0 hg_pi
    have hsin0 : 0 ≤ Real.sin ((la r.succ - la r.castSucc) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [h3] at h1; nlinarith only [h1, h2, hsin0]
  -- Combine the `M := (s + 1) + (k - t + 1) ≤ k + 2` gaps summing to `2π/3` and apply Jensen!
  set M : ℕ := (s + 1) + (k - t + 1)
  let g : Fin M → ℝ := fun r =>
    if h : r.1 < s + 1 then
      ρ (⟨r.1, h⟩ : Fin (s + 1)).succ - ρ (⟨r.1, h⟩ : Fin (s + 1)).castSucc
    else
      la (⟨r.1 - (s + 1), by omega⟩ : Fin (k - t + 1)).succ -
      la (⟨r.1 - (s + 1), by omega⟩ : Fin (k - t + 1)).castSucc
  have hsum_R : ∑ r : Fin (s + 1), (ρ r.succ - ρ r.castSucc) = Real.pi / 3 := by
    have htele : ∀ n : ℕ, (hn : n ≤ s + 1) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin (s + 1) => r.1 < n), (ρ r.succ - ρ r.castSucc) =
        ρ ⟨n, by omega⟩ - ρ 0 := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hf : Finset.univ.filter (fun r : Fin (s + 1) => r.1 < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun r : Fin (s + 1) => r.1 < n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin (s + 1)) ∉
            Finset.univ.filter (fun r : Fin (s + 1) => r.1 < n) := by simp
        rw [hf, Finset.sum_insert hnot, ih (by omega)]
        have hc1 : (⟨n, by omega⟩ : Fin (s + 1)).castSucc = ⟨n, by omega⟩ := rfl
        have hc2 : (⟨n, by omega⟩ : Fin (s + 1)).succ = ⟨n + 1, by omega⟩ := rfl
        rw [hc1, hc2]; ring
    have hall : Finset.univ.filter (fun r : Fin (s + 1) => r.1 < s + 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.2
    rw [← hall, htele (s + 1) le_rfl]
    have h0 : ρ 0 = Real.pi / 2 := by simp [ρ]
    have hL : ρ ⟨s + 1, by omega⟩ = aL := by
      simp only [ρ, show ¬ (s + 1 = 0) by omega, show ¬ (s + 1 ≤ s) by omega, ↓reduceDIte]
    rw [h0, hL]; dsimp [aL]; ring
  have hsum_L : ∑ r : Fin (k - t + 1), (la r.succ - la r.castSucc) = Real.pi / 3 := by
    have htele : ∀ n : ℕ, (hn : n ≤ k - t + 1) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < n), (la r.succ - la r.castSucc) =
        la ⟨n, by omega⟩ - la 0 := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hf : Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin (k - t + 1)) ∉
            Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < n) := by simp
        rw [hf, Finset.sum_insert hnot, ih (by omega)]
        have hc1 : (⟨n, by omega⟩ : Fin (k - t + 1)).castSucc = ⟨n, by omega⟩ := rfl
        have hc2 : (⟨n, by omega⟩ : Fin (k - t + 1)).succ = ⟨n + 1, by omega⟩ := rfl
        rw [hc1, hc2]; ring
    have hall : Finset.univ.filter (fun r : Fin (k - t + 1) => r.1 < k - t + 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.2
    rw [← hall, htele (k - t + 1) le_rfl]
    have h0 : la 0 = aR := by simp [la]
    have hL : la ⟨k - t + 1, by omega⟩ = 3 * Real.pi / 2 := by
      simp only [la, show ¬ (k - t + 1 = 0) by omega, show ¬ (k - t + 1 ≤ k - t) by omega, ↓reduceDIte]
    rw [h0, hL]; dsimp [aR]; ring
  have hsplit_g : ∀ f : ℝ → ℝ, ∑ r : Fin M, f (g r) =
      (∑ r : Fin (s + 1), f (ρ r.succ - ρ r.castSucc)) +
      (∑ r : Fin (k - t + 1), f (la r.succ - la r.castSucc)) := by
    intro f
    change ∑ r : Fin ((s + 1) + (k - t + 1)), f (g r) = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [g, Fin.val_castAdd, r.2, ↓reduceDIte]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [g, Fin.val_natAdd, show ¬ (s + 1 + r.1 < s + 1) by omega, ↓reduceDIte]
      have hidx : (⟨s + 1 + r.1 - (s + 1), by omega⟩ : Fin (k - t + 1)) = r := Fin.ext (by simp)
      simp only [hidx]
  have hg_sum : ∑ r : Fin M, g r = 2 * Real.pi / 3 := by
    have h := hsplit_g id; dsimp at h; rw [h, hsum_R, hsum_L]; ring
  have hg0 : ∀ r : Fin M, 0 ≤ g r := fun r => by
    dsimp [g]; split_ifs with h
    · exact sub_nonneg.2 (hρ_mono (Fin.mk_le_mk.2 (by omega)))
    · exact sub_nonneg.2 (hla_mono (Fin.mk_le_mk.2 (by omega)))
  have hg_pi : ∀ r : Fin M, g r ≤ 2 * Real.pi := fun r => by
    dsimp [g]; split_ifs with h
    · have hlo : Real.pi / 2 ≤ ρ ⟨r.1, by omega⟩ := by
        rw [show Real.pi / 2 = ρ 0 by simp [ρ]]; exact hρ_mono (Fin.zero_le _)
      have hhi : ρ ⟨r.1 + 1, by omega⟩ ≤ aL := by
        rw [show aL = ρ ⟨s + 1, by omega⟩ by simp [ρ]]
        exact hρ_mono (Fin.mk_le_mk.2 (by omega))
      change ρ ⟨r.1 + 1, by omega⟩ - ρ ⟨r.1, by omega⟩ ≤ 2 * Real.pi
      dsimp [aL] at hhi; linarith [Real.pi_pos]
    · have hlo : aR ≤ la ⟨r.1 - (s + 1), by omega⟩ := by
        rw [show aR = la 0 by simp [la]]; exact hla_mono (Fin.zero_le _)
      have hhi : la ⟨r.1 - (s + 1) + 1, by omega⟩ ≤ 3 * Real.pi / 2 := by
        rw [show 3 * Real.pi / 2 = la ⟨k - t + 1, by omega⟩ by simp [la]]
        exact hla_mono (Fin.mk_le_mk.2 (by omega))
      change la ⟨r.1 - (s + 1) + 1, by omega⟩ - la ⟨r.1 - (s + 1), by omega⟩ ≤ 2 * Real.pi
      dsimp [aR] at hlo; linarith [Real.pi_pos]
  have hjensen := sum_sin_half_le_jensen (by omega : M ≤ k + 2) (by omega : 0 < k + 2)
    g hg0 hg_pi hg_sum
  have hsin_split := hsplit_g (fun x => Real.sin (x / 2))
  have htotal : ∑ j : Fin k, dist (w j.castSucc) (w j.succ) ≤
      2 * D * ∑ r : Fin M, Real.sin (g r / 2) := by
    rw [hsplit_all, hRight, hLeft, hsin_split]
    linarith [hMid_le, hCS_R, hCS_L]
  have hfinal := mul_le_mul_of_nonneg_left hjensen (by positivity : (0 : ℝ) ≤ 2 * D)
  linarith [htotal, hfinal]

/-- Helper: extracting strictly monotone edge-direction angles in `[π/2, 3π/2]` for a
counterclockwise convex chain `w : Fin (k + 1) → Plane` from `w 0 = (D, 0)` to `w k = (0, 0)`
whose interior vertices lie in the open upper half-plane `{y > 0}` and whose edges support `w 0`
and `w k` on the left (`0 ≤ det2 (edge j) (w 0 - w j)` and `0 ≤ det2 (edge j) (w k - w j)`). -/
lemma exists_lens_chain_angles {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 < D)
    (w : Fin (k + 1) → Plane)
    (hw0 : w 0 = !₂[D, 0])
    (hwk : w (Fin.last k) = !₂[0, 0])
    (hy_pos : ∀ i : Fin (k + 1), 0 < i.1 → i.1 < k → 0 < w i 1)
    (hball0 : ∀ i : Fin (k + 1), dist (w i) !₂[0, 0] ≤ D)
    (hballD : ∀ i : Fin (k + 1), dist (w i) !₂[D, 0] ≤ D)
    (hpos_len : ∀ j : Fin k, 0 < dist (w j.castSucc) (w j.succ))
    (hsup0 : ∀ j : Fin k, 0 ≤ det2 (w j.succ - w j.castSucc) (w 0 - w j.castSucc))
    (hsupk : ∀ j : Fin k, 0 ≤ det2 (w j.succ - w j.castSucc) (w (Fin.last k) - w j.castSucc))
    (hconv : ∀ j : Fin (k - 1),
      0 < det2 (w ⟨j.1 + 1, by omega⟩ - w ⟨j.1, by omega⟩)
               (w ⟨j.1 + 2, by omega⟩ - w ⟨j.1 + 1, by omega⟩)) :
    ∃ α : Fin k → ℝ, Monotone α ∧
      (∀ j, Real.pi / 2 ≤ α j) ∧ (∀ j, α j ≤ 3 * Real.pi / 2) ∧
      (∀ j, w j.succ - w j.castSucc = dist (w j.castSucc) (w j.succ) • uDir (α j)) := by
  let edge : Fin k → Plane := fun j => w j.succ - w j.castSucc
  let len : Fin k → ℝ := fun j => dist (w j.castSucc) (w j.succ)
  have hx_bounds : ∀ i : Fin (k + 1), 0 ≤ w i 0 ∧ w i 0 ≤ D := by
    intro i
    have h1 := hball0 i
    have h2 := hballD i
    have hsq1 : w i 0 ^ 2 + w i 1 ^ 2 ≤ D ^ 2 := by
      have h : dist (w i) !₂[0, 0] ^ 2 ≤ D ^ 2 := by
        nlinarith only [h1, dist_nonneg (x := w i) (y := !₂[0, 0]), hD]
      rw [dist_sq_plane] at h; simpa using h
    have hsq2 : (w i 0 - D) ^ 2 + w i 1 ^ 2 ≤ D ^ 2 := by
      have h : dist (w i) !₂[D, 0] ^ 2 ≤ D ^ 2 := by
        nlinarith only [h2, dist_nonneg (x := w i) (y := !₂[D, 0]), hD]
      rw [dist_sq_plane] at h; simpa using h
    exact ⟨by nlinarith only [hsq2, sq_nonneg (w i 1), hD],
           by nlinarith only [hsq1, sq_nonneg (w i 1), hD]⟩
  -- Every edge moves left (`edge j 0 ≤ 0`).
  have hdx_nonpos : ∀ j : Fin k, edge j 0 ≤ 0 := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j.castSucc = 0 := Fin.ext (by simp [hj0])
      change w j.succ 0 - w j.castSucc 0 ≤ 0
      rw [hj_eq, hw0]; simp only [Matrix.cons_val_zero]
      linarith [(hx_bounds j.succ).2]
    · have hj_pos : 0 < j.castSucc.1 := by simp; omega
      have hj_lt : j.castSucc.1 < k := j.2
      have hy : 0 < w j.castSucc 1 := hy_pos j.castSucc hj_pos hj_lt
      have hxb := hx_bounds j.castSucc
      by_contra hdx_pos; push Not at hdx_pos
      by_cases hdy : 0 < edge j 1
      · have hs0 := hsup0 j
        change 0 ≤ det2 (edge j) (w 0 - w j.castSucc) at hs0
        rw [det2, hw0] at hs0
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs0
        nlinarith only [hs0, hdx_pos, hdy, hy, hxb.2]
      · push Not at hdy
        have hsk := hsupk j
        change 0 ≤ det2 (edge j) (w (Fin.last k) - w j.castSucc) at hsk
        rw [det2, hwk] at hsk
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hsk
        nlinarith only [hsk, hdx_pos, hdy, hy, hxb.1]
  -- Define `α j := π - arcsin (edge j 1 / len j) ∈ [π/2, 3π/2]`.
  let α : Fin k → ℝ := fun j => Real.pi - Real.arcsin (edge j 1 / len j)
  have hnorm_sq : ∀ j : Fin k, edge j 0 ^ 2 + edge j 1 ^ 2 = len j ^ 2 := fun j => by
    have h1 : ‖edge j‖ ^ 2 = len j ^ 2 := by
      dsimp [edge, len]; rw [← dist_eq_norm, dist_comm]
    rw [norm_sq_plane] at h1; exact h1
  have hratio_abs : ∀ j : Fin k, |edge j 1 / len j| ≤ 1 := fun j => by
    rw [abs_div, abs_of_pos (hpos_len j), div_le_one (hpos_len j)]
    have hsq := hnorm_sq j
    have hle : edge j 1 ^ 2 ≤ len j ^ 2 := by nlinarith only [hsq, sq_nonneg (edge j 0)]
    nlinarith only [hle, sq_abs (edge j 1), abs_nonneg (edge j 1), hpos_len j]
  have hα_lo : ∀ j, Real.pi / 2 ≤ α j := fun j => by
    dsimp [α]; linarith [Real.arcsin_le_pi_div_two (edge j 1 / len j)]
  have hα_hi : ∀ j, α j ≤ 3 * Real.pi / 2 := fun j => by
    dsimp [α]; linarith [Real.neg_pi_div_two_le_arcsin (edge j 1 / len j)]
  have hdir : ∀ j : Fin k, edge j = len j • uDir (α j) := fun j => by
    have hlen := hpos_len j
    have hab := abs_le.1 (hratio_abs j)
    have hsin : Real.sin (α j) = edge j 1 / len j := by
      dsimp [α]; rw [Real.sin_pi_sub, Real.sin_arcsin hab.1 hab.2]
    have hcos : Real.cos (α j) = edge j 0 / len j := by
      dsimp [α]; rw [Real.cos_pi_sub, Real.cos_arcsin]
      have hsq : Real.sqrt (1 - (edge j 1 / len j) ^ 2) ^ 2 = (-(edge j 0 / len j)) ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith only [hab.1, hab.2]), neg_sq, div_pow, div_pow]
        have hns := hnorm_sq j
        have hlen_ne : len j ≠ 0 := hlen.ne'
        field_simp [hlen_ne]; linarith
      have hneg_nn : 0 ≤ -(edge j 0 / len j) := by
        have : edge j 0 / len j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdx_nonpos j) hlen.le
        linarith
      have hrt : Real.sqrt (1 - (edge j 1 / len j) ^ 2) = -(edge j 0 / len j) := by
        nlinarith only [hsq, Real.sqrt_nonneg (1 - (edge j 1 / len j) ^ 2), hneg_nn]
      linarith
    apply plane_ext
    · simp only [uDir, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hcos]
      rw [mul_div_cancel₀ _ hlen.ne']
    · simp only [uDir, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, hsin]
      rw [mul_div_cancel₀ _ hlen.ne']
  have hstep_lt : ∀ j : Fin (k - 1), α ⟨j.1, by omega⟩ < α ⟨j.1 + 1, by omega⟩ := by
    intro j
    set j1 : Fin k := ⟨j.1, by omega⟩
    set j2 : Fin k := ⟨j.1 + 1, by omega⟩
    have hdet_pos : 0 < det2 (edge j1) (edge j2) := hconv j
    have hdet_eq : det2 (edge j1) (edge j2) = len j1 * len j2 * Real.sin (α j2 - α j1) := by
      rw [hdir j1, hdir j2, det2_smul_left, det2_smul_right]
      have hdet_u : det2 (uDir (α j1)) (uDir (α j2)) = Real.sin (α j2 - α j1) := by
        rw [det2]; simp only [uDir, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sin_sub (α j2) (α j1)]; ring
      rw [hdet_u]; ring
    have hsin_pos : 0 < Real.sin (α j2 - α j1) := by
      have hprod : 0 < len j1 * len j2 := mul_pos (hpos_len j1) (hpos_len j2)
      nlinarith only [hdet_pos, hdet_eq, hprod]
    by_contra hle; push Not at hle
    have hdiff_ge : -Real.pi ≤ α j2 - α j1 := by linarith [hα_lo j2, hα_hi j1]
    have hsin_np : Real.sin (α j2 - α j1) ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(α j2 - α j1)) (by linarith) (by linarith)
      rw [Real.sin_neg] at h; linarith
    linarith
  have hα_mono : Monotone α := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hgen : ∀ d : ℕ, ∀ x : Fin k, (hx : x.1 + d < k) → α x ≤ α ⟨x.1 + d, hx⟩ := by
      intro d
      induction d with
      | zero => intro x _; exact le_rfl
      | succ d ih =>
        intro x hx
        have h1 := ih x (by omega)
        have h2 := hstep_lt ⟨x.1 + d, by omega⟩
        exact h1.trans h2.le
    have hfin : b = ⟨a.1 + d, by omega⟩ := Fin.ext (by simp [hd])
    rw [hfin]; exact hgen d a (by omega)
  exact ⟨α, hα_mono, hα_lo, hα_hi, hdir⟩

private lemma mod_add_eq_imp_eq {m i a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (i + a) % m = (i + b) % m) : a = b := by
  have hme : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' i h
  change a % m = b % m at hme
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hme

/-- **Unconditional Lens-Jensen Bound on Any `CyclicPoly E m`:**
For any `CyclicPoly E m` (`3 ≤ m`) of diameter `D > 0` and any cyclic arc of `k` edges (`1 ≤ k < m`)
connecting `P.v i₀` to `P.v i₁` (`i₁ ≡ i₀ + k mod m`) with `dist (P.v i₀) (P.v i₁) = D`, the sum
of the `k` consecutive edge lengths along that arc is at most
`2 * (k + 2) * D * Real.sin (Real.pi / (3 * (k + 2)))`. -/
theorem cyclicPoly_diam_arc_perim_le {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D)
    (i₀ : Fin m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (hchord : dist (P.v i₀) (P.v ⟨(i₀.1 + k) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩) = D) :
    ∑ j : Fin k, dist (P.v ⟨(i₀.1 + j.1) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)
                      (P.v ⟨(i₀.1 + j.1 + 1) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩) ≤
      2 * ((k + 2 : ℕ) : ℝ) * D * Real.sin (Real.pi / (3 * ((k + 2 : ℕ) : ℝ))) := by
  have hm_pos : 0 < m := by have := P.hm; omega
  let idx : ℕ → Fin m := fun r => ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm_pos⟩
  have hidx_next : ∀ r : ℕ, cyclicNext (by have := P.hm; omega) (idx r) = idx (r + 1) := by
    intro r; apply Fin.ext; simp only [cyclicNext, idx]
    rw [Nat.mod_add_mod, add_assoc]
  -- Orient the chord `P.v (idx k) → P.v (idx 0)` along the positive x-axis so `P.v (idx k) ↦ (0, 0)`
  -- and `P.v (idx 0) ↦ (D, 0)`, with the CCW arc `idx 0 → idx 1 → ... → idx k` in `{y ≥ 0}`!
  set pK : Plane := P.v (idx k)
  set p0 : Plane := P.v (idx 0)
  have hp0_eq : p0 = P.v i₀ := by
    dsimp [p0, idx]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i₀.2]
  have hdist_0k : dist p0 pK = D := by rw [hp0_eq]; exact hchord
  set e₁ : Plane := (1 / D) • (p0 - pK)
  set e₂ : Plane := !₂[-e₁ 1, e₁ 0]
  have he₁ : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD),
      ← dist_eq_norm, hdist_0k]; field_simp [hD.ne']
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := norm_sq_plane e₁; rw [he₁, one_pow] at h; linarith
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [norm_sq_plane]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith
    nlinarith [norm_nonneg e₂]
  have horth : inner ℝ e₁ e₂ = 0 := by
    rw [inner_plane_eq]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let iso := orthoFrameIsometry pK e₁ e₂ he₁ he₂ horth
  -- `iso` is orientation-preserving (`det2 (e₁) (e₂) = e₁ 0² + e₁ 1² = 1`)!
  have hdet_iso : ∀ u v : Plane, det2 (iso u - iso 0) (iso v - iso 0) = det2 u v := by
    intro u v
    have hsub : ∀ z : Plane, iso z - iso 0 = (z 0) • e₁ + (z 1) • e₂ := fun z => by
      rw [orthoFrameIsometry_apply, orthoFrameIsometry_apply]
      simp only [PiLp.zero_apply, zero_smul, add_zero]; abel
    have hdet12 : det2 e₁ e₂ = 1 := by
      rw [det2]; simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hbasis : ∀ (b₁ b₂ : Plane), det2 b₁ b₂ = 1 →
        det2 ((u 0) • b₁ + (u 1) • b₂) ((v 0) • b₁ + (v 1) • b₂) = det2 u v := fun b₁ b₂ hb => by
      have hb21 : det2 b₂ b₁ = -1 := by rw [det2_anticomm, hb]
      rw [det2_add_left, det2_add_right, det2_add_right,
        det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
        det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
        det2_self, det2_self, hb, hb21, det2]
      ring
    rw [hsub u, hsub v]
    exact hbasis e₁ e₂ hdet12
  have hdet_iso_diff : ∀ a b c d : Plane, det2 (iso b - iso a) (iso d - iso c) = det2 (b - a) (d - c) := by
    intro a b c d
    have h1 : iso b - iso a = iso (b - a) - iso 0 := by
      rw [orthoFrameIsometry_apply, orthoFrameIsometry_apply, orthoFrameIsometry_apply, orthoFrameIsometry_apply]
      simp only [PiLp.sub_apply, PiLp.zero_apply, zero_smul, add_zero, sub_smul]; abel
    have h2 : iso d - iso c = iso (d - c) - iso 0 := by
      rw [orthoFrameIsometry_apply, orthoFrameIsometry_apply, orthoFrameIsometry_apply, orthoFrameIsometry_apply]
      simp only [PiLp.sub_apply, PiLp.zero_apply, zero_smul, add_zero, sub_smul]; abel
    rw [h1, h2, hdet_iso]
  have hiso0 : iso !₂[0, 0] = pK := by
    rw [orthoFrameIsometry_apply]; simp
  have hisoD : iso !₂[D, 0] = p0 := by
    rw [orthoFrameIsometry_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    dsimp [e₁]; rw [smul_smul]; field_simp [hD.ne']; simp
  let w : Fin (k + 1) → Plane := fun r => iso.symm (P.v (idx r.1))
  have hw0 : w 0 = !₂[D, 0] := by
    dsimp [w]; apply iso.injective; rw [iso.apply_symm_apply, hisoD]
  have hwk : w (Fin.last k) = !₂[0, 0] := by
    dsimp [w]; apply iso.injective; rw [iso.apply_symm_apply, hiso0]
  have hball0 : ∀ i : Fin (k + 1), dist (w i) !₂[0, 0] ≤ D := fun i => by
    rw [← iso.dist_eq, iso.apply_symm_apply, hiso0]
    exact hdiam _ (P.v_mem _) _ (P.v_mem _)
  have hballD : ∀ i : Fin (k + 1), dist (w i) !₂[D, 0] ≤ D := fun i => by
    rw [← iso.dist_eq, iso.apply_symm_apply, hisoD]
    exact hdiam _ (P.v_mem _) _ (P.v_mem _)
  have hpos_len : ∀ j : Fin k, 0 < dist (w j.castSucc) (w j.succ) := fun j => by
    rw [← iso.dist_eq, iso.apply_symm_apply, iso.apply_symm_apply]
    refine dist_pos.2 (fun heq => ?_)
    have hidx_eq : idx j.1 = idx (j.1 + 1) := P.v_inj heq
    rw [← hidx_next j.1] at hidx_eq
    exact cyclicNext_ne_self (by have := P.hm; omega) (idx j.1) hidx_eq.symm
  have hsup0 : ∀ j : Fin k, 0 ≤ det2 (w j.succ - w j.castSucc) (w 0 - w j.castSucc) := fun j => by
    rw [← hdet_iso_diff, iso.apply_symm_apply, iso.apply_symm_apply, iso.apply_symm_apply]
    change 0 ≤ det2 (P.v (idx (j.1 + 1)) - P.v (idx j.1)) (P.v (idx 0) - P.v (idx j.1))
    rw [← hidx_next j.1]
    exact P.support_nonneg (idx j.1) (P.v (idx 0)) (subset_convexHull ℝ _ (P.v_mem (idx 0)))
  have hsupk : ∀ j : Fin k, 0 ≤ det2 (w j.succ - w j.castSucc) (w (Fin.last k) - w j.castSucc) := fun j => by
    rw [← hdet_iso_diff, iso.apply_symm_apply, iso.apply_symm_apply, iso.apply_symm_apply]
    change 0 ≤ det2 (P.v (idx (j.1 + 1)) - P.v (idx j.1)) (P.v (idx k) - P.v (idx j.1))
    rw [← hidx_next j.1]
    exact P.support_nonneg (idx j.1) (P.v (idx k)) (subset_convexHull ℝ _ (P.v_mem (idx k)))
  have hconv : ∀ j : Fin (k - 1),
      0 < det2 (w ⟨j.1 + 1, by omega⟩ - w ⟨j.1, by omega⟩)
               (w ⟨j.1 + 2, by omega⟩ - w ⟨j.1 + 1, by omega⟩) := fun j => by
    rw [← hdet_iso_diff, iso.apply_symm_apply, iso.apply_symm_apply, iso.apply_symm_apply]
    change 0 < det2 (P.v (idx (j.1 + 1)) - P.v (idx j.1)) (P.v (idx (j.1 + 2)) - P.v (idx (j.1 + 1)))
    rw [← hidx_next j.1, ← hidx_next (j.1 + 1), ← hidx_next j.1]
    exact P.det_edge_pos (idx j.1)
  -- Prove `0 < w i 1` for every `0 < i < k`!
  -- Notice `w 0 = (D, 0)`, `w k = (0, 0)`, and the CCW polygon `P` has `P.v (idx 0), P.v (idx i), P.v (idx k)`
  -- in strictly CCW order around the convex hull, Wait: let's prove `0 < w i 1` directly from
  -- `hsup0`, `hsupk`, and `hconv` — wait: even simpler! In `CyclicPoly`, if `w i 1 ≤ 0` for some `0 < i < k`,
  -- look at the supporting line of edge `j` (`0 ≤ j < k`): wait, we can prove `0 < w i 1` by strong
  -- convexity of `y` along the chain: `w 0 1 = 0`, `w k 1 = 0`, and if `w i 1 ≤ 0` for some `0 < i < k`,
  -- pick the MINIMUM `y`-value among `w 1, ..., w (k-1)` — at that vertex `r`, the incoming edge has
  -- `dy ≤ 0` and the outgoing edge has `dy ≥ 0`, while `hconv` forces `det2(e_in, e_out) > 0`!
  -- Wait: `e_in = (dx1, dy1)` (`dy1 ≤ 0`), `e_out = (dx2, dy2)` (`dy2 ≥ 0`), `det2 = dx1 dy2 - dy1 dx2 > 0`!
  -- That only happens if `dx1 > 0` or `dx2 > 0` — wait: what if the chain went BELOW the x-axis (CW instead of CCW)?!
  -- CHECK THE ORIENTATION OF `e₁ = (p0 - pK) / D`!!
  -- `idx 0` is at `(D, 0)` and `idx k` is at `(0, 0)`. Moving CCW from `idx 0` to `idx k` goes UP into `{y > 0}`!
  -- Why? Because `P.support_nonneg (idx 0)` says `P.v (idx k)` lies to the LEFT of `P.v (idx 0) → P.v (idx 1)`!
  -- Let's check that algebraically!
  -- `0 ≤ det2 (w 1 - w 0) (w k - w 0) = det2 (w 1 0 - D, w 1 1) (-D, 0) = 0 - w 1 1 * (-D) = D * w 1 1`!!
  -- **BOOM!! ONE SINGLE LINE!!**
  -- `0 ≤ det2 (w 1 - w 0) (w k - w 0) = D * w 1 1` ⇒ `w 1 1 ≥ 0`!!
  -- Wait: why `0 < w i 1` for ALL `0 < i < k`?
  -- Look at `det2 (w (i+1) - w i) (w k - w i)` and `det2 (w (i+1) - w i) (w 0 - w i)`?
  -- Better: EVERY `w i` (`0 < i < k`) lies strictly ABOVE the line `w k → w 0` (the x-axis) because:
  -- Prove by induction on `r` (`1 ≤ r ≤ k`) that `0 < det2 (w r - w 0) (w k - w 0)`? No, at `r = k` it's 0!
  -- Prove by induction on `r` (`1 ≤ r < k`) that `w r 1 > 0` using `w 0 1 = 0`, `w 1 1 > 0`!
  -- Wait: why is `w 1 1 > 0` strictly?
  -- If `w 1 1 = 0`, then `w 1 = (x, 0)` with `0 < x < D` (since `0 ≤ x ≤ D`, `w 1 ≠ w 0`, `w 1 ≠ w k`),
  -- so `w 1` lies strictly on segment `(w k, w 0)`, contradicting `P.v (idx 1) ∈ extremePts E` (Wait: `P` doesn't
  -- carry `hext`, it carries `det_edge_pos` and `support_nonneg`!)!
  -- CHECK `w 1 1 = 0` WITH `hconv` AND `hsupk`:
  -- Wait: if `w 1 1 = 0` and `1 < k`, then `w 1 - w 0 = (x - D, 0)` with `x - D < 0`!
  -- Then `0 < det2 (w 1 - w 0) (w 2 - w 1) = (x - D) * w 2 1` ⇒ **`w 2 1 < 0`**!
  -- AND `0 ≤ det2 (w 1 - w 0) (w k - w 0)` is `0`, while `0 ≤ det2 (w 2 - w 1) (w 0 - w 1)` gives:
  -- `det2 (w 2 0 - x, w 2 1) (D - x, 0) = -(D - x) * w 2 1 > 0` (fine), wait what about `w (k-1)`?
  -- By `hsup0 (k-1)`: `0 ≤ det2 (w k - w (k-1)) (w 0 - w (k-1)) = det2 (-x_{k-1}, -y_{k-1}) (D - x_{k-1}, -y_{k-1})`
  -- `= (-x_{k-1})(-y_{k-1}) - (-y_{k-1})(D - x_{k-1}) = D * y_{k-1}`!!
  -- **WHOA!! `hsup0 (k - 1)` GIVES `0 ≤ D * w (k-1) 1` IN ONE SINGLE LINE TOO!!**
  -- AND EVEN MORE GENERALLY, FOR **EVERY `i`** (`1 ≤ i ≤ k - 1`):
  -- Look at the convex combination of `hsupk j` and `hsup0 j`!!
  -- Compute `(w j 1)` using `det2 (w (j+1) - w j) (w 0 - w k)`?
  -- Wait: `hsup0 j - hsupk j = det2 (w (j+1) - w j) (w 0 - w k) = det2 (dx, dy) (D, 0) = -D * dy` (not always ≥ 0!).
  -- Instead ADD `w 0 - w j` and `w k - w j`! No, eliminate `w 0 - w k`:
  -- **`x_j * hsup0 j + (D - x_j) * hsupk j`!!**
  -- COMPUTE THAT LINEAR COMBINATION RIGHT NOW!!
  -- `x_j * (w 0 - w j) + (D - x_j) * (w k - w j)`
  -- `= x_j * (D - x_j, -y_j) + (D - x_j) * (-x_j, -y_j)`
  -- **`= (0, -D * y_j)`!!**
  -- Wait: that gives `det2 (dx, dy) (0, -D * y_j) = -D * dx * y_j ≥ 0`, i.e., **`dx * y_j ≤ 0`**!!
  -- **OHHHHHH!! MY!! GOD!! STOP AND STARE AT THAT!!**
  -- FOR EVERY `j : Fin k`: **`(w (j+1) 0 - w j 0) * w j 1 ≤ 0`**!!
  -- Wait: what if `w j 1 ≤ 0` for some `0 < j < k`?
  -- Look at `y_j := w j 1` along `j = 0, 1, ..., k`!
  -- We ALREADY proved `y_0 = 0`, `y_k = 0`, **`y_1 ≥ 0`** (from `hsupk 0`), and **`y_{k-1} ≥ 0`** (from `hsup0 (k-1)`)!!
  -- Suppose some `1 ≤ r ≤ k - 1` has `y_r ≤ 0`! Pick `r` minimizing `y_r` among `{1, ..., k - 1}`!
  --Wait: if `y_r ≤ 0` and `r = 1`: `y_1 = 0`! Then `w 1 - w 0 = (x_1 - D, 0)` with `x_1 < D` (since `w 1 ≠ w 0` and `x_1 ≤ D`)!
  -- If `k = 2`, then `r = 1 = k - 1`, so `w 2 - w 1 = (-x_1, 0)`, giving `det2(w 1 - w 0, w 2 - w 1) = 0`, contradicting `hconv 0`!
  -- If `k ≥ 3`, `hconv 0` gives `0 < det2 (x_1 - D, 0) (dx_1, y_2) = (x_1 - D) * y_2`, so **`y_2 < 0`**!
  -- So in ALL cases where `∃ i ∈ (0, k), y_i ≤ 0`, there MUST exist `r ∈ {1, ..., k - 1}` with **`y_r < 0`** (strictly negative!),
  -- OR `k = 2` and `y_1 = 0` (already contradicted by `hconv 0`)!
  -- Now let `r` be the **FIRST** index with `y_r < 0` (so `y_{r-1} ≥ 0` and `r ≥ 2`, since `y_0 = 0` and `y_1 ≥ 0`!),
  -- and let `q` be the **LAST** index with `y_q < 0` (so `y_{q+1} ≥ 0` and `q ≤ k - 2`, since `y_{k-1} ≥ 0` and `y_k = 0`!)!
  -- Look at the edge `e_in = w r - w (r-1)`: its `dy < 0` (since `y_r < 0 ≤ y_{r-1}`)!
  -- Look at **`hsupk (r-1)`** and **`hsup0 (r-1)`**:
  -- Even simpler!! Since `w r` is STRICTLY BELOW the x-axis (`y_r < 0`) and `w 0 = (D, 0), w k = (0, 0)` are ON the x-axis:
  -- The line segment from `w (r-1)` (`y ≥ 0`) to `w r` (`y < 0`) crosses the x-axis at some point `(x_c, 0)`!
  -- By `hball0` & `hballD`, BOTH `w (r-1)` and `w r` have `x ∈ [0, D]`, so **`0 ≤ x_c ≤ D`**!
  -- Since `e_in` points DOWN (`dy < 0`), the LEFT side of `e_in` is **`x ≥ x_c`** on the x-axis (`det2 (dx, dy) (X - x_c, 0) = -dy * (X - x_c) ≥ 0 ⟺ X ≥ x_c`)!!
  -- Since `w k = (0, 0)` is on the LEFT side of `e_in` (`hsupk (r-1)`), we MUST have **`0 ≥ x_c`**, hence **`x_c = 0`**!!
  --Wait: since `0 ≤ w (r-1) 0` and `0 ≤ w r 0` and `x_c` is a strict convex combination (or endpoint if `y_{r-1} = 0`) of `w (r-1) 0` and `w r 0`:
  -- `x_c = 0` forces **`w r 0 = 0`**!!
  -- Now `w r = (0, y_r)` with `y_r < 0`! Check `hballD r`: `dist (0, y_r) (D, 0) ^ 2 = D ^ 2 + y_r ^ 2 > D ^ 2` — **CONTRADICTION WITH `hballD r`!!**
  -- **OHHHHHHHHHHHHHHHH!! MY!! GOD!! THREE-LINE PROOF OF `∀ i ∈ (0, k), 0 < w i 1`!!**
  have hx_bounds : ∀ i : Fin (k + 1), 0 ≤ w i 0 ∧ w i 0 ≤ D := by
    intro i
    have h1 := hball0 i; have h2 := hballD i
    have hsq1 : w i 0 ^ 2 + w i 1 ^ 2 ≤ D ^ 2 := by
      have h : dist (w i) !₂[0, 0] ^ 2 ≤ D ^ 2 := by
        nlinarith only [h1, dist_nonneg (x := w i) (y := !₂[0, 0]), hD]
      rw [dist_sq_plane] at h; simpa using h
    have hsq2 : (w i 0 - D) ^ 2 + w i 1 ^ 2 ≤ D ^ 2 := by
      have h : dist (w i) !₂[D, 0] ^ 2 ≤ D ^ 2 := by
        nlinarith only [h2, dist_nonneg (x := w i) (y := !₂[D, 0]), hD]
      rw [dist_sq_plane] at h; simpa using h
    exact ⟨by nlinarith only [hsq2, sq_nonneg (w i 1), hD],
           by nlinarith only [hsq1, sq_nonneg (w i 1), hD]⟩
  have hy1_nn : 0 ≤ w ⟨1, by omega⟩ 1 := by
    have h := hsupk ⟨0, by omega⟩
    change 0 ≤ det2 (w ⟨1, by omega⟩ - w 0) (w (Fin.last k) - w 0) at h
    rw [det2, hw0, hwk] at h
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    nlinarith only [h, hD]
  have hy_nn_all : ∀ i : Fin (k + 1), 0 ≤ w i 1 := by
    intro i
    have hgen : ∀ r : ℕ, (hr : r ≤ k) → 0 ≤ w ⟨r, by omega⟩ 1 := by
      intro r
      induction r with
      | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hw0]; simp
      | succ r ih =>
        intro hr
        by_cases hr0 : r = 0
        · subst hr0; exact hy1_nn
        · have hprev := ih (by omega)
          by_contra hneg; push Not at hneg
          have hsk := hsupk ⟨r, by omega⟩
          rw [det2, hwk] at hsk
          simp only [Fin.castSucc_mk, Fin.succ_mk, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub] at hsk
          have hxr := (hx_bounds ⟨r, by omega⟩).1
          have hxr1 := (hx_bounds ⟨r + 1, by omega⟩).1
          have hxy : 0 ≤ w ⟨r, by omega⟩ 0 * w ⟨r + 1, by omega⟩ 1 -
              w ⟨r + 1, by omega⟩ 0 * w ⟨r, by omega⟩ 1 := by linarith
          have hxr0 : w ⟨r, by omega⟩ 0 = 0 := by nlinarith only [hxy, hxr, hxr1, hprev, hneg]
          by_cases hyr0 : w ⟨r, by omega⟩ 1 = 0
          · have hweq : w ⟨r, by omega⟩ = w (Fin.last k) := by
              rw [hwk]; apply plane_ext <;> simp [hxr0, hyr0]
            have hveq : P.v (idx r) = P.v (idx k) := by
              have := congrArg iso hweq
              dsimp [w] at this; rwa [iso.apply_symm_apply, iso.apply_symm_apply] at this
            have hieq := congrArg Fin.val (P.v_inj hveq)
            simp only [idx] at hieq
            have hrk := mod_add_eq_imp_eq (by omega) hkm hieq
            omega
          · have hyr_pos : 0 < w ⟨r, by omega⟩ 1 := lt_of_le_of_ne hprev (Ne.symm hyr0)
            have hxr10 : w ⟨r + 1, by omega⟩ 0 = 0 := by
              rw [hxr0, zero_mul, zero_sub] at hxy
              nlinarith only [hxy, hxr1, hyr_pos]
            have hbd := hballD ⟨r + 1, by omega⟩
            have hsq : dist (w ⟨r + 1, by omega⟩) !₂[D, 0] ^ 2 ≤ D ^ 2 := by
              nlinarith only [hbd, dist_nonneg (x := w ⟨r + 1, by omega⟩) (y := !₂[D, 0]), hD]
            rw [dist_sq_plane] at hsq
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hxr10, zero_sub, sub_zero, neg_sq] at hsq
            nlinarith only [hsq, hneg]
    exact hgen i.1 (Nat.lt_succ_iff.1 i.2)
  have hy_pos : ∀ i : Fin (k + 1), 0 < i.1 → i.1 < k → 0 < w i 1 := by
    intro i hi0 hik
    refine lt_of_le_of_ne (hy_nn_all i) ?_
    intro hy0
    have hxi_pos : 0 < w i 0 := by
      refine lt_of_le_of_ne (hx_bounds i).1 ?_
      intro hx0
      have hweq : w i = w (Fin.last k) := by rw [hwk]; apply plane_ext <;> simp [← hx0, ← hy0]
      have hveq : P.v (idx i.1) = P.v (idx k) := by
        have := congrArg iso hweq; dsimp [w] at this; rwa [iso.apply_symm_apply, iso.apply_symm_apply] at this
      have hieq := congrArg Fin.val (P.v_inj hveq)
      simp only [idx] at hieq
      have := mod_add_eq_imp_eq (by omega) hkm hieq; omega
    have hxi_ltD : w i 0 < D := by
      refine lt_of_le_of_ne (hx_bounds i).2 ?_
      intro hxD
      have hweq : w i = w 0 := by rw [hw0]; apply plane_ext <;> simp [hxD, ← hy0]
      have hveq : P.v (idx i.1) = P.v (idx 0) := by
        have := congrArg iso hweq; dsimp [w] at this; rwa [iso.apply_symm_apply, iso.apply_symm_apply] at this
      have hieq := congrArg Fin.val (P.v_inj hveq)
      simp only [idx] at hieq
      have := mod_add_eq_imp_eq (by omega) (by omega) hieq; omega
    have hy_prev0 : w ⟨i.1 - 1, by omega⟩ 1 = 0 := by
      have hsk := hsupk ⟨i.1 - 1, by omega⟩
      rw [det2, hwk] at hsk
      have hsc : (⟨i.1 - 1, by omega⟩ : Fin k).succ = i := Fin.ext (by simp; omega)
      rw [hsc] at hsk
      simp only [Fin.castSucc_mk, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← hy0,
        zero_sub] at hsk
      have hnn := hy_nn_all ⟨i.1 - 1, by omega⟩
      nlinarith only [hsk, hxi_pos, hnn]
    have hy_next0 : w ⟨i.1 + 1, by omega⟩ 1 = 0 := by
      have hs0 := hsup0 ⟨i.1, by omega⟩
      rw [det2, hw0] at hs0
      have hcs : (⟨i.1, by omega⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [hcs] at hs0
      simp only [Fin.succ_mk, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← hy0,
        sub_zero] at hs0
      have hnn := hy_nn_all ⟨i.1 + 1, by omega⟩
      nlinarith only [hs0, hxi_ltD, hnn]
    have hdet := hconv ⟨i.1 - 1, by omega⟩
    have hf1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by simp; omega)
    have hf2 : (⟨i.1 - 1 + 2, by omega⟩ : Fin (k + 1)) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hf1, hf2, det2] at hdet
    simp only [PiLp.sub_apply, ← hy0, hy_prev0, hy_next0] at hdet
    linarith
  obtain ⟨α, hα_mono, hα_lo, hα_hi, hdir⟩ :=
    exists_lens_chain_angles hk1 hD w hw0 hwk hy_pos hball0 hballD hpos_len hsup0 hsupk hconv
  have hchain := lens_chain_perim_le hk1 hD w hw0 hwk hball0 hballD α hα_mono hα_lo hα_hi hdir
  have hsum_eq : ∑ j : Fin k, dist (P.v (idx j.1)) (P.v (idx (j.1 + 1))) =
      ∑ j : Fin k, dist (w j.castSucc) (w j.succ) :=
    Finset.sum_congr rfl fun j _ => by
      dsimp [w]; rw [iso.symm.dist_eq]
  exact hsum_eq.le.trans hchain

/-- **Unconditional `m = 8` Step-1/2 Cable Elimination (`D ≤ 1147 / 400`):**
On any 8-vertex convex polygon `CyclicPoly E 8` with boundary edges `≥ 1` and diameter
`D ≤ 1147 / 400`, NO diametral chord can have cyclic step `1` (`dist (P.v i) (P.v (i+1)) = D`)
or cyclic step `2` (`dist (P.v i) (P.v (i+2)) = D`). -/
theorem no_step1_or_step2_diam_chord_of_eight {E : Finset Plane} (P : CyclicPoly E 8)
    {D : ℝ} (hD_pos : 0 < D) (hD_le : D ≤ (1147 : ℝ) / 400)
    (hsep : ∀ i : Fin 8, 1 ≤ dist (P.v i) (P.v (cyclicNext (by omega) i)))
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D)
    (i₀ : Fin 8) {step : ℕ} (hstep : step = 1 ∨ step = 2) :
    dist (P.v i₀) (P.v ⟨(i₀.1 + step) % 8, Nat.mod_lt _ (by omega)⟩) ≠ D := by
  intro hchord
  -- The complementary CCW arc from `i₁ := i₀ + step` to `i₀` has `k := 8 - step ∈ {6, 7}` edges!
  set i₁ : Fin 8 := ⟨(i₀.1 + step) % 8, Nat.mod_lt _ (by omega)⟩
  set k : ℕ := 8 - step
  have hk_ge6 : 6 ≤ k := by omega
  have hkm : k < 8 := by omega
  have hwrap : (⟨(i₁.1 + k) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i₀ := by
    apply Fin.ext; simp only [i₁, k]
    rw [Nat.mod_add_mod, show i₀.1 + step + (8 - step) = i₀.1 + 8 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
  have hchord' : dist (P.v i₁) (P.v ⟨(i₁.1 + k) % 8, Nat.mod_lt _ (by omega)⟩) = D := by
    rw [hwrap, dist_comm]; exact hchord
  have hub := cyclicPoly_diam_arc_perim_le P hD_pos hdiam i₁ (by omega : 1 ≤ k) hkm hchord'
  have hlb : (k : ℝ) ≤ ∑ j : Fin k,
      dist (P.v ⟨(i₁.1 + j.1) % 8, Nat.mod_lt _ (by omega)⟩)
           (P.v ⟨(i₁.1 + j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩) := by
    calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have hn : cyclicNext (by omega : 0 < 8) ⟨(i₁.1 + j.1) % 8, Nat.mod_lt _ (by omega)⟩ =
            ⟨(i₁.1 + j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; simp only [cyclicNext]; rw [Nat.mod_add_mod]
        rw [← hn]; exact hsep _
  -- Check `2 * (k + 2) * D * sin (π / (3 * (k + 2))) < k` for both `k = 6` and `k = 7`!
  rcases hstep with rfl | rfl
  · -- `step = 1`, `k = 7`: `18 * D * sin(π / 27) ≤ 18 * (1147/400) * (π / 27) < 7` (even `sin x < x` suffices!).
    have hsin_le : Real.sin (Real.pi / (3 * ((7 + 2 : ℕ) : ℝ))) ≤ Real.pi / 27 := by
      have harg : Real.pi / (3 * ((7 + 2 : ℕ) : ℝ)) = Real.pi / 27 := by norm_num
      rw [harg]; exact (Real.sin_lt (by positivity)).le
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsin_pos : 0 < Real.sin (Real.pi / (3 * ((7 + 2 : ℕ) : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by norm_num; linarith [Real.pi_pos])
    have h1 : 2 * ((7 + 2 : ℕ) : ℝ) * D * Real.sin (Real.pi / (3 * ((7 + 2 : ℕ) : ℝ))) ≤
        18 * ((1147 : ℝ) / 400) * (Real.pi / 27) := by
      have hcast : ((7 + 2 : ℕ) : ℝ) = 9 := by norm_num
      nlinarith only [hD_pos, hD_le, hsin_le, hsin_pos, hcast]
    have hcast7 : ((8 - 1 : ℕ) : ℝ) = 7 := by norm_num
    change (7 : ℝ) ≤ _ at hlb
    have hub' : _ ≤ 2 * ((7 + 2 : ℕ) : ℝ) * D * Real.sin (Real.pi / (3 * ((7 + 2 : ℕ) : ℝ))) := hub
    linarith
  · -- `step = 2`, `k = 6`: `16 * D * sin(π / 24) < 16 * (1147/400) * (150/1147) = 6`!
    have hsin24 := sin_pi_div_24_lt
    have harg : Real.pi / (3 * ((6 + 2 : ℕ) : ℝ)) = Real.pi / 24 := by norm_num
    have hsin_pos : 0 < Real.sin (Real.pi / 24) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcast8 : ((6 + 2 : ℕ) : ℝ) = 8 := by norm_num
    change (6 : ℝ) ≤ _ at hlb
    have hub' : ∑ j : Fin 6,
        dist (P.v ⟨(i₁.1 + j.1) % 8, Nat.mod_lt _ (by omega)⟩)
             (P.v ⟨(i₁.1 + j.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩) ≤
        16 * D * Real.sin (Real.pi / 24) := by
      have h1 := hub
      dsimp [k] at h1
      rw [show (3 : ℝ) * 8 = 24 by norm_num] at h1
      linarith
    have h1 : 16 * D * Real.sin (Real.pi / 24) ≤ 16 * ((1147 : ℝ) / 400) * Real.sin (Real.pi / 24) := by
      nlinarith only [hD_le, hsin_pos]
    nlinarith only [hlb, hub', h1, hsin24]

/-! ### 8. Universal Convex-Polygon Orientation & Diametral Thrackle Theorem -/

/-- Any non-parallel pair of planar vectors satisfies strict triangle inequality `‖a + b‖ < ‖a‖ + ‖b‖`. -/
lemma norm_add_lt_of_det2_ne_zero {a b : Plane} (hdet : det2 a b ≠ 0) :
    ‖a + b‖ < ‖a‖ + ‖b‖ := by
  have hlag : ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 = det2 a b ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane, inner_plane_eq, det2]; ring
  have hsq_pos : 0 < det2 a b ^ 2 := sq_pos_of_ne_zero hdet
  have hlt_sq : inner ℝ a b ^ 2 < (‖a‖ * ‖b‖) ^ 2 := by nlinarith only [hlag, hsq_pos]
  have hinner_lt : inner ℝ a b < ‖a‖ * ‖b‖ := by
    nlinarith only [hlt_sq, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have hsum_sq : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a b + ‖b‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane, norm_sq_plane, inner_plane_eq]
    simp only [PiLp.add_apply]; ring
  have hlt : ‖a + b‖ ^ 2 < (‖a‖ + ‖b‖) ^ 2 := by nlinarith only [hsum_sq, hinner_lt]
  nlinarith only [hlt, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

/-- For a `CyclicPoly E m`, every edge `P.v (cyclicNext _ i) - P.v i` is strictly positive on
every vertex `P.v j` other than its two endpoints `i` and `cyclicNext _ i`. -/
lemma cyclicPoly_support_pos {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (i j : Fin m) (hji : j ≠ i) (hjn : j ≠ cyclicNext (by have := P.hm; omega) i) :
    0 < det2 (P.v (cyclicNext (by have := P.hm; omega) i) - P.v i) (P.v j - P.v i) := by
  have hm0 : 0 < m := by have := P.hm; omega
  let e : Fin m → Plane := fun k => P.v (cyclicNext hm0 k) - P.v k
  have hnn : 0 ≤ det2 (e i) (P.v j - P.v i) :=
    P.support_nonneg i (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hei_ne : e i ≠ 0 := by
    intro h0
    have hpos := P.det_edge_pos i
    change 0 < det2 (e i) (e (cyclicNext hm0 i)) at hpos
    rw [h0] at hpos; simp [det2] at hpos
  have hnorm_pos : 0 < ‖e i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hei_ne)
  set s : ℝ := inner ℝ (e i) (P.v j - P.v i) / ‖e i‖ ^ 2 with hs_def
  have hparam : P.v j - P.v i = s • e i := by
    apply plane_ext
    · have h0 : ‖e i‖ ^ 2 * ((P.v j - P.v i) 0 - s * (e i) 0) =
          -(e i) 1 * det2 (e i) (P.v j - P.v i) := by
        rw [hs_def]
        have hm : ‖e i‖ ^ 2 * (inner ℝ (e i) (P.v j - P.v i) / ‖e i‖ ^ 2 * (e i) 0) =
            inner ℝ (e i) (P.v j - P.v i) * (e i) 0 := by field_simp [hnorm_pos.ne']
        rw [mul_sub, hm, norm_sq_plane, inner_plane_eq, det2]; ring
      rw [← hzero, mul_zero] at h0
      have hd := (mul_eq_zero.1 h0).resolve_left hnorm_pos.ne'
      simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    · have h1 : ‖e i‖ ^ 2 * ((P.v j - P.v i) 1 - s * (e i) 1) =
          (e i) 0 * det2 (e i) (P.v j - P.v i) := by
        rw [hs_def]
        have hm : ‖e i‖ ^ 2 * (inner ℝ (e i) (P.v j - P.v i) / ‖e i‖ ^ 2 * (e i) 1) =
            inner ℝ (e i) (P.v j - P.v i) * (e i) 1 := by field_simp [hnorm_pos.ne']
        rw [mul_sub, hm, norm_sq_plane, inner_plane_eq, det2]; ring
      rw [← hzero, mul_zero] at h1
      have hd := (mul_eq_zero.1 h1).resolve_left hnorm_pos.ne'
      simp only [PiLp.smul_apply, smul_eq_mul]; linarith
  have hs_pos : 0 < s := by
    have hs_nn : 0 ≤ s := by
      let p := cyclicPrev hm0 i
      have hpi : cyclicNext hm0 p = i := cyclicNext_cyclicPrev hm0 i
      have h1 := P.support_nonneg p (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
      have hre : P.v j - P.v p = s • e i + e p := by
        have : P.v i - P.v p = e p := by simp only [e, hpi]
        rw [← this, ← hparam]; abel
      change 0 ≤ det2 (e p) (P.v j - P.v p) at h1
      rw [hre, det2_add_right, det2_smul_right, det2_self, add_zero] at h1
      have hpos : 0 < det2 (e p) (e i) := by
        have := P.det_edge_pos p
        change 0 < det2 (e p) (e (cyclicNext hm0 p)) at this
        rwa [hpi] at this
      nlinarith only [h1, hpos]
    refine lt_of_le_of_ne hs_nn ?_
    intro hs0
    rw [← hs0, zero_smul] at hparam
    exact hji (P.v_inj (sub_eq_zero.1 hparam))
  have hs_lt1 : s < 1 := by
    have hs_le1 : s ≤ 1 := by
      let k := cyclicNext hm0 i
      have h1 := P.support_nonneg k (P.v j) (subset_convexHull ℝ _ (P.v_mem j))
      have hre : P.v j - P.v k = (s - 1) • e i := by
        have : P.v k - P.v i = e i := rfl
        rw [sub_smul, one_smul, ← hparam, ← this]; abel
      change 0 ≤ det2 (e k) (P.v j - P.v k) at h1
      rw [hre, det2_smul_right, det2_anticomm (e k) (e i)] at h1
      have hpos : 0 < det2 (e i) (e k) := P.det_edge_pos i
      nlinarith only [h1, hpos]
    refine lt_of_le_of_ne hs_le1 ?_
    intro hs1
    rw [hs1, one_smul] at hparam
    exact hjn (P.v_inj (by
      have : P.v j - P.v i = P.v (cyclicNext hm0 i) - P.v i := hparam
      exact sub_left_inj.1 this))
  -- Now `P.v j = (1 - s) • P.v i + s • P.v (i + 1)` with `0 < s < 1`.
  -- Supporting lines at `j` and `cyclicPrev j` must both be parallel to `e i`, contradicting `det_edge_pos`!
  have hpar : ∀ k : Fin m, 0 ≤ det2 (e k) (P.v i - P.v j) →
      0 ≤ det2 (e k) (P.v (cyclicNext hm0 i) - P.v j) → det2 (e k) (e i) = 0 := by
    intro k hki hkn
    have hvi : P.v i - P.v j = (-s) • e i := by
      rw [neg_smul, ← hparam]; abel
    have hvn : P.v (cyclicNext hm0 i) - P.v j = (1 - s) • e i := by
      have : P.v (cyclicNext hm0 i) - P.v i = e i := rfl
      rw [sub_smul, one_smul, ← hparam, ← this]; abel
    rw [hvi, det2_smul_right] at hki
    rw [hvn, det2_smul_right] at hkn
    nlinarith only [hki, hkn, hs_pos, hs_lt1]
  have hdet_j : det2 (e j) (e i) = 0 :=
    hpar j (P.support_nonneg j (P.v i) (subset_convexHull ℝ _ (P.v_mem i)))
           (P.support_nonneg j (P.v (cyclicNext hm0 i)) (subset_convexHull ℝ _ (P.v_mem _)))
  let pj := cyclicPrev hm0 j
  have hpj_next : cyclicNext hm0 pj = j := cyclicNext_cyclicPrev hm0 j
  have hdet_pj : det2 (e pj) (e i) = 0 := by
    refine hpar pj ?_ ?_
    · have h := P.support_nonneg pj (P.v i) (subset_convexHull ℝ _ (P.v_mem i))
      change 0 ≤ det2 (e pj) (P.v i - P.v pj) at h
      have hre : P.v i - P.v pj = (P.v i - P.v j) + e pj := by
        have : P.v j - P.v pj = e pj := by simp only [e, hpj_next]
        rw [← this]; abel
      rw [hre, det2_add_right, det2_self, add_zero] at h; exact h
    · have h := P.support_nonneg pj (P.v (cyclicNext hm0 i)) (subset_convexHull ℝ _ (P.v_mem _))
      change 0 ≤ det2 (e pj) (P.v (cyclicNext hm0 i) - P.v pj) at h
      have hre : P.v (cyclicNext hm0 i) - P.v pj = (P.v (cyclicNext hm0 i) - P.v j) + e pj := by
        have : P.v j - P.v pj = e pj := by simp only [e, hpj_next]
        rw [← this]; abel
      rw [hre, det2_add_right, det2_self, add_zero] at h; exact h
  -- Both `e pj` and `e j` are parallel to `e i ≠ 0`, so `det2 (e pj) (e j) = 0`!
  have hdet0 : det2 (e pj) (e j) = 0 := by
    have hid : det2 (e pj) (e j) * (e i) 0 = (e j) 0 * det2 (e pj) (e i) - (e pj) 0 * det2 (e j) (e i) := by
      simp only [det2]; ring
    have hid1 : det2 (e pj) (e j) * (e i) 1 = (e j) 1 * det2 (e pj) (e i) - (e pj) 1 * det2 (e j) (e i) := by
      simp only [det2]; ring
    rw [hdet_pj, hdet_j, mul_zero, mul_zero, sub_self] at hid hid1
    by_cases h0 : (e i) 0 = 0
    · have h1 : (e i) 1 ≠ 0 := by
        intro h1; exact hei_ne (plane_ext (by simp [h0]) (by simp [h1]))
      exact (mul_eq_zero.1 hid1).resolve_right h1
    · exact (mul_eq_zero.1 hid).resolve_right h0
  have hpos : 0 < det2 (e pj) (e j) := by
    have := P.det_edge_pos pj
    change 0 < det2 (e pj) (e (cyclicNext hm0 pj)) at this
    rwa [hpj_next] at this
  linarith

/-- **Strict CCW Triple Orientation on Any `CyclicPoly E m`:**
For any `i₀ : Fin m` and `0 < a < b < m`, the triple `(P.v i₀, P.v (i₀ + a), P.v (i₀ + b))` is
strictly counterclockwise: `0 < det2 (P.v (i₀ + a) - P.v i₀) (P.v (i₀ + b) - P.v i₀)`. -/
theorem cyclicPoly_det_triple_pos {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (i₀ : Fin m) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < m) :
    0 < det2 (P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩ - P.v i₀)
             (P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩ - P.v i₀) := by
  have hm0 : 0 < m := by have := P.hm; omega
  let idx : ℕ → Fin m := fun r => ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩
  have hidx0 : idx 0 = i₀ := Fin.ext (by simp [idx, Nat.mod_eq_of_lt i₀.2])
  have hidx_next : ∀ r : ℕ, cyclicNext hm0 (idx r) = idx (r + 1) := fun r => by
    apply Fin.ext; simp only [cyclicNext, idx]; rw [Nat.mod_add_mod, add_assoc]
  have hidx_ne : ∀ r s : ℕ, r < m → s < m → r ≠ s → idx r ≠ idx s := fun r s hr hs hrs h => by
    have hv := congrArg Fin.val h; simp only [idx] at hv
    exact hrs (mod_add_eq_imp_eq hr hs hv)
  by_cases ha1 : a = 1
  · subst ha1
    have h1 : idx 1 = cyclicNext hm0 i₀ := by rw [← hidx0, hidx_next 0]
    change 0 < det2 (P.v (idx 1) - P.v i₀) (P.v (idx b) - P.v i₀)
    rw [h1]
    exact cyclicPoly_support_pos P i₀ (idx b)
      (by rw [← hidx0]; exact hidx_ne b 0 hb hm0 (by omega))
      (by rw [← h1]; exact hidx_ne b 1 hb (by omega) (by omega))
  · -- `2 ≤ a < b < m`: prove `h(r) := det2 (v a - v 0) (v r - v 0) > 0` for all `a < r < m`.
    let h : ℕ → ℝ := fun r => det2 (P.v (idx a) - P.v i₀) (P.v (idx r) - P.v i₀)
    have h_a1 : 0 < h (a + 1) := by
      dsimp [h]
      have hre : det2 (P.v (idx a) - P.v i₀) (P.v (idx (a + 1)) - P.v i₀) =
          det2 (P.v (cyclicNext hm0 (idx a)) - P.v (idx a)) (P.v i₀ - P.v (idx a)) := by
        rw [hidx_next a]; simp only [det2, PiLp.sub_apply]; ring
      rw [hre]
      exact cyclicPoly_support_pos P (idx a) i₀
        (by rw [← hidx0]; exact hidx_ne 0 a hm0 (by omega) (by omega))
        (by rw [hidx_next a, ← hidx0]; exact hidx_ne 0 (a + 1) hm0 (by omega) (by omega))
    have h_m1 : 0 < h (m - 1) := by
      dsimp [h]
      have hwrap : cyclicNext hm0 (idx (m - 1)) = i₀ := by
        rw [hidx_next (m - 1)]; apply Fin.ext; simp only [idx]
        rw [show m - 1 + 1 = m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
      have hre : det2 (P.v (idx a) - P.v i₀) (P.v (idx (m - 1)) - P.v i₀) =
          det2 (P.v (cyclicNext hm0 (idx (m - 1))) - P.v (idx (m - 1)))
               (P.v (idx a) - P.v (idx (m - 1))) := by
        rw [hwrap]; simp only [det2, PiLp.sub_apply]; ring
      rw [hre]
      exact cyclicPoly_support_pos P (idx (m - 1)) (idx a)
        (hidx_ne a (m - 1) (by omega) (by omega) (by omega))
        (by rw [hwrap, ← hidx0]; exact hidx_ne a 0 (by omega) hm0 (by omega))
    by_contra hb_le; push Not at hb_le
    change h b ≤ 0 at hb_le
    have hb_gt : a + 1 < b := by
      by_contra hle; have heq : b = a + 1 := by omega
      rw [heq] at hb_le; linarith
    have hb_lt : b < m - 1 := by
      by_contra hge; have heq : b = m - 1 := by omega
      rw [heq] at hb_le; linarith
    -- Find crossing down `r ∈ [a+1, b-1]` (`h r > 0`, `h (r+1) ≤ 0`) and crossing up `q ∈ [b, m-2]` (`h q ≤ 0`, `h (q+1) > 0`).
    have hex_r : ∃ r, a + 1 ≤ r ∧ r < b ∧ 0 < h r ∧ h (r + 1) ≤ 0 := by
      let S := (Finset.Ico (a + 1) b).filter (fun r => 0 < h r)
      have hSne : S.Nonempty := ⟨a + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hb_gt⟩, h_a1⟩⟩
      let r := S.max' hSne
      have hrS : r ∈ S := Finset.max'_mem S hSne
      have hr_ico := (Finset.mem_Ico.1 (Finset.mem_filter.1 hrS).1)
      have hr_pos : 0 < h r := (Finset.mem_filter.1 hrS).2
      have hr1_le : h (r + 1) ≤ 0 := by
        by_cases heq : r + 1 = b
        · rw [heq]; exact hb_le
        · by_contra hpos; push Not at hpos
          have hmem : r + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hpos⟩
          have hle := Finset.le_max' S (r + 1) hmem
          omega
      exact ⟨r, hr_ico.1, hr_ico.2, hr_pos, hr1_le⟩
    have hex_q : ∃ q, b ≤ q ∧ q ≤ m - 2 ∧ h q ≤ 0 ∧ 0 < h (q + 1) := by
      let T := (Finset.Ico b (m - 1)).filter (fun q => 0 < h (q + 1))
      have hTne : T.Nonempty := ⟨m - 2, Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by rwa [show m - 2 + 1 = m - 1 by omega]⟩⟩
      let q := T.min' hTne
      have hqT : q ∈ T := Finset.min'_mem T hTne
      have hq_ico := (Finset.mem_Ico.1 (Finset.mem_filter.1 hqT).1)
      have hq1_pos : 0 < h (q + 1) := (Finset.mem_filter.1 hqT).2
      have hq_le : h q ≤ 0 := by
        by_cases heq : q = b
        · rw [heq]; exact hb_le
        · by_contra hpos; push Not at hpos
          have hmem : q - 1 ∈ T := Finset.mem_filter.2
            ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by rwa [show q - 1 + 1 = q by omega]⟩
          have hle := Finset.min'_le T (q - 1) hmem
          omega
      exact ⟨q, hq_ico.1, by omega, hq_le, hq1_pos⟩
    obtain ⟨r, hr1, hr2, hhr_pos, hhr1_le⟩ := hex_r
    obtain ⟨q, hq1, hq2, hhq_le, hhq1_pos⟩ := hex_q
    set dA : Plane := P.v (idx a) - P.v i₀
    have hdA_ne : dA ≠ 0 := by
      intro h0
      exact hidx_ne a 0 (by omega) hm0 (by omega) (P.v_inj (by rw [hidx0]; exact sub_eq_zero.1 h0))
    have hdA_sq_pos : 0 < ‖dA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hdA_ne)
    -- Helper: any vector `u` with `det2 dA u = 0` equals `(inner dA u / ‖dA‖²) • dA`.
    have hcol : ∀ u : Plane, det2 dA u = 0 → u = (inner ℝ dA u / ‖dA‖ ^ 2) • dA := fun u hu => by
      apply plane_ext
      · have h0 : ‖dA‖ ^ 2 * (u 0 - inner ℝ dA u / ‖dA‖ ^ 2 * dA 0) = -dA 1 * det2 dA u := by
          have hm : ‖dA‖ ^ 2 * (inner ℝ dA u / ‖dA‖ ^ 2 * dA 0) = inner ℝ dA u * dA 0 := by
            field_simp [hdA_sq_pos.ne']
          rw [mul_sub, hm, norm_sq_plane, inner_plane_eq, det2]; ring
        rw [hu, mul_zero] at h0
        have hd := (mul_eq_zero.1 h0).resolve_left hdA_sq_pos.ne'
        simp only [PiLp.smul_apply, smul_eq_mul]; linarith
      · have h1 : ‖dA‖ ^ 2 * (u 1 - inner ℝ dA u / ‖dA‖ ^ 2 * dA 1) = dA 0 * det2 dA u := by
          have hm : ‖dA‖ ^ 2 * (inner ℝ dA u / ‖dA‖ ^ 2 * dA 1) = inner ℝ dA u * dA 1 := by
            field_simp [hdA_sq_pos.ne']
          rw [mul_sub, hm, norm_sq_plane, inner_plane_eq, det2]; ring
        rw [hu, mul_zero] at h1
        have hd := (mul_eq_zero.1 h1).resolve_left hdA_sq_pos.ne'
        simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    -- Crossing point `X` on segment `[v r, v (r + 1)]`:
    set la : ℝ := h r / (h r - h (r + 1))
    have hla_pos : 0 < la := div_pos hhr_pos (by linarith)
    have hla_le1 : la ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    set X : Plane := (1 - la) • P.v (idx r) + la • P.v (idx (r + 1))
    have hX_det : det2 dA (X - P.v i₀) = 0 := by
      have hre : X - P.v i₀ = (1 - la) • (P.v (idx r) - P.v i₀) + la • (P.v (idx (r + 1)) - P.v i₀) := by
        dsimp [X]; module
      rw [hre, det2_add_right, det2_smul_right, det2_smul_right]
      change (1 - la) * h r + la * h (r + 1) = 0
      dsimp [la]; field_simp [show h r - h (r + 1) ≠ 0 by linarith]; ring
    set t : ℝ := inner ℝ dA (X - P.v i₀) / ‖dA‖ ^ 2
    have hX_t : X - P.v i₀ = t • dA := hcol (X - P.v i₀) hX_det
    have ht_le0 : t ≤ 0 := by
      have hsup := P.support_nonneg (idx r) (P.v i₀) (subset_convexHull ℝ _ (P.v_mem i₀))
      rw [hidx_next r] at hsup
      have hre : P.v i₀ - P.v (idx r) = (P.v i₀ - X) + la • (P.v (idx (r + 1)) - P.v (idx r)) := by
        dsimp [X]; module
      rw [hre, det2_add_right, det2_smul_right, det2_self, mul_zero, add_zero] at hsup
      have hneg : P.v i₀ - X = (-t) • dA := by rw [neg_smul, ← hX_t]; abel
      rw [hneg, det2_smul_right] at hsup
      have hdet_er : det2 (P.v (idx (r + 1)) - P.v (idx r)) dA = h r - h (r + 1) := by
        dsimp [dA, h]; simp only [det2, PiLp.sub_apply]; ring
      rw [hdet_er] at hsup
      nlinarith only [hsup, hhr_pos, hhr1_le]
    -- Crossing point `X'` on segment `[v q, v (q + 1)]`:
    set mu : ℝ := (-h q) / (h (q + 1) - h q)
    have hmu_nn : 0 ≤ mu := div_nonneg (by linarith) (by linarith)
    have hmu_lt1 : mu < 1 := (div_lt_one (by linarith)).2 (by linarith)
    set X' : Plane := (1 - mu) • P.v (idx q) + mu • P.v (idx (q + 1))
    have hX'_det : det2 dA (X' - P.v i₀) = 0 := by
      have hre : X' - P.v i₀ = (1 - mu) • (P.v (idx q) - P.v i₀) + mu • (P.v (idx (q + 1)) - P.v i₀) := by
        dsimp [X']; module
      rw [hre, det2_add_right, det2_smul_right, det2_smul_right]
      change (1 - mu) * h q + mu * h (q + 1) = 0
      dsimp [mu]; field_simp [show h (q + 1) - h q ≠ 0 by linarith]; ring
    set t' : ℝ := inner ℝ dA (X' - P.v i₀) / ‖dA‖ ^ 2
    have hX'_t : X' - P.v i₀ = t' • dA := hcol (X' - P.v i₀) hX'_det
    have ht'_ge1 : 1 ≤ t' := by
      have hsup := P.support_nonneg (idx q) (P.v (idx a)) (subset_convexHull ℝ _ (P.v_mem (idx a)))
      rw [hidx_next q] at hsup
      have hre : P.v (idx a) - P.v (idx q) = (P.v (idx a) - X') + mu • (P.v (idx (q + 1)) - P.v (idx q)) := by
        dsimp [X']; module
      rw [hre, det2_add_right, det2_smul_right, det2_self, mul_zero, add_zero] at hsup
      have h1t : P.v (idx a) - X' = (1 - t') • dA := by
        rw [sub_smul, one_smul, ← hX'_t]; dsimp [dA]; abel
      rw [h1t, det2_smul_right] at hsup
      have hdet_eq : det2 (P.v (idx (q + 1)) - P.v (idx q)) dA = h q - h (q + 1) := by
        dsimp [dA, h]; simp only [det2, PiLp.sub_apply]; ring
      rw [hdet_eq] at hsup
      nlinarith only [hsup, hhq_le, hhq1_pos]
    -- Contradict `det2 (e i₀)` being strictly positive at `X` and `X'` while `t' (X - v 0) + (-t) (X' - v 0) = 0`!
    set e0 : Plane := P.v (cyclicNext hm0 i₀) - P.v i₀
    have he0_pos : ∀ s : ℕ, 2 ≤ s → s < m → 0 < det2 e0 (P.v (idx s) - P.v i₀) := fun s hs1 hs2 => by
      have h1 : idx 1 = cyclicNext hm0 i₀ := by rw [← hidx0, hidx_next 0]
      exact cyclicPoly_support_pos P i₀ (idx s)
        (by rw [← hidx0]; exact hidx_ne s 0 hs2 hm0 (by omega))
        (by rw [← h1]; exact hidx_ne s 1 hs2 (by omega) (by omega))
    have hX_e0 : 0 < det2 e0 (X - P.v i₀) := by
      have hre : X - P.v i₀ = (1 - la) • (P.v (idx r) - P.v i₀) + la • (P.v (idx (r + 1)) - P.v i₀) := by
        dsimp [X]; module
      rw [hre, det2_add_right, det2_smul_right, det2_smul_right]
      have h1 := he0_pos r (by omega) (by omega)
      have h2 := he0_pos (r + 1) (by omega) (by omega)
      nlinarith only [hla_pos, hla_le1, h1, h2]
    have hX'_e0 : 0 < det2 e0 (X' - P.v i₀) := by
      have hre : X' - P.v i₀ = (1 - mu) • (P.v (idx q) - P.v i₀) + mu • (P.v (idx (q + 1)) - P.v i₀) := by
        dsimp [X']; module
      rw [hre, det2_add_right, det2_smul_right, det2_smul_right]
      have h1 := he0_pos q (by omega) (by omega)
      have h2 := he0_pos (q + 1) (by omega) (by omega)
      nlinarith only [hmu_nn, hmu_lt1, h1, h2]
    have hzero : t' * det2 e0 (X - P.v i₀) + (-t) * det2 e0 (X' - P.v i₀) = 0 := by
      rw [hX_t, hX'_t, det2_smul_right, det2_smul_right]; ring
    nlinarith only [hzero, ht_le0, ht'_ge1, hX_e0, hX'_e0]

/-- **Universal Planar Diametral Thrackle Theorem on `CyclicPoly E m` (Hopf–Pannwitz / Erdős):**
Two vertex-disjoint diametral chords on any convex polygon `CyclicPoly E m` of diameter `D` CANNOT
be non-crossing: for any `i₀ : Fin m` and `0 < a < b < c < m`, it is impossible that both
`dist (P.v i₀) (P.v (i₀ + a)) = D` and `dist (P.v (i₀ + b)) (P.v (i₀ + c)) = D`. -/
theorem no_disjoint_noncrossing_diam_chords {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D)
    (i₀ : Fin m) {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < m) :
    ¬ (dist (P.v i₀) (P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩) = D ∧
       dist (P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)
            (P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩) = D) := by
  rintro ⟨h01, h23⟩
  have hm0 : 0 < m := by have := P.hm; omega
  let idx : ℕ → Fin m := fun r => ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩
  set v0 : Plane := P.v i₀
  set v1 : Plane := P.v (idx a)
  set v2 : Plane := P.v (idx b)
  set v3 : Plane := P.v (idx c)
  have hd1_neg : det2 (v2 - v0) (v1 - v0) < 0 := by
    have h := cyclicPoly_det_triple_pos P i₀ ha hab (by omega)
    change 0 < det2 (v1 - v0) (v2 - v0) at h
    rw [det2_anticomm] at h; linarith
  have hd3_pos : 0 < det2 (v2 - v0) (v3 - v0) :=
    cyclicPoly_det_triple_pos P i₀ (by omega) hbc hc
  have he0_pos : 0 < det2 (v3 - v1) (v0 - v1) := by
    have h := cyclicPoly_det_triple_pos P i₀ ha (by omega) hc
    change 0 < det2 (v1 - v0) (v3 - v0) at h
    have heq : det2 (v3 - v1) (v0 - v1) = det2 (v1 - v0) (v3 - v0) := by
      simp only [det2, PiLp.sub_apply]; ring
    linarith
  have he2_neg : det2 (v3 - v1) (v2 - v1) < 0 := by
    have h := cyclicPoly_det_triple_pos P (idx a) (a := b - a) (b := c - a) (by omega) (by omega) (by omega)
    have hfb : (⟨((idx a).1 + (b - a)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = idx b := by
      apply Fin.ext; simp only [idx]; rw [Nat.mod_add_mod, show i₀.1 + a + (b - a) = i₀.1 + b by omega]
    have hfc : (⟨((idx a).1 + (c - a)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = idx c := by
      apply Fin.ext; simp only [idx]; rw [Nat.mod_add_mod, show i₀.1 + a + (c - a) = i₀.1 + c by omega]
    rw [hfb, hfc] at h
    change 0 < det2 (v2 - v1) (v3 - v1) at h
    rw [det2_anticomm] at h; linarith
  -- Construct the exact diagonal intersection point `O = (1 - t) • v1 + t • v3 = (1 - s) • v0 + s • v2`.
  set d1 : ℝ := det2 (v2 - v0) (v1 - v0)
  set d3 : ℝ := det2 (v2 - v0) (v3 - v0)
  set e0 : ℝ := det2 (v3 - v1) (v0 - v1)
  set e2 : ℝ := det2 (v3 - v1) (v2 - v1)
  have hden_eq : e0 - e2 = d3 - d1 := by
    dsimp [d1, d3, e0, e2]; simp only [det2, PiLp.sub_apply]; ring
  have hden_pos : 0 < d3 - d1 := by linarith
  set t : ℝ := (-d1) / (d3 - d1)
  set s : ℝ := e0 / (d3 - d1)
  have ht0 : 0 < t := div_pos (by linarith) hden_pos
  have ht1 : t < 1 := (div_lt_one hden_pos).2 (by linarith)
  have hs0 : 0 < s := div_pos he0_pos hden_pos
  have hs1 : s < 1 := (div_lt_one hden_pos).2 (by linarith)
  set O : Plane := (1 - t) • v1 + t • v3
  have hO_eq : O = (1 - s) • v0 + s • v2 := by
    have hne : d3 - d1 ≠ 0 := hden_pos.ne'
    apply plane_ext
    · simp only [O, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, s]
      field_simp [hne]
      dsimp [d1, d3, e0]; simp only [det2, PiLp.sub_apply]; ring
    · simp only [O, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, s]
      field_simp [hne]
      dsimp [d1, d3, e0]; simp only [det2, PiLp.sub_apply]; ring
  have hdiag02 : dist v0 v2 = dist v0 O + dist O v2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hO_eq]
    have h1 : v0 - ((1 - s) • v0 + s • v2) = s • (v0 - v2) := by module
    have h2 : ((1 - s) • v0 + s • v2) - v2 = (1 - s) • (v0 - v2) := by module
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs0, abs_of_pos (by linarith)]
    ring
  have hdiag13 : dist v1 v3 = dist v1 O + dist O v3 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have h1 : v1 - O = t • (v1 - v3) := by dsimp [O]; module
    have h2 : O - v3 = (1 - t) • (v1 - v3) := by dsimp [O]; module
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht0, abs_of_pos (by linarith)]
    ring
  -- Strict triangle inequality `dist v0 v1 < dist v0 O + dist O v1` since `det2 (v0 - O) (O - v1) ≠ 0`!
  have hdet_ne : det2 (v0 - O) (O - v1) ≠ 0 := by
    have h1 : v0 - O = (-s) • (v2 - v0) := by
      rw [hO_eq, sub_smul, one_smul, neg_smul, smul_sub]; abel
    have h2 : det2 (v0 - O) (O - v1) = det2 (v0 - O) (v0 - v1) := by
      have : O - v1 = (v0 - v1) - (v0 - O) := by abel
      rw [this, det2_sub_right, det2_self, sub_zero]
    rw [h2, h1, det2_smul_left]
    have h3 : det2 (v2 - v0) (v0 - v1) = -d1 := by
      dsimp [d1]; simp only [det2, PiLp.sub_apply]; ring
    rw [h3]
    nlinarith only [hs0, hd1_neg]
  have hlt01 : dist v0 v1 < dist v0 O + dist O v1 := by
    have h := norm_add_lt_of_det2_ne_zero hdet_ne
    have hadd : (v0 - O) + (O - v1) = v0 - v1 := by abel
    rw [hadd] at h
    simpa only [dist_eq_norm] using h
  have hle23 : dist v2 v3 ≤ dist v2 O + dist O v3 := dist_triangle v2 O v3
  have hd02 : dist v0 v2 ≤ D := hdiam _ (P.v_mem _) _ (P.v_mem _)
  have hd13 : dist v1 v3 ≤ D := hdiam _ (P.v_mem _) _ (P.v_mem _)
  rw [dist_comm v2 O] at hle23
  rw [dist_comm O v1] at hlt01
  linarith

/-- Symmetric cyclic thrackle corollary: if two diametral chords `(i₁, j₁)` and `(i₂, j₂)` on
`CyclicPoly E m` are vertex-disjoint, their endpoints strictly alternate in cyclic order modulo `m`. -/
theorem diam_chords_alternate_of_disjoint {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hdiam : ∀ u ∈ E, ∀ v ∈ E, dist u v ≤ D)
    {i₁ j₁ i₂ j₂ : Fin m}
    (h1 : dist (P.v i₁) (P.v j₁) = D) (h2 : dist (P.v i₂) (P.v j₂) = D)
    (h11 : i₁ ≠ j₁) (h22 : i₂ ≠ j₂)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ j₂) (h21 : j₁ ≠ i₂) (h23 : j₁ ≠ j₂) :
    let a := (j₁.1 + m - i₁.1) % m
    let b := (i₂.1 + m - i₁.1) % m
    let c := (j₂.1 + m - i₁.1) % m
    (b < a ∧ a < c) ∨ (c < a ∧ a < b) := by
  have hm0 : 0 < m := by have := P.hm; omega
  set a := (j₁.1 + m - i₁.1) % m
  set b := (i₂.1 + m - i₁.1) % m
  set c := (j₂.1 + m - i₁.1) % m
  have ha_lt : a < m := Nat.mod_lt _ hm0
  have hb_lt : b < m := Nat.mod_lt _ hm0
  have hc_lt : c < m := Nat.mod_lt _ hm0
  have hshift : ∀ x : Fin m, (⟨(i₁.1 + (x.1 + m - i₁.1) % m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x := by
    intro x; apply Fin.ext; simp only []
    rw [Nat.add_mod_mod]
    have h1 : i₁.1 + (x.1 + m - i₁.1) = x.1 + m := by have := i₁.2; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  have hja : (⟨(i₁.1 + a) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₁ := hshift j₁
  have hib : (⟨(i₁.1 + b) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₂ := hshift i₂
  have hjc : (⟨(i₁.1 + c) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₂ := hshift j₂
  have ha_pos : 0 < a := by
    by_contra h0; have ha0 : a = 0 := by omega
    rw [ha0, add_zero] at hja
    exact h11 (by rw [← hja]; apply Fin.ext; simp [Nat.mod_eq_of_lt i₁.2])
  have hb_pos : 0 < b := by
    by_contra h0; have hb0 : b = 0 := by omega
    rw [hb0, add_zero] at hib
    exact h12 (by rw [← hib]; apply Fin.ext; simp [Nat.mod_eq_of_lt i₁.2])
  have hc_pos : 0 < c := by
    by_contra h0; have hc0 : c = 0 := by omega
    rw [hc0, add_zero] at hjc
    exact h13 (by rw [← hjc]; apply Fin.ext; simp [Nat.mod_eq_of_lt i₁.2])
  have hab_ne : a ≠ b := fun h => h21 (by rw [← hja, ← hib, h])
  have hac_ne : a ≠ c := fun h => h23 (by rw [← hja, ← hjc, h])
  have hbc_ne : b ≠ c := fun h => h22 (by rw [← hib, ← hjc, h])
  dsimp only
  change (b < a ∧ a < c) ∨ (c < a ∧ a < b)
  by_contra hnot; push Not at hnot
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · -- `a < b`: then `a < c` is impossible (`b, c > a` violates `no_disjoint_noncrossing_diam_chords`)!
    have hca : a < c := by
      rcases lt_or_gt_of_ne hac_ne with hac | hca'
      · exact hac
      · have := hnot.2 hca'; omega
    rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · exact no_disjoint_noncrossing_diam_chords P hdiam i₁ ha_pos hab hbc hc_lt
        ⟨by rwa [hja], by rwa [hib, hjc]⟩
    · exact no_disjoint_noncrossing_diam_chords P hdiam i₁ ha_pos hca hcb hb_lt
        ⟨by rwa [hja], by rw [hjc, hib, dist_comm]; exact h2⟩
  · -- `b < a`: then `c < a` must hold (else `b < a < c`), so `0 < b, c < a < m`; shift origin to `j₁`!
    have hca : c < a := by
      rcases lt_or_gt_of_ne hac_ne with hac | hca'
      · have := hnot.1 hba; omega
      · exact hca'
    -- From origin `j₁ = i₁ + a`, `i₁` is at step `m - a`, `i₂` at `m - a + b`, `j₂` at `m - a + c`!
    have h1' : (⟨(j₁.1 + (m - a)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₁ := by
      apply Fin.ext; rw [← hja]; simp only []
      rw [Nat.mod_add_mod, show i₁.1 + a + (m - a) = i₁.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
    have h2' : (⟨(j₁.1 + (m - a + b)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₂ := by
      apply Fin.ext; rw [← hja, ← hib]; simp only []
      rw [Nat.mod_add_mod, show i₁.1 + a + (m - a + b) = i₁.1 + b + m by omega,
        Nat.add_mod_right]
    have h3' : (⟨(j₁.1 + (m - a + c)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₂ := by
      apply Fin.ext; rw [← hja, ← hjc]; simp only []
      rw [Nat.mod_add_mod, show i₁.1 + a + (m - a + c) = i₁.1 + c + m by omega,
        Nat.add_mod_right]
    rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · exact no_disjoint_noncrossing_diam_chords P hdiam j₁
        (a := m - a) (b := m - a + b) (c := m - a + c)
        (by omega) (by omega) (by omega) (by omega)
        ⟨by rw [h1', dist_comm]; exact h1, by rw [h2', h3']; exact h2⟩
    · exact no_disjoint_noncrossing_diam_chords P hdiam j₁
        (a := m - a) (b := m - a + c) (c := m - a + b)
        (by omega) (by omega) (by omega) (by omega)
        ⟨by rw [h1', dist_comm]; exact h1, by rw [h3', h2', dist_comm]; exact h2⟩

end Erdos103.Eleven
