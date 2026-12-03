module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.HullDefectScaling
public import Erdos103.CircularityAndWidthStability
public import Erdos103.K3DomainsAndCrystallinity

/-!
# Central Symmetry, `$C_6$` / `$D_6$` Quantization Obstructions, and Annihilation of Odd Support Harmonics

This module formalizes the geometric obstructions forced by point-inversion symmetry (`2 • c₀ - x ∈ A`),
`$C_6$` (`60°` rotational) symmetry (`rot60Vec x ∈ A`), and full `$D_6$` dihedral symmetry:

1. **Circumradius Collapse & Even-Cardinality Central Cavity:**
   Every centrally symmetric finite set `A` around `c₀` lies inside `Metric.closedBall c₀ (diam A / 2)`.
   If `A` is `1`-separated and `Even A.card`, then `c₀ ∉ A` and every point satisfies `1 / 2 ≤ dist x c₀`.
2. **Identical Annihilation of Odd Support Harmonics & Concentric Hull Pinning:**
   For every centrally symmetric `n`-minimiser `A` (`n ≥ 3`) with convex-hull polygon
   `P : CyclicPoly (extremePts A) m`, `steinerCentroid P = c₀`, `centeredOdd P θ = 0` identically,
   and every extreme vertex is pinned to the concentric circular annulus
   `[D / 2 - (1 / 2) √(2 π (√3 / 2 - c_n) D + 2 √3), D / 2]`.
3. **`$C_6$` / `$D_6$` Modulo-6 Quantization & Unit Central Cavity:**
   Every finite `$C_6$`-symmetric set `A` (and hence every `$D_6$`-symmetric set) is centrally
   symmetric around `0`, satisfies `(0 ∈ A ↔ A.card % 6 = 1)` and `A.card % 6 = 0 ∨ A.card % 6 = 1`
   (ruling out `4 / 6` of all integers `n`, including `506` and `1395`), and if `1`-separated
   excludes all nonzero points from the open unit ball `Metric.ball 0 1`.
-/

@[expose] public section

namespace Erdos103

open scoped RealInnerProductSpace
open Erdos103.BezdekFodor8

/-! ### 1. Definitions -/

/-- Point-inversion central symmetry of `A` around `c₀ : Plane` (`2 • c₀ - x ∈ A`). -/
def IsCentrallySymmetric (c₀ : Plane) (A : Finset Plane) : Prop :=
  ∀ x ∈ A, (2 : ℝ) • c₀ - x ∈ A

/-- `$C_6$` (`60°` rotational) symmetry around the origin (`rot60Vec x ∈ A`). -/
def IsC6Symmetric (A : Finset Plane) : Prop :=
  ∀ x ∈ A, rot60Vec x ∈ A

/-- Full dihedral `$D_6$` symmetry around the origin (`rot60Vec`-invariant and `x`-axis reflection-invariant). -/
def IsD6Symmetric (A : Finset Plane) : Prop :=
  (∀ x ∈ A, rot60Vec x ∈ A) ∧ (∀ x ∈ A, (!₂[x 0, -x 1] : Plane) ∈ A)

/-! ### 2. Private Geometric & Integral Helpers -/

private lemma plane_ext_sym {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_plane_sym (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane_sym (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_sym] at h; linarith

private lemma dist_sq_plane_sym (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_sym]
  simp only [PiLp.sub_apply]

private lemma norm_uVec_sym (θ : ℝ) : ‖uVec θ‖ = 1 := by
  have hsq : ‖uVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane_sym]; simp [uVec, Real.cos_sq_add_sin_sq]
  nlinarith only [hsq, norm_nonneg (uVec θ)]

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (f : α → α) : ∀ (n : ℕ) (B : Finset α), B.card = n →
      (∀ x ∈ B, f x ∈ B) → (∀ x ∈ B, f (f x) = x) → (∀ x ∈ B, f x ≠ x) → Even B.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hcard hmem hinv hfpf
    rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    · have hfx : f x ∈ B := hmem x hx
      have hne : f x ≠ x := hfpf x hx
      set B' := (B.erase x).erase (f x)
      have hfx_er : f x ∈ B.erase x := Finset.mem_erase.2 ⟨hne, hfx⟩
      have hcard_er : (B.erase x).card = B.card - 1 := Finset.card_erase_of_mem hx
      have hcard' : B'.card = B.card - 2 := by
        dsimp only [B']
        rw [Finset.card_erase_of_mem hfx_er, hcard_er]
        omega
      have hB_ge2 : 2 ≤ B.card := by
        have hsub : ({x, f x} : Finset α) ⊆ B := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : ({x, f x} : Finset α).card = 2 := Finset.card_pair hne.symm
        exact h2 ▸ Finset.card_le_card hsub
      have hlt : B'.card < n := by omega
      have hmem' : ∀ y ∈ B', f y ∈ B' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.1 hy).1
        have hy2 : y ∈ B.erase x := (Finset.mem_erase.1 hy).2
        have hyx : y ≠ x := (Finset.mem_erase.1 hy2).1
        have hyB : y ∈ B := (Finset.mem_erase.1 hy2).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hmem y hyB⟩⟩
        · intro heq
          have := congrArg f heq
          rw [hinv y hyB, hinv x hx] at this
          exact hyx this
        · intro heq
          have := congrArg f heq
          rw [hinv y hyB] at this
          exact hy1 this
      have hev' : Even B'.card :=
        ih B'.card hlt B' rfl hmem'
          (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
          (fun y hy => hfpf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma isCentrallySymmetric_extremePts {c₀ : Plane} {A : Finset Plane}
    (hsym : IsCentrallySymmetric c₀ A) :
    IsCentrallySymmetric c₀ (extremePts A) := by
  classical
  intro x hx
  have hxA : x ∈ A := extremePts_subset A hx
  have hinv_mem : (2 : ℝ) • c₀ - x ∈ A := hsym x hxA
  simp only [extremePts, Finset.mem_filter] at hx ⊢
  refine ⟨hinv_mem, ?_⟩
  intro hmem_hull
  -- Apply the affine involution `T y = 2 • c₀ - y` to map `A.erase (2 • c₀ - x)` onto `A.erase x`.
  let T : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun y => (2 : ℝ) • c₀ - y
      linear := -LinearMap.id
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.id_apply]
        abel }
  have hT_hull : T ((2 : ℝ) • c₀ - x) ∈
      convexHull ℝ (T '' ((A.erase ((2 : ℝ) • c₀ - x) : Finset Plane) : Set Plane)) := by
    rw [← AffineMap.image_convexHull]
    exact Set.mem_image_of_mem T hmem_hull
  have hTx : T ((2 : ℝ) • c₀ - x) = x := by
    change (2 : ℝ) • c₀ - ((2 : ℝ) • c₀ - x) = x; abel
  have hsub : T '' ((A.erase ((2 : ℝ) • c₀ - x) : Finset Plane) : Set Plane) ⊆
      ((A.erase x : Finset Plane) : Set Plane) := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
    refine ⟨?_, hsym y hy.2⟩
    intro heq
    apply hy.1
    change (2 : ℝ) • c₀ - y = x at heq
    have : y = (2 : ℝ) • c₀ - x := by
      have := congrArg (fun z => (2 : ℝ) • c₀ - z) heq
      simpa using this
    exact this
  rw [hTx] at hT_hull
  have hx_in : x ∈ convexHull ℝ ((A.erase x : Finset Plane) : Set Plane) :=
    convexHull_mono hsub hT_hull
  exact hx.2 hx_in

private lemma supportFun_add_pi_of_isCentrallySymmetric {c₀ : Plane} {E : Finset Plane} {m : ℕ}
    (P : CyclicPoly E m) (hsymE : IsCentrallySymmetric c₀ E) (θ : ℝ) :
    supportFun P (θ + Real.pi) = supportFun P θ - 2 * inner ℝ c₀ (uVec θ) := by
  have hm0 : 0 < m := by have := P.hm; omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · unfold supportFun
    refine Finset.sup'_le hne _ fun i _ => ?_
    have hiE : (2 : ℝ) • c₀ - P.v i ∈ E := hsymE (P.v i) (P.v_mem i)
    obtain ⟨j, hj⟩ := P.v_surj _ hiE
    have hle : inner ℝ (P.v j) (uVec θ) ≤
        Finset.univ.sup' hne (fun k : Fin m => inner ℝ (P.v k) (uVec θ)) :=
      Finset.le_sup' (fun k : Fin m => inner ℝ (P.v k) (uVec θ)) (Finset.mem_univ j)
    have heq : inner ℝ (P.v i) (uVec (θ + Real.pi)) =
        inner ℝ (P.v j) (uVec θ) - 2 * inner ℝ c₀ (uVec θ) := by
      rw [uVec_add_pi, inner_neg_right, hj, inner_sub_left, real_inner_smul_left]
      ring
    linarith
  · have hstep : supportFun P θ ≤ supportFun P (θ + Real.pi) + 2 * inner ℝ c₀ (uVec θ) := by
      unfold supportFun
      refine Finset.sup'_le hne _ fun i _ => ?_
      have hiE : (2 : ℝ) • c₀ - P.v i ∈ E := hsymE (P.v i) (P.v_mem i)
      obtain ⟨j, hj⟩ := P.v_surj _ hiE
      have hle : inner ℝ (P.v j) (uVec (θ + Real.pi)) ≤
          Finset.univ.sup' hne (fun k : Fin m => inner ℝ (P.v k) (uVec (θ + Real.pi))) :=
        Finset.le_sup' (fun k : Fin m => inner ℝ (P.v k) (uVec (θ + Real.pi))) (Finset.mem_univ j)
      have heq : inner ℝ (P.v j) (uVec (θ + Real.pi)) =
          inner ℝ (P.v i) (uVec θ) - 2 * inner ℝ c₀ (uVec θ) := by
        rw [uVec_add_pi, inner_neg_right, hj, inner_sub_left, real_inner_smul_left]
        ring
      linarith
    linarith

private lemma integral_cos_sq_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 = Real.pi / 2 := by
  have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x : ℝ => x / 2 + Real.sin x * Real.cos x / 2) (Real.cos θ ^ 2) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    convert h1.add h2 using 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  simp [Real.sin_pi]

private lemma integral_sin_sq_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
  have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x : ℝ => x / 2 - Real.sin x * Real.cos x / 2) (Real.sin θ ^ 2) θ := fun θ _ => by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / 2)
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2
    convert h1.sub h2 using 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
  simp [Real.sin_pi]

private lemma integral_sin_mul_cos_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ = 0 := by
  have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x : ℝ => Real.sin x ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := fun θ _ => by
    have h := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
  simp [Real.sin_pi]

private lemma det2_tVec_eq_neg_inner_uVec (θ : ℝ) (w : Plane) :
    det2 (tVec θ) w = -inner ℝ w (uVec θ) := by
  rw [inner_plane_sym]
  simp only [det2, tVec, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma rot60Vec_iter_three (x : Plane) : rot60Vec^[3] x = -x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply plane_ext_sym <;>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      rot60Vec, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination (-(3 / 8) * x 0 + (1 / 8) * Real.sqrt 3 * x 1) * h3
  · linear_combination (-(1 / 8) * Real.sqrt 3 * x 0 - (3 / 8) * x 1) * h3

private lemma rot60Vec_iter_six (x : Plane) : rot60Vec^[6] x = x := by
  have h3 := rot60Vec_iter_three x
  have hneg : ∀ y : Plane, rot60Vec (-y) = -rot60Vec y := fun y => by
    apply plane_ext_sym <;>
      simp only [rot60Vec, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hneg3 : rot60Vec^[3] (-x) = -rot60Vec^[3] x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hneg]
  calc rot60Vec^[6] x = rot60Vec^[3] (rot60Vec^[3] x) := by
        rw [← Function.iterate_add_apply]
    _ = rot60Vec^[3] (-x) := by rw [h3]
    _ = -rot60Vec^[3] x := hneg3
    _ = -(-x) := by rw [h3]
    _ = x := neg_neg x

private lemma dist_rot60Vec_eq_norm (x : Plane) : dist (rot60Vec x) x = ‖x‖ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (rot60Vec x) x ^ 2 = ‖x‖ ^ 2 := by
    rw [dist_sq_plane_sym, norm_sq_plane_sym]
    simp only [rot60Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 4) * h3
  nlinarith only [hsq, dist_nonneg (x := rot60Vec x) (y := x), norm_nonneg x]

private lemma rot60Vec_zero : rot60Vec 0 = 0 := by
  apply plane_ext_sym <;>
    simp only [rot60Vec, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma rot60Vec_eq_zero_iff (x : Plane) : rot60Vec x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hnorm : ‖x‖ = 0 := by
      have hd := dist_rot60Vec_eq_norm x
      rw [h, dist_zero_left] at hd
      have hsq : ‖x‖ ^ 2 = 0 := by
        have h0 : (1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1 = 0 := by
          have := congrArg (fun v : Plane => v 0) h
          simpa [rot60Vec] using this
        have h1 : Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1 = 0 := by
          have := congrArg (fun v : Plane => v 1) h
          simpa [rot60Vec] using this
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [norm_sq_plane_sym]
        linear_combination (1 / 2 * x 0 - Real.sqrt 3 / 2 * x 1) * h0 +
          (Real.sqrt 3 / 2 * x 0 + 1 / 2 * x 1) * h1 - ((x 0 ^ 2 + x 1 ^ 2) / 4) * h3
      nlinarith only [hsq, norm_nonneg x]
    exact norm_eq_zero.1 hnorm
  · rintro rfl; exact rot60Vec_zero

private lemma rot60Vec_iter_ne_self {x : Plane} (hx : x ≠ 0) :
    ∀ k : ℕ, 0 < k → k < 6 → rot60Vec^[k] x ≠ x := by
  intro k hk0 hk6 heq
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx2_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by rw [← norm_sq_plane_sym]; positivity
  interval_cases k
  · have hd := dist_rot60Vec_eq_norm x
    rw [Function.iterate_one] at heq
    rw [heq, dist_self] at hd; linarith
  · have h0 := congrArg (fun v : Plane => v 0) heq
    have h1 := congrArg (fun v : Plane => v 1) heq
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      rot60Vec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h0' : -(1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1 = x 0 := by
      linear_combination h0 + (x 0 / 4) * h3
    have h1' : Real.sqrt 3 / 2 * x 0 - (1 / 2 : ℝ) * x 1 = x 1 := by
      linear_combination h1 + (x 1 / 4) * h3
    have hzero : 3 * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
      linear_combination (-2 * x 0) * h0' + (-2 * x 1) * h1'
    linarith
  · rw [rot60Vec_iter_three] at heq
    have : x = 0 := by
      apply plane_ext_sym
      · have := congrArg (fun v : Plane => v 0) heq; simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢; linarith
      · have := congrArg (fun v : Plane => v 1) heq; simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢; linarith
    exact hx this
  · -- `rot60^[4] x = x` implies `rot60^[2] (rot60^[4] x) = rot60^[2] x`, so `x = rot60^[2] x`.
    have h2 : rot60Vec^[2] x = x := by
      have := congrArg (rot60Vec^[2]) heq
      rw [← Function.iterate_add_apply] at this
      simpa [rot60Vec_iter_six] using this.symm
    have h0 := congrArg (fun v : Plane => v 0) h2
    have h1 := congrArg (fun v : Plane => v 1) h2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      rot60Vec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h0' : -(1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1 = x 0 := by
      linear_combination h0 + (x 0 / 4) * h3
    have h1' : Real.sqrt 3 / 2 * x 0 - (1 / 2 : ℝ) * x 1 = x 1 := by
      linear_combination h1 + (x 1 / 4) * h3
    have hzero : 3 * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
      linear_combination (-2 * x 0) * h0' + (-2 * x 1) * h1'
    linarith
  · -- `rot60^[5] x = x` implies `rot60 x = rot60^[6] x = x`.
    have h1 : rot60Vec x = x := by
      have := congrArg rot60Vec heq
      change rot60Vec^[6] x = rot60Vec x at this
      rw [rot60Vec_iter_six] at this
      exact this.symm
    have hd := dist_rot60Vec_eq_norm x
    rw [h1, dist_self] at hd; linarith

private lemma rot60Vec_orbit_inj {x : Plane} (hx : x ≠ 0) :
    Function.Injective (fun k : Fin 6 => rot60Vec^[k.1] x) := by
  have hlt_imp : ∀ a b : Fin 6, a.1 < b.1 → rot60Vec^[a.1] x ≠ rot60Vec^[b.1] x := by
    intro a b hlt hab
    have hk0 : 0 < b.1 - a.1 := by omega
    have hk6 : b.1 - a.1 < 6 := by omega
    have hcomp : rot60Vec^[6 - a.1] (rot60Vec^[a.1] x) = rot60Vec^[6 - a.1] (rot60Vec^[b.1] x) :=
      congrArg (rot60Vec^[6 - a.1]) hab
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hcomp
    have h6a : 6 - a.1 + a.1 = 6 := by omega
    have h6b : 6 - a.1 + b.1 = (b.1 - a.1) + 6 := by omega
    rw [h6a, rot60Vec_iter_six, h6b, Function.iterate_add_apply, rot60Vec_iter_six] at hcomp
    exact rot60Vec_iter_ne_self hx (b.1 - a.1) hk0 hk6 hcomp.symm
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_imp a b hlt hab
  · exact hlt_imp b a hgt hab.symm

private lemma dvd_six_card_of_c6_nonzero :
    ∀ (n : ℕ) (B : Finset Plane), B.card = n →
      (∀ x ∈ B, x ≠ 0) → (∀ x ∈ B, rot60Vec x ∈ B) → 6 ∣ B.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hcard hnz hrot
    rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp⟩
    · have hx0 : x ≠ 0 := hnz x hx
      let O : Finset Plane := Finset.univ.image (fun k : Fin 6 => rot60Vec^[k.1] x)
      have hO_card : O.card = 6 := by
        rw [Finset.card_image_of_injective _ (rot60Vec_orbit_inj hx0), Finset.card_fin]
      have hiter_mem : ∀ (k : ℕ), rot60Vec^[k] x ∈ B := by
        intro k
        induction k with
        | zero => exact hx
        | succ k ihk => rw [Function.iterate_succ_apply']; exact hrot _ ihk
      have hO_sub : O ⊆ B := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
        exact hiter_mem k.1
      have hO_rot : ∀ y ∈ O, rot60Vec y ∈ O := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
        by_cases hk5 : k.1 + 1 < 6
        · exact Finset.mem_image.2 ⟨⟨k.1 + 1, hk5⟩, Finset.mem_univ _, by
            rw [Function.iterate_succ_apply']⟩
        · have hk_eq : k.1 = 5 := by omega
          refine Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [hk_eq]
          change x = rot60Vec^[6] x
          exact (rot60Vec_iter_six x).symm
      set B' := B \ O
      have hcard_eq : B.card = B'.card + O.card := by
        dsimp only [B']
        exact (Finset.card_sdiff_add_card_eq_card hO_sub).symm
      have hlt : B'.card < n := by omega
      have hrot' : ∀ y ∈ B', rot60Vec y ∈ B' := by
        intro y hy
        have hyB : y ∈ B := (Finset.mem_sdiff.1 hy).1
        have hyO : y ∉ O := (Finset.mem_sdiff.1 hy).2
        refine Finset.mem_sdiff.2 ⟨hrot y hyB, ?_⟩
        intro hmemO
        -- If `rot60Vec y ∈ O`, then `y = rot60Vec^[5] (rot60Vec y) ∈ O`.
        have h5 : ∀ (k : ℕ) (z : Plane), z ∈ O → rot60Vec^[k] z ∈ O := by
          intro k
          induction k with
          | zero => intro z hz; exact hz
          | succ k ihk => intro z hz; rw [Function.iterate_succ_apply']; exact hO_rot _ (ihk z hz)
        have hy_back : rot60Vec^[5] (rot60Vec y) ∈ O := h5 5 (rot60Vec y) hmemO
        have hy_eq : rot60Vec^[5] (rot60Vec y) = y := by
          change rot60Vec^[6] y = y
          exact rot60Vec_iter_six y
        rw [hy_eq] at hy_back
        exact hyO hy_back
      have hdvd' : 6 ∣ B'.card :=
        ih B'.card hlt B' rfl (fun y hy => hnz y (Finset.mem_sdiff.1 hy).1) hrot'
      rcases hdvd' with ⟨q, hq⟩
      exact ⟨q + 1, by omega⟩

/-! ### 3. Public Main Theorems -/

/-- **Circumradius Collapse (`≤ D / 2`) Under Central Symmetry:**
Every finite centrally symmetric set `A` around `c₀` lies inside `Metric.closedBall c₀ (diam A / 2)`. -/
theorem subset_closedBall_diam_div_two_of_isCentrallySymmetric {c₀ : Plane} {A : Finset Plane}
    (hsym : IsCentrallySymmetric c₀ A) :
    (A : Set Plane) ⊆ Metric.closedBall c₀ (Metric.diam (A : Set Plane) / 2) := by
  intro x hx
  have hxA : x ∈ A := Finset.mem_coe.1 hx
  have hinv : (2 : ℝ) • c₀ - x ∈ A := hsym x hxA
  have hdist_le : dist x ((2 : ℝ) • c₀ - x) ≤ Metric.diam (A : Set Plane) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx (Finset.mem_coe.2 hinv)
  have hdist_eq : dist x ((2 : ℝ) • c₀ - x) = 2 * dist x c₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - ((2 : ℝ) • c₀ - x) = (2 : ℝ) • (x - c₀) := by
      apply plane_ext_sym <;> simp <;> ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Metric.mem_closedBall]
  linarith

/-- **Even-Cardinality `1 / 2`-Ball Central Cavity Under Central Symmetry:**
Every `1`-separated centrally symmetric set `A` of even cardinality avoids `c₀` and keeps all points
at distance at least `1 / 2` from `c₀`. -/
theorem dist_ge_half_of_isCentrallySymmetric_of_even_card {c₀ : Plane} {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hsym : IsCentrallySymmetric c₀ A)
    (heven : Even A.card) :
    c₀ ∉ A ∧ ∀ x ∈ A, (1 / 2 : ℝ) ≤ dist x c₀ := by
  have hc0 : c₀ ∉ A := by
    intro hmem
    set B := A.erase c₀
    have hB_card : B.card + 1 = A.card := Finset.card_erase_add_one hmem
    have hB_ev : Even B.card :=
      even_card_of_fpf_involution (fun y => (2 : ℝ) • c₀ - y) B.card B rfl
        (fun y hy => by
          have hyne : y ≠ c₀ := (Finset.mem_erase.1 hy).1
          have hyA : y ∈ A := (Finset.mem_erase.1 hy).2
          refine Finset.mem_erase.2 ⟨?_, hsym y hyA⟩
          intro heq
          apply hyne
          apply plane_ext_sym
          · have := congrArg (fun v : Plane => v 0) heq; simp at this; linarith
          · have := congrArg (fun v : Plane => v 1) heq; simp at this; linarith)
        (fun y _ => by abel)
        (fun y hy heq => by
          have hyne : y ≠ c₀ := (Finset.mem_erase.1 hy).1
          apply hyne
          apply plane_ext_sym
          · have := congrArg (fun v : Plane => v 0) heq; simp at this; linarith
          · have := congrArg (fun v : Plane => v 1) heq; simp at this; linarith)
    rcases heven with ⟨k, hk⟩
    rcases hB_ev with ⟨j, hj⟩
    omega
  refine ⟨hc0, fun x hx => ?_⟩
  have hinv : (2 : ℝ) • c₀ - x ∈ A := hsym x hx
  have hne : x ≠ (2 : ℝ) • c₀ - x := by
    intro heq
    apply hc0
    have hxc : x = c₀ := by
      apply plane_ext_sym
      · have := congrArg (fun v : Plane => v 0) heq; simp at this; linarith
      · have := congrArg (fun v : Plane => v 1) heq; simp at this; linarith
    exact hxc ▸ hx
  have h1 : (1 : ℝ) ≤ dist x ((2 : ℝ) • c₀ - x) := by
    have he := hsep hx hinv hne
    dsimp only at he
    rw [edist_dist] at he
    exact ENNReal.one_le_ofReal.1 he
  have hdist_eq : dist x ((2 : ℝ) • c₀ - x) = 2 * dist x c₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - ((2 : ℝ) • c₀ - x) = (2 : ℝ) • (x - c₀) := by
      apply plane_ext_sym <;> simp <;> ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- **Identical Odd-Support Annihilation & Concentric Circular Hull Pinning (`∀ n ≥ 3`):**
For any centrally symmetric `n`-minimiser `A` around `c₀` with hull `P : CyclicPoly (extremePts A) m`,
`steinerCentroid P = c₀`, `centeredOdd P θ = 0` identically, and every extreme vertex lies inside
the concentric annulus `[D / 2 - (1 / 2) √(2 π (√3 / 2 - c_n) D + 2 √3), D / 2]` around `c₀`. -/
theorem steinerCentroid_eq_and_centeredOdd_eq_zero_of_isCentrallySymmetric {n m : ℕ} (hn : 3 ≤ n)
    {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A)
    (hsym : IsCentrallySymmetric c₀ A)
    (P : BezdekFodor8.CyclicPoly (BezdekFodor8.extremePts A) m) :
    steinerCentroid P = c₀ ∧
    (∀ θ : ℝ, centeredOdd P θ = 0) ∧
    (∀ i : Fin m,
      minDiam n / 2 - (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) *
        minDiam n + 2 * Real.sqrt 3) ≤ dist (P.v i) c₀ ∧
      dist (P.v i) c₀ ≤ minDiam n / 2) := by
  have hsymE : IsCentrallySymmetric c₀ (extremePts A) := isCentrallySymmetric_extremePts hsym
  have hodd_eq : ∀ θ : ℝ, oddSupportFun P θ = inner ℝ c₀ (uVec θ) := fun θ => by
    unfold oddSupportFun
    rw [supportFun_add_pi_of_isCentrallySymmetric P hsymE θ]
    ring
  have hcent : steinerCentroid P = c₀ := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    apply plane_ext_sym
    · simp only [steinerCentroid, Matrix.cons_val_zero]
      have hfn : (fun θ : ℝ => oddSupportFun P θ * Real.cos θ) =
          fun θ => c₀ 0 * Real.cos θ ^ 2 + c₀ 1 * (Real.sin θ * Real.cos θ) := by
        ext θ; rw [hodd_eq θ, inner_plane_sym]; simp [uVec]; ring
      have hint1 : IntervalIntegrable (fun θ : ℝ => c₀ 0 * Real.cos θ ^ 2) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ : ℝ => c₀ 1 * (Real.sin θ * Real.cos θ)) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
      rw [hfn, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_sq_pi, integral_sin_mul_cos_pi]
      field_simp [hpi_ne]; ring
    · simp only [steinerCentroid, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hfn : (fun θ : ℝ => oddSupportFun P θ * Real.sin θ) =
          fun θ => c₀ 0 * (Real.sin θ * Real.cos θ) + c₀ 1 * Real.sin θ ^ 2 := by
        ext θ; rw [hodd_eq θ, inner_plane_sym]; simp [uVec]; ring
      have hint1 : IntervalIntegrable (fun θ : ℝ => c₀ 0 * (Real.sin θ * Real.cos θ)) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ : ℝ => c₀ 1 * Real.sin θ ^ 2) MeasureTheory.volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
      rw [hfn, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sin_mul_cos_pi, integral_sin_sq_pi]
      field_simp [hpi_ne]; ring
  have hco_zero : ∀ θ : ℝ, centeredOdd P θ = 0 := fun θ => by
    unfold centeredOdd
    rw [hodd_eq θ, hcent, sub_self]
  refine ⟨hcent, hco_zero, fun i => ?_⟩
  have hup : dist (P.v i) c₀ ≤ minDiam n / 2 := by
    have hmem : P.v i ∈ (A : Set Plane) := Finset.mem_coe.2 (extremePts_subset A (P.v_mem i))
    have hball := subset_closedBall_diam_div_two_of_isCentrallySymmetric hsym hmem
    rw [Metric.mem_closedBall, hA.diam_eq] at hball
    exact hball
  -- For the lower bound, evaluate `widthFun P` at the outward normal `α i.castSucc` of edge `i`.
  obtain ⟨α, _, _, _, ht_edge⟩ := cyclicPoly_edge_angles_public P
  set θ := α i.castSucc
  have hm0 : 0 < m := by have := P.hm; omega
  have hL_pos : 0 < dist (P.v i) (P.v (cyclicNext hm0 i)) :=
    dist_pos.2 fun h => cyclicNext_ne_self (by have := P.hm; omega) i (P.v_inj h.symm)
  have hsup_eq : supportFun P θ = inner ℝ (P.v i) (uVec θ) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    apply le_antisymm
    · unfold supportFun
      refine Finset.sup'_le hne _ fun j _ => ?_
      have hdet := P.support_nonneg i (P.v j) (subset_convexHull ℝ _ (Finset.mem_coe.2 (P.v_mem j)))
      rw [ht_edge i] at hdet
      have hdet_eq : det2 (dist (P.v i) (P.v (cyclicNext hm0 i)) • tVec θ) (P.v j - P.v i) =
          -dist (P.v i) (P.v (cyclicNext hm0 i)) * inner ℝ (P.v j - P.v i) (uVec θ) := by
        have hlin : det2 (dist (P.v i) (P.v (cyclicNext hm0 i)) • tVec θ) (P.v j - P.v i) =
            dist (P.v i) (P.v (cyclicNext hm0 i)) * det2 (tVec θ) (P.v j - P.v i) := by
          simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hlin, det2_tVec_eq_neg_inner_uVec]; ring
      rw [hdet_eq, inner_sub_left] at hdet
      nlinarith only [hdet, hL_pos]
    · exact Finset.le_sup' (fun k : Fin m => inner ℝ (P.v k) (uVec θ)) (Finset.mem_univ i)
  have hw_le : widthFun P θ ≤ 2 * dist (P.v i) c₀ := by
    unfold widthFun
    rw [supportFun_add_pi_of_isCentrallySymmetric P hsymE θ, hsup_eq]
    have hcs : inner ℝ (P.v i - c₀) (uVec θ) ≤ ‖P.v i - c₀‖ * ‖uVec θ‖ :=
      real_inner_le_norm (P.v i - c₀) (uVec θ)
    rw [norm_uVec_sym, mul_one, ← dist_eq_norm, inner_sub_left] at hcs
    linarith
  have hw_ge := directional_width_ge_of_isMinimiser hn hA P θ
  exact ⟨by linarith, hup⟩

/-- **`$C_6$ / $D_6$` Modulo-6 Quantization Obstruction (`n % 6 ∈ {0, 1}`) & Unit Central Cavity:**
Every finite `$C_6$`-symmetric set `A` is centrally symmetric around `0`, satisfies
`(0 ∈ A ↔ A.card % 6 = 1)` and `A.card % 6 = 0 ∨ A.card % 6 = 1`, and if `1`-separated places
every nonzero point outside `Metric.ball 0 1` (`1 ≤ ‖x‖`). -/
theorem isCentrallySymmetric_zero_and_mod_six_and_unitCavity_of_isC6Symmetric {A : Finset Plane}
    (hc6 : IsC6Symmetric A) :
    IsCentrallySymmetric 0 A ∧
    ((0 : Plane) ∈ A ↔ A.card % 6 = 1) ∧
    (A.card % 6 = 0 ∨ A.card % 6 = 1) ∧
    (IsSeparated' 1 (A : Set Plane) → ∀ x ∈ A, x ≠ 0 → (1 : ℝ) ≤ ‖x‖) := by
  have hsym0 : IsCentrallySymmetric 0 A := by
    intro x hx
    have h1 : rot60Vec x ∈ A := hc6 x hx
    have h2 : rot60Vec (rot60Vec x) ∈ A := hc6 _ h1
    have h3 : rot60Vec (rot60Vec (rot60Vec x)) ∈ A := hc6 _ h2
    have hneg : rot60Vec (rot60Vec (rot60Vec x)) = -x := rot60Vec_iter_three x
    rw [hneg] at h3
    simpa using h3
  set B := A.erase 0
  have hB_dvd : 6 ∣ B.card :=
    dvd_six_card_of_c6_nonzero B.card B rfl
      (fun x hx => (Finset.mem_erase.1 hx).1)
      (fun x hx => by
        have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
        have hxA : x ∈ A := (Finset.mem_erase.1 hx).2
        refine Finset.mem_erase.2 ⟨?_, hc6 x hxA⟩
        intro h0; exact hx0 ((rot60Vec_eq_zero_iff x).1 h0))
  rcases hB_dvd with ⟨q, hq⟩
  have hmod_iff : (0 : Plane) ∈ A ↔ A.card % 6 = 1 := by
    by_cases h0 : (0 : Plane) ∈ A
    · have hcard : B.card + 1 = A.card := Finset.card_erase_add_one h0
      constructor
      · intro _; omega
      · intro _; exact h0
    · have hcard : B.card = A.card := by
        dsimp only [B]; rw [Finset.erase_eq_of_notMem h0]
      constructor
      · intro h; exact absurd h h0
      · intro hmod; omega
  have hmod_or : A.card % 6 = 0 ∨ A.card % 6 = 1 := by
    by_cases h0 : (0 : Plane) ∈ A
    · exact Or.inr (hmod_iff.1 h0)
    · have hcard : B.card = A.card := by
        dsimp only [B]; rw [Finset.erase_eq_of_notMem h0]
      exact Or.inl (by omega)
  have hcav : IsSeparated' 1 (A : Set Plane) → ∀ x ∈ A, x ≠ 0 → (1 : ℝ) ≤ ‖x‖ := by
    intro hsep x hx hx0
    have hrx : rot60Vec x ∈ A := hc6 x hx
    have hne : rot60Vec x ≠ x := by
      intro heq
      have hd := dist_rot60Vec_eq_norm x
      rw [heq, dist_self] at hd
      exact hx0 (norm_eq_zero.1 hd.symm)
    have h1 : (1 : ℝ) ≤ dist (rot60Vec x) x := by
      have he := hsep hrx hx hne
      dsimp only at he
      rw [edist_dist] at he
      exact ENNReal.one_le_ofReal.1 he
    rwa [dist_rot60Vec_eq_norm] at h1
  exact ⟨hsym0, hmod_iff, hmod_or, hcav⟩

/-- **No `$D_6$`-Symmetric Configurations for `n % 6 ∈ {2, 3, 4, 5}`:**
For `4 / 6` of all positive integers `n` (including `n = 506` and `n = 1395`), no `$D_6$`-symmetric
`n`-point configuration exists in `ℝ²`. -/
theorem not_exists_isD6Symmetric_of_mod_six_notMem {n : ℕ}
    (hmod : n % 6 ≠ 0 ∧ n % 6 ≠ 1) :
    ¬ ∃ A : Finset Plane, A.card = n ∧ IsD6Symmetric A := by
  rintro ⟨A, hcard, hsym⟩
  have hor := (isCentrallySymmetric_zero_and_mod_six_and_unitCavity_of_isC6Symmetric hsym.1).2.2.1
  rw [hcard] at hor
  rcases hor with h0 | h1
  · exact hmod.1 h0
  · exact hmod.2 h1

end Erdos103
