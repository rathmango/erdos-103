module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Bateman–Erdős (1951) Classification (`n = 5, 6, 7`) & Sharp Threshold at `n = 8`

Self-contained, strictly `sorry`-free Lean 4 formalization of the exact minimal diameters and
uniqueness theorems of P. Bateman and P. Erdős (*"Geometrical extrema suggested by a lemma of
Besicovitch"*, *Amer. Math. Monthly* **58** (1951), 306–314) for `n = 5, 6, 7`, combined with
`Erdos103.SmallN` (`n ≤ 4`) and `Erdos103.BezdekFodor8` (`n = 8`) to prove the exact onset of
non-uniqueness for Erdős Problem #103:

* `minDiam_five : minDiam 5 = (1 + Real.sqrt 5) / 2` and `h_five : h 5 = 1`
* `minDiam_six : minDiam 6 = Real.sqrt ((5 + Real.sqrt 5) / 2)` and `h_six : h 6 = 1`
* `minDiam_seven : minDiam 7 = 2` and `h_seven : h 7 = 1`
* `h_eq_one_of_le_seven : ∀ {n : ℕ}, n ≤ 7 → h n = 1`
* `least_n_two_le_h : IsLeast {n : ℕ | (2 : ℕ∞) ≤ h n} 8`
* `least_n_h_eq_top : IsLeast {n : ℕ | h n = ⊤} 8`
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103

namespace BatemanErdos

open BezdekFodor8

/-! ### 1. Exact Closed-Form Trig Identities, Planar Polar Helpers, and Radial Ordering -/

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  dsimp [phi]; nlinarith only [sqrt5_sq]

private lemma phi_pos : 0 < phi := by
  dsimp [phi]; linarith [Real.sqrt_nonneg 5]

private lemma one_lt_phi : 1 < phi := by
  dsimp [phi]
  have h : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
  linarith

private lemma phi_lt_two : phi < 2 := by
  dsimp [phi]
  have h : Real.sqrt 5 < 3 := by
    nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
  linarith

private lemma sin_pi_div_ten_eq : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  have hcos := Real.cos_pi_div_five
  have h2 : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
  rw [h2, Real.cos_two_mul'] at hcos
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 10)
  have hsq : Real.sin (Real.pi / 10) ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 := by
    have h1 : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by linarith
    rw [h1]; nlinarith only [sqrt5_sq]
  have hpos1 : 0 ≤ Real.sin (Real.pi / 10) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos2 : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
    have : (1 : ℝ) ≤ Real.sqrt 5 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
    linarith
  nlinarith only [hsq, hpos1, hpos2]

private lemma inv_two_sin_pi_div_ten : 1 / (2 * Real.sin (Real.pi / 10)) = phi := by
  rw [sin_pi_div_ten_eq]
  have hpos : 0 < (Real.sqrt 5 - 1) / 4 := by
    have : (1 : ℝ) < Real.sqrt 5 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
    linarith
  rw [div_eq_iff (by positivity)]
  dsimp [phi]
  nlinarith only [sqrt5_sq]

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith only [sqrt5_sq]

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]; ring

private lemma two_sin_two_pi_div_five_sq :
    (2 * Real.sin (2 * Real.pi / 5)) ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos_two_pi_div_five] at hsc
  nlinarith only [hsc, sqrt5_sq]

private lemma two_sin_two_pi_div_five_eq :
    2 * Real.sin (2 * Real.pi / 5) = Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  have hnn : 0 ≤ 2 * Real.sin (2 * Real.pi / 5) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
  have hsq : (2 * Real.sin (2 * Real.pi / 5)) ^ 2 = Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 2 := by
    rw [two_sin_two_pi_div_five_sq, Real.sq_sqrt (by positivity)]
  nlinarith only [hnn, hsq, Real.sqrt_nonneg ((5 + Real.sqrt 5) / 2)]

private lemma sin_pi_div_twelve_sq : (2 * Real.sin (Real.pi / 12)) ^ 2 = 2 - Real.sqrt 3 := by
  have hcos := Real.cos_pi_div_six
  have h2 : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
  rw [h2, Real.cos_two_mul'] at hcos
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
  linarith

private lemma sin_pi_div_eight_bound : 16 * Real.sin (Real.pi / 8) < 62 / 10 := by
  have hcos := Real.cos_pi_div_four
  have h2 : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
  rw [h2, Real.cos_two_mul'] at hcos
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have hsq : (16 * Real.sin (Real.pi / 8)) ^ 2 = 128 - 64 * Real.sqrt 2 := by linarith
  have hrt2 : (90 : ℝ) < 64 * Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [this, Real.sqrt_nonneg 2]
  have hnn : 0 ≤ 16 * Real.sin (Real.pi / 8) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
  nlinarith only [hsq, hrt2, hnn]

private lemma inner_uVec (α β : ℝ) : inner ℝ (uVec α) (uVec β) = Real.cos (β - α) := by
  rw [inner_plane_eq]
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]; ring

private lemma inner_tVec (α β : ℝ) : inner ℝ (tVec α) (tVec β) = Real.cos (β - α) := by
  rw [inner_plane_eq]
  simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]; ring

private lemma inner_uVec_tVec (θ : ℝ) : inner ℝ (uVec θ) (tVec θ) = 0 := by
  rw [inner_plane_eq]
  simp only [uVec, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma tVec_add_eq (φ ψ : ℝ) :
    tVec (φ + ψ) = (-Real.sin ψ) • uVec φ + Real.cos ψ • tVec φ := by
  apply plane_ext
  · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    rw [Real.sin_add]; ring
  · simp only [uVec, tVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.cos_add]; ring

private lemma dist_sq_polar {p₀ u v : Plane} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hu : u - p₀ = r₁ • uVec θ₁) (hv : v - p₀ = r₂ • uVec θ₂) :
    dist u v ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
  have hsub : u - v = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by
    calc u - v = (u - p₀) - (v - p₀) := by abel
      _ = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by rw [hu, hv]
  rw [dist_eq_norm, hsub, norm_sq_plane]
  simp only [uVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  have hcos := Real.cos_sub θ₂ θ₁
  linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2 + 2 * r₁ * r₂ * hcos

/-- Helper: `dist (uVec α) (uVec β) ^ 2 = 2 - 2 * cos (β - α)`. -/
private lemma dist_sq_uVec (α β : ℝ) : dist (uVec α) (uVec β) ^ 2 = 2 - 2 * Real.cos (β - α) := by
  have h := dist_sq_polar (p₀ := 0) (u := uVec α) (v := uVec β) (r₁ := 1) (r₂ := 1) (θ₁ := α) (θ₂ := β)
    (by simp) (by simp)
  linarith

/-- Radial cyclic ordering of a 1-separated `m`-point set `E` around an interior reference point
`p₀` whose distances to `E` lie in `[1, 2)`. -/
private lemma exists_radialOrder {E : Finset Plane} {m : ℕ} (hm : 2 ≤ m) (hcard : E.card = m)
    {p₀ : Plane} (hsep : IsSeparated' 1 (E : Set Plane))
    (hr_ge : ∀ v ∈ E, 1 ≤ dist p₀ v) (hr_lt : ∀ v ∈ E, dist p₀ v < 2) :
    ∃ (v : Fin m → Plane) (φ : Fin (m + 1) → ℝ),
      (∀ i, v i ∈ E) ∧ Function.Injective v ∧ (∀ x ∈ E, ∃ i, v i = x) ∧
      StrictMono φ ∧ φ (Fin.last m) = φ 0 + 2 * Real.pi ∧
      ∀ i : Fin m, v i - p₀ = dist p₀ (v i) • uVec (φ i.castSucc) := by
  classical
  have hm0 : 0 < m := by omega
  have hsep_d := (isSeparated'_one_iff_dist (E : Set Plane)).1 hsep
  let eE : Fin m ≃ E := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let w0 : Fin m → Plane := fun i => (eE i).1
  let ang0 : Fin m → ℝ := fun i => angle2 (w0 i - p₀)
  have hang_inj : Function.Injective ang0 := by
    intro i j hij
    by_contra hne
    have hwne : w0 i ≠ w0 j := fun h => hne (eE.injective (Subtype.ext h))
    have hd1 : 1 ≤ dist (w0 i) (w0 j) := hsep_d (eE i).2 (eE j).2 hwne
    have hri : 1 ≤ dist p₀ (w0 i) ∧ dist p₀ (w0 i) < 2 := ⟨hr_ge _ (eE i).2, hr_lt _ (eE i).2⟩
    have hrj : 1 ≤ dist p₀ (w0 j) ∧ dist p₀ (w0 j) < 2 := ⟨hr_ge _ (eE j).2, hr_lt _ (eE j).2⟩
    have hwi : w0 i - p₀ = dist p₀ (w0 i) • uVec (ang0 i) := by
      have h := eq_norm_smul_uVec_angle2 (w0 i - p₀)
      rwa [← dist_eq_norm, dist_comm] at h
    have hwj : w0 j - p₀ = dist p₀ (w0 j) • uVec (ang0 j) := by
      have h := eq_norm_smul_uVec_angle2 (w0 j - p₀)
      rwa [← dist_eq_norm, dist_comm] at h
    have hdsq := dist_sq_polar hwi hwj
    rw [hij, sub_self, Real.cos_zero] at hdsq
    nlinarith only [hd1, hri.1, hri.2, hrj.1, hrj.2, hdsq]
  let σ : Equiv.Perm (Fin m) := Tuple.sort ang0
  let v : Fin m → Plane := fun i => w0 (σ i)
  have hv_mem : ∀ i, v i ∈ E := fun i => (eE (σ i)).2
  have hv_inj : Function.Injective v := fun i j hij =>
    σ.injective (eE.injective (Subtype.ext hij))
  have hv_surj : ∀ x ∈ E, ∃ i, v i = x := fun x hx =>
    ⟨σ.symm (eE.symm ⟨x, hx⟩), by simp [v, w0]⟩
  have hmono_ang : Monotone (ang0 ∘ σ) := Tuple.monotone_sort ang0
  have hstrict_ang : StrictMono (ang0 ∘ σ) :=
    hmono_ang.strictMono_of_injective (hang_inj.comp σ.injective)
  let φ : Fin (m + 1) → ℝ := fun k =>
    if hk : k.1 < m then ang0 (σ ⟨k.1, hk⟩) else ang0 (σ ⟨0, hm0⟩) + 2 * Real.pi
  have hφ_cast : ∀ i : Fin m, φ i.castSucc = ang0 (σ i) := fun i => by
    simp only [φ, Fin.val_castSucc, i.2, ↓reduceDIte]
  have hφ_last : φ (Fin.last m) = φ 0 + 2 * Real.pi := by
    have h0 : φ 0 = ang0 (σ ⟨0, hm0⟩) := by
      simpa using hφ_cast ⟨0, hm0⟩
    simp only [φ, Fin.val_last, lt_irrefl, ↓reduceDIte, h0]
  have hφ_strict : StrictMono φ := by
    intro a b hab
    by_cases hb : b.1 < m
    · have ha : a.1 < m := lt_trans hab hb
      simp only [φ, ha, hb, ↓reduceDIte]
      exact hstrict_ang (Fin.mk_lt_mk.2 hab)
    · have ha : a.1 < m := by omega
      simp only [φ, ha, hb, ↓reduceDIte]
      have h1 := angle2_mem_Ioc (w0 (σ ⟨a.1, ha⟩) - p₀)
      have h2 := angle2_mem_Ioc (w0 (σ ⟨0, hm0⟩) - p₀)
      dsimp [ang0]
      linarith
  refine ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_last, fun i => ?_⟩
  rw [hφ_cast i]
  have h := eq_norm_smul_uVec_angle2 (v i - p₀)
  rwa [← dist_eq_norm, dist_comm] at h

/-- If `p₀ ∈ conv E`, no cyclic radial gap around `p₀` can strictly exceed `π`. -/
private lemma radialOrder_gap_le_pi {E : Finset Plane} {m : ℕ} (_hm : 2 ≤ m)
    {p₀ : Plane} (hp₀ : p₀ ∈ convexHull ℝ (E : Set Plane))
    {v : Fin m → Plane} {φ : Fin (m + 1) → ℝ}
    (hv_mem : ∀ i, v i ∈ E) (hv_inj : Function.Injective v) (hv_surj : ∀ x ∈ E, ∃ i, v i = x)
    (hφ_strict : StrictMono φ) (hφ_wrap : φ (Fin.last m) = φ 0 + 2 * Real.pi)
    (hpolar : ∀ i : Fin m, v i - p₀ = dist p₀ (v i) • uVec (φ i.castSucc))
    (hr_pos : ∀ i : Fin m, 0 < dist p₀ (v i)) :
    ∀ i : Fin m, φ i.succ - φ i.castSucc ≤ Real.pi := by
  classical
  intro i
  by_contra hgt
  push Not at hgt
  set mid : ℝ := (φ i.succ + (φ i.castSucc + 2 * Real.pi)) / 2 with hmid_def
  have hpos_all : ∀ k : Fin m, 0 < inner ℝ (uVec mid) (v k - p₀) := by
    intro k
    rw [hpolar k, real_inner_smul_right, inner_uVec]
    have hcos_pos : 0 < Real.cos (φ k.castSucc - mid) := by
      by_cases hk : k.1 ≤ i.1
      · have hre : φ k.castSucc - mid = (φ k.castSucc + 2 * Real.pi - mid) - 2 * Real.pi := by ring
        rw [hre, Real.cos_sub_two_pi]
        have hlo : φ 0 ≤ φ k.castSucc := hφ_strict.monotone (Fin.zero_le _)
        have hhi : φ k.castSucc ≤ φ i.castSucc :=
          hφ_strict.monotone (Fin.mk_le_mk.2 (by simpa using hk))
        have hlt_pi2 : -(Real.pi / 2) < φ k.castSucc + 2 * Real.pi - mid := by
          have h1 : φ i.succ ≤ φ (Fin.last m) := hφ_strict.monotone (Fin.le_last _)
          linarith
        have hlt_pi2' : φ k.castSucc + 2 * Real.pi - mid < Real.pi / 2 := by
          linarith
        exact Real.cos_pos_of_mem_Ioo ⟨hlt_pi2, hlt_pi2'⟩
      · have hge : i.succ ≤ k.castSucc := Fin.mk_le_mk.2 (by simp; omega)
        have hlo : φ i.succ ≤ φ k.castSucc := hφ_strict.monotone hge
        have hhi : φ k.castSucc ≤ φ (Fin.last m) := hφ_strict.monotone (Fin.le_last _)
        have h0 : φ 0 ≤ φ i.castSucc := hφ_strict.monotone (Fin.zero_le _)
        have h1 : -(Real.pi / 2) < φ k.castSucc - mid := by linarith
        have h2 : φ k.castSucc - mid < Real.pi / 2 := by linarith
        exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
    exact mul_pos (hr_pos k) hcos_pos
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp₀
  have hE_eq : E = Finset.univ.image v := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => hv_surj x hx, fun ⟨k, hk⟩ => hk ▸ hv_mem k⟩
  have hsum_zero : ∑ k : Fin m, lam (v k) * inner ℝ (uVec mid) (v k - p₀) = 0 := by
    have h1 : ∑ x ∈ E, lam x • (x - p₀) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hlamp, ← Finset.sum_smul, hlam1, one_smul, sub_self]
    have h2 : inner ℝ (uVec mid) (∑ x ∈ E, lam x • (x - p₀)) = 0 := by
      rw [h1, inner_zero_right]
    rw [inner_sum] at h2
    rw [hE_eq, Finset.sum_image (fun _ _ _ _ h => hv_inj h)] at h2
    simpa [real_inner_smul_right] using h2
  have hex : ∃ k : Fin m, 0 < lam (v k) := by
    by_contra h0; push Not at h0
    have htot : ∑ x ∈ E, lam x = 0 := by
      rw [hE_eq, Finset.sum_image (fun _ _ _ _ h => hv_inj h)]
      exact Finset.sum_eq_zero (fun k _ => le_antisymm (h0 k) (hlam0 (v k) (hv_mem k)))
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hstrict : ∑ _k : Fin m, (0 : ℝ) < ∑ k : Fin m, lam (v k) * inner ℝ (uVec mid) (v k - p₀) :=
    Finset.sum_lt_sum (fun k _ => mul_nonneg (hlam0 (v k) (hv_mem k)) (hpos_all k).le)
      ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (hpos_all k₀)⟩
  simp only [Finset.sum_const_zero] at hstrict
  linarith

/-! ### 2. `n = 5`: Exact Minimal Diameter `φ = (1 + √5) / 2` and Uniqueness `h 5 = 1` -/

/-- Canonical unit-side regular pentagon vertices `v_k = ∑_{j < k} tVec (j * 2π / 5)`. -/
private noncomputable def pent5Vert (k : Fin 5) : Plane :=
  ∑ j ∈ Finset.range k.1, tVec ((j : ℝ) * (2 * Real.pi / 5))

private lemma sum_five_tVec : ∑ j ∈ Finset.range 5, tVec ((j : ℝ) * (2 * Real.pi / 5)) = 0 := by
  have hsum : ∑ j ∈ Finset.range 5, tVec ((j : ℝ) * (2 * Real.pi / 5)) =
      tVec 0 + tVec (2 * Real.pi / 5) + tVec (4 * Real.pi / 5) +
      tVec (6 * Real.pi / 5) + tVec (8 * Real.pi / 5) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ((0 : ℕ) : ℝ) * (2 * Real.pi / 5) = 0 := by norm_num
    have h1 : ((1 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by norm_num
    have h2 : ((2 : ℕ) : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by push_cast; ring
    have h3 : ((3 : ℕ) : ℝ) * (2 * Real.pi / 5) = 6 * Real.pi / 5 := by push_cast; ring
    have h4 : ((4 : ℕ) : ℝ) * (2 * Real.pi / 5) = 8 * Real.pi / 5 := by push_cast; ring
    rw [h0, h1, h2, h3, h4]
  rw [hsum]
  have hs6 : Real.sin (6 * Real.pi / 5) = -Real.sin (4 * Real.pi / 5) := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hs8 : Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hc6 : Real.cos (6 * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have hc8 : Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  apply plane_ext
  · simp only [tVec, PiLp.add_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      Real.sin_zero, hs6, hs8]; ring
  · simp only [tVec, PiLp.add_apply, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.cos_zero, hc6, hc8, cos_two_pi_div_five, cos_four_pi_div_five]; ring

private lemma norm_tVec_add_step (θ : ℝ) :
    ‖tVec θ + tVec (θ + 2 * Real.pi / 5)‖ = phi := by
  have hsq : ‖tVec θ + tVec (θ + 2 * Real.pi / 5)‖ ^ 2 = phi ^ 2 := by
    rw [norm_sq_plane]
    simp only [tVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq (θ + 2 * Real.pi / 5)
    have hcos : Real.cos (2 * Real.pi / 5) =
        Real.cos (θ + 2 * Real.pi / 5) * Real.cos θ +
        Real.sin (θ + 2 * Real.pi / 5) * Real.sin θ := by
      have := Real.cos_sub (θ + 2 * Real.pi / 5) θ
      rwa [show θ + 2 * Real.pi / 5 - θ = 2 * Real.pi / 5 by ring] at this
    have hc2 := cos_two_pi_div_five
    have hphi2 : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
      rw [phi_sq]; dsimp [phi]; ring
    linear_combination h1 + h2 - 2 * hcos + 2 * hc2 - hphi2
  nlinarith only [hsq, norm_nonneg (tVec θ + tVec (θ + 2 * Real.pi / 5)), phi_pos]

private lemma pent5Vert_dist_bounds (j k : Fin 5) (hjk : j ≠ k) :
    1 ≤ dist (pent5Vert j) (pent5Vert k) ∧ dist (pent5Vert j) (pent5Vert k) ≤ phi := by
  have hsym : ∀ a b : Fin 5, a.1 < b.1 →
      dist (pent5Vert a) (pent5Vert b) = 1 ∨ dist (pent5Vert a) (pent5Vert b) = phi := by
    intro a b hab
    have hdiff : pent5Vert b - pent5Vert a =
        ∑ r ∈ Finset.Ico a.1 b.1, tVec ((r : ℝ) * (2 * Real.pi / 5)) := by
      dsimp [pent5Vert]
      have hsplit : ∑ r ∈ Finset.range b.1, tVec ((r : ℝ) * (2 * Real.pi / 5)) =
          (∑ r ∈ Finset.range a.1, tVec ((r : ℝ) * (2 * Real.pi / 5))) +
          ∑ r ∈ Finset.Ico a.1 b.1, tVec ((r : ℝ) * (2 * Real.pi / 5)) := by
        rw [show Finset.range b.1 = Finset.Ico 0 b.1 by ext; simp,
          show Finset.range a.1 = Finset.Ico 0 a.1 by ext; simp,
          Finset.sum_Ico_consecutive _ (Nat.zero_le a.1) hab.le]
      rw [hsplit]; abel
    have hdist_eq : dist (pent5Vert a) (pent5Vert b) =
        ‖∑ r ∈ Finset.Ico a.1 b.1, tVec ((r : ℝ) * (2 * Real.pi / 5))‖ := by
      rw [dist_comm, dist_eq_norm, hdiff]
    rw [hdist_eq]
    have hcase : b.1 - a.1 = 1 ∨ b.1 - a.1 = 2 ∨ b.1 - a.1 = 3 ∨ b.1 - a.1 = 4 := by omega
    rcases hcase with h1 | h2 | h3 | h4
    · left
      have hb : b.1 = a.1 + 1 := by omega
      rw [hb, Finset.sum_Ico_succ_top (le_refl a.1), Finset.Ico_self, Finset.sum_empty, zero_add]
      exact norm_tVec _
    · right
      have hb : b.1 = a.1 + 2 := by omega
      rw [hb, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (le_refl a.1),
        Finset.Ico_self, Finset.sum_empty, zero_add]
      have harg : ((a.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / 5) =
          (a.1 : ℝ) * (2 * Real.pi / 5) + 2 * Real.pi / 5 := by push_cast; ring
      rw [harg]; exact norm_tVec_add_step _
    · right
      -- Complementary sum of 2 terms has identical norm since total sum of 5 terms is 0
      have hb : b.1 = a.1 + 3 := by omega
      have ha01 : a.1 = 0 ∨ a.1 = 1 := by omega
      have hcomp : ∑ r ∈ Finset.Ico a.1 b.1, tVec ((r : ℝ) * (2 * Real.pi / 5)) =
          -(tVec ((b.1 : ℝ) * (2 * Real.pi / 5)) + tVec (((b.1 : ℝ) * (2 * Real.pi / 5)) + 2 * Real.pi / 5)) := by
        rcases ha01 with ha0 | ha1
        · have hb3 : b.1 = 3 := by omega
          rw [ha0, hb3]
          have h5 := sum_five_tVec
          have hexp : ∑ r ∈ Finset.range 5, tVec ((r : ℝ) * (2 * Real.pi / 5)) =
              (∑ r ∈ Finset.Ico (0 : ℕ) 3, tVec ((r : ℝ) * (2 * Real.pi / 5))) +
              (tVec ((3 : ℝ) * (2 * Real.pi / 5)) + tVec ((4 : ℝ) * (2 * Real.pi / 5))) := by
            rw [show Finset.range 5 = Finset.Ico (0 : ℕ) 5 by ext; simp,
              ← Finset.sum_Ico_consecutive _ (Nat.zero_le 3) (by decide : (3 : ℕ) ≤ 5),
              Finset.sum_Ico_succ_top (by decide : (3 : ℕ) ≤ 4),
              Finset.sum_Ico_succ_top (le_refl (3 : ℕ)),
              Finset.Ico_self, Finset.sum_empty, zero_add]
            push_cast; abel
          rw [hexp] at h5
          have h4 : (4 : ℝ) * (2 * Real.pi / 5) = (3 : ℝ) * (2 * Real.pi / 5) + 2 * Real.pi / 5 := by ring
          rw [h4] at h5
          exact eq_neg_of_add_eq_zero_left h5
        · have hb4 : b.1 = 4 := by omega
          rw [ha1, hb4]
          have h5 := sum_five_tVec
          have hexp : ∑ r ∈ Finset.range 5, tVec ((r : ℝ) * (2 * Real.pi / 5)) =
              (∑ r ∈ Finset.Ico (1 : ℕ) 4, tVec ((r : ℝ) * (2 * Real.pi / 5))) +
              (tVec ((4 : ℝ) * (2 * Real.pi / 5)) + tVec ((0 : ℝ) * (2 * Real.pi / 5))) := by
            rw [show Finset.range 5 = Finset.Ico (0 : ℕ) 5 by ext; simp,
              ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by decide : (1 : ℕ) ≤ 5),
              ← Finset.sum_Ico_consecutive _ (by decide : (1 : ℕ) ≤ 4) (by decide : (4 : ℕ) ≤ 5),
              Finset.sum_Ico_succ_top (le_refl (0 : ℕ)), Finset.Ico_self, Finset.sum_empty, zero_add,
              Finset.sum_Ico_succ_top (le_refl (4 : ℕ)), Finset.Ico_self, Finset.sum_empty, zero_add]
            push_cast; abel
          rw [hexp] at h5
          have h05 : tVec ((0 : ℝ) * (2 * Real.pi / 5)) =
              tVec ((4 : ℝ) * (2 * Real.pi / 5) + 2 * Real.pi / 5) := by
            rw [show (4 : ℝ) * (2 * Real.pi / 5) + 2 * Real.pi / 5 = 0 + 2 * Real.pi by ring,
              tVec_add_two_pi]; simp
          rw [h05] at h5
          exact eq_neg_of_add_eq_zero_left h5
      rw [hcomp, norm_neg]; exact norm_tVec_add_step _
    · left
      have ha0 : a.1 = 0 := by omega
      have hb4 : b.1 = 4 := by omega
      rw [ha0, hb4]
      have h5 := sum_five_tVec
      have hexp : ∑ r ∈ Finset.range 5, tVec ((r : ℝ) * (2 * Real.pi / 5)) =
          (∑ r ∈ Finset.Ico (0 : ℕ) 4, tVec ((r : ℝ) * (2 * Real.pi / 5))) +
          tVec ((4 : ℝ) * (2 * Real.pi / 5)) := by
        rw [show Finset.range 5 = Finset.Ico (0 : ℕ) 5 by ext; simp,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le 4) (by decide : (4 : ℕ) ≤ 5),
          Finset.sum_Ico_succ_top (le_refl (4 : ℕ)), Finset.Ico_self, Finset.sum_empty, zero_add]
        push_cast; abel
      rw [hexp] at h5
      rw [eq_neg_of_add_eq_zero_left h5, norm_neg]
      exact norm_tVec _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · rcases hsym j k hlt with h1 | h2 <;> [exact ⟨h1.ge, h1.le.trans one_lt_phi.le⟩; exact ⟨one_lt_phi.le.trans h2.ge, h2.le⟩]
  · rw [dist_comm]
    rcases hsym k j hgt with h1 | h2 <;> [exact ⟨h1.ge, h1.le.trans one_lt_phi.le⟩; exact ⟨one_lt_phi.le.trans h2.ge, h2.le⟩]

private noncomputable def pentagon5 : Finset Plane := Finset.univ.image pent5Vert

private lemma pentagon5_mem_and_diam :
    pentagon5 ∈ separatedSets 5 ∧ Metric.diam (pentagon5 : Set Plane) = phi := by
  have hinj : Function.Injective pent5Vert := by
    intro j k hjk
    by_contra hne
    have h := (pent5Vert_dist_bounds j k hne).1
    rw [hjk, dist_self] at h; linarith
  have hcard : pentagon5.card = 5 := by
    rw [pentagon5, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsep : IsSeparated' 1 (pentagon5 : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    simp only [pentagon5, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨j, rfl⟩ := hx; obtain ⟨k, rfl⟩ := hy
    exact (pent5Vert_dist_bounds j k (fun h => hxy (congrArg pent5Vert h))).1
  have hle : Metric.diam (pentagon5 : Set Plane) ≤ phi := by
    refine Metric.diam_le_of_forall_dist_le phi_pos.le (fun x hx y hy => ?_)
    simp only [pentagon5, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨j, rfl⟩ := hx; obtain ⟨k, rfl⟩ := hy
    by_cases hjk : j = k
    · subst hjk; rw [dist_self]; exact phi_pos.le
    · exact (pent5Vert_dist_bounds j k hjk).2
  have hge : phi ≤ Metric.diam (pentagon5 : Set Plane) := by
    have h02 : dist (pent5Vert 0) (pent5Vert 2) = phi := by
      rw [dist_comm, dist_eq_norm]
      have hsub : pent5Vert 2 - pent5Vert 0 = tVec 0 + tVec (0 + 2 * Real.pi / 5) := by
        simp only [pent5Vert, Fin.val_two, Fin.val_zero, Finset.range_zero, Finset.sum_empty,
          sub_zero, Finset.sum_range_succ]
        norm_num
      rw [hsub]; exact norm_tVec_add_step 0
    rw [← h02]
    exact Metric.dist_le_diam_of_mem pentagon5.finite_toSet.isBounded
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ 2)))
  exact ⟨⟨hcard, hsep⟩, le_antisymm hle hge⟩

/-- Variance identity: if `p ∈ conv E` is unit-separated from every `x ∈ E` and `E.card ≤ 4`,
then `8 / 3 ≤ D ^ 2` (killing `|E| ≤ 4` for `n = 5` since `φ² < 8 / 3`). -/
private lemma eight_div_three_le_diam_sq_of_card_le_four {E : Finset Plane} {p : Plane} {D : ℝ}
    (hcard : E.card ≤ 4) (hp : p ∈ convexHull ℝ (E : Set Plane))
    (hsep : ∀ x ∈ E, 1 ≤ dist p x) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    (8 : ℝ) / 3 ≤ D ^ 2 := by
  obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_finset_iff.1 hp
  have hEne : E.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hw1; linarith
  have hD0 : 0 ≤ D := by
    obtain ⟨x₀, hx₀⟩ := hEne; exact le_trans dist_nonneg (hdiam x₀ hx₀ x₀ hx₀)
  -- Variance identity: `2 ∑ w_x ‖x - p‖² = ∑_{x,y} w_x w_y ‖x - y‖²`.
  have hvar : 2 * ∑ x ∈ E, w x * dist p x ^ 2 =
      ∑ x ∈ E, ∑ y ∈ E, w x * w y * dist x y ^ 2 := by
    have hsum0 : ∑ x ∈ E, w x • (x - p) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hwp, ← Finset.sum_smul, hw1, one_smul, sub_self]
    have h0 : (0 : ℝ) = ∑ x ∈ E, ∑ y ∈ E, w x * w y * (2 * inner ℝ (x - p) (y - p)) := by
      have h1 : (2 : ℝ) * inner ℝ (∑ x ∈ E, w x • (x - p)) (∑ y ∈ E, w y • (y - p)) = 0 := by
        rw [hsum0, inner_zero_left, mul_zero]
      rw [sum_inner, Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    have hpol : ∀ x y : Plane,
        2 * inner ℝ (x - p) (y - p) = dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2 := fun x y => by
      rw [inner_plane_eq, dist_sq_plane, dist_sq_plane, dist_sq_plane]
      simp only [PiLp.sub_apply]; ring
    have hexp : ∑ x ∈ E, ∑ y ∈ E, w x * w y * (2 * inner ℝ (x - p) (y - p)) =
        (∑ x ∈ E, w x * dist p x ^ 2) * (∑ y ∈ E, w y) +
        (∑ x ∈ E, w x) * (∑ y ∈ E, w y * dist p y ^ 2) -
        ∑ x ∈ E, ∑ y ∈ E, w x * w y * dist x y ^ 2 := by
      simp_rw [hpol, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hexp, hw1, mul_one, one_mul] at h0
    linarith
  have hlhs : 2 ≤ 2 * ∑ x ∈ E, w x * dist p x ^ 2 := by
    have hge : 1 ≤ ∑ x ∈ E, w x * dist p x ^ 2 := by
      calc (1 : ℝ) = ∑ x ∈ E, w x * 1 := by simp [hw1]
        _ ≤ ∑ x ∈ E, w x * dist p x ^ 2 :=
          Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
            (by have := hsep x hx; nlinarith only [this]) (hw0 x hx))
    linarith
  have hrhs : ∑ x ∈ E, ∑ y ∈ E, w x * w y * dist x y ^ 2 ≤ (1 - ∑ x ∈ E, w x ^ 2) * D ^ 2 := by
    have hle : ∀ x ∈ E, ∀ y ∈ E, w x * w y * dist x y ^ 2 ≤
        (if x = y then 0 else w x * w y) * D ^ 2 := by
      intro x hx y hy
      split_ifs with hxy
      · subst hxy; simp
      · have hd : dist x y ^ 2 ≤ D ^ 2 := by
          have := hdiam x hx y hy; nlinarith only [this, dist_nonneg (x := x) (y := y)]
        exact mul_le_mul_of_nonneg_left hd (mul_nonneg (hw0 x hx) (hw0 y hy))
    calc ∑ x ∈ E, ∑ y ∈ E, w x * w y * dist x y ^ 2
        ≤ ∑ x ∈ E, ∑ y ∈ E, (if x = y then 0 else w x * w y) * D ^ 2 :=
          Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hle x hx y hy))
      _ = (∑ x ∈ E, ∑ y ∈ E, if x = y then 0 else w x * w y) * D ^ 2 := by
          simp_rw [← Finset.sum_mul]
      _ = (1 - ∑ x ∈ E, w x ^ 2) * D ^ 2 := by
          congr 1
          have htot : (∑ x ∈ E, ∑ y ∈ E, w x * w y) = 1 := by
            have : ∑ x ∈ E, ∑ y ∈ E, w x * w y = (∑ x ∈ E, w x) * (∑ y ∈ E, w y) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
            rw [this, hw1, mul_one]
          have hdiag : ∑ x ∈ E, ∑ y ∈ E, (if x = y then w x * w y else 0) = ∑ x ∈ E, w x ^ 2 := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            simp [hx, sq]
          have hsplit : ∑ x ∈ E, ∑ y ∈ E, w x * w y =
              (∑ x ∈ E, ∑ y ∈ E, if x = y then w x * w y else 0) +
              (∑ x ∈ E, ∑ y ∈ E, if x = y then 0 else w x * w y) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            split_ifs <;> ring
          linarith
  have hcs : (1 : ℝ) ≤ (E.card : ℝ) * ∑ x ∈ E, w x ^ 2 := by
    have hnn : 0 ≤ ∑ x ∈ E, ∑ y ∈ E, (w x - w y) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ x ∈ E, ∑ y ∈ E, (w x - w y) ^ 2 =
        2 * (E.card : ℝ) * (∑ x ∈ E, w x ^ 2) - 2 * (∑ x ∈ E, w x) ^ 2 := by
      have h1 : ∀ x y : Plane, (w x - w y) ^ 2 = w x ^ 2 + w y ^ 2 - 2 * (w x * w y) := fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcross : ∑ x ∈ E, ∑ y ∈ E, 2 * (w x * w y) = 2 * (∑ x ∈ E, w x) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hcross, ← Finset.mul_sum]
      ring
    rw [hexp, hw1, one_pow] at hnn; linarith
  have hcardR : (E.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  have hsq_ge : (1 : ℝ) / 4 ≤ ∑ x ∈ E, w x ^ 2 := by
    nlinarith only [hcs, hcardR, Finset.sum_nonneg (fun x (_ : x ∈ E) => sq_nonneg (w x))]
  nlinarith only [hvar, hlhs, hrhs, hsq_ge, sq_nonneg D]

/-- Characterization of all 5-point sets with diameter `≤ φ`: exact lower bound `D ≥ φ` and,
at equality `D = φ`, congruence to `pentagon5`. -/
private lemma five_diam_ge_and_unique {A : Finset Plane} (hA : A ∈ separatedSets 5)
    (hD_le : Metric.diam (A : Set Plane) ≤ phi) :
    Metric.diam (A : Set Plane) = phi ∧ Congruent A pentagon5 := by
  classical
  set E := extremePts A
  set D := Metric.diam (A : Set Plane)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hE_eq : E = A := by
    by_contra hne
    have hss : E ⊂ A := Finset.ssubset_iff_subset_ne.2 ⟨extremePts_subset A, hne⟩
    have hcard4 : E.card ≤ 4 := by
      have := Finset.card_lt_card hss; rw [hA.1] at this; omega
    obtain ⟨p, hpA, hpE⟩ := Finset.exists_of_ssubset hss
    have hp_hull : p ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hpA)
    have hsepP : ∀ x ∈ E, 1 ≤ dist p x := fun x hx =>
      hsep hpA (extremePts_subset A hx) (fun h => hpE (h ▸ hx))
    have hdiamE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D := fun x hx y hy =>
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (extremePts_subset A hx) (extremePts_subset A hy)
    have h83 := eight_div_three_le_diam_sq_of_card_le_four hcard4 hp_hull hsepP hdiamE
    have hphi_sq_lt : phi ^ 2 < 8 / 3 := by
      rw [phi_sq]; dsimp [phi]
      have hrt5 : Real.sqrt 5 < 7 / 3 := by
        nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
      linarith
    have hDsq : D ^ 2 ≤ phi ^ 2 := by nlinarith only [hD0, hD_le, phi_pos]
    linarith
  have hEcard : E.card = 5 := by rw [hE_eq, hA.1]
  obtain ⟨O⟩ := exists_cyclicOrder (by omega : 3 ≤ 5) hEcard
    (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  obtain ⟨α, hα_strict, hα_wrap, ht_edge⟩ := exists_edge_angles O
  have hdiamE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim_le : ∑ i : Fin 5, dist (O.v i) (O.v (cyclicNext (by omega) i)) ≤
      2 * (5 : ℕ) * D * Real.sin (Real.pi / (2 * (5 : ℕ))) :=
    reinhardt_of_edge_angles (by omega : 3 ≤ 5) O.v α hα_strict hα_wrap ht_edge hD0
      (fun i j => hdiamE (O.v i) (O.v_mem i) (O.v j) (O.v_mem j))
  have hO_edge_ge1 : ∀ i : Fin 5, 1 ≤ dist (O.v i) (O.v (cyclicNext (by omega) i)) := fun i =>
    hsep (extremePts_subset A (O.v_mem i)) (extremePts_subset A (O.v_mem _))
      (fun h => (cyclicNext_ne_self (by omega) i).symm (O.v_inj h))
  have hperim_ge : (5 : ℝ) ≤ ∑ i : Fin 5, dist (O.v i) (O.v (cyclicNext (by omega) i)) := by
    calc (5 : ℝ) = ∑ _i : Fin 5, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin 5, dist (O.v i) (O.v (cyclicNext (by omega) i)) :=
        Finset.sum_le_sum (fun i _ => hO_edge_ge1 i)
  have h10 : (2 : ℝ) * (5 : ℕ) = 10 := by norm_num
  rw [h10] at hperim_le
  have hsin_pos : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hD_ge : phi ≤ D := by
    rw [← inv_two_sin_pi_div_ten, div_le_iff₀ (by positivity)]
    linarith
  have hD_eq : D = phi := le_antisymm hD_le hD_ge
  refine ⟨hD_eq, ?_⟩
  -- At equality `D = φ`, `∑ l_i = 5` forces `l_i = 1` for every `i : Fin 5`.
  have h5_eq : 10 * D * Real.sin (Real.pi / 10) = 5 := by
    rw [hD_eq, ← inv_two_sin_pi_div_ten]
    field_simp [hsin_pos.ne']; ring
  have hperim_eq : ∑ i : Fin 5, dist (O.v i) (O.v (cyclicNext (by omega) i)) = 5 :=
    le_antisymm (by linarith) hperim_ge
  have hl_eq1 : ∀ i : Fin 5, dist (O.v i) (O.v (cyclicNext (by omega) i)) = 1 := by
    intro i
    by_contra hne
    have hgt : 1 < dist (O.v i) (O.v (cyclicNext (by omega) i)) :=
      lt_of_le_of_ne (hO_edge_ge1 i) (Ne.symm hne)
    have hstrict : ∑ _j : Fin 5, (1 : ℝ) <
        ∑ j : Fin 5, dist (O.v j) (O.v (cyclicNext (by omega) j)) :=
      Finset.sum_lt_sum (fun j _ => hO_edge_ge1 j) ⟨i, Finset.mem_univ i, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hstrict
    linarith
  -- Every turn angle `ψ_i = α i.succ - α i.castSucc` lies in `(0, π)` and satisfies `2π / 5 ≤ ψ_i`.
  have hturn_lt_pi : ∀ i : Fin 5, α i.succ - α i.castSucc < Real.pi := by
    intro i
    have hpos := O.det_edge_pos i
    have he1 := ht_edge i
    have he2 := ht_edge (cyclicNext (by omega) i)
    rw [hl_eq1 i, one_smul] at he1
    rw [hl_eq1 (cyclicNext (by omega) i), one_smul] at he2
    have hnext_t : tVec (α (cyclicNext (by omega) i).castSucc) = tVec (α i.succ) := by
      by_cases hi : i.1 + 1 < 5
      · have heq : (cyclicNext (by omega) i).castSucc = i.succ := by
          apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hi]
        rw [heq]
      · have hi4 : i.1 = 4 := by omega
        have h0 : (cyclicNext (by omega) i).castSucc = 0 := by
          apply Fin.ext; simp [cyclicNext, hi4]
        have hlast : i.succ = Fin.last 5 := by
          apply Fin.ext; simp [hi4]
        rw [h0, hlast, hα_wrap, tVec_add_two_pi]
    rw [he1, he2, hnext_t, det2_tVec] at hpos
    by_contra hge; push Not at hge
    have hle2pi : α i.succ - α i.castSucc ≤ 2 * Real.pi := by
      have h1 : α 0 ≤ α i.castSucc := hα_strict.monotone (Fin.zero_le _)
      have h2 : α i.succ ≤ α (Fin.last 5) := hα_strict.monotone (Fin.le_last _)
      linarith [hα_wrap]
    have hsin_le : Real.sin (α i.succ - α i.castSucc) ≤ 0 := by
      rw [show α i.succ - α i.castSucc = (α i.succ - α i.castSucc - Real.pi) + Real.pi by ring,
        Real.sin_add_pi]
      have hnn : 0 ≤ Real.sin (α i.succ - α i.castSucc - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    linarith
  have hturn_ge : ∀ i : Fin 5, 2 * Real.pi / 5 ≤ α i.succ - α i.castSucc := by
    intro i
    have he1 := ht_edge i
    have he2 := ht_edge (cyclicNext (by omega) i)
    rw [hl_eq1 i, one_smul] at he1
    rw [hl_eq1 (cyclicNext (by omega) i), one_smul] at he2
    have hnext_t : tVec (α (cyclicNext (by omega) i).castSucc) = tVec (α i.succ) := by
      by_cases hi : i.1 + 1 < 5
      · have heq : (cyclicNext (by omega) i).castSucc = i.succ := by
          apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hi]
        rw [heq]
      · have hi4 : i.1 = 4 := by omega
        have h0 : (cyclicNext (by omega) i).castSucc = 0 := by
          apply Fin.ext; simp [cyclicNext, hi4]
        have hlast : i.succ = Fin.last 5 := by
          apply Fin.ext; simp [hi4]
        rw [h0, hlast, hα_wrap, tVec_add_two_pi]
    rw [hnext_t] at he2
    have hchord_vec : O.v (cyclicNext (by omega) (cyclicNext (by omega) i)) - O.v i =
        tVec (α i.castSucc) + tVec (α i.succ) := by
      calc O.v (cyclicNext (by omega) (cyclicNext (by omega) i)) - O.v i
          = (O.v (cyclicNext (by omega) i) - O.v i) +
            (O.v (cyclicNext (by omega) (cyclicNext (by omega) i)) -
              O.v (cyclicNext (by omega) i)) := by abel
        _ = tVec (α i.castSucc) + tVec (α i.succ) := by rw [he1, he2]
    have hchord_le : dist (O.v (cyclicNext (by omega) (cyclicNext (by omega) i))) (O.v i) ≤ phi := by
      rw [← hD_eq]; exact hdiamE _ (O.v_mem _) _ (O.v_mem _)
    have hnorm_sq : ‖tVec (α i.castSucc) + tVec (α i.succ)‖ ^ 2 =
        2 + 2 * Real.cos (α i.succ - α i.castSucc) := by
      rw [norm_sq_plane]
      simp only [tVec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := Real.sin_sq_add_cos_sq (α i.castSucc)
      have h2 := Real.sin_sq_add_cos_sq (α i.succ)
      have hc := Real.cos_sub (α i.succ) (α i.castSucc)
      linear_combination h1 + h2 - 2 * hc
    have hcos_le : Real.cos (α i.succ - α i.castSucc) ≤ Real.cos (2 * Real.pi / 5) := by
      have hsq : ‖tVec (α i.castSucc) + tVec (α i.succ)‖ ^ 2 ≤ phi ^ 2 := by
        rw [← hchord_vec, ← dist_eq_norm]
        nlinarith only [hchord_le, dist_nonneg (x := O.v (cyclicNext (by omega) (cyclicNext (by omega) i))) (y := O.v i)]
      rw [hnorm_sq] at hsq
      rw [cos_two_pi_div_five]
      have hphi2 : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by rw [phi_sq]; dsimp [phi]; ring
      linarith
    have hpos_diff : 0 ≤ α i.succ - α i.castSucc :=
      sub_nonneg.2 (hα_strict (Fin.castSucc_lt_succ)).le
    have hlt_pi := hturn_lt_pi i
    by_contra hlt; push Not at hlt
    have hcos_gt : Real.cos (2 * Real.pi / 5) < Real.cos (α i.succ - α i.castSucc) :=
      Real.strictAntiOn_cos ⟨hpos_diff, hlt_pi.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
    linarith
  have hturn_sum : ∑ i : Fin 5, (α i.succ - α i.castSucc) = 2 * Real.pi := by
    rw [Fin.sum_univ_five]
    have h0 : (0 : Fin 5).castSucc = 0 := rfl
    have h4 : (4 : Fin 5).succ = Fin.last 5 := rfl
    have h0s : (0 : Fin 5).succ = (1 : Fin 5).castSucc := rfl
    have h1s : (1 : Fin 5).succ = (2 : Fin 5).castSucc := rfl
    have h2s : (2 : Fin 5).succ = (3 : Fin 5).castSucc := rfl
    have h3s : (3 : Fin 5).succ = (4 : Fin 5).castSucc := rfl
    rw [h0, h4, h0s, h1s, h2s, h3s, hα_wrap]; ring
  have hturn_eq : ∀ i : Fin 5, α i.succ - α i.castSucc = 2 * Real.pi / 5 := by
    intro i
    by_contra hne
    have hgt : 2 * Real.pi / 5 < α i.succ - α i.castSucc :=
      lt_of_le_of_ne (hturn_ge i) (Ne.symm hne)
    have hstrict : ∑ _j : Fin 5, (2 * Real.pi / 5) < ∑ j : Fin 5, (α j.succ - α j.castSucc) :=
      Finset.sum_lt_sum (fun j _ => hturn_ge j) ⟨i, Finset.mem_univ i, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
    linarith
  have hα_formula : ∀ k : Fin 5, α k.castSucc = α 0 + (k.1 : ℝ) * (2 * Real.pi / 5) := by
    intro k
    fin_cases k
    · simp
    · have := hturn_eq 0; simp at this ⊢; linarith
    · have h0 := hturn_eq 0; have h1 := hturn_eq 1; simp at h0 h1 ⊢; linarith
    · have h0 := hturn_eq 0; have h1 := hturn_eq 1; have h2 := hturn_eq 2
      simp at h0 h1 h2 ⊢; linarith
    · have h0 := hturn_eq 0; have h1 := hturn_eq 1; have h2 := hturn_eq 2; have h3 := hturn_eq 3
      simp at h0 h1 h2 h3 ⊢; linarith
  have hO_pos : ∀ k : Fin 5, O.v k = O.v 0 + ∑ j ∈ Finset.range k.1,
      tVec (α 0 + (j : ℝ) * (2 * Real.pi / 5)) := by
    have hstep : ∀ (j : ℕ) (hj : j + 1 < 5),
        O.v ⟨j + 1, hj⟩ = O.v ⟨j, by omega⟩ + tVec (α 0 + (j : ℝ) * (2 * Real.pi / 5)) := by
      intro j hj
      have he := ht_edge ⟨j, by omega⟩
      rw [hl_eq1 ⟨j, by omega⟩, one_smul, hα_formula ⟨j, by omega⟩] at he
      have hcn : cyclicNext (by omega : 0 < 5) ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
        apply Fin.ext; simp [cyclicNext, Nat.mod_eq_of_lt hj]
      rw [hcn] at he
      exact eq_add_of_sub_eq' (by simpa [add_comm] using he)
    intro k
    fin_cases k
    · simp
    · simpa [Finset.sum_range_one] using hstep 0 (by decide)
    · rw [hstep 1 (by decide), hstep 0 (by decide), Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_assoc]
    · rw [hstep 2 (by decide), hstep 1 (by decide), hstep 0 (by decide),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_assoc]
    · rw [hstep 3 (by decide), hstep 2 (by decide), hstep 1 (by decide), hstep 0 (by decide),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_assoc]
  -- Build the isometry `iso : pentagon5 ≃ A` mapping `pent5Vert k ↦ O.v k`.
  let iso := orthoFrameIsometry (O.v 0) (uVec (α 0)) (tVec (α 0))
    (norm_uVec (α 0)) (norm_tVec (α 0)) (inner_uVec_tVec (α 0))
  have hiso_map : ∀ k : Fin 5, iso (pent5Vert k) = O.v k := by
    intro k
    rw [orthoFrameIsometry_apply, hO_pos k]
    have hlin : ∀ (n : ℕ),
        ((∑ j ∈ Finset.range n, tVec ((j : ℝ) * (2 * Real.pi / 5))) 0) • uVec (α 0) +
        ((∑ j ∈ Finset.range n, tVec ((j : ℝ) * (2 * Real.pi / 5))) 1) • tVec (α 0) =
        ∑ j ∈ Finset.range n, tVec (α 0 + (j : ℝ) * (2 * Real.pi / 5)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, PiLp.add_apply,
          add_smul, add_smul]
        have h1 := tVec_add_eq (α 0) ((n : ℝ) * (2 * Real.pi / 5))
        have ht0 : (tVec ((n : ℝ) * (2 * Real.pi / 5))) 0 = -Real.sin ((n : ℝ) * (2 * Real.pi / 5)) := by
          simp [tVec]
        have ht1 : (tVec ((n : ℝ) * (2 * Real.pi / 5))) 1 = Real.cos ((n : ℝ) * (2 * Real.pi / 5)) := by
          simp [tVec]
        rw [ht0, ht1]
        calc _ = (((∑ j ∈ Finset.range n, tVec ((j : ℝ) * (2 * Real.pi / 5))) 0) • uVec (α 0) +
              ((∑ j ∈ Finset.range n, tVec ((j : ℝ) * (2 * Real.pi / 5))) 1) • tVec (α 0)) +
              ((-Real.sin ((n : ℝ) * (2 * Real.pi / 5))) • uVec (α 0) +
               Real.cos ((n : ℝ) * (2 * Real.pi / 5)) • tVec (α 0)) := by abel
          _ = _ := by rw [ih, ← h1]
    dsimp [pent5Vert]
    rw [add_assoc, hlin k.1]
  refine congruent_symm ⟨iso, ?_⟩
  ext x
  simp only [Set.mem_image, Finset.mem_coe, pentagon5, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [hiso_map k, ← hE_eq]; exact O.v_mem k
  · intro hxA
    have hxE : x ∈ E := hE_eq.symm ▸ hxA
    obtain ⟨k, rfl⟩ := O.v_surj x hxE
    exact ⟨pent5Vert k, ⟨k, rfl⟩, hiso_map k⟩

/-! ### 3. `n = 6`: Exact Minimal Diameter `√((5 + √5) / 2) = 2 sin(2π / 5)` and Uniqueness `h 6 = 1` -/

private noncomputable def diam6 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 2)

private lemma diam6_sq : diam6 ^ 2 = (5 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)

private lemma diam6_sq_eq_phi : diam6 ^ 2 = 2 + phi := by
  rw [diam6_sq]; dsimp [phi]; ring

private lemma diam6_pos : 0 < diam6 :=
  Real.sqrt_pos.2 (by positivity)

private lemma diam6_lt_two : diam6 < 2 := by
  have hrt5 : Real.sqrt 5 < 3 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
  nlinarith only [diam6_sq, diam6_pos, hrt5]

private lemma diam6_eq_two_sin : diam6 = 2 * Real.sin (2 * Real.pi / 5) :=
  two_sin_two_pi_div_five_eq.symm

/-- Canonical 6-point minimiser: `0` together with the 5 vertices of the unit-radius regular pentagon. -/
private noncomputable def pent6Vert (k : Fin 5) : Plane :=
  uVec ((k.1 : ℝ) * (2 * Real.pi / 5))

private noncomputable def pentagon6 : Finset Plane :=
  insert (0 : Plane) (Finset.univ.image pent6Vert)

private lemma pent6Vert_dist_bounds (j k : Fin 5) (hjk : j ≠ k) :
    1 ≤ dist (pent6Vert j) (pent6Vert k) ∧ dist (pent6Vert j) (pent6Vert k) ≤ diam6 := by
  have hcos_pair : ∀ a b : Fin 5, a.1 < b.1 →
      Real.cos (((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5)) = (Real.sqrt 5 - 1) / 4 ∨
      Real.cos (((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5)) = -(1 + Real.sqrt 5) / 4 := by
    intro a b hab
    have hcase : b.1 - a.1 = 1 ∨ b.1 - a.1 = 2 ∨ b.1 - a.1 = 3 ∨ b.1 - a.1 = 4 := by omega
    rcases hcase with h1 | h2 | h3 | h4
    · left
      have : ((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by
        have : (b.1 : ℝ) - (a.1 : ℝ) = 1 := by
          have hb : b.1 = a.1 + 1 := by omega
          rw [hb]; push_cast; ring
        rw [this, one_mul]
      rw [this]; exact cos_two_pi_div_five
    · right
      have : ((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by
        have : (b.1 : ℝ) - (a.1 : ℝ) = 2 := by
          have hb : b.1 = a.1 + 2 := by omega
          rw [hb]; push_cast; ring
        rw [this]; ring
      rw [this]; exact cos_four_pi_div_five
    · right
      have : ((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 := by
        have hb : b.1 = a.1 + 3 := by omega
        rw [hb]; push_cast; ring
      rw [this, Real.cos_two_pi_sub]; exact cos_four_pi_div_five
    · left
      have : ((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 := by
        have hb : b.1 = a.1 + 4 := by omega
        rw [hb]; push_cast; ring
      rw [this, Real.cos_two_pi_sub]; exact cos_two_pi_div_five
  have hsym : ∀ a b : Fin 5, a.1 < b.1 →
      1 ≤ dist (pent6Vert a) (pent6Vert b) ∧ dist (pent6Vert a) (pent6Vert b) ≤ diam6 := by
    intro a b hab
    have hdsq := dist_sq_uVec ((a.1 : ℝ) * (2 * Real.pi / 5)) ((b.1 : ℝ) * (2 * Real.pi / 5))
    change dist (pent6Vert a) (pent6Vert b) ^ 2 = _ at hdsq
    rw [show (b.1 : ℝ) * (2 * Real.pi / 5) - (a.1 : ℝ) * (2 * Real.pi / 5) =
      ((b.1 : ℝ) - (a.1 : ℝ)) * (2 * Real.pi / 5) by ring] at hdsq
    have hrt5_lo : (2 : ℝ) < Real.sqrt 5 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
    have hrt5_hi : Real.sqrt 5 < 3 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
    have hdnn := dist_nonneg (x := pent6Vert a) (y := pent6Vert b)
    rcases hcos_pair a b hab with hc | hc
    · rw [hc] at hdsq
      constructor
      · nlinarith only [hdsq, hrt5_hi, hdnn]
      · nlinarith only [hdsq, diam6_sq, diam6_pos, hrt5_lo, hdnn]
    · rw [hc] at hdsq
      have hdeq : dist (pent6Vert a) (pent6Vert b) ^ 2 = diam6 ^ 2 := by rw [diam6_sq]; linarith
      constructor
      · nlinarith only [hdeq, diam6_sq, hrt5_lo, hdnn]
      · nlinarith only [hdeq, diam6_pos, hdnn]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · exact hsym j k hlt
  · rw [dist_comm]; exact hsym k j hgt

private lemma pentagon6_mem_and_diam :
    pentagon6 ∈ separatedSets 6 ∧ Metric.diam (pentagon6 : Set Plane) = diam6 := by
  have h0_dist : ∀ k : Fin 5, dist (0 : Plane) (pent6Vert k) = 1 := fun k => by
    rw [dist_zero_left]; exact norm_uVec _
  have hinj : Function.Injective pent6Vert := by
    intro j k hjk
    by_contra hne
    have h := (pent6Vert_dist_bounds j k hne).1
    rw [hjk, dist_self] at h; linarith
  have h0_notMem : (0 : Plane) ∉ Finset.univ.image pent6Vert := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hmem
    have h1 := h0_dist k
    rw [hk, dist_self] at h1; linarith
  have hcard : pentagon6.card = 6 := by
    rw [pentagon6, Finset.card_insert_of_notMem h0_notMem,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsep : IsSeparated' 1 (pentagon6 : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    simp only [pentagon6, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨k, rfl⟩
    · exact (hxy rfl).elim
    · rw [h0_dist k]
    · rw [dist_comm, h0_dist j]
    · exact (pent6Vert_dist_bounds j k (fun h => hxy (congrArg pent6Vert h))).1
  have h1_le_d6 : 1 ≤ diam6 := by
    have hrt5 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith only [diam6_sq, diam6_pos, hrt5]
  have hle : Metric.diam (pentagon6 : Set Plane) ≤ diam6 := by
    refine Metric.diam_le_of_forall_dist_le diam6_pos.le (fun x hx y hy => ?_)
    simp only [pentagon6, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨k, rfl⟩
    · rw [dist_self]; exact diam6_pos.le
    · rw [h0_dist k]; exact h1_le_d6
    · rw [dist_comm, h0_dist j]; exact h1_le_d6
    · by_cases hjk : j = k
      · subst hjk; rw [dist_self]; exact diam6_pos.le
      · exact (pent6Vert_dist_bounds j k hjk).2
  have hge : diam6 ≤ Metric.diam (pentagon6 : Set Plane) := by
    have h02 : dist (pent6Vert 0) (pent6Vert 2) = diam6 := by
      have hdsq := dist_sq_uVec ((0 : ℕ) * (2 * Real.pi / 5)) ((2 : ℕ) * (2 * Real.pi / 5))
      change dist (pent6Vert 0) (pent6Vert 2) ^ 2 = _ at hdsq
      rw [show ((2 : ℕ) : ℝ) * (2 * Real.pi / 5) - ((0 : ℕ) : ℝ) * (2 * Real.pi / 5) =
        4 * Real.pi / 5 by push_cast; ring, cos_four_pi_div_five] at hdsq
      nlinarith only [hdsq, diam6_sq, diam6_pos, dist_nonneg (x := pent6Vert 0) (y := pent6Vert 2)]
    rw [← h02]
    exact Metric.dist_le_diam_of_mem pentagon6.finite_toSet.isBounded
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 2))))
  exact ⟨⟨hcard, hsep⟩, le_antisymm hle hge⟩

/-- Strict 4-corner convexity lemma for `n = 6`: for `1 ≤ x < φ` and `1 ≤ y < φ`,
`x² + y² - 1 < φ * x * y`. -/
private lemma pent6_gap_poly_lt {x y : ℝ} (hx1 : 1 ≤ x) (hx : x < phi) (hy1 : 1 ≤ y) (hy : y < phi) :
    x ^ 2 + y ^ 2 - 1 < phi * x * y := by
  have hcore : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b < phi → a ^ 2 + b ^ 2 - 1 < phi * a * b := by
    intro a b ha1 hab hb
    have hf1 : b ^ 2 - phi * b < 0 := by nlinarith only [ha1, hab, hb]
    have hfb : (2 - phi) * b ^ 2 - 1 < 0 := by
      have h2m : 0 < 2 - phi := by linarith only [phi_lt_two]
      have hb_sq : b ^ 2 < phi ^ 2 := by nlinarith only [ha1, hab, hb]
      have hphi_id : (2 - phi) * phi ^ 2 - 1 = 0 := by nlinarith only [phi_sq]
      nlinarith only [h2m, hb_sq, hphi_id]
    by_cases hbe1 : b = 1
    · subst hbe1
      have hae1 : a = 1 := le_antisymm hab ha1
      subst hae1; linarith only [one_lt_phi]
    · have hbm1 : 0 < b - 1 := sub_pos.2 (lt_of_le_of_ne (le_trans ha1 hab) (Ne.symm hbe1))
      set t : ℝ := (a - 1) / (b - 1)
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [ha1]) hbm1.le
      have ht1 : t ≤ 1 := (div_le_one hbm1).2 (by linarith only [hab])
      have ha_eq : a = (1 - t) + t * b := by
        dsimp [t]; field_simp [hbm1.ne']; ring
      have hid : a ^ 2 + b ^ 2 - 1 - phi * a * b =
          (1 - t) * (b ^ 2 - phi * b) + t * ((2 - phi) * b ^ 2 - 1) -
          t * (1 - t) * (b - 1) ^ 2 := by
        rw [ha_eq]; ring
      have hneg_comb : (1 - t) * (b ^ 2 - phi * b) + t * ((2 - phi) * b ^ 2 - 1) < 0 := by
        by_cases ht : t = 0
        · rw [ht]; linarith only [hf1]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith only [ht_pos, ht1, hf1, hfb]
      have hsq_nn : 0 ≤ t * (1 - t) * (b - 1) ^ 2 := by
        have : 0 ≤ 1 - t := by linarith only [ht1]
        positivity
      linarith only [hid, hneg_comb, hsq_nn]
  by_cases hxy : x ≤ y
  · exact hcore x y hx1 hxy hy
  · have h := hcore y x hy1 (le_of_not_ge hxy) hx
    nlinarith only [h]

/-- Characterization of all 6-point sets with diameter `≤ diam6`: exact lower bound `D = diam6`
and congruence to `pentagon6`. -/
private lemma six_diam_ge_and_unique {A : Finset Plane} (hA : A ∈ separatedSets 6)
    (hD_le : Metric.diam (A : Set Plane) ≤ diam6) :
    Metric.diam (A : Set Plane) = diam6 ∧ Congruent A pentagon6 := by
  classical
  set E := extremePts A
  set D := Metric.diam (A : Set Plane)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hdiamE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  -- First, `√2 ≤ D` from any 4-element subset of `A`.
  obtain ⟨C, hCA, hC4⟩ := Finset.exists_subset_card_eq (by rw [hA.1]; omega : 4 ≤ A.card)
  have hD_lo : Real.sqrt 2 ≤ D := by
    rw [← minDiam_four]
    exact (minDiam_le_of_mem ⟨hC4, hA.2.mono (Finset.coe_subset.2 hCA)⟩).trans
      (Metric.diam_mono (Finset.coe_subset.2 hCA) A.finite_toSet.isBounded)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hD_lo
  -- Exclude `E.card = 6` via Reinhardt `12 * D * sin(π/12) ≥ 6`.
  have hE_ne6 : E.card ≠ 6 := by
    intro h6
    obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 6) h6
      (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hperim_le := P.perim_le D hD0 hdiamE
    have hperim_ge : (6 : ℝ) ≤ ∑ i : Fin 6, dist (P.v i) (P.v (cyclicNext (by omega) i)) := by
      calc (6 : ℝ) = ∑ _i : Fin 6, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 6, dist (P.v i) (P.v (cyclicNext (by omega) i)) :=
          Finset.sum_le_sum (fun i _ =>
            hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
              (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h)))
    have h12 : (2 : ℝ) * (6 : ℕ) = 12 := by norm_num
    rw [h12] at hperim_le
    have h2sin : 1 ≤ 2 * D * Real.sin (Real.pi / 12) := by linarith
    have hsq : 1 ≤ D ^ 2 * (2 * Real.sin (Real.pi / 12)) ^ 2 := by
      have h1 : 1 ≤ (2 * D * Real.sin (Real.pi / 12)) ^ 2 := by nlinarith only [h2sin]
      linarith [show (2 * D * Real.sin (Real.pi / 12)) ^ 2 =
        D ^ 2 * (2 * Real.sin (Real.pi / 12)) ^ 2 by ring]
    rw [sin_pi_div_twelve_sq] at hsq
    have hDsq_le : D ^ 2 ≤ diam6 ^ 2 := by nlinarith only [hD0, hD_le, diam6_pos]
    have h2m3_pos : 0 < 2 - Real.sqrt 3 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [this, Real.sqrt_nonneg 3]
    have hprod_le : diam6 ^ 2 * (2 - Real.sqrt 3) < 1 := by
      rw [diam6_sq]
      have hrt3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
        have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith only [this, Real.sqrt_nonneg 3]
      have hrt5 : Real.sqrt 5 < 224 / 100 := by
        nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
      nlinarith only [hrt3, hrt5, h2m3_pos]
    nlinarith only [hsq, hDsq_le, h2m3_pos, hprod_le]
  -- Exclude `E.card ≤ 4` via `dist_le_diam_sub_two_div`: `1 ≤ d ≤ D - 2/D ≤ diam6 - 2/diam6 < 1`.
  have hE_gt4 : ¬ E.card ≤ 4 := by
    intro hle4
    have hEsub : E ⊆ A := extremePts_subset A
    have hcard_sdiff : 2 ≤ (A \ E).card := by
      rw [Finset.card_sdiff_of_subset hEsub, hA.1]; omega
    obtain ⟨B, hBsdiff, hB2⟩ := Finset.exists_subset_card_eq hcard_sdiff
    obtain ⟨p₁, p₂, hp12, hBeq⟩ := Finset.card_eq_two.1 hB2
    have hp₁s : p₁ ∈ A \ E := hBsdiff (by rw [hBeq]; simp)
    have hp₂s : p₂ ∈ A \ E := hBsdiff (by rw [hBeq]; simp)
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
    have hd_le : dist p₁ p₂ ≤ D :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (Finset.mem_sdiff.1 hp₁s).1 (Finset.mem_sdiff.1 hp₂s).1
    have hd_ge1 : 1 ≤ dist p₁ p₂ :=
      hsep (Finset.mem_sdiff.1 hp₁s).1 (Finset.mem_sdiff.1 hp₂s).1 hp12
    have hshr := dist_le_diam_sub_two_div hp₁E hp₂E hsep₁ hsep₂ hdiamE hd_le hD_lo
      (lt_of_le_of_lt hD_le (lt_trans diam6_lt_two (by norm_num)))
    have hD_sub_lt1 : D - 2 / D < 1 := by
      have hD_lt2 : D < 2 := lt_of_le_of_lt hD_le diam6_lt_two
      have hmul : D * (D - 2 / D) = D ^ 2 - 2 := by field_simp [hD_pos.ne']
      nlinarith only [hmul, hD_lt2, hD_pos]
    linarith
  have hE_le6 : E.card ≤ 6 := by
    calc E.card ≤ A.card := Finset.card_le_card (extremePts_subset A)
      _ = 6 := hA.1
  have hE5 : E.card = 5 := by omega
  have hcard_sdiff : (A \ E).card = 1 := by
    have hEsub : E ⊆ A := extremePts_subset A
    rw [Finset.card_sdiff_of_subset hEsub, hA.1, hE5]
  obtain ⟨p₀, hsdiff_eq⟩ := Finset.card_eq_one.1 hcard_sdiff
  have hp₀s : p₀ ∈ A \ E := by rw [hsdiff_eq]; simp
  have hp₀A : p₀ ∈ A := (Finset.mem_sdiff.1 hp₀s).1
  have hp₀E : p₀ ∉ E := (Finset.mem_sdiff.1 hp₀s).2
  have hp₀_hull : p₀ ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hp₀A)
  have hsep0 : ∀ v ∈ E, 1 ≤ dist p₀ v := fun v hv =>
    hsep hp₀A (extremePts_subset A hv) (fun h => hp₀E (h ▸ hv))
  have hr_le_phi : ∀ v ∈ E, dist p₀ v ≤ phi := fun v hv => by
    have h1 := dist_sq_le_diam_sq_sub_one hp₀_hull hv hsep0 hdiamE
    rw [dist_comm] at h1
    have hDsq : D ^ 2 ≤ diam6 ^ 2 := by nlinarith only [hD0, hD_le, diam6_pos]
    have hsq : dist p₀ v ^ 2 ≤ phi ^ 2 := by linarith only [h1, hDsq, diam6_sq_eq_phi, phi_sq]
    nlinarith only [hsq, dist_nonneg (x := p₀) (y := v), phi_pos]
  -- Strict `dist p₀ v < phi`: if `dist p₀ v = phi`, all other vertices lie in `inner ≥ 0`,
  -- forcing two vertices at `180°` apart on the perpendicular line (`dist ≥ 2 > diam6`).
  have hr_lt_phi : ∀ v ∈ E, dist p₀ v < phi := by
    intro v hv
    refine lt_of_le_of_ne (hr_le_phi v hv) ?_
    intro hreq
    have hinner_nn : ∀ w ∈ E, 0 ≤ inner ℝ (v - p₀) (w - p₀) := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv; rw [real_inner_self_eq_norm_sq]; positivity
      · have hpol : 2 * inner ℝ (v - p₀) (w - p₀) =
            dist p₀ v ^ 2 + dist p₀ w ^ 2 - dist v w ^ 2 := by
          rw [inner_plane_eq, dist_sq_plane, dist_sq_plane, dist_sq_plane]
          simp only [PiLp.sub_apply]; ring
        have hdw : dist v w ^ 2 ≤ diam6 ^ 2 := by
          have := (hdiamE v hv w hw).trans hD_le
          nlinarith only [this, dist_nonneg (x := v) (y := w)]
        have hrw : 1 ≤ dist p₀ w ^ 2 := by have := hsep0 w hw; nlinarith only [this]
        have hreq2 : dist p₀ v ^ 2 = phi ^ 2 := by rw [hreq]
        linarith only [hpol, hreq2, hdw, hrw, diam6_sq_eq_phi, phi_sq]
    obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp₀_hull
    have hsum0 : ∑ w ∈ E, lam w * inner ℝ (v - p₀) (w - p₀) = 0 := by
      have h1 : ∑ w ∈ E, lam w • (w - p₀) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hlamp, ← Finset.sum_smul, hlam1, one_smul, sub_self]
      have h2 : inner ℝ (v - p₀) (∑ w ∈ E, lam w • (w - p₀)) = 0 := by rw [h1, inner_zero_right]
      rw [inner_sum] at h2
      simpa [real_inner_smul_right] using h2
    have hterm0 : ∀ w ∈ E, lam w * inner ℝ (v - p₀) (w - p₀) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => mul_nonneg (hlam0 w hw) (hinner_nn w hw))).1 hsum0
    -- Pick unit vector `t₀` orthogonal to `v - p₀`: every `w` with `lam w > 0` has `inner(v - p₀, w - p₀) = 0`,
    -- so `w - p₀ = (inner t₀ (w - p₀)) • t₀` with `|inner t₀ (w - p₀)| = dist p₀ w ≥ 1`.
    let e₀ : Plane := (1 / phi) • (v - p₀)
    let t₀ : Plane := !₂[-e₀ 1, e₀ 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 phi_pos)]
      have : ‖v - p₀‖ = phi := by rw [← dist_eq_norm, dist_comm, hreq]
      rw [this]; field_simp [phi_pos.ne']
    have ht₀ : ‖t₀‖ = 1 := by
      have hsq1 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by have h := norm_sq_plane e₀; rw [he₀, one_pow] at h; linarith
      have hsq2 : ‖t₀‖ ^ 2 = 1 := by
        rw [norm_sq_plane]; simp only [t₀, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith
      nlinarith only [hsq2, norm_nonneg t₀]
    have horth : ∀ w ∈ E, 0 < lam w → inner ℝ e₀ (w - p₀) = 0 := by
      intro w hw hlamw
      have h0 := (mul_eq_zero.1 (hterm0 w hw)).resolve_left hlamw.ne'
      dsimp [e₀]; rw [real_inner_smul_left, h0, mul_zero]
    have hproj_abs : ∀ w ∈ E, 0 < lam w → 1 ≤ |inner ℝ t₀ (w - p₀)| := by
      intro w hw hlamw
      have hid := inner_sq_add_det2_sq e₀ (w - p₀)
      have hdet_eq : det2 e₀ (w - p₀) = inner ℝ t₀ (w - p₀) := by
        rw [det2, inner_plane_eq]; simp only [t₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [horth w hw hlamw, he₀, one_pow, one_mul, zero_pow two_ne_zero, zero_add, hdet_eq,
        ← dist_eq_norm, dist_comm] at hid
      have h1 : 1 ≤ dist p₀ w ^ 2 := by have := hsep0 w hw; nlinarith only [this]
      nlinarith only [hid, h1, sq_abs (inner ℝ t₀ (w - p₀)), abs_nonneg (inner ℝ t₀ (w - p₀))]
    have hsum_t : ∑ w ∈ E, lam w * inner ℝ t₀ (w - p₀) = 0 := by
      have h1 : ∑ w ∈ E, lam w • (w - p₀) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hlamp, ← Finset.sum_smul, hlam1, one_smul, sub_self]
      have h2 : inner ℝ t₀ (∑ w ∈ E, lam w • (w - p₀)) = 0 := by rw [h1, inner_zero_right]
      rw [inner_sum] at h2; simpa [real_inner_smul_right] using h2
    have hex_pos : ∃ w₁ ∈ E, 0 < lam w₁ ∧ 0 < inner ℝ t₀ (w₁ - p₀) := by
      by_contra hall; push Not at hall
      have hex_lam : ∃ w ∈ E, 0 < lam w := by
        by_contra h0; push Not at h0
        have : ∑ w ∈ E, lam w = 0 := Finset.sum_eq_zero (fun w hw => le_antisymm (h0 w hw) (hlam0 w hw))
        linarith
      obtain ⟨w₀, hw₀E, hw₀l⟩ := hex_lam
      have hlt0 : inner ℝ t₀ (w₀ - p₀) < 0 := by
        have hle := hall w₀ hw₀E hw₀l
        have habs := hproj_abs w₀ hw₀E hw₀l
        rw [abs_of_nonpos hle] at habs; linarith
      have hstrict : ∑ w ∈ E, lam w * inner ℝ t₀ (w - p₀) < ∑ _w ∈ E, (0 : ℝ) := by
        refine Finset.sum_lt_sum (fun w hw => ?_) ⟨w₀, hw₀E, mul_neg_of_pos_of_neg hw₀l hlt0⟩
        by_cases hl : 0 < lam w
        · exact mul_nonpos_of_nonneg_of_nonpos hl.le (hall w hw hl)
        · rw [le_antisymm (le_of_not_gt hl) (hlam0 w hw), zero_mul]
      simp only [Finset.sum_const_zero] at hstrict; linarith
    have hex_neg : ∃ w₂ ∈ E, 0 < lam w₂ ∧ inner ℝ t₀ (w₂ - p₀) < 0 := by
      by_contra hall; push Not at hall
      obtain ⟨w₁, hw₁E, hw₁l, hw₁t⟩ := hex_pos
      have hstrict : ∑ _w ∈ E, (0 : ℝ) < ∑ w ∈ E, lam w * inner ℝ t₀ (w - p₀) := by
        refine Finset.sum_lt_sum (fun w hw => ?_) ⟨w₁, hw₁E, mul_pos hw₁l hw₁t⟩
        by_cases hl : 0 < lam w
        · exact mul_nonneg hl.le (hall w hw hl)
        · rw [le_antisymm (le_of_not_gt hl) (hlam0 w hw), zero_mul]
      simp only [Finset.sum_const_zero] at hstrict; linarith
    obtain ⟨w₁, hw₁E, hw₁l, hw₁t⟩ := hex_pos
    obtain ⟨w₂, hw₂E, hw₂l, hw₂t⟩ := hex_neg
    have h1ge : 1 ≤ inner ℝ t₀ (w₁ - p₀) := by
      have := hproj_abs w₁ hw₁E hw₁l; rwa [abs_of_pos hw₁t] at this
    have h2le : inner ℝ t₀ (w₂ - p₀) ≤ -1 := by
      have := hproj_abs w₂ hw₂E hw₂l; rw [abs_of_neg hw₂t] at this; linarith
    have hdist_ge2 : 2 ≤ dist w₁ w₂ := by
      have hcs : |inner ℝ t₀ (w₁ - w₂)| ≤ ‖t₀‖ * ‖w₁ - w₂‖ := abs_real_inner_le_norm t₀ (w₁ - w₂)
      have hre : w₁ - w₂ = (w₁ - p₀) - (w₂ - p₀) := by abel
      rw [hre, inner_sub_right, ht₀, one_mul, ← hre, ← dist_eq_norm] at hcs
      have hpos_diff : 2 ≤ inner ℝ t₀ (w₁ - p₀) - inner ℝ t₀ (w₂ - p₀) := by linarith
      rw [abs_of_nonneg (by linarith)] at hcs
      linarith
    have hdist_lt2 : dist w₁ w₂ < 2 := lt_of_le_of_lt ((hdiamE w₁ hw₁E w₂ hw₂E).trans hD_le) diam6_lt_two
    linarith
  -- Now radially order `E` around `p₀`.
  obtain ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_wrap, hpolar⟩ :=
    exists_radialOrder (by omega : 2 ≤ 5) hE5 (hA.2.mono (Finset.coe_subset.2 (extremePts_subset A)))
      hsep0 (fun w hw => lt_trans (hr_lt_phi w hw) phi_lt_two)
  -- Helper: cyclic angle difference `0 < θ ≤ π` between any two vertices `v i, v j` (`i ≠ j`)
  -- satisfies `θ ≤ 4π / 5` (and if `D < diam6` or `r_i > 1` or `r_j > 1`, strictly `< 4π / 5`).
  have hang_le_4pi5 : ∀ {i j : Fin 5} {θ : ℝ}, i ≠ j → 0 ≤ θ → θ ≤ Real.pi →
      Real.cos θ = Real.cos (φ j.castSucc - φ i.castSucc) →
      θ ≤ 4 * Real.pi / 5 ∧
      ((D < diam6 ∨ 1 < dist p₀ (v i) ∨ 1 < dist p₀ (v j)) → θ < 4 * Real.pi / 5) := by
    intro i j θ hij hθ0 hθpi hcos_eq
    have hri : 1 ≤ dist p₀ (v i) := hsep0 (v i) (hv_mem i)
    have hrj : 1 ≤ dist p₀ (v j) := hsep0 (v j) (hv_mem j)
    have hdsq := dist_sq_polar (hpolar i) (hpolar j)
    rw [← hcos_eq] at hdsq
    have hd_le_D : dist (v i) (v j) ^ 2 ≤ D ^ 2 := by
      have := hdiamE (v i) (hv_mem i) (v j) (hv_mem j)
      nlinarith only [this, dist_nonneg (x := v i) (y := v j)]
    have hDsq_le : D ^ 2 ≤ diam6 ^ 2 := by nlinarith only [hD0, hD_le, diam6_pos]
    have hmain : Real.cos (4 * Real.pi / 5) ≤ Real.cos θ := by
      by_cases hc : 0 ≤ Real.cos θ
      · rw [cos_four_pi_div_five]; linarith [Real.sqrt_nonneg 5]
      · push Not at hc
        have h2c : 2 - 2 * Real.cos θ ≤ diam6 ^ 2 := by
          have : 1 ≤ dist p₀ (v i) * dist p₀ (v j) := by nlinarith only [hri, hrj]
          nlinarith only [hdsq, hd_le_D, hDsq_le, hri, hrj, hc, this]
        rw [cos_four_pi_div_five]; rw [diam6_sq] at h2c; linarith
    constructor
    · by_contra hgt; push Not at hgt
      have hcos_lt : Real.cos θ < Real.cos (4 * Real.pi / 5) :=
        Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨hθ0, hθpi⟩ hgt
      linarith
    · intro hstrict_hyp
      by_contra hge; push Not at hge
      have hθ_eq : θ = 4 * Real.pi / 5 := le_antisymm (by
        by_contra hgt; push Not at hgt
        have hcos_lt : Real.cos θ < Real.cos (4 * Real.pi / 5) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨hθ0, hθpi⟩ hgt
        linarith) hge
      rw [hθ_eq, cos_four_pi_div_five] at hdsq
      have hneg_c : -(1 + Real.sqrt 5) / 4 < 0 := by linarith [Real.sqrt_nonneg 5]
      have hstrict_sq : 2 - 2 * (-(1 + Real.sqrt 5) / 4) = diam6 ^ 2 := by
        rw [diam6_sq]; ring
      rcases hstrict_hyp with hDlt | hri_gt | hrj_gt
      · have hDsq_lt : D ^ 2 < diam6 ^ 2 := by nlinarith only [hD0, hDlt, diam6_pos]
        have h1 : 1 ≤ dist p₀ (v i) * dist p₀ (v j) := by nlinarith only [hri, hrj]
        nlinarith only [hdsq, hd_le_D, hDsq_lt, hri, hrj, hneg_c, hstrict_sq, h1]
      · have h1 : 1 < dist p₀ (v i) * dist p₀ (v j) := by nlinarith only [hri_gt, hrj]
        nlinarith only [hdsq, hd_le_D, hDsq_le, hri_gt, hrj, hneg_c, hstrict_sq, h1]
      · have h1 : 1 < dist p₀ (v i) * dist p₀ (v j) := by nlinarith only [hri, hrj_gt]
        nlinarith only [hdsq, hd_le_D, hDsq_le, hri, hrj_gt, hneg_c, hstrict_sq, h1]
  -- Every cyclic gap `Δ i := φ i.succ - φ i.castSucc` satisfies `π / 5 < Δ i ≤ 4π / 5`.
  have hgap_le_pi : ∀ i : Fin 5, φ i.succ - φ i.castSucc ≤ Real.pi :=
    radialOrder_gap_le_pi (by omega) hp₀_hull hv_mem hv_inj hv_surj hφ_strict hφ_wrap hpolar
      (fun i => lt_of_lt_of_le zero_lt_one (hsep0 (v i) (hv_mem i)))
  have hgap_gt_pi5 : ∀ i : Fin 5, Real.pi / 5 < φ i.succ - φ i.castSucc := by
    intro i
    let j := cyclicNext (by omega : 0 < 5) i
    have hij : i ≠ j := (cyclicNext_ne_self (by omega) i).symm
    have hcos_eq : Real.cos (φ i.succ - φ i.castSucc) = Real.cos (φ j.castSucc - φ i.castSucc) := by
      by_cases hi : i.1 + 1 < 5
      · have hj : j.castSucc = i.succ := Fin.ext (by simp [j, cyclicNext, Nat.mod_eq_of_lt hi])
        rw [hj]
      · have hi4 : i.1 = 4 := by omega
        have hj0 : j.castSucc = 0 := Fin.ext (by simp [j, cyclicNext, hi4])
        have hlast : i.succ = Fin.last 5 := Fin.ext (by simp [hi4])
        rw [hj0, hlast, hφ_wrap]
        rw [show φ 0 + 2 * Real.pi - φ i.castSucc = (φ 0 - φ i.castSucc) + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
    have hdsq := dist_sq_polar (hpolar i) (hpolar j)
    rw [← hcos_eq] at hdsq
    have hd1 : 1 ≤ dist (v i) (v j) ^ 2 := by
      have := hsep (extremePts_subset A (hv_mem i)) (extremePts_subset A (hv_mem j))
        (fun h => hij (hv_inj h))
      nlinarith only [this]
    have hri1 := hsep0 (v i) (hv_mem i)
    have hrj1 := hsep0 (v j) (hv_mem j)
    have hri_lt := hr_lt_phi (v i) (hv_mem i)
    have hrj_lt := hr_lt_phi (v j) (hv_mem j)
    have hpoly := pent6_gap_poly_lt hri1 hri_lt hrj1 hrj_lt
    have hcos_lt : Real.cos (φ i.succ - φ i.castSucc) < Real.cos (Real.pi / 5) := by
      rw [Real.cos_pi_div_five]
      have hphi2 : (1 + Real.sqrt 5) / 4 = phi / 2 := by dsimp [phi]; ring
      rw [hphi2]
      have hprod_pos : 0 < dist p₀ (v i) * dist p₀ (v j) := by nlinarith only [hri1, hrj1]
      nlinarith only [hdsq, hd1, hpoly, hprod_pos]
    have hpos : 0 ≤ φ i.succ - φ i.castSucc :=
      sub_nonneg.2 (hφ_strict (Fin.castSucc_lt_succ)).le
    by_contra hle; push Not at hle
    have hcos_ge : Real.cos (Real.pi / 5) ≤ Real.cos (φ i.succ - φ i.castSucc) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hpos, hgap_le_pi i⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    linarith
  -- Extend `φ` cyclically to `ℤ` via `φZ (k) := φ (k % 5) + (k / 5) * 2π`, or simply check the 5
  -- 2-step arcs `θ i := Δ i + Δ (cyclicNext i)`.
  let Δ : Fin 5 → ℝ := fun i => φ i.succ - φ i.castSucc
  have hΔ_sum : ∑ i : Fin 5, Δ i = 2 * Real.pi := by
    rw [Fin.sum_univ_five]
    change (φ 1 - φ 0) + (φ 2 - φ 1) + (φ 3 - φ 2) + (φ 4 - φ 3) + (φ (Fin.last 5) - φ 4) = 2 * Real.pi
    rw [hφ_wrap]; ring
  -- Helper: `cos (φ (i + k) - φ i)` for `k = 1, 2`.
  have hcos_step1 : ∀ i : Fin 5,
      Real.cos (Δ i) = Real.cos (φ (cyclicNext (by omega) i).castSucc - φ i.castSucc) := by
    intro i; dsimp [Δ]
    by_cases hi : i.1 + 1 < 5
    · have hj : (cyclicNext (by omega) i).castSucc = i.succ :=
        Fin.ext (by simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [hj]
    · have hi4 : i.1 = 4 := by omega
      have hj0 : (cyclicNext (by omega) i).castSucc = 0 := Fin.ext (by simp [cyclicNext, hi4])
      have hlast : i.succ = Fin.last 5 := Fin.ext (by simp [hi4])
      rw [hj0, hlast, hφ_wrap,
        show φ 0 + 2 * Real.pi - φ i.castSucc = (φ 0 - φ i.castSucc) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  have hΔ_le_4pi5 : ∀ i : Fin 5, Δ i ≤ 4 * Real.pi / 5 := fun i =>
    (hang_le_4pi5 (cyclicNext_ne_self (by omega) i).symm
      (sub_nonneg.2 (hφ_strict Fin.castSucc_lt_succ).le) (hgap_le_pi i) (hcos_step1 i)).1
  -- Next, for any 2-step sum `θ i := Δ i + Δ (cyclicNext i)`:
  -- `cos (θ i) = cos (φ (i + 2) - φ i)`.
  let θ : Fin 5 → ℝ := fun i => Δ i + Δ (cyclicNext (by omega) i)
  have hcos_step2 : ∀ i : Fin 5,
      Real.cos (θ i) = Real.cos (φ (cyclicNext (by omega) (cyclicNext (by omega) i)).castSucc - φ i.castSucc) := by
    intro i; dsimp [θ, Δ]
    fin_cases i
    · simp [cyclicNext]
    · simp [cyclicNext]
    · simp [cyclicNext]
    · simp only [cyclicNext]
      change Real.cos ((φ 4 - φ 3) + (φ (Fin.last 5) - φ 4)) = Real.cos (φ 0 - φ 3)
      rw [hφ_wrap, show (φ 4 - φ 3) + (φ 0 + 2 * Real.pi - φ 4) = (φ 0 - φ 3) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    · simp only [cyclicNext]
      change Real.cos ((φ (Fin.last 5) - φ 4) + (φ 1 - φ 0)) = Real.cos (φ 1 - φ 4)
      rw [hφ_wrap, show (φ 0 + 2 * Real.pi - φ 4) + (φ 1 - φ 0) = (φ 1 - φ 4) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  -- Key kill: NO 2-step sum `θ i` can exceed `π` (hence every `θ i ≤ 4π/5`!).
  have hθ_le_pi : ∀ i : Fin 5, θ i ≤ Real.pi := by
    intro i
    by_contra hgt; push Not at hgt
    -- `2π - θ i < π` is the unsigned angle between `v i` and `v (i+2)`, so `2π - θ i ≤ 4π/5`,
    -- i.e. the remaining 3 gaps `Δ (i+2), Δ (i+3), Δ (i+4)` sum to `2π - θ i ≤ 4π/5`!
    let j1 := cyclicNext (by omega : 0 < 5) i
    let j2 := cyclicNext (by omega : 0 < 5) j1
    let j3 := cyclicNext (by omega : 0 < 5) j2
    let j4 := cyclicNext (by omega : 0 < 5) j3
    have hij2 : i ≠ j2 := by fin_cases i <;> simp [j2, j1, cyclicNext]
    have h2pi_sub_le : 2 * Real.pi - θ i ≤ 4 * Real.pi / 5 := by
      have hpos : 0 ≤ 2 * Real.pi - θ i := by
        have h1 := hΔ_le_4pi5 i; have h2 := hΔ_le_4pi5 j1; dsimp [θ]; linarith
      have hcos_eq : Real.cos (2 * Real.pi - θ i) = Real.cos (φ j2.castSucc - φ i.castSucc) := by
        rw [Real.cos_two_pi_sub]; exact hcos_step2 i
      exact (hang_le_4pi5 hij2 hpos (by linarith) hcos_eq).1
    -- The three gaps `Δ j2, Δ j3, Δ j4` sum to `2π - θ i ≤ 4π/5`.
    have h3sum : Δ j2 + Δ j3 + Δ j4 = 2 * Real.pi - θ i := by
      have h5 : Δ i + Δ j1 + Δ j2 + Δ j3 + Δ j4 = 2 * Real.pi := by
        rw [← hΔ_sum, Fin.sum_univ_five]
        fin_cases i <;> simp [j1, j2, j3, j4, cyclicNext] <;> ring
      dsimp [θ]; linarith
    -- Now consider `v j1` (the isolated vertex between `v i` and `v j2`):
    -- Its antipodal ray `-v j1` lies at cumulative angle `π` from `v j1`!
    -- Since `Δ i ≤ 4π/5 < π` and `Δ j1 ≤ 4π/5 < π`, the 3 angles from `v j1` to `v j2, v j3, v j4, v i`
    -- cross `π` inside one of the 3 gaps `Δ j2, Δ j3, Δ j4`!
    -- Let `a0 := Δ j1`, `a1 := a0 + Δ j2`, `a2 := a1 + Δ j3`, `a3 := a2 + Δ j4 = 2π - Δ i`.
    set a0 := Δ j1
    set a1 := a0 + Δ j2
    set a2 := a1 + Δ j3
    set a3 := a2 + Δ j4
    have ha0_lt : a0 < Real.pi := lt_of_le_of_lt (hΔ_le_4pi5 j1) (by linarith [Real.pi_pos])
    have ha3_gt : Real.pi < a3 := by
      have : a3 = 2 * Real.pi - Δ i := by dsimp [a3, a2, a1, a0]; linarith [h3sum]
      linarith [hΔ_le_4pi5 i, Real.pi_pos]
    -- Helper: for any `k ∈ {j2, j3, j4, i}` at cumulative angle `c` from `v j1`, `c ∉ (4π/5, 6π/5)`!
    have hnot_band : ∀ (k : Fin 5) (c : ℝ), j1 ≠ k → 0 ≤ c → c ≤ 2 * Real.pi →
        Real.cos c = Real.cos (φ k.castSucc - φ j1.castSucc) →
        c ≤ 4 * Real.pi / 5 ∨ 6 * Real.pi / 5 ≤ c := by
      intro k c hne hc0 hc2pi hce
      by_cases hcpi : c ≤ Real.pi
      · left; exact (hang_le_4pi5 hne hc0 hcpi hce).1
      · right
        have hce' : Real.cos (2 * Real.pi - c) = Real.cos (φ k.castSucc - φ j1.castSucc) := by
          rw [Real.cos_two_pi_sub]; exact hce
        have hle := (hang_le_4pi5 hne (by linarith) (by linarith) hce').1
        linarith
    have hc_a0 : a0 ≤ 4 * Real.pi / 5 := hΔ_le_4pi5 j1
    have hc_a3 : 6 * Real.pi / 5 ≤ a3 := by
      have : a3 = 2 * Real.pi - Δ i := by dsimp [a3, a2, a1, a0]; linarith [h3sum]
      linarith [hΔ_le_4pi5 i]
    have hcos_a1 : Real.cos a1 = Real.cos (φ j3.castSucc - φ j1.castSucc) := by
      change Real.cos (θ j1) = _; exact hcos_step2 j1
    have hcos_a2 : Real.cos a2 = Real.cos (φ j4.castSucc - φ j1.castSucc) := by
      have hsum_j4 : a2 = 2 * Real.pi - θ j4 := by
        have h5 : Δ i + Δ j1 + Δ j2 + Δ j3 + Δ j4 = 2 * Real.pi := by
          rw [← hΔ_sum, Fin.sum_univ_five]
          fin_cases i <;> simp [j1, j2, j3, j4, cyclicNext] <;> ring
        have hθ4 : θ j4 = Δ j4 + Δ i := by
          fin_cases i <;> simp [θ, j1, j2, j3, j4, cyclicNext]
        dsimp [a2, a1, a0]; linarith
      rw [hsum_j4, Real.cos_two_pi_sub, hcos_step2 j4]
      have hcy : cyclicNext (by omega : 0 < 5) (cyclicNext (by omega : 0 < 5) j4) = j1 := by
        fin_cases i <;> simp [j4, j3, j2, j1, cyclicNext]
      rw [hcy, ← Real.cos_neg]; congr 1; ring
    have ha1_band := hnot_band j3 a1 (by fin_cases i <;> simp [j3, j2, j1, cyclicNext])
      (by dsimp [a1, a0]; linarith [hgap_gt_pi5 j1, hgap_gt_pi5 j2, Real.pi_pos])
      (by have : a1 ≤ a3 := by dsimp [a3, a2]; linarith [hgap_gt_pi5 j3, hgap_gt_pi5 j4, Real.pi_pos]
          have : a3 = 2 * Real.pi - Δ i := by dsimp [a3, a2, a1, a0]; linarith [h3sum]
          linarith [hgap_gt_pi5 i, Real.pi_pos]) hcos_a1
    have ha2_band := hnot_band j4 a2 (by fin_cases i <;> simp [j4, j3, j2, j1, cyclicNext])
      (by dsimp [a2, a1, a0]; linarith [hgap_gt_pi5 j1, hgap_gt_pi5 j2, hgap_gt_pi5 j3, Real.pi_pos])
      (by have : a2 ≤ a3 := by dsimp [a3]; linarith [hgap_gt_pi5 j4, Real.pi_pos]
          have : a3 = 2 * Real.pi - Δ i := by dsimp [a3, a2, a1, a0]; linarith [h3sum]
          linarith [hgap_gt_pi5 i, Real.pi_pos]) hcos_a2
    -- Whichever gap straddles `(4π/5, 6π/5)` has width `≥ 2π/5`, and the other two are `> π/5`!
    rcases ha1_band with ha1_lo | ha1_hi
    · rcases ha2_band with ha2_lo | ha2_hi
      · -- `a2 ≤ 4π/5` and `6π/5 ≤ a3`, so `Δ j4 = a3 - a2 ≥ 2π/5`!
        linarith [hgap_gt_pi5 j2, hgap_gt_pi5 j3]
      · -- `a1 ≤ 4π/5` and `6π/5 ≤ a2`, so `Δ j3 = a2 - a1 ≥ 2π/5`!
        linarith [hgap_gt_pi5 j2, hgap_gt_pi5 j4]
    · -- `a0 ≤ 4π/5` and `6π/5 ≤ a1`, so `Δ j2 = a1 - a0 ≥ 2π/5`!
      linarith [hgap_gt_pi5 j3, hgap_gt_pi5 j4]
  -- Now EVERY `θ i ≤ 4π / 5` (strictly `< 4π / 5` if `D < diam6` or any `dist p₀ (v k) > 1`),
  -- while `∑ i : Fin 5, θ i = 2 * ∑ Δ i = 4π`!
  have hθ_le : ∀ i : Fin 5, θ i ≤ 4 * Real.pi / 5 := fun i =>
    (hang_le_4pi5 (by fin_cases i <;> simp [cyclicNext])
      (by dsimp [θ]; linarith [hgap_gt_pi5 i, hgap_gt_pi5 (cyclicNext (by omega) i), Real.pi_pos])
      (hθ_le_pi i) (hcos_step2 i)).1
  have hθ_sum : ∑ i : Fin 5, θ i = 4 * Real.pi := by
    dsimp [θ]; rw [Finset.sum_add_distrib]
    have hbij : ∑ i : Fin 5, Δ (cyclicNext (by omega) i) = ∑ i : Fin 5, Δ i :=
      Fintype.sum_bijective (cyclicNext (by omega)) (cyclicNext_bijective (by omega)) _ _ (fun _ => rfl)
    rw [hbij, hΔ_sum]; ring
  have hθ_eq : ∀ i : Fin 5, θ i = 4 * Real.pi / 5 := by
    intro i
    by_contra hne
    have hlt : θ i < 4 * Real.pi / 5 := lt_of_le_of_ne (hθ_le i) hne
    have hstrict : ∑ j : Fin 5, θ j < ∑ _j : Fin 5, (4 * Real.pi / 5) :=
      Finset.sum_lt_sum (fun j _ => hθ_le j) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
    linarith
  have hD_eq : D = diam6 := by
    refine le_antisymm hD_le ?_
    by_contra hlt; push Not at hlt
    have hst := (hang_le_4pi5 (i := 0) (j := cyclicNext (by omega) (cyclicNext (by omega) 0))
      (by simp [cyclicNext])
      (by dsimp [θ]; linarith [hgap_gt_pi5 0, hgap_gt_pi5 (cyclicNext (by omega) 0), Real.pi_pos])
      (hθ_le_pi 0) (hcos_step2 0)).2 (Or.inl hlt)
    linarith [hθ_eq 0]
  refine ⟨hD_eq, ?_⟩
  -- Equality forces `dist p₀ (v i) = 1` for every `i : Fin 5` and `Δ i = 2π / 5` for every `i : Fin 5`.
  have hr_eq1 : ∀ i : Fin 5, dist p₀ (v i) = 1 := by
    intro i
    refine le_antisymm ?_ (hsep0 (v i) (hv_mem i))
    by_contra hgt; push Not at hgt
    have hst := (hang_le_4pi5 (i := i) (j := cyclicNext (by omega) (cyclicNext (by omega) i))
      (by fin_cases i <;> simp [cyclicNext])
      (by dsimp [θ]; linarith [hgap_gt_pi5 i, hgap_gt_pi5 (cyclicNext (by omega) i), Real.pi_pos])
      (hθ_le_pi i) (hcos_step2 i)).2 (Or.inr (Or.inl hgt))
    linarith [hθ_eq i]
  have hΔ_eq : ∀ i : Fin 5, Δ i = 2 * Real.pi / 5 := by
    have h0 : Δ 0 + Δ 1 = 4 * Real.pi / 5 := hθ_eq 0
    have h1 : Δ 1 + Δ 2 = 4 * Real.pi / 5 := hθ_eq 1
    have h2 : Δ 2 + Δ 3 = 4 * Real.pi / 5 := hθ_eq 2
    have h3 : Δ 3 + Δ 4 = 4 * Real.pi / 5 := hθ_eq 3
    have h4 : Δ 4 + Δ 0 = 4 * Real.pi / 5 := hθ_eq 4
    have hd0 : Δ 0 = 2 * Real.pi / 5 := by linarith
    have hd1 : Δ 1 = 2 * Real.pi / 5 := by linarith
    have hd2 : Δ 2 = 2 * Real.pi / 5 := by linarith
    have hd3 : Δ 3 = 2 * Real.pi / 5 := by linarith
    have hd4 : Δ 4 = 2 * Real.pi / 5 := by linarith
    intro i; fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
  have hφ_formula : ∀ k : Fin 5, φ k.castSucc = φ 0 + (k.1 : ℝ) * (2 * Real.pi / 5) := by
    have h0 := hΔ_eq 0; have h1 := hΔ_eq 1; have h2 := hΔ_eq 2; have h3 := hΔ_eq 3
    dsimp [Δ] at h0 h1 h2 h3
    intro k; fin_cases k <;> simp at h0 h1 h2 h3 ⊢ <;> linarith
  -- Congruence `pentagon6 ≃ A` via `orthoFrameIsometry p₀ (uVec (φ 0)) (tVec (φ 0))`.
  let iso := orthoFrameIsometry p₀ (uVec (φ 0)) (tVec (φ 0))
    (norm_uVec (φ 0)) (norm_tVec (φ 0)) (inner_uVec_tVec (φ 0))
  have hiso_0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
  have hiso_v : ∀ k : Fin 5, iso (pent6Vert k) = v k := by
    intro k
    rw [orthoFrameIsometry_apply]
    have h1 := hpolar k
    rw [hr_eq1 k, one_smul, hφ_formula k] at h1
    have hadd := uVec_add_eq (φ 0) ((k.1 : ℝ) * (2 * Real.pi / 5))
    have h0' : (pent6Vert k) 0 = Real.cos ((k.1 : ℝ) * (2 * Real.pi / 5)) := by simp [pent6Vert, uVec]
    have h1' : (pent6Vert k) 1 = Real.sin ((k.1 : ℝ) * (2 * Real.pi / 5)) := by simp [pent6Vert, uVec]
    rw [h0', h1', add_assoc, ← hadd, ← h1]; abel
  refine congruent_symm ⟨iso, ?_⟩
  ext x
  simp only [Set.mem_image, Finset.mem_coe, pentagon6, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl | ⟨k, rfl⟩, rfl⟩
    · rw [hiso_0]; exact hp₀A
    · rw [hiso_v k]; exact extremePts_subset A (hv_mem k)
  · intro hxA
    by_cases hxp : x = p₀
    · exact ⟨0, Or.inl rfl, by rw [hiso_0, hxp]⟩
    · have hxE : x ∈ E := by
        by_contra hxnot
        have hmem : x ∈ A \ E := Finset.mem_sdiff.2 ⟨hxA, hxnot⟩
        rw [hsdiff_eq, Finset.mem_singleton] at hmem
        exact hxp hmem
      obtain ⟨k, rfl⟩ := hv_surj x hxE
      exact ⟨pent6Vert k, Or.inr ⟨k, rfl⟩, hiso_v k⟩

/-! ### 4. `n = 7`: Exact Minimal Diameter `2` and Uniqueness `h 7 = 1` -/

/-- Canonical 7-point minimiser: `0` together with the 6 vertices of the unit-radius regular hexagon. -/
private noncomputable def hex7Vert (k : Fin 6) : Plane :=
  uVec ((k.1 : ℝ) * (Real.pi / 3))

private noncomputable def hexagon7 : Finset Plane :=
  insert (0 : Plane) (Finset.univ.image hex7Vert)

private lemma hex7Vert_dist_bounds (j k : Fin 6) (hjk : j ≠ k) :
    1 ≤ dist (hex7Vert j) (hex7Vert k) ∧ dist (hex7Vert j) (hex7Vert k) ≤ 2 := by
  have hcos_pair : ∀ a b : Fin 6, a.1 < b.1 →
      Real.cos (((b.1 : ℝ) - (a.1 : ℝ)) * (Real.pi / 3)) = 1 / 2 ∨
      Real.cos (((b.1 : ℝ) - (a.1 : ℝ)) * (Real.pi / 3)) = -1 / 2 ∨
      Real.cos (((b.1 : ℝ) - (a.1 : ℝ)) * (Real.pi / 3)) = -1 := by
    intro a b hab
    have hcase : b.1 - a.1 = 1 ∨ b.1 - a.1 = 2 ∨ b.1 - a.1 = 3 ∨
        b.1 - a.1 = 4 ∨ b.1 - a.1 = 5 := by omega
    rcases hcase with h1 | h2 | h3 | h4 | h5
    · left
      have hb : b.1 = a.1 + 1 := by omega
      rw [hb]; push_cast
      rw [show ((a.1 : ℝ) + 1 - (a.1 : ℝ)) * (Real.pi / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    · right; left
      have hb : b.1 = a.1 + 2 := by omega
      rw [hb]; push_cast
      rw [show ((a.1 : ℝ) + 2 - (a.1 : ℝ)) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · right; right
      have hb : b.1 = a.1 + 3 := by omega
      rw [hb]; push_cast
      rw [show ((a.1 : ℝ) + 3 - (a.1 : ℝ)) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
    · right; left
      have hb : b.1 = a.1 + 4 := by omega
      rw [hb]; push_cast
      rw [show ((a.1 : ℝ) + 4 - (a.1 : ℝ)) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]; ring
    · left
      have hb : b.1 = a.1 + 5 := by omega
      rw [hb]; push_cast
      rw [show ((a.1 : ℝ) + 5 - (a.1 : ℝ)) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsym : ∀ a b : Fin 6, a.1 < b.1 →
      1 ≤ dist (hex7Vert a) (hex7Vert b) ∧ dist (hex7Vert a) (hex7Vert b) ≤ 2 := by
    intro a b hab
    have hdsq := dist_sq_uVec ((a.1 : ℝ) * (Real.pi / 3)) ((b.1 : ℝ) * (Real.pi / 3))
    change dist (hex7Vert a) (hex7Vert b) ^ 2 = _ at hdsq
    rw [show (b.1 : ℝ) * (Real.pi / 3) - (a.1 : ℝ) * (Real.pi / 3) =
      ((b.1 : ℝ) - (a.1 : ℝ)) * (Real.pi / 3) by ring] at hdsq
    have hdnn := dist_nonneg (x := hex7Vert a) (y := hex7Vert b)
    rcases hcos_pair a b hab with hc | hc | hc
    · rw [hc] at hdsq; constructor <;> nlinarith only [hdsq, hdnn]
    · rw [hc] at hdsq; constructor <;> nlinarith only [hdsq, hdnn]
    · rw [hc] at hdsq; constructor <;> nlinarith only [hdsq, hdnn]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · exact hsym j k hlt
  · rw [dist_comm]; exact hsym k j hgt

private lemma hexagon7_mem_and_diam :
    hexagon7 ∈ separatedSets 7 ∧ Metric.diam (hexagon7 : Set Plane) = 2 := by
  have h0_dist : ∀ k : Fin 6, dist (0 : Plane) (hex7Vert k) = 1 := fun k => by
    rw [dist_zero_left]; exact norm_uVec _
  have hinj : Function.Injective hex7Vert := by
    intro j k hjk
    by_contra hne
    have h := (hex7Vert_dist_bounds j k hne).1
    rw [hjk, dist_self] at h; linarith
  have h0_notMem : (0 : Plane) ∉ Finset.univ.image hex7Vert := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hmem
    have h1 := h0_dist k
    rw [hk, dist_self] at h1; linarith
  have hcard : hexagon7.card = 7 := by
    rw [hexagon7, Finset.card_insert_of_notMem h0_notMem,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsep : IsSeparated' 1 (hexagon7 : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    simp only [hexagon7, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨k, rfl⟩
    · exact (hxy rfl).elim
    · rw [h0_dist k]
    · rw [dist_comm, h0_dist j]
    · exact (hex7Vert_dist_bounds j k (fun h => hxy (congrArg hex7Vert h))).1
  have hle : Metric.diam (hexagon7 : Set Plane) ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) (fun x hx y hy => ?_)
    simp only [hexagon7, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | ⟨j, rfl⟩ <;> rcases hy with rfl | ⟨k, rfl⟩
    · rw [dist_self]; norm_num
    · rw [h0_dist k]; norm_num
    · rw [dist_comm, h0_dist j]; norm_num
    · by_cases hjk : j = k
      · subst hjk; rw [dist_self]; norm_num
      · exact (hex7Vert_dist_bounds j k hjk).2
  have hge : 2 ≤ Metric.diam (hexagon7 : Set Plane) := by
    have h03 : dist (hex7Vert 0) (hex7Vert 3) = 2 := by
      have hdsq := dist_sq_uVec ((0 : ℕ) * (Real.pi / 3)) ((3 : ℕ) * (Real.pi / 3))
      change dist (hex7Vert 0) (hex7Vert 3) ^ 2 = _ at hdsq
      rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) - ((0 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by
        push_cast; ring, Real.cos_pi] at hdsq
      nlinarith only [hdsq, dist_nonneg (x := hex7Vert 0) (y := hex7Vert 3)]
    rw [← h03]
    exact Metric.dist_le_diam_of_mem hexagon7.finite_toSet.isBounded
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 3))))
  exact ⟨⟨hcard, hsep⟩, le_antisymm hle hge⟩

/-- One-line Stewart pair bound at `D ≤ 2`: if `a, b ∈ [0, 1]` and `(1 + a)(1 + b) ≤ 3/2`, then
`a ≤ 1/2`, `b ≤ 1/2`, and `2√(1 - a²) + 2√(1 - b²) > 37/10`. -/
private lemma stewart_pair_sum_D2 {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hprod : (1 + a) * (1 + b) ≤ 3 / 2) :
    a ≤ 1 / 2 ∧ b ≤ 1 / 2 ∧ (37 / 10 : ℝ) < 2 * Real.sqrt (1 - a ^ 2) + 2 * Real.sqrt (1 - b ^ 2) := by
  have ha : a ≤ 1 / 2 := by nlinarith only [ha0, hb0, hprod]
  have hb : b ≤ 1 / 2 := by nlinarith only [ha0, hb0, hprod]
  have hsqrt : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 1 - (4 / 7) * x ^ 2 ≤ Real.sqrt (1 - x ^ 2) := by
    intro x hx0 hx5
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith only [hx0, hx5]
    have hsq := Real.sq_sqrt hnn
    have hsr_nn : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
    have hdiff : (1 - (4 / 7) * x ^ 2) ^ 2 ≤ 1 - x ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx0, hx5]
      have hid : (1 - x ^ 2) - (1 - (4 / 7) * x ^ 2) ^ 2 = (1 / 49) * x ^ 2 * (7 - 16 * x ^ 2) := by ring
      nlinarith only [hid, hx2, sq_nonneg x]
    nlinarith only [hsq, hsr_nn, hdiff, hx0, hx5]
  have hsa := hsqrt a ha0 ha
  have hsb := hsqrt b hb0 hb
  have hab_sum : a + b ≤ 1 / 2 := by nlinarith only [ha0, hb0, hprod]
  have hab_sq : a ^ 2 + b ^ 2 ≤ 1 / 4 := by nlinarith only [ha0, hb0, hab_sum]
  exact ⟨ha, hb, by linarith only [hsa, hsb, hab_sq]⟩

/-- Universal 4-corner convexity lemma for radial gaps: for any `R ≥ 1` and `x, y ∈ [1, R]`,
`x² + y² - 1 ≤ 2 * max (R / 2) (1 - 1 / (2 * R²)) * x * y`. -/
private lemma four_corner_gap_cos {R x y : ℝ} (hR : 1 ≤ R)
    (hx1 : 1 ≤ x) (hxR : x ≤ R) (hy1 : 1 ≤ y) (hyR : y ≤ R) :
    x ^ 2 + y ^ 2 - 1 ≤ 2 * max (R / 2) (1 - 1 / (2 * R ^ 2)) * x * y := by
  set c := max (R / 2) (1 - 1 / (2 * R ^ 2))
  have hc1 : R / 2 ≤ c := le_max_left _ _
  have hc2 : 1 - 1 / (2 * R ^ 2) ≤ c := le_max_right _ _
  have hR_pos : 0 < R := by linarith only [hR]
  have hcore : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ R → a ^ 2 + b ^ 2 - 1 ≤ 2 * c * a * b := by
    intro a b ha1 hab hbR
    have hf1 : b ^ 2 - 2 * c * b ≤ 0 := by nlinarith only [ha1, hab, hbR, hc1]
    have hfb : (2 - 2 * c) * b ^ 2 - 1 ≤ 0 := by
      have h1 : 2 * (1 - c) ≤ 1 / R ^ 2 := by
        have hdiv : 2 * (1 / (2 * R ^ 2)) = 1 / R ^ 2 := by ring
        linarith only [hc2, hdiv]
      have h2 : 2 * (1 - c) * R ^ 2 ≤ 1 := by
        have hR2 : 0 < R ^ 2 := by positivity
        have hmul : (1 / R ^ 2) * R ^ 2 = 1 := by field_simp [hR2.ne']
        nlinarith only [h1, hR2, hmul]
      have hb2 : b ^ 2 ≤ R ^ 2 := by nlinarith only [ha1, hab, hbR]
      have h1mc : 0 ≤ 1 - c ∨ 1 - c < 0 := le_or_gt 0 (1 - c)
      rcases h1mc with hnn | hneg
      · nlinarith only [h2, hb2, hnn]
      · nlinarith only [hneg, sq_nonneg b]
    by_cases hbe1 : b = 1
    · subst hbe1
      have hae1 : a = 1 := le_antisymm hab ha1
      subst hae1; nlinarith only [hR, hc1]
    · have hbm1 : 0 < b - 1 := sub_pos.2 (lt_of_le_of_ne (le_trans ha1 hab) (Ne.symm hbe1))
      set t : ℝ := (a - 1) / (b - 1)
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [ha1]) hbm1.le
      have ht1 : t ≤ 1 := (div_le_one hbm1).2 (by linarith only [hab])
      have ha_eq : a = (1 - t) + t * b := by dsimp [t]; field_simp [hbm1.ne']; ring
      have hid : a ^ 2 + b ^ 2 - 1 - 2 * c * a * b =
          (1 - t) * (b ^ 2 - 2 * c * b) + t * ((2 - 2 * c) * b ^ 2 - 1) -
          t * (1 - t) * (b - 1) ^ 2 := by
        rw [ha_eq]; ring
      have h1mt : 0 ≤ 1 - t := by linarith only [ht1]
      have hcomb : (1 - t) * (b ^ 2 - 2 * c * b) + t * ((2 - 2 * c) * b ^ 2 - 1) ≤ 0 := by
        nlinarith only [ht0, h1mt, hf1, hfb]
      have hsq : 0 ≤ t * (1 - t) * (b - 1) ^ 2 := by positivity
      linarith only [hid, hcomb, hsq]
  by_cases hxy : x ≤ y
  · exact hcore x y hx1 hxy hyR
  · have h := hcore y x hy1 (le_of_not_ge hxy) hxR
    nlinarith only [h]

/-- Exact Chebyshev-3 polynomial kill for `n = 7` (`1 < r < √3`):
if `c = max (r / 2) (1 - 1 / (2 * r²))`, then `4 * c³ - 3 * c < (r² - 3) / (2 * r)`. -/
private lemma cheb3_lt_ca {r : ℝ} (hr1 : 1 < r) (hr3 : r < Real.sqrt 3) :
    let c := max (r / 2) (1 - 1 / (2 * r ^ 2))
    4 * c ^ 3 - 3 * c < (r ^ 2 - 3) / (2 * r) := by
  intro c
  have hr_pos : 0 < r := by linarith only [hr1]
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2_lt3 : r ^ 2 < 3 := by nlinarith only [hr1, hr3, hrt3_sq, Real.sqrt_nonneg 3]
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith only [hr1]
  rcases max_choice (r / 2) (1 - 1 / (2 * r ^ 2)) with hc | hc
  · dsimp only [c]; rw [hc]
    have hmul : 2 * r * (4 * (r / 2) ^ 3 - 3 * (r / 2) - (r ^ 2 - 3) / (2 * r)) =
        (r ^ 2 - 1) * (r ^ 2 - 3) := by
      field_simp [hr_pos.ne']; ring
    have hneg : (r ^ 2 - 1) * (r ^ 2 - 3) < 0 := by nlinarith only [hr2_gt1, hr2_lt3]
    nlinarith only [hmul, hneg, hr_pos]
  · dsimp only [c]; rw [hc]
    set u : ℝ := r - 1
    have hu : 0 < u := by linarith only [hr1]
    have hr_eq : r = 1 + u := by dsimp [u]; ring
    have hr6_pos : 0 < 2 * r ^ 6 := by positivity
    have hmul : 2 * r ^ 6 * (4 * (1 - 1 / (2 * r ^ 2)) ^ 3 - 3 * (1 - 1 / (2 * r ^ 2)) -
        (r ^ 2 - 3) / (2 * r)) =
        -u * (u ^ 6 + 5 * u ^ 5 + 5 * u ^ 4 + u ^ 2 * (u - 1 / 2) ^ 2 +
          (3 / 4) * u ^ 2 + 9 * u + 4) := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have h1 : 2 * r ^ 6 * (4 * (1 - 1 / (2 * r ^ 2)) ^ 3 - 3 * (1 - 1 / (2 * r ^ 2)) -
          (r ^ 2 - 3) / (2 * r)) =
          -r ^ 7 + 2 * r ^ 6 + 3 * r ^ 5 - 9 * r ^ 4 + 6 * r ^ 2 - 1 := by
        field_simp [hr0]; ring
      rw [h1, hr_eq]; ring
    have hpos_poly : 0 < u ^ 6 + 5 * u ^ 5 + 5 * u ^ 4 + u ^ 2 * (u - 1 / 2) ^ 2 +
        (3 / 4) * u ^ 2 + 9 * u + 4 := by
      have : 0 ≤ u ^ 2 * (u - 1 / 2) ^ 2 := by positivity
      have : 0 ≤ u ^ 6 := by positivity
      have : 0 ≤ u ^ 5 := by positivity
      have : 0 ≤ u ^ 4 := by positivity
      have : 0 ≤ u ^ 2 := by positivity
      linarith
    have hneg : -u * (u ^ 6 + 5 * u ^ 5 + 5 * u ^ 4 + u ^ 2 * (u - 1 / 2) ^ 2 +
        (3 / 4) * u ^ 2 + 9 * u + 4) < 0 := by nlinarith only [hu, hpos_poly]
    nlinarith only [hmul, hneg, hr6_pos]

/-- Quadrant impossibility helper for the `r₀ = √3` boundary case of `n = 7`:
two unit-separated points at angles `0 < β₁ < β₂ < π/2` and radii `∈ [1, √3]` cannot coexist
with vertices at `0` (`r = √3`), `+π/2` (`r = 1`), and `-π/2` (`r = 1`) in a set of diameter `≤ 2`. -/
private lemma r3_quadrant_contradiction {β₁ β₂ r₁ r₂ : ℝ}
    (hβ1_pos : 0 < β₁) (hβ12 : β₁ < β₂) (hβ2_lt : β₂ < Real.pi / 2)
    (hr1_lo : 1 ≤ r₁) (hr1_hi : r₁ ≤ Real.sqrt 3)
    (hr2_lo : 1 ≤ r₂) (hr2_hi : r₂ ≤ Real.sqrt 3)
    (h01 : 1 ≤ 3 + r₁ ^ 2 - 2 * Real.sqrt 3 * r₁ * Real.cos β₁)
    (h12 : 1 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (β₂ - β₁))
    (h2pos : 1 ≤ r₂ ^ 2 + 1 - 2 * r₂ * Real.cos (Real.pi / 2 - β₂))
    (h2neg : r₂ ^ 2 + 1 - 2 * r₂ * Real.cos (β₂ + Real.pi / 2) ≤ 4) : False := by
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt1 : 1 < Real.sqrt 3 := by nlinarith only [hrt3_sq, Real.sqrt_nonneg 3]
  have hmax_rt3 : max (Real.sqrt 3 / 2) (1 - 1 / (2 * Real.sqrt 3 ^ 2)) = Real.sqrt 3 / 2 := by
    rw [hrt3_sq]
    apply max_eq_left
    nlinarith only [hrt3_sq, Real.sqrt_nonneg 3]
  -- Helper: any gap `θ ∈ (0, π/2)` between radii `x, y ∈ [1, √3]` satisfies `π / 6 ≤ θ`.
  have hgap_ge : ∀ x y θ : ℝ, 1 ≤ x → x ≤ Real.sqrt 3 → 1 ≤ y → y ≤ Real.sqrt 3 →
      0 ≤ θ → θ ≤ Real.pi → 1 ≤ x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ →
      Real.pi / 6 ≤ θ := by
    intro x y θ hx1 hx3 hy1 hy3 hθ0 hθpi hd
    have h4 := four_corner_gap_cos hrt3_gt1.le hx1 hx3 hy1 hy3
    rw [hmax_rt3] at h4
    have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 6) := by
      rw [Real.cos_pi_div_six]
      have hxy_pos : 0 < x * y := by nlinarith only [hx1, hy1]
      nlinarith only [h4, hd, hxy_pos]
    by_contra hlt; push Not at hlt
    have hcos_gt : Real.cos (Real.pi / 6) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ0, hθpi⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
    linarith
  have hβ1_ge : Real.pi / 6 ≤ β₁ :=
    hgap_ge (Real.sqrt 3) r₁ β₁ hrt3_gt1.le (le_refl _) hr1_lo hr1_hi hβ1_pos.le
      (by linarith [Real.pi_pos]) (by rw [hrt3_sq]; linarith)
  have hβ12_ge : Real.pi / 6 ≤ β₂ - β₁ :=
    hgap_ge r₁ r₂ (β₂ - β₁) hr1_lo hr1_hi hr2_lo hr2_hi (by linarith)
      (by linarith [Real.pi_pos]) h12
  have hβ2_ge : Real.pi / 3 ≤ β₂ := by linarith
  -- Compare `w₂` with `v_neg` at `-π/2`: `cos(β₂ + π/2) = -sin β₂ ≤ -sin(π/3) = -√3/2`,
  -- forcing `r₂ < √3` strictly!
  have hcos_neg : Real.cos (β₂ + Real.pi / 2) ≤ -Real.sqrt 3 / 2 := by
    rw [Real.cos_add_pi_div_two]
    have hsin_ge : Real.sin (Real.pi / 3) ≤ Real.sin β₂ :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hβ2_lt.le⟩ hβ2_ge
    rw [Real.sin_pi_div_three] at hsin_ge
    linarith
  have hr2_lt : r₂ < Real.sqrt 3 := by
    refine lt_of_le_of_ne hr2_hi ?_
    intro heq; subst heq
    nlinarith only [h2neg, hcos_neg, hrt3_sq, hrt3_gt1]
  -- Now compare `w₂` (`r₂ < √3`) with `v_pos` (`r = 1`) at `+π/2`: strictly `π / 6 < π / 2 - β₂`!
  have hcos_pos_lt : Real.cos (Real.pi / 2 - β₂) < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have hr2_pos : 0 < r₂ := by linarith only [hr2_lo]
    nlinarith only [h2pos, hr2_lt, hr2_pos]
  have htop_gt : Real.pi / 6 < Real.pi / 2 - β₂ := by
    by_contra hle; push Not at hle
    have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 2 - β₂) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    linarith
  linarith

/-- Characterization of all 7-point sets with diameter `≤ 2`: exact lower bound `D = 2`
and congruence to `hexagon7`. -/
private lemma seven_diam_ge_and_unique {A : Finset Plane} (hA : A ∈ separatedSets 7)
    (hD_le : Metric.diam (A : Set Plane) ≤ 2) :
    Metric.diam (A : Set Plane) = 2 ∧ Congruent A hexagon7 := by
  classical
  set E := extremePts A
  set D := Metric.diam (A : Set Plane)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.2
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hdiamE : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  obtain ⟨C, hCA, hC4⟩ := Finset.exists_subset_card_eq (by rw [hA.1]; omega : 4 ≤ A.card)
  have hD_lo : Real.sqrt 2 ≤ D := by
    rw [← minDiam_four]
    exact (minDiam_le_of_mem ⟨hC4, hA.2.mono (Finset.coe_subset.2 hCA)⟩).trans
      (Metric.diam_mono (Finset.coe_subset.2 hCA) A.finite_toSet.isBounded)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hD_lo
  have hD_sq_le : D ^ 2 ≤ 4 := by nlinarith only [hD0, hD_le]
  -- Step 1: Exclude `E.card = 7` via Reinhardt `14 * D * sin(π/14) < 2π < 7`.
  have hE_ne7 : E.card ≠ 7 := by
    intro h7
    obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 7) h7
      (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hperim_le := P.perim_le D hD0 hdiamE
    have hperim_ge : (7 : ℝ) ≤ ∑ i : Fin 7, dist (P.v i) (P.v (cyclicNext (by omega) i)) := by
      calc (7 : ℝ) = ∑ _i : Fin 7, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 7, dist (P.v i) (P.v (cyclicNext (by omega) i)) :=
          Finset.sum_le_sum (fun i _ =>
            hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
              (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h)))
    have h14 : (2 : ℝ) * (7 : ℕ) = 14 := by norm_num
    rw [h14] at hperim_le
    have hsin_lt : Real.sin (Real.pi / 14) < Real.pi / 14 := Real.sin_lt (by positivity)
    have hsin_pos : 0 < Real.sin (Real.pi / 14) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have h2pi : 14 * D * Real.sin (Real.pi / 14) < 2 * Real.pi := by
      nlinarith only [hD_le, hsin_lt, hsin_pos]
    linarith [Real.pi_lt_d2]
  -- Step 2: Exclude `E.card ≤ 3` via `dist_le_diam_sub_two_div` + `minDiam_four = √2 > 1`.
  have hE_gt3 : ¬ E.card ≤ 3 := by
    intro hle3
    have hEsub : E ⊆ A := extremePts_subset A
    have hcard_sdiff : 4 ≤ (A \ E).card := by
      rw [Finset.card_sdiff_of_subset hEsub, hA.1]; omega
    obtain ⟨B, hBsdiff, hB4⟩ := Finset.exists_subset_card_eq hcard_sdiff
    have hBA : B ⊆ A := hBsdiff.trans Finset.sdiff_subset
    have hB_mem : B ∈ separatedSets 4 := ⟨hB4, hA.2.mono (Finset.coe_subset.2 hBA)⟩
    have hB_diam_ge : Real.sqrt 2 ≤ Metric.diam (B : Set Plane) := by
      rw [← minDiam_four]; exact minDiam_le_of_mem hB_mem
    have hD_sub_le1 : D - 2 / D ≤ 1 := by
      have hmul : D * (D - 2 / D) = D ^ 2 - 2 := by field_simp [hD_pos.ne']
      nlinarith only [hmul, hD_le, hD_pos]
    have hB_diam_le1 : Metric.diam (B : Set Plane) ≤ 1 := by
      refine Metric.diam_le_of_forall_dist_le zero_le_one (fun x hx y hy => ?_)
      have hxs : x ∈ A \ E := hBsdiff (Finset.mem_coe.1 hx)
      have hys : y ∈ A \ E := hBsdiff (Finset.mem_coe.1 hy)
      have hxE : x ∈ convexHull ℝ (E : Set Plane) := by
        rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hxs).1)
      have hyE : y ∈ convexHull ℝ (E : Set Plane) := by
        rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hys).1)
      have hsepx : ∀ v ∈ E, 1 ≤ dist x v := fun v hv =>
        hsep (Finset.mem_sdiff.1 hxs).1 (extremePts_subset A hv)
          (fun h => (Finset.mem_sdiff.1 hxs).2 (h ▸ hv))
      have hsepy : ∀ v ∈ E, 1 ≤ dist y v := fun v hv =>
        hsep (Finset.mem_sdiff.1 hys).1 (extremePts_subset A hv)
          (fun h => (Finset.mem_sdiff.1 hys).2 (h ▸ hv))
      have hdxy : dist x y ≤ D :=
        Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_sdiff.1 hxs).1 (Finset.mem_sdiff.1 hys).1
      exact (dist_le_diam_sub_two_div hxE hyE hsepx hsepy hdiamE hdxy hD_lo
        (lt_of_le_of_lt hD_le (by norm_num))).trans hD_sub_le1
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [h2, Real.sqrt_nonneg 2]
    linarith
  -- Step 3: Exclude `E.card = 5` via single Stewart opposite-edge pair (`Perim > 6.7 > 6.2`).
  have hE_ne5 : E.card ≠ 5 := by
    intro h5
    obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 5) h5
      (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hEsub : E ⊆ A := extremePts_subset A
    have hcard_sdiff : (A \ E).card = 2 := by
      rw [Finset.card_sdiff_of_subset hEsub, hA.1, h5]
    obtain ⟨p₁, p₂, hp12, hsdiff_eq⟩ := Finset.card_eq_two.1 hcard_sdiff
    have hp₁s : p₁ ∈ A \ E := by rw [hsdiff_eq]; simp
    have hp₂s : p₂ ∈ A \ E := by rw [hsdiff_eq]; simp
    have hp₁E : p₁ ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₁s).1)
    have hp₂E : p₂ ∈ convexHull ℝ (E : Set Plane) := by
      rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 hp₂s).1)
    have hsep₁ : ∀ v ∈ E, 1 ≤ dist p₁ v := fun v hv =>
      hsep (Finset.mem_sdiff.1 hp₁s).1 (extremePts_subset A hv)
        (fun h => (Finset.mem_sdiff.1 hp₁s).2 (h ▸ hv))
    have hsep₂ : ∀ v ∈ E, 1 ≤ dist p₂ v := fun v hv =>
      hsep (Finset.mem_sdiff.1 hp₂s).1 (extremePts_subset A hv)
        (fun h => (Finset.mem_sdiff.1 hp₂s).2 (h ▸ hv))
    have hp12_dist : 1 ≤ dist p₁ p₂ :=
      hsep (Finset.mem_sdiff.1 hp₁s).1 (Finset.mem_sdiff.1 hp₂s).1 hp12
    obtain ⟨R⟩ := stewart_opposite_edges P hp₁E hp₂E hp12_dist hsep₁ hsep₂ hdiamE
    have hprod : (1 + R.a) * (1 + R.b) ≤ 3 / 2 := by linarith only [R.hprod, hD_sq_le]
    have hsum_pair : (37 / 10 : ℝ) <
        dist (P.v R.iX) (P.v (cyclicNext (by omega) R.iX)) +
        dist (P.v R.iY) (P.v (cyclicNext (by omega) R.iY)) := by
      have hst := (stewart_pair_sum_D2 R.ha.1 R.hb.1 hprod).2.2
      linarith only [hst, R.hlX, R.hlY]
    let l : Fin 5 → ℝ := fun i => dist (P.v i) (P.v (cyclicNext (by omega) i))
    have hl1 : ∀ i : Fin 5, 1 ≤ l i := fun i =>
      hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
        (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
    have hperim_gt : (67 / 10 : ℝ) < ∑ i : Fin 5, l i := by
      let S : Finset (Fin 5) := {R.iX, R.iY}
      have hScard : S.card = 2 := Finset.card_pair R.hne
      have hSsum : ∑ i ∈ S, l i = l R.iX + l R.iY := Finset.sum_pair R.hne
      have hsplit : ∑ i : Fin 5, l i = (∑ i ∈ S, l i) + ∑ i ∈ Finset.univ \ S, l i := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      have hrcard : (Finset.univ \ S).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
      have hrest : (3 : ℝ) ≤ ∑ i ∈ Finset.univ \ S, l i := by
        calc (3 : ℝ) = ((Finset.univ \ S).card : ℝ) * 1 := by rw [hrcard]; norm_num
          _ = ∑ _i ∈ Finset.univ \ S, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Finset.univ \ S, l i := Finset.sum_le_sum (fun i _ => hl1 i)
      linarith only [hsplit, hSsum, hsum_pair, hrest]
    have hperim_le := P.perim_le D hD0 hdiamE
    have h10 : (2 : ℝ) * (5 : ℕ) = 10 := by norm_num
    rw [h10, sin_pi_div_ten_eq] at hperim_le
    have hrt5 : Real.sqrt 5 < 224 / 100 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
    have hrt5_gt1 : 1 < Real.sqrt 5 := by nlinarith only [sqrt5_sq, Real.sqrt_nonneg 5]
    have hperim_lt : ∑ i : Fin 5, l i < 67 / 10 := by
      nlinarith only [hperim_le, hD_le, hrt5, hrt5_gt1]
    linarith
  -- Step 4: Exclude `E.card = 4` via 3 interior Stewart pairs + `edge_two_points_lb`.
  have hE_ne4 : E.card ≠ 4 := by
    intro h4
    obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 4) h4
      (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    let l : Fin 4 → ℝ := fun i => dist (P.v i) (P.v (cyclicNext (by omega) i))
    have hl1 : ∀ i : Fin 4, 1 ≤ l i := fun i =>
      hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
        (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
    have hl2 : ∀ i : Fin 4, l i ≤ 2 := fun i =>
      (hdiamE (P.v i) (P.v_mem i) (P.v _) (P.v_mem _)).trans hD_le
    have hperim_lt : ∑ i : Fin 4, l i < 62 / 10 := by
      have hp := P.perim_le D hD0 hdiamE
      have h8 : (2 : ℝ) * (4 : ℕ) = 8 := by norm_num
      rw [h8] at hp
      have hs := sin_pi_div_eight_bound
      have hs_pos : 0 < Real.sin (Real.pi / 8) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith only [hp, hD_le, hs, hs_pos]
    have hEsub : E ⊆ A := extremePts_subset A
    have hcard_sdiff : (A \ E).card = 3 := by
      rw [Finset.card_sdiff_of_subset hEsub, hA.1, h4]
    obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, hsdiff_eq⟩ := Finset.card_eq_three.1 hcard_sdiff
    have hp_s : ∀ q ∈ ({p₁, p₂, p₃} : Finset Plane), q ∈ A \ E := fun q hq => by
      rw [hsdiff_eq]; exact hq
    have hp_hull : ∀ q ∈ ({p₁, p₂, p₃} : Finset Plane), q ∈ convexHull ℝ (E : Set Plane) := fun q hq => by
      rw [← convexHull_extremePts A]
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_sdiff.1 (hp_s q hq)).1)
    have hp_sep : ∀ q ∈ ({p₁, p₂, p₃} : Finset Plane), ∀ v ∈ E, 1 ≤ dist q v := fun q hq v hv =>
      hsep (Finset.mem_sdiff.1 (hp_s q hq)).1 (extremePts_subset A hv)
        (fun h => (Finset.mem_sdiff.1 (hp_s q hq)).2 (h ▸ hv))
    have hmk : ∀ q₁ ∈ ({p₁, p₂, p₃} : Finset Plane), ∀ q₂ ∈ ({p₁, p₂, p₃} : Finset Plane),
        q₁ ≠ q₂ → Nonempty (RayPair P D q₁ q₂) := fun q₁ h1 q₂ h2 hne =>
      stewart_opposite_edges P (hp_hull q₁ h1) (hp_hull q₂ h2)
        (hsep (Finset.mem_sdiff.1 (hp_s q₁ h1)).1 (Finset.mem_sdiff.1 (hp_s q₂ h2)).1 hne)
        (hp_sep q₁ h1) (hp_sep q₂ h2) hdiamE
    -- Helper: any `RayPair` gives `a ≤ 1/2`, `b ≤ 1/2`, and `l iX + l iY > 37/10`.
    have hR_sum : ∀ {q₁ q₂ : Plane} (R : RayPair P D q₁ q₂),
        R.a ≤ 1 / 2 ∧ R.b ≤ 1 / 2 ∧ (37 / 10 : ℝ) < l R.iX + l R.iY := by
      intro q₁ q₂ R
      have hprod : (1 + R.a) * (1 + R.b) ≤ 3 / 2 := by linarith only [R.hprod, hD_sq_le]
      have hst := stewart_pair_sum_D2 R.ha.1 R.hb.1 hprod
      exact ⟨hst.1, hst.2.1, by linarith only [hst.2.2, R.hlX, R.hlY]⟩
    -- Helper: two disjoint pairs in `Fin 4` give `Perim > 74/10 > 62/10`.
    have hdisj_contra : ∀ {a₁ b₁ a₂ b₂ : Fin 4},
        a₁ ≠ b₁ → a₂ ≠ b₂ → a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ →
        (37 / 10 : ℝ) < l a₁ + l b₁ → (37 / 10 : ℝ) < l a₂ + l b₂ → False := by
      intro a₁ b₁ a₂ b₂ h1 h2 h3 h4 h5 h6 hs1 hs2
      have hsum : ∑ i : Fin 4, l i = l a₁ + l b₁ + l a₂ + l b₂ := by
        let S : Finset (Fin 4) := {a₁, b₁, a₂, b₂}
        have ha1 : a₁ ∉ ({b₁, a₂, b₂} : Finset (Fin 4)) := by simp [h1, h3, h4]
        have hb1 : b₁ ∉ ({a₂, b₂} : Finset (Fin 4)) := by simp [h5, h6]
        have hScard : S.card = 4 := by
          rw [show S = insert a₁ (insert b₁ {a₂, b₂}) from rfl,
            Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem hb1, Finset.card_pair h2]
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hScard]; decide)
        rw [← hSuniv, show S = insert a₁ (insert b₁ {a₂, b₂}) from rfl,
          Finset.sum_insert ha1, Finset.sum_insert hb1, Finset.sum_pair h2]; ring
      linarith only [hsum, hs1, hs2, hperim_lt]
    -- Helper: two pairs sharing a single edge `e₀` with distinct opposite edges `e₁ ≠ e₂`
    -- give `l e₀ + l e₁ > 37/10`, `l e₂ > 17/10`, plus the 4th edge `≥ 1`, so `Perim > 64/10 > 62/10`.
    have hshare_contra : ∀ {e₀ e₁ e₂ : Fin 4},
        e₀ ≠ e₁ → e₀ ≠ e₂ → e₁ ≠ e₂ →
        (37 / 10 : ℝ) < l e₀ + l e₁ → (37 / 10 : ℝ) < l e₀ + l e₂ → False := by
      intro e₀ e₁ e₂ h01 h02 h12 hs1 hs2
      have hl_e2 : (17 / 10 : ℝ) < l e₂ := by linarith only [hs2, hl2 e₀]
      let S : Finset (Fin 4) := {e₀, e₁, e₂}
      have h0not : e₀ ∉ ({e₁, e₂} : Finset (Fin 4)) := by simp [h01, h02]
      have hScard : S.card = 3 := by
        rw [show S = insert e₀ {e₁, e₂} from rfl, Finset.card_insert_of_notMem h0not, Finset.card_pair h12]
      have hSsum : ∑ i ∈ S, l i = l e₀ + l e₁ + l e₂ := by
        rw [show S = insert e₀ {e₁, e₂} from rfl, Finset.sum_insert h0not, Finset.sum_pair h12]; ring
      have hsplit : ∑ i : Fin 4, l i = (∑ i ∈ S, l i) + ∑ i ∈ Finset.univ \ S, l i := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      have hrcard : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
      have hrest : (1 : ℝ) ≤ ∑ i ∈ Finset.univ \ S, l i := by
        calc (1 : ℝ) = ((Finset.univ \ S).card : ℝ) * 1 := by rw [hrcard]; norm_num
          _ = ∑ _i ∈ Finset.univ \ S, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Finset.univ \ S, l i := Finset.sum_le_sum (fun i _ => hl1 i)
      linarith only [hsplit, hSsum, hs1, hl_e2, hrest, hperim_lt]
    -- Helper: ANY two `RayPair`s whose unordered edge sets differ yield `False`!
    have hpair_eq_or_false : ∀ {q₁ q₂ q₃ q₄ : Plane} (R₁ : RayPair P D q₁ q₂) (R₂ : RayPair P D q₃ q₄),
        (R₂.iX = R₁.iX ∧ R₂.iY = R₁.iY) ∨ (R₂.iX = R₁.iY ∧ R₂.iY = R₁.iX) := by
      intro q₁ q₂ q₃ q₄ R₁ R₂
      have hs1 := (hR_sum R₁).2.2
      have hs2 := (hR_sum R₂).2.2
      by_cases h1 : R₂.iX = R₁.iX
      · by_cases h2 : R₂.iY = R₁.iY
        · exact Or.inl ⟨h1, h2⟩
        · exfalso; exact hshare_contra R₁.hne (h1 ▸ R₂.hne) (Ne.symm h2) hs1 (h1 ▸ hs2)
      · by_cases h2 : R₂.iX = R₁.iY
        · by_cases h3 : R₂.iY = R₁.iX
          · exact Or.inr ⟨h2, h3⟩
          · exfalso; exact hshare_contra R₁.hne.symm (h2 ▸ R₂.hne) (Ne.symm h3) (by linarith) (h2 ▸ hs2)
        · by_cases h3 : R₂.iY = R₁.iX
          · exfalso; exact hshare_contra R₁.hne (h3 ▸ R₂.hne.symm) (Ne.symm h2) hs1 (by rw [← h3]; linarith)
          · by_cases h4 : R₂.iY = R₁.iY
            · exfalso; exact hshare_contra R₁.hne.symm (h4 ▸ R₂.hne.symm) (Ne.symm h1) (by linarith) (by rw [← h4]; linarith)
            · exfalso; exact hdisj_contra R₁.hne R₂.hne (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) hs1 hs2
    -- Pick a reference `RayPair` for `(p₁, p₂)` to fix the common edge `e₀ := R₀.iX`.
    obtain ⟨R₀⟩ := hmk p₁ (by simp) p₂ (by simp) hp12
    let e₀ := R₀.iX
    let H : Plane → ℝ := fun q => det2 (P.v (cyclicNext (by omega) e₀) - P.v e₀) (q - P.v e₀)
    -- Order `{p₁, p₂, p₃}` as `q₁, q₂, q₃` with `H q₁ ≤ H q₂ ≤ H q₃`.
    have hex_ord : ∃ q₁ q₂ q₃ : Plane,
        q₁ ∈ ({p₁, p₂, p₃} : Finset Plane) ∧ q₂ ∈ ({p₁, p₂, p₃} : Finset Plane) ∧
        q₃ ∈ ({p₁, p₂, p₃} : Finset Plane) ∧
        q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧ H q₁ ≤ H q₂ ∧ H q₂ ≤ H q₃ := by
      rcases le_total (H p₁) (H p₂) with h12 | h21
      · rcases le_total (H p₂) (H p₃) with h23 | h32
        · exact ⟨p₁, p₂, p₃, by simp, by simp, by simp, hp12, hp13, hp23, h12, h23⟩
        · rcases le_total (H p₁) (H p₃) with h13 | h31
          · exact ⟨p₁, p₃, p₂, by simp, by simp, by simp, hp13, hp12, hp23.symm, h13, h32⟩
          · exact ⟨p₃, p₁, p₂, by simp, by simp, by simp, hp13.symm, hp23.symm, hp12, h31, h12⟩
      · rcases le_total (H p₁) (H p₃) with h13 | h31
        · exact ⟨p₂, p₁, p₃, by simp, by simp, by simp, hp12.symm, hp23, hp13, h21, h13⟩
        · rcases le_total (H p₂) (H p₃) with h23 | h32
          · exact ⟨p₂, p₃, p₁, by simp, by simp, by simp, hp23, hp12.symm, hp13.symm, h23, h31⟩
          · exact ⟨p₃, p₂, p₁, by simp, by simp, by simp, hp23.symm, hp13.symm, hp12.symm, h32, h21⟩
    obtain ⟨q₁, q₂, q₃, hq1m, hq2m, hq3m, hq12, hq13, hq23, hH12, hH23⟩ := hex_ord
    obtain ⟨R₁₃⟩ := hmk q₁ hq1m q₃ hq3m hq13
    obtain ⟨R₂₃⟩ := hmk q₂ hq2m q₃ hq3m hq23
    -- Because `H q₁ ≤ H q₃` and `H q₂ ≤ H q₃`, neither `R₁₃.iY` nor `R₂₃.iY` can be `e₀`;
    -- so BOTH `R₁₃` and `R₂₃` hit `e₀` at their `iX` endpoints `q₁` and `q₂`!
    have hhit_e0 : ∀ {qa qb : Plane} (R : RayPair P D qa qb), H qa ≤ H qb → R.iX = e₀ := by
      intro qa qb R hHab
      have hdet_nn : 0 ≤ det2 (P.v (cyclicNext (by omega) e₀) - P.v e₀) (qb - qa) := by
        have hre : qb - qa = (qb - P.v e₀) - (qa - P.v e₀) := by abel
        rw [hre, det2_sub_right]
        dsimp [H] at hHab; linarith
      have hneY : R.iY ≠ e₀ := by
        intro hY
        have hlt := R.hdetY
        have hveq : P.v (cyclicNext (by omega : 0 < 4) R.iY) - P.v R.iY =
            P.v (cyclicNext (by omega : 0 < 4) e₀) - P.v e₀ := by
          rw [congrArg (fun j : Fin 4 => P.v (cyclicNext (by omega : 0 < 4) j)) hY,
            congrArg P.v hY]
        rw [hveq] at hlt; linarith
      rcases hpair_eq_or_false R₀ R with ⟨hX, _⟩ | ⟨_, hY⟩
      · exact hX
      · exact (hneY hY).elim
    have hX13 : R₁₃.iX = e₀ := hhit_e0 R₁₃ (le_trans hH12 hH23)
    have hX23 : R₂₃.iX = e₀ := hhit_e0 R₂₃ hH23
    have ha1_le : R₁₃.a ≤ 1 / 2 := (hR_sum R₁₃).1
    have ha2_le : R₂₃.a ≤ 1 / 2 := (hR_sum R₂₃).1
    have hdist1 : dist ((1 - R₁₃.sX) • P.v e₀ + R₁₃.sX • P.v (cyclicNext (by omega) e₀)) q₁ ≤ R₁₃.a := by
      have h := R₁₃.hdistX (by linarith only [ha1_le])
      have hv1 : P.v R₁₃.iX = P.v e₀ := congrArg P.v hX13
      have hv2 : P.v (cyclicNext (by omega : 0 < 4) R₁₃.iX) = P.v (cyclicNext (by omega : 0 < 4) e₀) :=
        congrArg (fun j : Fin 4 => P.v (cyclicNext (by omega : 0 < 4) j)) hX13
      rw [hv1, hv2] at h; exact h.le
    have hdist2 : dist ((1 - R₂₃.sX) • P.v e₀ + R₂₃.sX • P.v (cyclicNext (by omega) e₀)) q₂ ≤ R₂₃.a := by
      have h := R₂₃.hdistX (by linarith only [ha2_le])
      have hv1 : P.v R₂₃.iX = P.v e₀ := congrArg P.v hX23
      have hv2 : P.v (cyclicNext (by omega : 0 < 4) R₂₃.iX) = P.v (cyclicNext (by omega : 0 < 4) e₀) :=
        congrArg (fun j : Fin 4 => P.v (cyclicNext (by omega : 0 < 4) j)) hX23
      rw [hv1, hv2] at h; exact h.le
    have h2pts := edge_two_points_lb
      (fun h => (cyclicNext_ne_self (by omega) e₀).symm (P.v_inj h))
      R₁₃.hsX R₂₃.hsX
      (P.support_nonneg e₀ q₁ (hp_hull q₁ hq1m)) (P.support_nonneg e₀ q₂ (hp_hull q₂ hq2m))
      (hsep (Finset.mem_sdiff.1 (hp_s q₁ hq1m)).1 (Finset.mem_sdiff.1 (hp_s q₂ hq2m)).1 hq12)
      (hp_sep q₁ hq1m _ (P.v_mem e₀)) (hp_sep q₁ hq1m _ (P.v_mem _))
      (hp_sep q₂ hq2m _ (P.v_mem e₀)) (hp_sep q₂ hq2m _ (P.v_mem _))
      R₁₃.ha.1 (by linarith only [ha1_le]) R₂₃.ha.1 (by linarith only [ha2_le])
      hdist1 hdist2
    have hsr : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (8 / 10 : ℝ) < Real.sqrt (1 - x ^ 2) := by
      intro x hx0 hx5
      have hsq := Real.sq_sqrt (by nlinarith only [hx0, hx5] : 0 ≤ 1 - x ^ 2)
      nlinarith only [hsq, Real.sqrt_nonneg (1 - x ^ 2), hx0, hx5]
    have hs1 := hsr R₁₃.a R₁₃.ha.1 ha1_le
    have hs2 := hsr R₂₃.a R₂₃.ha.1 ha2_le
    have hs3 := hsr (max R₁₃.a R₂₃.a) (le_trans R₁₃.ha.1 (le_max_left _ _)) (max_le ha1_le ha2_le)
    have hl_e0 : l e₀ ≤ 2 := hl2 e₀
    dsimp [l] at hl_e0
    linarith only [h2pts, hs1, hs2, hs3, hl_e0]
  -- Step 5: Therefore `E.card = 6` and `A \ E = {p₀}`!
  have hE_le7 : E.card ≤ 7 := by
    calc E.card ≤ A.card := Finset.card_le_card (extremePts_subset A)
      _ = 7 := hA.1
  have hE6 : E.card = 6 := by omega
  have hcard_sdiff : (A \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset (extremePts_subset A), hA.1, hE6]
  obtain ⟨p₀, hsdiff_eq⟩ := Finset.card_eq_one.1 hcard_sdiff
  have hp₀s : p₀ ∈ A \ E := by rw [hsdiff_eq]; simp
  have hp₀A : p₀ ∈ A := (Finset.mem_sdiff.1 hp₀s).1
  have hp₀E : p₀ ∉ E := (Finset.mem_sdiff.1 hp₀s).2
  have hp₀_hull : p₀ ∈ convexHull ℝ (E : Set Plane) := by
    rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hp₀A)
  have hsep0 : ∀ w ∈ E, 1 ≤ dist p₀ w := fun w hw =>
    hsep hp₀A (extremePts_subset A hw) (fun h => hp₀E (h ▸ hw))
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hrt3_sq, Real.sqrt_nonneg 3]
  have hr_le_rt3 : ∀ w ∈ E, dist p₀ w ≤ Real.sqrt 3 := fun w hw => by
    have h1 := dist_sq_le_diam_sq_sub_one hp₀_hull hw hsep0 hdiamE
    rw [dist_comm] at h1
    nlinarith only [h1, hD_sq_le, hrt3_sq, dist_nonneg (x := p₀) (y := w), Real.sqrt_nonneg 3]
  -- Radially order `E` around `p₀`.
  obtain ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_wrap, hpolar⟩ :=
    exists_radialOrder (by omega : 2 ≤ 6) hE6 (hA.2.mono (Finset.coe_subset.2 (extremePts_subset A)))
      hsep0 (fun w hw => lt_of_le_of_lt (hr_le_rt3 w hw) hrt3_lt2)
  let r : Fin 6 → ℝ := fun i => dist p₀ (v i)
  have hr_ge1 : ∀ i : Fin 6, 1 ≤ r i := fun i => hsep0 (v i) (hv_mem i)
  have hr_le3 : ∀ i : Fin 6, r i ≤ Real.sqrt 3 := fun i => hr_le_rt3 (v i) (hv_mem i)
  let Δ : Fin 6 → ℝ := fun i => φ i.succ - φ i.castSucc
  have hΔ_pos : ∀ i : Fin 6, 0 < Δ i := fun i => sub_pos.2 (hφ_strict Fin.castSucc_lt_succ)
  have hΔ_le_pi : ∀ i : Fin 6, Δ i ≤ Real.pi :=
    radialOrder_gap_le_pi (by omega) hp₀_hull hv_mem hv_inj hv_surj hφ_strict hφ_wrap hpolar
      (fun i => lt_of_lt_of_le zero_lt_one (hr_ge1 i))
  have hΔ_sum : ∑ i : Fin 6, Δ i = 2 * Real.pi := by
    rw [Fin.sum_univ_six]
    change (φ 1 - φ 0) + (φ 2 - φ 1) + (φ 3 - φ 2) + (φ 4 - φ 3) + (φ 5 - φ 4) +
      (φ (Fin.last 6) - φ 5) = 2 * Real.pi
    rw [hφ_wrap]; ring
  have hcos_step1 : ∀ i : Fin 6,
      Real.cos (Δ i) = Real.cos (φ (cyclicNext (by omega) i).castSucc - φ i.castSucc) := by
    intro i; dsimp [Δ]
    by_cases hi : i.1 + 1 < 6
    · have hj : (cyclicNext (by omega) i).castSucc = i.succ :=
        Fin.ext (by simp [cyclicNext, Nat.mod_eq_of_lt hi])
      rw [hj]
    · have hi5 : i.1 = 5 := by omega
      have hj0 : (cyclicNext (by omega) i).castSucc = 0 := Fin.ext (by simp [cyclicNext, hi5])
      have hlast : i.succ = Fin.last 6 := Fin.ext (by simp [hi5])
      rw [hj0, hlast, hφ_wrap,
        show φ 0 + 2 * Real.pi - φ i.castSucc = (φ 0 - φ i.castSucc) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  -- Pick `i₀ : Fin 6` maximizing `r i`.
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  set r₀ := r i₀
  have hr₀_ge1 : 1 ≤ r₀ := hr_ge1 i₀
  have hr₀_le3 : r₀ ≤ Real.sqrt 3 := hr_le3 i₀
  have hr_le_r₀ : ∀ i : Fin 6, r i ≤ r₀ := fun i => hi₀_max i (Finset.mem_univ i)
  -- Step 6: Rule out `r₀ = √3` via `arcsin (sin (φ k - φ i₀))` + `r3_quadrant_contradiction`.
  have hr₀_lt_rt3 : r₀ < Real.sqrt 3 := by
    refine lt_of_le_of_ne hr₀_le3 ?_
    intro hr₀_eq
    have hr₀_sq : r₀ ^ 2 = 3 := by rw [hr₀_eq, hrt3_sq]
    let e₀ : Plane := uVec (φ i₀.castSucc)
    let t₀ : Plane := tVec (φ i₀.castSucc)
    have hvi₀ : v i₀ - p₀ = r₀ • e₀ := hpolar i₀
    -- Every vertex has `cos (φ k - φ i₀) ≥ 0` (closed right half-plane relative to `e₀`).
    have hcos_nn : ∀ k : Fin 6, 0 ≤ Real.cos (φ k.castSucc - φ i₀.castSucc) := by
      intro k
      have hdsq := dist_sq_polar (hpolar i₀) (hpolar k)
      have hdk : dist (v i₀) (v k) ^ 2 ≤ 4 := by
        have := (hdiamE (v i₀) (hv_mem i₀) (v k) (hv_mem k)).trans hD_le
        nlinarith only [this, dist_nonneg (x := v i₀) (y := v k)]
      have hrk1 : 1 ≤ r k ^ 2 := by have := hr_ge1 k; nlinarith only [this]
      have hprod_pos : 0 < r₀ * r k := by nlinarith only [hr₀_ge1, hr_ge1 k]
      dsimp [r, r₀] at hprod_pos hrk1 hr₀_sq
      nlinarith only [hdsq, hdk, hrk1, hr₀_sq, hprod_pos]
    have hinner_e : ∀ k : Fin 6, inner ℝ e₀ (v k - p₀) = r k * Real.cos (φ k.castSucc - φ i₀.castSucc) := by
      intro k; rw [hpolar k, real_inner_smul_right, inner_uVec]
    have hinner_t : ∀ k : Fin 6, inner ℝ t₀ (v k - p₀) = r k * Real.sin (φ k.castSucc - φ i₀.castSucc) := by
      intro k
      rw [hpolar k, real_inner_smul_right, inner_plane_eq]
      simp only [t₀, tVec, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sin_sub]; dsimp [r]; ring
    -- Convex combination `p₀ = ∑ lam_w • w` gives two perpendicular vertices at `±π/2` with `r = 1`.
    obtain ⟨lam, hlam0, hlam1, hlamp⟩ := mem_convexHull_finset_iff.1 hp₀_hull
    let μ : Fin 6 → ℝ := fun k => lam (v k)
    have hμ0 : ∀ k : Fin 6, 0 ≤ μ k := fun k => hlam0 (v k) (hv_mem k)
    have hμ1 : ∑ k : Fin 6, μ k = 1 := by
      have hbij : ∑ k : Fin 6, μ k = ∑ w ∈ E, lam w :=
        Finset.sum_nbij v (fun k _ => hv_mem k) (fun a _ b _ h => hv_inj h)
          (fun w hw => by obtain ⟨k, rfl⟩ := hv_surj w hw; exact ⟨k, Finset.mem_univ k, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, hlam1]
    have hμ_vec : ∑ k : Fin 6, μ k • (v k - p₀) = 0 := by
      have hbij : ∑ k : Fin 6, μ k • (v k - p₀) = ∑ w ∈ E, lam w • (w - p₀) :=
        Finset.sum_nbij v (fun k _ => hv_mem k) (fun a _ b _ h => hv_inj h)
          (fun w hw => by obtain ⟨k, rfl⟩ := hv_surj w hw; exact ⟨k, Finset.mem_univ k, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      simp only [smul_sub, Finset.sum_sub_distrib, hlamp, ← Finset.sum_smul, hlam1, one_smul, sub_self]
    have hsum_e : ∑ k : Fin 6, μ k * inner ℝ e₀ (v k - p₀) = 0 := by
      have h2 : inner ℝ e₀ (∑ k : Fin 6, μ k • (v k - p₀)) = 0 := by rw [hμ_vec, inner_zero_right]
      rw [inner_sum] at h2; simpa [real_inner_smul_right] using h2
    have hsum_t : ∑ k : Fin 6, μ k * inner ℝ t₀ (v k - p₀) = 0 := by
      have h2 : inner ℝ t₀ (∑ k : Fin 6, μ k • (v k - p₀)) = 0 := by rw [hμ_vec, inner_zero_right]
      rw [inner_sum] at h2; simpa [real_inner_smul_right] using h2
    have hterm_e : ∀ k : Fin 6, μ k * inner ℝ e₀ (v k - p₀) = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hμ0 j)
        (by rw [hinner_e j]; exact mul_nonneg (by linarith [hr_ge1 j]) (hcos_nn j)))).1 hsum_e k (Finset.mem_univ k)
    have hperp_info : ∀ k : Fin 6, 0 < μ k →
        Real.cos (φ k.castSucc - φ i₀.castSucc) = 0 ∧ r k = 1 ∧
        (Real.sin (φ k.castSucc - φ i₀.castSucc) = 1 ∨ Real.sin (φ k.castSucc - φ i₀.castSucc) = -1) := by
      intro k hμk
      have h0 : inner ℝ e₀ (v k - p₀) = 0 := (mul_eq_zero.1 (hterm_e k)).resolve_left hμk.ne'
      rw [hinner_e k] at h0
      have hc0 : Real.cos (φ k.castSucc - φ i₀.castSucc) = 0 :=
        (mul_eq_zero.1 h0).resolve_left (by linarith [hr_ge1 k])
      have hrk1 : r k = 1 := by
        have hdsq := dist_sq_polar (hpolar i₀) (hpolar k)
        rw [hc0, mul_zero, sub_zero] at hdsq
        have hdk : dist (v i₀) (v k) ^ 2 ≤ 4 := by
          have := (hdiamE (v i₀) (hv_mem i₀) (v k) (hv_mem k)).trans hD_le
          nlinarith only [this, dist_nonneg (x := v i₀) (y := v k)]
        dsimp [r, r₀] at hr₀_sq ⊢
        nlinarith only [hdsq, hdk, hr₀_sq, hr_ge1 k]
      have hsin_sq : Real.sin (φ k.castSucc - φ i₀.castSucc) ^ 2 = 1 ^ 2 := by
        have h := Real.sin_sq_add_cos_sq (φ k.castSucc - φ i₀.castSucc)
        rw [hc0] at h; linarith
      exact ⟨hc0, hrk1, sq_eq_sq_iff_eq_or_eq_neg.1 hsin_sq⟩
    have hex_pos : ∃ i₁ : Fin 6, 0 < μ i₁ ∧ Real.sin (φ i₁.castSucc - φ i₀.castSucc) = 1 := by
      by_contra hall; push Not at hall
      have hex_μ : ∃ k : Fin 6, 0 < μ k := by
        by_contra h0; push Not at h0
        have : ∑ k : Fin 6, μ k = 0 := Finset.sum_eq_zero (fun k _ => le_antisymm (h0 k) (hμ0 k))
        linarith
      obtain ⟨k₀, hk₀⟩ := hex_μ
      have hneg_all : ∀ k : Fin 6, 0 < μ k → inner ℝ t₀ (v k - p₀) = -1 := by
        intro k hμk
        obtain ⟨_, hr1, hs1 | hsm1⟩ := hperp_info k hμk
        · exact (hall k hμk hs1).elim
        · rw [hinner_t k, hr1, hsm1]; ring
      have hstrict : ∑ k : Fin 6, μ k * inner ℝ t₀ (v k - p₀) < ∑ _k : Fin 6, (0 : ℝ) := by
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, by rw [hneg_all k₀ hk₀]; linarith⟩
        by_cases h : 0 < μ k
        · rw [hneg_all k h]; linarith
        · rw [le_antisymm (le_of_not_gt h) (hμ0 k), zero_mul]
      simp only [Finset.sum_const_zero] at hstrict; linarith
    have hex_neg : ∃ i₂ : Fin 6, 0 < μ i₂ ∧ Real.sin (φ i₂.castSucc - φ i₀.castSucc) = -1 := by
      by_contra hall; push Not at hall
      obtain ⟨i₁, hi₁, hsin₁⟩ := hex_pos
      have hpos_all : ∀ k : Fin 6, 0 < μ k → inner ℝ t₀ (v k - p₀) = 1 := by
        intro k hμk
        obtain ⟨_, hr1, hs1 | hsm1⟩ := hperp_info k hμk
        · rw [hinner_t k, hr1, hs1]; ring
        · exact (hall k hμk hsm1).elim
      have hstrict : ∑ _k : Fin 6, (0 : ℝ) < ∑ k : Fin 6, μ k * inner ℝ t₀ (v k - p₀) := by
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i₁, Finset.mem_univ i₁, by rw [hpos_all i₁ hi₁]; linarith⟩
        by_cases h : 0 < μ k
        · rw [hpos_all k h]; linarith
        · rw [le_antisymm (le_of_not_gt h) (hμ0 k), zero_mul]
      simp only [Finset.sum_const_zero] at hstrict; linarith
    obtain ⟨i₁, hμ₁, hsin₁⟩ := hex_pos
    obtain ⟨i₂, hμ₂, hsin₂⟩ := hex_neg
    have hr₁_eq : r i₁ = 1 := (hperp_info i₁ hμ₁).2.1
    have hr₂_eq : r i₂ = 1 := (hperp_info i₂ hμ₂).2.1
    -- Define wraparound-free signed angle `α k := arcsin (sin (φ k - φ i₀)) ∈ [-π/2, π/2]`.
    let α : Fin 6 → ℝ := fun k => Real.arcsin (Real.sin (φ k.castSucc - φ i₀.castSucc))
    have hα_sin : ∀ k : Fin 6, Real.sin (α k) = Real.sin (φ k.castSucc - φ i₀.castSucc) := fun k =>
      Real.sin_arcsin (Real.neg_one_le_sin _) (Real.sin_le_one _)
    have hα_cos : ∀ k : Fin 6, Real.cos (α k) = Real.cos (φ k.castSucc - φ i₀.castSucc) := fun k => by
      have hsq1 := Real.sin_sq_add_cos_sq (α k)
      have hsq2 := Real.sin_sq_add_cos_sq (φ k.castSucc - φ i₀.castSucc)
      rw [hα_sin k] at hsq1
      have hnn1 : 0 ≤ Real.cos (α k) := Real.cos_arcsin_nonneg _
      have hnn2 : 0 ≤ Real.cos (φ k.castSucc - φ i₀.castSucc) := hcos_nn k
      nlinarith only [hsq1, hsq2, hnn1, hnn2]
    have hα_cos_diff : ∀ j k : Fin 6,
        Real.cos (α k - α j) = Real.cos (φ k.castSucc - φ j.castSucc) := fun j k => by
      rw [Real.cos_sub, hα_cos k, hα_cos j, hα_sin k, hα_sin j, ← Real.cos_sub]
      congr 1; ring
    have hα_i0 : α i₀ = 0 := by simp [α]
    have hα_i1 : α i₁ = Real.pi / 2 := by dsimp [α]; rw [hsin₁, Real.arcsin_one]
    have hα_i2 : α i₂ = -(Real.pi / 2) := by dsimp [α]; rw [hsin₂, Real.arcsin_neg_one]
    have hα_range : ∀ k : Fin 6, -(Real.pi / 2) ≤ α k ∧ α k ≤ Real.pi / 2 := fun k =>
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hα_inj : Function.Injective α := by
      intro j k hjk
      by_contra hne
      have hdsq := dist_sq_polar (hpolar j) (hpolar k)
      rw [← hα_cos_diff j k, hjk, sub_self, Real.cos_zero] at hdsq
      have hd1 : 1 ≤ dist (v j) (v k) ^ 2 := by
        have := hsep (extremePts_subset A (hv_mem j)) (extremePts_subset A (hv_mem k))
          (fun h => hne (hv_inj h))
        nlinarith only [this]
      have hrj := hr_ge1 j; have hrk := hr_ge1 k
      have hrj3 := hr_le3 j; have hrk3 := hr_le3 k
      dsimp [r] at hrj hrk hrj3 hrk3
      have hdiff_lt1 : (dist p₀ (v j) - dist p₀ (v k)) ^ 2 < 1 := by
        nlinarith only [hrj, hrk, hrj3, hrk3, hrt3_lt2]
      nlinarith only [hdsq, hd1, hdiff_lt1]
    -- The 3 indices in `S := univ \ {i₀, i₁, i₂}` split into `α > 0` and `α < 0`; one side has `≥ 2`!
    let T : Finset (Fin 6) := {i₀, i₁, i₂}
    have hi01 : i₀ ≠ i₁ := fun h => by have := hα_i0.symm.trans (congrArg α h |>.trans hα_i1); linarith [Real.pi_pos]
    have hi02 : i₀ ≠ i₂ := fun h => by have := hα_i0.symm.trans (congrArg α h |>.trans hα_i2); linarith [Real.pi_pos]
    have hi12 : i₁ ≠ i₂ := fun h => by have := hα_i1.symm.trans (congrArg α h |>.trans hα_i2); linarith [Real.pi_pos]
    have hTcard : T.card = 3 := by
      rw [show T = insert i₀ {i₁, i₂} from rfl,
        Finset.card_insert_of_notMem (by simp [hi01, hi02]), Finset.card_pair hi12]
    let S : Finset (Fin 6) := Finset.univ \ T
    have hScard : S.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
    let Spos := S.filter (fun k => 0 < α k)
    let Sneg := S.filter (fun k => α k < 0)
    have hS_split : Spos.card + Sneg.card = 3 := by
      have hunion : Spos ∪ Sneg = S := by
        ext k; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        · intro hk
          have hne0 : k ≠ i₀ := fun h => (Finset.mem_sdiff.1 hk).2 (by simp [T, h])
          have hαne0 : α k ≠ 0 := fun h => hne0 (hα_inj (h.trans hα_i0.symm))
          rcases lt_or_gt_of_ne hαne0 with hlt | hgt
          · exact Or.inr ⟨hk, hlt⟩
          · exact Or.inl ⟨hk, hgt⟩
      have hdisj : Disjoint Spos Sneg :=
        Finset.disjoint_filter.2 (fun _ _ h1 h2 => by linarith)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
    -- Helper: distance inequalities in terms of `α`.
    have hdist_ge1_α : ∀ j k : Fin 6, j ≠ k →
        1 ≤ r j ^ 2 + r k ^ 2 - 2 * r j * r k * Real.cos (α k - α j) := by
      intro j k hjk
      have hdsq := dist_sq_polar (hpolar j) (hpolar k)
      rw [← hα_cos_diff j k] at hdsq
      have hd1 : 1 ≤ dist (v j) (v k) ^ 2 := by
        have := hsep (extremePts_subset A (hv_mem j)) (extremePts_subset A (hv_mem k))
          (fun h => hjk (hv_inj h))
        nlinarith only [this]
      dsimp [r]; linarith only [hdsq, hd1]
    have hdist_le4_α : ∀ j k : Fin 6,
        r j ^ 2 + r k ^ 2 - 2 * r j * r k * Real.cos (α k - α j) ≤ 4 := by
      intro j k
      have hdsq := dist_sq_polar (hpolar j) (hpolar k)
      rw [← hα_cos_diff j k] at hdsq
      have hdk : dist (v j) (v k) ^ 2 ≤ 4 := by
        have := (hdiamE (v j) (hv_mem j) (v k) (hv_mem k)).trans hD_le
        nlinarith only [this, dist_nonneg (x := v j) (y := v k)]
      dsimp [r]; linarith only [hdsq, hdk]
    by_cases hpos2 : 2 ≤ Spos.card
    · obtain ⟨P2, hP2sub, hP2card⟩ := Finset.exists_subset_card_eq hpos2
      obtain ⟨a, b, hab, hP2eq⟩ := Finset.card_eq_two.1 hP2card
      have haS : a ∈ Spos := hP2sub (by rw [hP2eq]; simp)
      have hbS : b ∈ Spos := hP2sub (by rw [hP2eq]; simp)
      -- WLOG `α a < α b`
      have hord : ∃ k₁ k₂ : Fin 6, k₁ ∈ Spos ∧ k₂ ∈ Spos ∧ k₁ ≠ k₂ ∧ α k₁ < α k₂ := by
        rcases lt_or_gt_of_ne (fun h => hab (hα_inj h)) with hlt | hgt
        · exact ⟨a, b, haS, hbS, hab, hlt⟩
        · exact ⟨b, a, hbS, haS, hab.symm, hgt⟩
      obtain ⟨k₁, k₂, hk1, hk2, hk12, hα12⟩ := hord
      have hk1_gt0 : 0 < α k₁ := (Finset.mem_filter.1 hk1).2
      have hk2_ne1 : k₂ ≠ i₁ := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk2).1).2 (by simp [T, h])
      have hk1_ne0 : k₁ ≠ i₀ := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk1).1).2 (by simp [T, h])
      have hα2_lt : α k₂ < Real.pi / 2 :=
        lt_of_le_of_ne (hα_range k₂).2 (fun h => hk2_ne1 (hα_inj (h.trans hα_i1.symm)))
      have h01 := hdist_ge1_α i₀ k₁ hk1_ne0.symm
      rw [hα_i0, sub_zero, show r i₀ = Real.sqrt 3 from hr₀_eq, hrt3_sq] at h01
      have h12 := hdist_ge1_α k₁ k₂ hk12
      have h2pos := hdist_ge1_α k₂ i₁ hk2_ne1
      rw [hα_i1, hr₁_eq, one_pow, mul_one] at h2pos
      have h2neg := hdist_le4_α i₂ k₂
      rw [hα_i2, sub_neg_eq_add, hr₂_eq] at h2neg
      exact r3_quadrant_contradiction hk1_gt0 hα12 hα2_lt (hr_ge1 k₁) (hr_le3 k₁)
        (hr_ge1 k₂) (hr_le3 k₂) h01 h12 h2pos (by linarith only [h2neg])
    · have hneg2 : 2 ≤ Sneg.card := by omega
      obtain ⟨P2, hP2sub, hP2card⟩ := Finset.exists_subset_card_eq hneg2
      obtain ⟨a, b, hab, hP2eq⟩ := Finset.card_eq_two.1 hP2card
      have haS : a ∈ Sneg := hP2sub (by rw [hP2eq]; simp)
      have hbS : b ∈ Sneg := hP2sub (by rw [hP2eq]; simp)
      have hord : ∃ k₁ k₂ : Fin 6, k₁ ∈ Sneg ∧ k₂ ∈ Sneg ∧ k₁ ≠ k₂ ∧ -α k₁ < -α k₂ := by
        rcases lt_or_gt_of_ne (fun h => hab (hα_inj (neg_inj.1 h))) with hlt | hgt
        · exact ⟨a, b, haS, hbS, hab, hlt⟩
        · exact ⟨b, a, hbS, haS, hab.symm, hgt⟩
      obtain ⟨k₁, k₂, hk1, hk2, hk12, hα12⟩ := hord
      have hk1_gt0 : 0 < -α k₁ := neg_pos.2 (Finset.mem_filter.1 hk1).2
      have hk2_ne2 : k₂ ≠ i₂ := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk2).1).2 (by simp [T, h])
      have hk1_ne0 : k₁ ≠ i₀ := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hk1).1).2 (by simp [T, h])
      have hα2_lt : -α k₂ < Real.pi / 2 :=
        lt_of_le_of_ne (by linarith [(hα_range k₂).1])
          (fun h => hk2_ne2 (hα_inj (by linarith [hα_i2])))
      have h01 := hdist_ge1_α i₀ k₁ hk1_ne0.symm
      rw [hα_i0, sub_zero, ← Real.cos_neg (α k₁), show r i₀ = Real.sqrt 3 from hr₀_eq, hrt3_sq] at h01
      have h12 := hdist_ge1_α k₁ k₂ hk12
      rw [← Real.cos_neg (α k₂ - α k₁), show -(α k₂ - α k₁) = (-α k₂) - (-α k₁) by ring] at h12
      have h2pos := hdist_ge1_α k₂ i₂ hk2_ne2
      rw [hα_i2, ← Real.cos_neg, show -(-(Real.pi / 2) - α k₂) = Real.pi / 2 - (-α k₂) by ring,
        hr₂_eq, one_pow, mul_one] at h2pos
      have h2neg := hdist_le4_α i₁ k₂
      rw [hα_i1, ← Real.cos_neg, show -(α k₂ - Real.pi / 2) = (-α k₂) + Real.pi / 2 by ring,
        hr₁_eq] at h2neg
      exact r3_quadrant_contradiction hk1_gt0 hα12 hα2_lt (hr_ge1 k₁) (hr_le3 k₁)
        (hr_ge1 k₂) (hr_le3 k₂) h01 h12 h2pos (by linarith only [h2neg])
  -- Step 7: Rule out `1 < r₀ < √3` via the opposite vertex `j₀ = i₀ + 3` and `cheb3_lt_ca`.
  have hr₀_eq1 : r₀ = 1 := by
    refine le_antisymm ?_ hr₀_ge1
    by_contra hgt; push Not at hgt
    set c := max (r₀ / 2) (1 - 1 / (2 * r₀ ^ 2))
    have hc_gt : 1 / 2 < c := lt_of_lt_of_le (by linarith only [hgt]) (le_max_left _ _)
    have hc_lt : c < Real.sqrt 3 / 2 := by
      refine max_lt (by linarith only [hr₀_lt_rt3]) ?_
      have hr0_pos : 0 < r₀ := by linarith only [hgt]
      have hr2_lt3 : r₀ ^ 2 < 3 := by nlinarith only [hgt, hr₀_lt_rt3, hrt3_sq, Real.sqrt_nonneg 3]
      have hr2_pos : 0 < r₀ ^ 2 := by positivity
      have h1 : 1 / 6 < 1 / (2 * r₀ ^ 2) := by
        have hmul : (1 / (2 * r₀ ^ 2)) * (2 * r₀ ^ 2) = 1 := by field_simp [hr2_pos.ne']
        nlinarith only [hmul, hr2_lt3, hr2_pos]
      have h56 : (5 / 6 : ℝ) < Real.sqrt 3 / 2 := by nlinarith only [hrt3_sq, Real.sqrt_nonneg 3]
      linarith only [h1, h56]
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [hc_gt], by linarith only [hc_lt, hrt3_lt2]⟩
    set g := Real.arccos c
    have hcos_g : Real.cos g = c := Real.cos_arccos hc_mem.1 hc_mem.2
    have hg_bounds : 0 ≤ g ∧ g ≤ Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
    have hg_gt : Real.pi / 6 < g := by
      by_contra hle; push Not at hle
      have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos g :=
        Real.strictAntiOn_cos.antitoneOn hg_bounds ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
      rw [Real.cos_pi_div_six, hcos_g] at hcos_ge; linarith
    have hg_lt : g < Real.pi / 3 := by
      by_contra hge; push Not at hge
      have hcos_le : Real.cos g ≤ Real.cos (Real.pi / 3) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩ hg_bounds hge
      rw [Real.cos_pi_div_three, hcos_g] at hcos_le; linarith
    -- Every adjacent gap satisfies `g ≤ Δ i`.
    have hΔ_ge_g : ∀ i : Fin 6, g ≤ Δ i := by
      intro i
      let j := cyclicNext (by omega : 0 < 6) i
      have hdsq := dist_sq_polar (hpolar i) (hpolar j)
      rw [← hcos_step1 i] at hdsq
      have hd1 : 1 ≤ dist (v i) (v j) ^ 2 := by
        have := hsep (extremePts_subset A (hv_mem i)) (extremePts_subset A (hv_mem j))
          (fun h => (cyclicNext_ne_self (by omega) i).symm (hv_inj h))
        nlinarith only [this]
      have h4 := four_corner_gap_cos hr₀_ge1 (hr_ge1 i) (hr_le_r₀ i) (hr_ge1 j) (hr_le_r₀ j)
      have hcos_le : Real.cos (Δ i) ≤ Real.cos g := by
        rw [hcos_g]
        have hprod_pos : 0 < r i * r j := by nlinarith only [hr_ge1 i, hr_ge1 j]
        dsimp [r, c] at hprod_pos h4 ⊢
        nlinarith only [hdsq, hd1, h4, hprod_pos]
      by_contra hlt; push Not at hlt
      have hcos_gt : Real.cos g < Real.cos (Δ i) :=
        Real.strictAntiOn_cos ⟨(hΔ_pos i).le, hΔ_le_pi i⟩ hg_bounds hlt
      linarith
    -- Opposite vertex `j₀ = i₀ + 3`: two 3-gap arcs `s₁, s₂` sum to `2π`, both `≥ 3g`,
    -- and both have `cos = cos (φ j₀ - φ i₀)`.
    let j1 := cyclicNext (by omega : 0 < 6) i₀
    let j2 := cyclicNext (by omega : 0 < 6) j1
    let j0 := cyclicNext (by omega : 0 < 6) j2
    let j4 := cyclicNext (by omega : 0 < 6) j0
    let j5 := cyclicNext (by omega : 0 < 6) j4
    set s₁ := Δ i₀ + Δ j1 + Δ j2
    set s₂ := Δ j0 + Δ j4 + Δ j5
    have hs12_sum : s₁ + s₂ = 2 * Real.pi := by
      rw [← hΔ_sum, Fin.sum_univ_six]
      dsimp [s₁, s₂, j1, j2, j0, j4, j5]
      fin_cases i₀ <;> simp [cyclicNext] <;> ring
    have hcos_s1 : Real.cos s₁ = Real.cos (φ j0.castSucc - φ i₀.castSucc) := by
      dsimp [s₁, Δ, j1, j2, j0]
      fin_cases i₀
      · simp [cyclicNext]
      · simp [cyclicNext]
      · simp [cyclicNext]
      · simp only [cyclicNext]
        change Real.cos ((φ 4 - φ 3) + (φ 5 - φ 4) + (φ (Fin.last 6) - φ 5)) = Real.cos (φ 0 - φ 3)
        rw [hφ_wrap, show (φ 4 - φ 3) + (φ 5 - φ 4) + (φ 0 + 2 * Real.pi - φ 5) =
          (φ 0 - φ 3) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      · simp only [cyclicNext]
        change Real.cos ((φ 5 - φ 4) + (φ (Fin.last 6) - φ 5) + (φ 1 - φ 0)) = Real.cos (φ 1 - φ 4)
        rw [hφ_wrap, show (φ 5 - φ 4) + (φ 0 + 2 * Real.pi - φ 5) + (φ 1 - φ 0) =
          (φ 1 - φ 4) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      · simp only [cyclicNext]
        change Real.cos ((φ (Fin.last 6) - φ 5) + (φ 1 - φ 0) + (φ 2 - φ 1)) = Real.cos (φ 2 - φ 5)
        rw [hφ_wrap, show (φ 0 + 2 * Real.pi - φ 5) + (φ 1 - φ 0) + (φ 2 - φ 1) =
          (φ 2 - φ 5) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    set s := min s₁ s₂
    have hs_ge_3g : 3 * g ≤ s := le_min
      (by dsimp [s₁]; linarith [hΔ_ge_g i₀, hΔ_ge_g j1, hΔ_ge_g j2])
      (by dsimp [s₂]; linarith [hΔ_ge_g j0, hΔ_ge_g j4, hΔ_ge_g j5])
    have hs_le_pi : s ≤ Real.pi := by
      by_cases h12 : s₁ ≤ s₂
      · rw [show s = s₁ from min_eq_left h12]; linarith
      · rw [show s = s₂ from min_eq_right (le_of_not_ge h12)]; linarith
    have hcos_s : Real.cos s = Real.cos (φ j0.castSucc - φ i₀.castSucc) := by
      dsimp only [s]
      rcases min_choice s₁ s₂ with h | h
      · rw [h]; exact hcos_s1
      · rw [h, show s₂ = 2 * Real.pi - s₁ by linarith, Real.cos_two_pi_sub]; exact hcos_s1
    have hcos_s_le : Real.cos s ≤ 4 * c ^ 3 - 3 * c := by
      have h3g_bounds : 3 * g ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have hs_bounds : s ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, hs_le_pi⟩
      have hmono := Real.strictAntiOn_cos.antitoneOn h3g_bounds hs_bounds hs_ge_3g
      rwa [Real.cos_three_mul, hcos_g] at hmono
    -- Diameter bound `dist(v i₀, v j0) ≤ 2` gives `(r₀² - 3)/(2 r₀) ≤ cos s`, contradicting `cheb3_lt_ca`!
    have hca_le : (r₀ ^ 2 - 3) / (2 * r₀) ≤ Real.cos s := by
      have hdsq := dist_sq_polar (hpolar i₀) (hpolar j0)
      rw [← hcos_s] at hdsq
      have hdj : dist (v i₀) (v j0) ^ 2 ≤ 4 := by
        have := (hdiamE (v i₀) (hv_mem i₀) (v j0) (hv_mem j0)).trans hD_le
        nlinarith only [this, dist_nonneg (x := v i₀) (y := v j0)]
      have hfac : r₀ ^ 2 + r j0 ^ 2 - 4 - r j0 * (r₀ ^ 2 - 3) =
          (r j0 - 1) * (r j0 + 4 - r₀ ^ 2) := by ring
      have hr₀_sq_lt3 : r₀ ^ 2 < 3 := by nlinarith only [hgt, hr₀_lt_rt3, hrt3_sq, Real.sqrt_nonneg 3]
      have hfac_nn : 0 ≤ (r j0 - 1) * (r j0 + 4 - r₀ ^ 2) := by
        have h1 : 0 ≤ r j0 - 1 := by linarith [hr_ge1 j0]
        have h2 : 0 ≤ r j0 + 4 - r₀ ^ 2 := by linarith [hr_ge1 j0, hr₀_sq_lt3]
        nlinarith only [h1, h2]
      have hmul : 2 * r₀ * r j0 * ((r₀ ^ 2 - 3) / (2 * r₀)) = r j0 * (r₀ ^ 2 - 3) := by
        field_simp [show r₀ ≠ 0 by linarith only [hgt]]
      have hprod_pos : 0 < 2 * r₀ * r j0 := by nlinarith only [hgt, hr_ge1 j0]
      dsimp [r, r₀] at hdsq hfac hfac_nn hmul hprod_pos ⊢
      nlinarith only [hdsq, hdj, hfac, hfac_nn, hmul, hprod_pos]
    have hkill := cheb3_lt_ca hgt hr₀_lt_rt3
    linarith
  -- Step 8: `r₀ = 1`, hence every `r i = 1`, every `Δ i = π / 3`, `D = 2`, and `A ≃ hexagon7`!
  have hr_eq1 : ∀ i : Fin 6, dist p₀ (v i) = 1 := fun i =>
    le_antisymm (by have := hr_le_r₀ i; dsimp [r] at this; linarith) (hr_ge1 i)
  have hΔ_ge_pi3 : ∀ i : Fin 6, Real.pi / 3 ≤ Δ i := by
    intro i
    let j := cyclicNext (by omega : 0 < 6) i
    have hdsq := dist_sq_polar (hpolar i) (hpolar j)
    rw [hr_eq1 i, hr_eq1 j, ← hcos_step1 i] at hdsq
    have hd1 : 1 ≤ dist (v i) (v j) ^ 2 := by
      have := hsep (extremePts_subset A (hv_mem i)) (extremePts_subset A (hv_mem j))
        (fun h => (cyclicNext_ne_self (by omega) i).symm (hv_inj h))
      nlinarith only [this]
    have hcos_le : Real.cos (Δ i) ≤ Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; linarith
    by_contra hlt; push Not at hlt
    have hcos_gt : Real.cos (Real.pi / 3) < Real.cos (Δ i) :=
      Real.strictAntiOn_cos ⟨(hΔ_pos i).le, hΔ_le_pi i⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
    linarith
  have hΔ_eq : ∀ i : Fin 6, Δ i = Real.pi / 3 := by
    intro i
    by_contra hne
    have hgt : Real.pi / 3 < Δ i := lt_of_le_of_ne (hΔ_ge_pi3 i) (Ne.symm hne)
    have hstrict : ∑ _j : Fin 6, (Real.pi / 3) < ∑ j : Fin 6, Δ j :=
      Finset.sum_lt_sum (fun j _ => hΔ_ge_pi3 j) ⟨i, Finset.mem_univ i, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
    linarith
  have hφ_formula : ∀ k : Fin 6, φ k.castSucc = φ 0 + (k.1 : ℝ) * (Real.pi / 3) := by
    have h0 := hΔ_eq 0; have h1 := hΔ_eq 1; have h2 := hΔ_eq 2
    have h3 := hΔ_eq 3; have h4 := hΔ_eq 4
    dsimp [Δ] at h0 h1 h2 h3 h4
    intro k; fin_cases k <;> simp at h0 h1 h2 h3 h4 ⊢ <;> linarith
  have hD_eq : D = 2 := by
    refine le_antisymm hD_le ?_
    have hdsq := dist_sq_polar (hpolar 0) (hpolar 3)
    rw [hr_eq1 0, hr_eq1 3, hφ_formula 0, hφ_formula 3] at hdsq
    have harg : (φ 0 + ((3 : Fin 6).1 : ℝ) * (Real.pi / 3)) -
        (φ 0 + ((0 : Fin 6).1 : ℝ) * (Real.pi / 3)) = Real.pi := by simp; ring
    rw [harg, Real.cos_pi] at hdsq
    have hd03 : dist (v 0) (v 3) = 2 := by
      nlinarith only [hdsq, dist_nonneg (x := v 0) (y := v 3)]
    have hle := hdiamE (v 0) (hv_mem 0) (v 3) (hv_mem 3)
    linarith
  refine ⟨hD_eq, ?_⟩
  let iso := orthoFrameIsometry p₀ (uVec (φ 0)) (tVec (φ 0))
    (norm_uVec (φ 0)) (norm_tVec (φ 0)) (inner_uVec_tVec (φ 0))
  have hiso_0 : iso 0 = p₀ := by rw [orthoFrameIsometry_apply]; simp
  have hiso_v : ∀ k : Fin 6, iso (hex7Vert k) = v k := by
    intro k
    rw [orthoFrameIsometry_apply]
    have h1 := hpolar k
    rw [hr_eq1 k, one_smul, hφ_formula k] at h1
    have hadd := uVec_add_eq (φ 0) ((k.1 : ℝ) * (Real.pi / 3))
    have h0' : (hex7Vert k) 0 = Real.cos ((k.1 : ℝ) * (Real.pi / 3)) := by simp [hex7Vert, uVec]
    have h1' : (hex7Vert k) 1 = Real.sin ((k.1 : ℝ) * (Real.pi / 3)) := by simp [hex7Vert, uVec]
    rw [h0', h1', add_assoc, ← hadd, ← h1]; abel
  refine congruent_symm ⟨iso, ?_⟩
  ext x
  simp only [Set.mem_image, Finset.mem_coe, hexagon7, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl | ⟨k, rfl⟩, rfl⟩
    · rw [hiso_0]; exact hp₀A
    · rw [hiso_v k]; exact extremePts_subset A (hv_mem k)
  · intro hxA
    by_cases hxp : x = p₀
    · exact ⟨0, Or.inl rfl, by rw [hiso_0, hxp]⟩
    · have hxE : x ∈ E := by
        by_contra hxnot
        have hmem : x ∈ A \ E := Finset.mem_sdiff.2 ⟨hxA, hxnot⟩
        rw [hsdiff_eq, Finset.mem_singleton] at hmem
        exact hxp hmem
      obtain ⟨k, rfl⟩ := hv_surj x hxE
      exact ⟨hex7Vert k, Or.inr ⟨k, rfl⟩, hiso_v k⟩

end BatemanErdos

/-! ### 5. Public Unconditional Bateman–Erdős (`n = 5, 6, 7`) & Sharp Threshold Headlines -/

/-- **Bateman–Erdős Theorem (`n = 5` Exact Minimal Diameter):**
The minimal diameter of a 5-point unit-separated planar set is the golden ratio `(1 + √5) / 2`. -/
theorem minDiam_five : minDiam 5 = (1 + Real.sqrt 5) / 2 := by
  have ⟨hmem, hdiam⟩ := BatemanErdos.pentagon5_mem_and_diam
  dsimp only [BatemanErdos.phi] at hdiam
  refine le_antisymm ?_ ?_
  · rw [← hdiam]; exact minDiam_le_of_mem hmem
  · obtain ⟨A, hmin⟩ := exists_isMinimiser 5
    have hle : Metric.diam (A : Set Plane) ≤ BatemanErdos.phi := by
      dsimp only [BatemanErdos.phi]
      rw [hmin.diam_eq, ← hdiam]; exact minDiam_le_of_mem hmem
    have heq := (BatemanErdos.five_diam_ge_and_unique hmin.1 hle).1
    dsimp only [BatemanErdos.phi] at heq
    rw [← hmin.diam_eq, heq]

/-- Trigonometric form of `minDiam 5`: the circumdiameter `1 / (2 sin(π / 10))` of a unit-side
regular pentagon. -/
theorem minDiam_five_eq_sin : minDiam 5 = 1 / (2 * Real.sin (Real.pi / 10)) := by
  rw [minDiam_five, BatemanErdos.inv_two_sin_pi_div_ten]; rfl

/-- **Bateman–Erdős Uniqueness (`n = 5`):** The regular unit-side pentagon is the unique diameter
minimiser up to planar congruence, so `h 5 = 1`. -/
theorem h_five : h 5 = 1 :=
  h_eq_one_of_forall_congruent BatemanErdos.pentagon5 fun A hmin =>
    (BatemanErdos.five_diam_ge_and_unique hmin.1 (by
      rw [hmin.diam_eq, minDiam_five]; exact le_rfl)).2

/-- **Bateman–Erdős Theorem (`n = 6` Exact Minimal Diameter):**
The minimal diameter of a 6-point unit-separated planar set is `√((5 + √5) / 2)`. -/
theorem minDiam_six : minDiam 6 = Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  have ⟨hmem, hdiam⟩ := BatemanErdos.pentagon6_mem_and_diam
  dsimp only [BatemanErdos.diam6] at hdiam
  refine le_antisymm ?_ ?_
  · rw [← hdiam]; exact minDiam_le_of_mem hmem
  · obtain ⟨A, hmin⟩ := exists_isMinimiser 6
    have hle : Metric.diam (A : Set Plane) ≤ BatemanErdos.diam6 := by
      dsimp only [BatemanErdos.diam6]
      rw [hmin.diam_eq, ← hdiam]; exact minDiam_le_of_mem hmem
    have heq := (BatemanErdos.six_diam_ge_and_unique hmin.1 hle).1
    dsimp only [BatemanErdos.diam6] at heq
    rw [← hmin.diam_eq, heq]

/-- Trigonometric form of `minDiam 6`: `2 sin(2π / 5)`, the diagonal of a unit-circumradius
regular pentagon with centre. -/
theorem minDiam_six_eq_sin : minDiam 6 = 2 * Real.sin (2 * Real.pi / 5) := by
  rw [minDiam_six, BatemanErdos.two_sin_two_pi_div_five_eq]

/-- **Bateman–Erdős Uniqueness (`n = 6`):** The centred unit-radius regular pentagon is the unique
diameter minimiser up to planar congruence, so `h 6 = 1`. -/
theorem h_six : h 6 = 1 :=
  h_eq_one_of_forall_congruent BatemanErdos.pentagon6 fun A hmin =>
    (BatemanErdos.six_diam_ge_and_unique hmin.1 (by
      rw [hmin.diam_eq, minDiam_six]; exact le_rfl)).2

/-- **Bateman–Erdős Theorem (`n = 7` Exact Minimal Diameter):**
The minimal diameter of a 7-point unit-separated planar set is `2`. -/
theorem minDiam_seven : minDiam 7 = 2 := by
  have ⟨hmem, hdiam⟩ := BatemanErdos.hexagon7_mem_and_diam
  refine le_antisymm ?_ ?_
  · rw [← hdiam]; exact minDiam_le_of_mem hmem
  · obtain ⟨A, hmin⟩ := exists_isMinimiser 7
    have hle : Metric.diam (A : Set Plane) ≤ 2 := by
      rw [hmin.diam_eq, ← hdiam]; exact minDiam_le_of_mem hmem
    have heq := (BatemanErdos.seven_diam_ge_and_unique hmin.1 hle).1
    rw [← hmin.diam_eq, heq]

/-- **Bateman–Erdős Uniqueness (`n = 7`):** The centred unit-radius regular hexagon is the unique
diameter minimiser up to planar congruence, so `h 7 = 1`. -/
theorem h_seven : h 7 = 1 :=
  h_eq_one_of_forall_congruent BatemanErdos.hexagon7 fun A hmin =>
    (BatemanErdos.seven_diam_ge_and_unique hmin.1 (by rw [hmin.diam_eq, minDiam_seven])).2

/-- **Complete Uniqueness Below `n = 8`:** For every `n ≤ 7`, the minimal-diameter unit-separated
`n`-point planar configuration is unique up to congruence (`h n = 1`). -/
theorem h_eq_one_of_le_seven {n : ℕ} (hn : n ≤ 7) : h n = 1 := by
  interval_cases n
  · exact h_zero
  · exact h_one
  · exact h_two
  · exact h_three
  · exact h_four
  · exact h_five
  · exact h_six
  · exact h_seven

/-- **Sharp Onset of Non-Uniqueness for Erdős Problem #103:**
`n = 8` is the least natural number with more than one incongruent diameter minimiser (`2 ≤ h n`). -/
theorem least_n_two_le_h : IsLeast {n : ℕ | (2 : ℕ∞) ≤ h n} 8 := by
  refine ⟨by show (2 : ℕ∞) ≤ h 8; rw [h_eight]; exact le_top, ?_⟩
  intro n hn
  by_contra hlt
  have hle7 : n ≤ 7 := by omega
  have h1 : h n = 1 := h_eq_one_of_le_seven hle7
  change (2 : ℕ∞) ≤ h n at hn
  rw [h1] at hn
  exact absurd hn (by decide)

/-- **Sharp Onset of Infinitely Many Minimisers for Erdős Problem #103:**
`n = 8` is the least natural number with `h n = ⊤`. -/
theorem least_n_h_eq_top : IsLeast {n : ℕ | h n = ⊤} 8 := by
  refine ⟨h_eight, ?_⟩
  intro n hn
  by_contra hlt
  have hle7 : n ≤ 7 := by omega
  have h1 : h n = 1 := h_eq_one_of_le_seven hle7
  change h n = ⊤ at hn
  rw [h1] at hn
  exact absurd hn (by decide)

end Erdos103