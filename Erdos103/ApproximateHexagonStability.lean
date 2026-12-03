module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.UnitContactAndDegreeBounds
public import Erdos103.K3DomainsAndCrystallinity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Quantitative `(1 + η)`-Kissing Number & Approximate Hexagon Stability (`ApproximateHexagonStability`)

This module (Cycle 23 Track 1C) is strictly `sorry`-free (zero edits to any frozen module,
zero `native_decide`) and provides micro-gap-immune quantitative metric stability for
`(1 + η)`-near-contact neighborhoods in any unit-separated planar configuration:

1. **Universal `(1 + η)`-Kissing Number `≤ 6` (`0 ≤ η ≤ 1 / 7`; classical threshold
   `1 / (2 sin (π / 7)) - 1 ≈ 0.1524`, cf. Fejes Tóth 1953, Radin 1981, Theil 2006, De Luca–Friesecke 2018):**
   - `nearNeighbors A η p`, `nearDegSix A η`.
   - `card_nearNeighbors_le_six`: every `1`-separated planar set satisfies
     `(nearNeighbors A η p).card ≤ 6` for all `0 ≤ η ≤ 1 / 7`, proved via the exact
     asymmetric-radius concavity bound `cos Δ ≤ 1 - 1 / (2 (1 + η)²)` and the zero-calculus
     heptagonal cubic `8 x³ + 4 x² - 4 x - 1` (`g(79 / 128) = -16849 / 262144 < 0`,
     yielding `79 / 128 < cos (2π / 7)`).
2. **Quantitative `O(η)` Regular-Hexagon `rot60Vec` Orbit Stability (`0 ≤ η ≤ 1 / 10`;
   cf. Radin 1981, Theil 2006, De Luca–Friesecke 2018):**
   - `nearNeighbors_degSix_approx_rot60_orbit`: every vertex with `6` `(1 + η)`-near neighbors
     admits a counterclockwise enumeration `v : Fin 6 → Plane` satisfying
     `‖(v j - p) - (rot60Vec^[j]) (v 0 - p)‖ ≤ 12 η` and
     `1 ≤ dist (v j) (v (j + 1 mod 6)) ≤ 1 + 13 η`.
3. **Micro-Gap-Immune Pairwise Diameter Shrinking & Unconditional Defect-Site Lower Bounds (`∀ n ≥ 3`):**
   - `dist_nearDegSix_le_sub_sqrt_three_add`: `diam(A_{6,η}) ≤ D - √3 + 10 η` (including `p₁ = p₂`).
   - `card_nearDegSix_le_of_isMinimiser` & `card_sdiff_nearDegSix_ge_of_isMinimiser`:
     `((π / 2) + (π / √3) * secondOrderDefect n - (10 π / √3) * η) * minDiam n - 1 ≤ |A \ A_{6,η}|`,
     preserving the exact `- 1` constant and reducing verbatim to `card_degSix_le_of_isMinimiser` at `η = 0`.
     *(Note on slope sign: algebraically valid on `0 ≤ η ≤ 1 / 10`, with a strictly positive
     `Ω(D)` defect slope on `η < √3 / 20 ≈ 0.0866` at `c_n = 0`; sharpened to a strictly positive
     slope across the full range `0 ≤ η ≤ 1 / 7` by Cycle 25's Chebyshev tightening in
     `BulkCrystallinityAndDefectScaling`.)*
-/

open scoped BigOperators Real Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Public Definitions & Local Private Polar / `rot60Vec` Helpers -/

/-- `(1 + η)`-near-contact neighbors of `p` inside `A`: `{q ∈ A | q ≠ p ∧ dist p q ≤ 1 + η}`. -/
noncomputable def nearNeighbors (A : Finset Plane) (η : ℝ) (p : Plane) : Finset Plane :=
  A.filter (fun q => q ≠ p ∧ dist p q ≤ 1 + η)

/-- Subset `A_{6,η} ⊆ A` of vertices having `6` `(1 + η)`-near neighbors in `A`. -/
noncomputable def nearDegSix (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => (nearNeighbors A η p).card = 6)

private lemma plane_ext_ah {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane_ah (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane_ah (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_ah] at h
  linarith

private lemma norm_uVec_ah (θ : ℝ) : ‖uVec θ‖ = 1 := by
  have hsq : ‖uVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane_ah]
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  nlinarith only [hsq, norm_nonneg (uVec θ)]

private lemma inner_uVec_uVec_ah (α β : ℝ) : inner ℝ (uVec α) (uVec β) = Real.cos (β - α) := by
  rw [inner_plane_ah]
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]
  ring

private lemma uVec_add_two_pi_mul_int (θ : ℝ) (k : ℤ) :
    uVec (θ + k * (2 * Real.pi)) = uVec θ := by
  apply plane_ext_ah <;>
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact Real.cos_add_int_mul_two_pi θ k
  · exact Real.sin_add_int_mul_two_pi θ k

private lemma dist_sq_polar_ah {p₀ u v : Plane} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hu : u - p₀ = r₁ • uVec θ₁) (hv : v - p₀ = r₂ • uVec θ₂) :
    dist u v ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
  have hsub : u - v = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by
    calc u - v = (u - p₀) - (v - p₀) := by abel
      _ = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by rw [hu, hv]
  rw [dist_eq_norm, hsub, norm_sq_plane_ah]
  simp only [uVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  have hcos := Real.cos_sub θ₂ θ₁
  linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2 + 2 * r₁ * r₂ * hcos

private lemma norm_uVec_sub_uVec_le (α β : ℝ) : ‖uVec α - uVec β‖ ≤ |α - β| := by
  have hsq : ‖uVec α - uVec β‖ ^ 2 = (2 * Real.sin ((α - β) / 2)) ^ 2 := by
    have hdist := dist_sq_polar_ah (p₀ := 0) (u := uVec α) (v := uVec β)
      (r₁ := 1) (r₂ := 1) (θ₁ := α) (θ₂ := β) (by simp) (by simp)
    rw [dist_eq_norm] at hdist
    have hcos_even : Real.cos (β - α) = Real.cos (α - β) := by
      rw [← Real.cos_neg]; congr 1; ring
    have hhalf : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((α - β) / 2)
      have h2 : 2 * ((α - β) / 2) = α - β := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq ((α - β) / 2)
      linarith
    linarith
  have hnorm_eq : ‖uVec α - uVec β‖ = 2 * |Real.sin ((α - β) / 2)| := by
    have h1 : ‖uVec α - uVec β‖ ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
      rw [hsq, mul_pow, mul_pow, sq_abs]
    have hnn1 : 0 ≤ ‖uVec α - uVec β‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin ((α - β) / 2)| := by positivity
    nlinarith only [h1, hnn1, hnn2]
  rw [hnorm_eq]
  have hsin := Real.abs_sin_le_abs (x := (α - β) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma rot60Vec_uVec_ah (θ : ℝ) : rot60Vec (uVec θ) = uVec (θ + Real.pi / 3) := by
  apply plane_ext_ah <;>
    simp only [rot60Vec, uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

private lemma rot60Vec_smul_ah (r : ℝ) (u : Plane) : rot60Vec (r • u) = r • rot60Vec u := by
  apply plane_ext_ah <;>
    simp only [rot60Vec, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma rot60Vec_iterate_smul_uVec (k : ℕ) (r θ : ℝ) :
    (rot60Vec^[k]) (r • uVec θ) = r • uVec (θ + (k : ℝ) * (Real.pi / 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rot60Vec_smul_ah, rot60Vec_uVec_ah]
    congr 2
    push_cast
    ring

/-- Local radial cyclic ordering around `p₀` for a `1`-separated set `E` with `1 ≤ dist p₀ v < 2`. -/
private lemma exists_radialOrder_ah {E : Finset Plane} {m : ℕ} (hm : 2 ≤ m) (hcard : E.card = m)
    {p₀ : Plane} (hsep : IsSeparated' 1 (E : Set Plane))
    (hr_ge : ∀ v ∈ E, 1 ≤ dist p₀ v) (hr_lt : ∀ v ∈ E, dist p₀ v < 2) :
    ∃ (v : Fin m → Plane) (φ : Fin (m + 1) → ℝ),
      (∀ i, v i ∈ E) ∧ Function.Injective v ∧ (∀ x ∈ E, ∃ i, v i = x) ∧
      StrictMono φ ∧ φ (Fin.last m) = φ 0 + 2 * Real.pi ∧
      ∀ i : Fin m, v i - p₀ = dist p₀ (v i) • uVec (φ i.castSucc) := by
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
    have hdsq := dist_sq_polar_ah hwi hwj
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
    have h0 : φ 0 = ang0 (σ ⟨0, hm0⟩) := by simpa using hφ_cast ⟨0, hm0⟩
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

/-- Exact asymmetric-radius concavity bound: for `1 ≤ r₁, r₂ ≤ M ≤ 3 / 2` and `dist ≥ 1`,
`cos Δ ≤ 1 - 1 / (2 M²)`. -/
private lemma cos_le_one_sub_inv_two_sq {r₁ r₂ M c : ℝ}
    (h1l : 1 ≤ r₁) (h1u : r₁ ≤ M) (h2l : 1 ≤ r₂) (h2u : r₂ ≤ M) (hMu : M ≤ 3 / 2)
    (hcos : 2 * r₁ * r₂ * c ≤ r₁ ^ 2 + r₂ ^ 2 - 1) :
    c ≤ 1 - 1 / (2 * M ^ 2) := by
  have hM1 : 1 ≤ M := le_trans h1l h1u
  have hMpos : 0 < M := by linarith
  have hP_nn : 0 ≤ (2 * M ^ 2 - 1) * r₁ * r₂ - M ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1) := by
    rcases eq_or_lt_of_le hM1 with rfl | hMgt
    · have hr1 : r₁ = 1 := le_antisymm h1u h1l
      have hr2 : r₂ = 1 := le_antisymm h2u h2l
      rw [hr1, hr2]; norm_num
    · have hMsub : 0 < M - 1 := by linarith
      have hquad_pos : 0 < 1 + M - M ^ 2 := by nlinarith only [hM1, hMu]
      have hP1 : 0 ≤ (2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1) := by
        have h1 : (2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1) =
            r₂ * (2 * M ^ 2 - 1 - M ^ 2 * r₂) := by ring
        have h2 : (M - 1) * (1 + M - M ^ 2) ≤ 2 * M ^ 2 - 1 - M ^ 2 * r₂ := by
          nlinarith only [h2u, hMpos]
        rw [h1]
        exact mul_nonneg (by linarith) (le_trans (mul_nonneg hMsub.le hquad_pos.le) h2)
      have hPM : 0 ≤ (2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1) := by
        have h1 : (2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1) =
            M * (M - r₂) * (M * r₂ + 1 - M ^ 2) := by ring
        have h2 : 1 + M - M ^ 2 ≤ M * r₂ + 1 - M ^ 2 := by nlinarith only [h2l, hMpos]
        rw [h1]
        exact mul_nonneg (mul_nonneg hMpos.le (by linarith)) (le_trans hquad_pos.le h2)
      have hid : (M - 1) * ((2 * M ^ 2 - 1) * r₁ * r₂ - M ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1)) =
          (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) +
          (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) +
          M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by ring
      have hrhs_nn : 0 ≤ (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) +
          (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) +
          M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by
        have ht1 : 0 ≤ (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) :=
          mul_nonneg (by linarith) hP1
        have ht2 : 0 ≤ (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) :=
          mul_nonneg (by linarith) hPM
        have ht3 : 0 ≤ M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by
          have h1 : 0 ≤ M ^ 2 * (M - 1) := by positivity
          have h2 : 0 ≤ (r₁ - 1) * (M - r₁) := mul_nonneg (by linarith) (by linarith)
          nlinarith only [h1, h2]
        linarith
      nlinarith only [hid, hrhs_nn, hMsub]
  have hmul : 2 * M ^ 2 * (r₁ * r₂) * c ≤ (2 * M ^ 2 - 1) * (r₁ * r₂) := by
    nlinarith only [hcos, hP_nn, hMpos]
  have hr12_pos : 0 < r₁ * r₂ := by positivity
  have hle_num : 2 * M ^ 2 * c ≤ 2 * M ^ 2 - 1 := by
    nlinarith only [hmul, hr12_pos]
  have h2M2_pos : 0 < 2 * M ^ 2 := by positivity
  rw [le_sub_iff_add_le]
  have hcomb : c + 1 / (2 * M ^ 2) = (2 * M ^ 2 * c + 1) / (2 * M ^ 2) := by
    field_simp [h2M2_pos.ne']
  rw [hcomb, div_le_iff₀ h2M2_pos]
  linarith

/-- Zero-calculus heptagonal cubic lower bound: `79 / 128 < cos (2π / 7)`.
Uses `g(x) = 8 x³ + 4 x² - 4 x - 1` with exact `g(79 / 128) = -16849 / 262144 < 0`. -/
private lemma div_79_128_lt_cos_two_pi_div_seven :
    (79 / 128 : ℝ) < Real.cos (2 * Real.pi / 7) := by
  set θ : ℝ := 2 * Real.pi / 7
  set x : ℝ := Real.cos θ
  have hpi : 0 < Real.pi := Real.pi_pos
  have h43 : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    have hsum : 4 * θ = 2 * Real.pi - 3 * θ := by dsimp only [θ]; ring
    rw [hsum, Real.cos_two_pi_sub]
  have hcos2 : Real.cos (2 * θ) = 2 * x ^ 2 - 1 := Real.cos_two_mul θ
  have hcos4 : Real.cos (4 * θ) = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
    have h : 4 * θ = 2 * (2 * θ) := by ring
    rw [h, Real.cos_two_mul, hcos2]; ring
  have hcos3 : Real.cos (3 * θ) = 4 * x ^ 3 - 3 * x := by
    have h : 3 * θ = 2 * θ + θ := by ring
    rw [h, Real.cos_add, hcos2, Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp only [x]
    linear_combination -2 * Real.cos θ * hsc
  have hpoly : (x - 1) * (8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1) = 0 := by
    linarith only [h43, hcos4, hcos3]
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt_pi3 : θ < Real.pi / 3 := by dsimp only [θ]; linarith
  have hx_lt1 : x < 1 := by
    have h1 := Real.strictAntiOn_cos (a := 0) (b := θ)
      (Set.left_mem_Icc.2 hpi.le) ⟨hθ_pos.le, by linarith⟩ hθ_pos
    simpa [x, Real.cos_zero] using h1
  have hx_gt_half : (1 / 2 : ℝ) < x := by
    have h1 := Real.strictAntiOn_cos (a := θ) (b := Real.pi / 3)
      ⟨hθ_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_lt_pi3
    simpa [x, Real.cos_pi_div_three] using h1
  have hcubic : 8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1 = 0 := by
    rcases mul_eq_zero.1 hpoly with h1 | h2
    · linarith
    · exact h2
  by_contra hle
  push Not at hle
  set t : ℝ := 79 / 128
  have hgt : 8 * t ^ 3 + 4 * t ^ 2 - 4 * t - 1 = -16849 / 262144 := by
    dsimp only [t]; norm_num
  have hdiff : (8 * t ^ 3 + 4 * t ^ 2 - 4 * t - 1) - (8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1) =
      (t - x) * (8 * (t ^ 2 + t * x + x ^ 2) + 4 * (t + x) - 4) := by ring
  have hfac_pos : 0 < 8 * (t ^ 2 + t * x + x ^ 2) + 4 * (t + x) - 4 := by
    dsimp only [t]
    nlinarith only [hx_gt_half]
  have hdiff_nn : 0 ≤ (8 * t ^ 3 + 4 * t ^ 2 - 4 * t - 1) - (8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1) := by
    rw [hdiff]
    exact mul_nonneg (by linarith) hfac_pos.le
  rw [hgt, hcubic] at hdiff_nn
  norm_num at hdiff_nn

/-- Telescoping sum of consecutive differences `φ i.succ - φ i.castSucc = φ (Fin.last m) - φ 0`. -/
private lemma sum_fin_succ_sub_castSucc {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (φ i.succ - φ i.castSucc) = φ (Fin.last m) - φ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (m + 1) => φ k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hstep : ∑ i : Fin m, (φ i.castSucc.succ - φ i.castSucc.castSucc) =
        ∑ i : Fin m, (φ i.succ.castSucc - φ i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => rfl
    rw [hstep, hprev]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [hlast]
    ring

/-! ### 1. Universal `(1 + η)`-Kissing Number `≤ 6` (`0 ≤ η ≤ 1 / 7`) -/

/-- **Universal `(1 + η)`-Kissing Number Bound (`0 ≤ η ≤ 1 / 7`):**
Every point `p ∈ A` in a `1`-separated planar set has at most `6` neighbors within distance `1 + η`. -/
theorem card_nearNeighbors_le_six {A : Finset Plane} (hsep : IsSeparated' 1 (A : Set Plane))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) {p : Plane} (hpA : p ∈ A) :
    (nearNeighbors A η p).card ≤ 6 := by
  by_contra hgt
  push Not at hgt
  set E : Finset Plane := nearNeighbors A η p
  set m : ℕ := E.card
  have hm7 : 7 ≤ m := hgt
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hE_sub : E ⊆ A := Finset.filter_subset _ _
  have hsepE : IsSeparated' 1 (E : Set Plane) := hsep.mono (Finset.coe_subset.2 hE_sub)
  have hr_ge : ∀ q ∈ E, 1 ≤ dist p q := fun q hq => by
    rcases Finset.mem_filter.1 hq with ⟨hqA, hqp, _⟩
    exact hsepA hpA hqA hqp.symm
  have hr_le : ∀ q ∈ E, dist p q ≤ 1 + η := fun q hq => (Finset.mem_filter.1 hq).2.2
  have hr_lt2 : ∀ q ∈ E, dist p q < 2 := fun q hq => by linarith [hr_le q hq, hη]
  obtain ⟨v, φ, hv_mem, hv_inj, _, hφ_strict, hφ_last, hpolar⟩ :=
    exists_radialOrder_ah (by omega : 2 ≤ m) rfl hsepE hr_ge hr_lt2
  -- Sum of the `m` cyclic gaps equals `2π`, so some gap is `≤ 2π / 7`
  have hsum : ∑ i : Fin m, (φ i.succ - φ i.castSucc) = 2 * Real.pi := by
    rw [sum_fin_succ_sub_castSucc, hφ_last]; ring
  have hex_gap : ∃ i : Fin m, φ i.succ - φ i.castSucc ≤ 2 * Real.pi / 7 := by
    by_contra hall
    push Not at hall
    have hgt_sum : (m : ℝ) * (2 * Real.pi / 7) < ∑ i : Fin m, (φ i.succ - φ i.castSucc) := by
      have hm_pos : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      calc (m : ℝ) * (2 * Real.pi / 7)
          = ∑ _i : Fin m, (2 * Real.pi / 7) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < ∑ i : Fin m, (φ i.succ - φ i.castSucc) :=
              Finset.sum_lt_sum_of_nonempty hm_pos (fun i _ => hall i)
    have hm_real : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith only [hgt_sum, hsum, hm_real, hpi]
  rcases hex_gap with ⟨i, hi_gap⟩
  set Δ : ℝ := φ i.succ - φ i.castSucc
  have hΔ_pos : 0 < Δ := sub_pos.2 (hφ_strict Fin.castSucc_lt_succ)
  -- Next vertex in cyclic order
  let j : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hij_ne : i ≠ j := by
    intro h
    have hv : i.1 = (i.1 + 1) % m := congrArg Fin.val h
    by_cases hlast : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.1 + 1 = m := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hcos_eq : Real.cos (φ j.castSucc - φ i.castSucc) = Real.cos Δ := by
    dsimp only [Δ, j]
    by_cases hlast : i.1 + 1 < m
    · have hj_eq : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).castSucc = i.succ := by
        ext; simp [Nat.mod_eq_of_lt hlast]
      rw [hj_eq]
    · have hi_eq : i.1 + 1 = m := by omega
      have hsucc : i.succ = Fin.last m := by ext; simpa [Fin.val_succ, Fin.val_last] using hi_eq
      have hj0 : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m).castSucc = 0 := by
        ext; simp [hi_eq]
      rw [hj0, hsucc, hφ_last]
      have hsub : φ 0 - φ i.castSucc = (φ 0 + 2 * Real.pi - φ i.castSucc) - 2 * Real.pi := by ring
      rw [hsub, Real.cos_sub_two_pi]
  have hd1 : 1 ≤ dist (v i) (v j) :=
    hsepA (hE_sub (hv_mem i)) (hE_sub (hv_mem j)) (fun h => hij_ne (hv_inj h))
  have hpol := dist_sq_polar_ah (hpolar i) (hpolar j)
  rw [hcos_eq] at hpol
  have hcos_ineq : 2 * dist p (v i) * dist p (v j) * Real.cos Δ ≤
      dist p (v i) ^ 2 + dist p (v j) ^ 2 - 1 := by
    nlinarith only [hpol, hd1]
  have hcos_ub := cos_le_one_sub_inv_two_sq
    (hr_ge (v i) (hv_mem i)) (hr_le (v i) (hv_mem i))
    (hr_ge (v j) (hv_mem j)) (hr_le (v j) (hv_mem j))
    (by linarith) hcos_ineq
  have hM_le : 1 - 1 / (2 * (1 + η) ^ 2) ≤ (79 / 128 : ℝ) := by
    have h1 : (1 + η) ^ 2 ≤ (8 / 7 : ℝ) ^ 2 := by nlinarith only [hη0, hη]
    have h2 : (0 : ℝ) < 2 * (1 + η) ^ 2 := by positivity
    have h3 : (0 : ℝ) < 2 * (8 / 7 : ℝ) ^ 2 := by positivity
    have hinv : 1 / (2 * (8 / 7 : ℝ) ^ 2) ≤ 1 / (2 * (1 + η) ^ 2) :=
      one_div_le_one_div_of_le h2 (by linarith)
    have hval : 1 / (2 * (8 / 7 : ℝ) ^ 2) = 49 / 128 := by norm_num
    linarith
  have hcos_mono : Real.cos (2 * Real.pi / 7) ≤ Real.cos Δ := by
    have hpi := Real.pi_pos
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨hΔ_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hi_gap
  have h79 := div_79_128_lt_cos_two_pi_div_seven
  linarith

/-! ### 2. Quantitative `O(η)` Regular-Hexagon `rot60Vec` Orbit Stability (`0 ≤ η ≤ 1 / 10`) -/

/-- For `0 ≤ η ≤ 1 / 10`, `cos Δ ≤ 1 / 2 + η` and `0 < Δ` force `π / 3 - 2 η ≤ Δ`. -/
private lemma pi_div_three_sub_two_mul_le_of_cos_le {η Δ : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) (hΔ0 : 0 < Δ)
    (hcos : Real.cos Δ ≤ 1 / 2 + η) :
    Real.pi / 3 - 2 * η ≤ Δ := by
  by_cases hge : Real.pi / 3 ≤ Δ
  · linarith
  · push Not at hge
    have hpi := Real.pi_pos
    -- Show `π / 6 < Δ` from `cos Δ ≤ 3 / 5 < √3 / 2 = cos (π / 6)`
    have hrt3_gt : (3 / 5 : ℝ) < Real.sqrt 3 / 2 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      nlinarith only [hsq, hpos]
    have hcos_lt : Real.cos Δ < Real.cos (Real.pi / 6) := by
      rw [Real.cos_pi_div_six]; linarith
    have hΔ_gt : Real.pi / 6 < Δ := by
      by_contra hle
      push Not at hle
      have hmono := Real.strictAntiOn_cos.antitoneOn
        ⟨hΔ0.le, by linarith⟩ ⟨by linarith, by linarith⟩ hle
      linarith
    -- Apply MVT to `Real.cos` on `[Δ, π / 3]`
    have hcont : ContinuousOn Real.cos (Set.Icc Δ (Real.pi / 3)) :=
      Real.continuous_cos.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo Δ (Real.pi / 3), HasDerivAt Real.cos (-Real.sin x) x :=
      fun x _ => Real.hasDerivAt_cos x
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x)
      hge hcont hderiv
    have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin ξ := by
      have h := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        (le_of_lt (lt_trans hΔ_gt hξ.1))
      simpa [Real.sin_pi_div_six] using h
    have hsub_pos : 0 < Real.pi / 3 - Δ := sub_pos.2 hge
    rw [Real.cos_pi_div_three, eq_div_iff hsub_pos.ne'] at hslope
    nlinarith only [hslope, hsin_ge, hsub_pos, hcos]

/-- Core radial-order package for a vertex `p ∈ A` with `6` `(1 + η)`-near neighbors (`0 ≤ η ≤ 1 / 10`). -/
private lemma nearDegSix_radial_structure {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    {p : Plane} (hpA : p ∈ A) (hdeg6 : 6 ≤ (nearNeighbors A η p).card) :
    (nearNeighbors A η p).card = 6 ∧
    ∃ (v : Fin 6 → Plane) (φ : Fin 7 → ℝ),
      (∀ i, v i ∈ nearNeighbors A η p) ∧ Function.Injective v ∧
      (∀ x ∈ nearNeighbors A η p, ∃ i, v i = x) ∧
      StrictMono φ ∧ φ (Fin.last 6) = φ 0 + 2 * Real.pi ∧
      (∀ i : Fin 6, v i - p = dist p (v i) • uVec (φ i.castSucc)) ∧
      (∀ i : Fin 6, Real.pi / 3 - 2 * η ≤ φ i.succ - φ i.castSucc ∧
        φ i.succ - φ i.castSucc ≤ Real.pi / 3 + 10 * η) ∧
      (∀ i : Fin 6, |φ i.castSucc - (φ 0 + (i.1 : ℝ) * (Real.pi / 3))| ≤ 10 * η) := by
  have hle6 : (nearNeighbors A η p).card ≤ 6 :=
    card_nearNeighbors_le_six hsep hη0 (by linarith) hpA
  have hcard6 : (nearNeighbors A η p).card = 6 := le_antisymm hle6 hdeg6
  refine ⟨hcard6, ?_⟩
  set E : Finset Plane := nearNeighbors A η p
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hE_sub : E ⊆ A := Finset.filter_subset _ _
  have hsepE : IsSeparated' 1 (E : Set Plane) := hsep.mono (Finset.coe_subset.2 hE_sub)
  have hr_ge : ∀ q ∈ E, 1 ≤ dist p q := fun q hq => by
    rcases Finset.mem_filter.1 hq with ⟨hqA, hqp, _⟩
    exact hsepA hpA hqA hqp.symm
  have hr_le : ∀ q ∈ E, dist p q ≤ 1 + η := fun q hq => (Finset.mem_filter.1 hq).2.2
  have hr_lt2 : ∀ q ∈ E, dist p q < 2 := fun q hq => by linarith [hr_le q hq, hη]
  obtain ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_last, hpolar⟩ :=
    exists_radialOrder_ah (by omega : 2 ≤ 6) hcard6 hsepE hr_ge hr_lt2
  -- Each consecutive gap `Δ_i = φ i.succ - φ i.castSucc ≥ π / 3 - 2η`
  have hgap_lb : ∀ i : Fin 6, Real.pi / 3 - 2 * η ≤ φ i.succ - φ i.castSucc := by
    intro i
    set Δ : ℝ := φ i.succ - φ i.castSucc
    have hΔ_pos : 0 < Δ := sub_pos.2 (hφ_strict Fin.castSucc_lt_succ)
    let j : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
    have hij_ne : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      fin_cases i <;> simp [j] at hv
    have hcos_eq : Real.cos (φ j.castSucc - φ i.castSucc) = Real.cos Δ := by
      dsimp only [Δ, j]
      fin_cases i
      all_goals try rfl
      -- Wrap case `i = 5`
      change Real.cos (φ 0 - φ ⟨5, by omega⟩) = Real.cos (φ (Fin.last 6) - φ ⟨5, by omega⟩)
      rw [hφ_last]
      have hsub : φ 0 - φ ⟨5, by omega⟩ = (φ 0 + 2 * Real.pi - φ ⟨5, by omega⟩) - 2 * Real.pi := by ring
      rw [hsub, Real.cos_sub_two_pi]
    have hd1 : 1 ≤ dist (v i) (v j) :=
      hsepA (hE_sub (hv_mem i)) (hE_sub (hv_mem j)) (fun h => hij_ne (hv_inj h))
    have hpol := dist_sq_polar_ah (hpolar i) (hpolar j)
    rw [hcos_eq] at hpol
    have hcos_ineq : 2 * dist p (v i) * dist p (v j) * Real.cos Δ ≤
        dist p (v i) ^ 2 + dist p (v j) ^ 2 - 1 := by
      nlinarith only [hpol, hd1]
    have hcos_ub1 := cos_le_one_sub_inv_two_sq
      (hr_ge (v i) (hv_mem i)) (hr_le (v i) (hv_mem i))
      (hr_ge (v j) (hv_mem j)) (hr_le (v j) (hv_mem j))
      (by linarith) hcos_ineq
    have hcos_ub2 : 1 - 1 / (2 * (1 + η) ^ 2) ≤ 1 / 2 + η := by
      have hpos : 0 < 2 * (1 + η) ^ 2 := by positivity
      have hnum : 1 / 2 - η ≤ 1 / (2 * (1 + η) ^ 2) := by
        rw [le_div_iff₀ hpos]
        have hsq : 0 ≤ η ^ 2 := sq_nonneg η
        have hcu : 0 ≤ η ^ 3 := pow_nonneg hη0 3
        nlinarith only [hsq, hcu]
      linarith
    exact pi_div_three_sub_two_mul_le_of_cos_le hη0 hη hΔ_pos (hcos_ub1.trans hcos_ub2)
  have hsum_explicit :
      (φ 1 - φ 0) + (φ 2 - φ 1) + (φ 3 - φ 2) + (φ 4 - φ 3) + (φ 5 - φ 4) +
      (φ (Fin.last 6) - φ 5) = 2 * Real.pi := by
    linarith [hφ_last]
  have hg0 : Real.pi / 3 - 2 * η ≤ φ 1 - φ 0 := hgap_lb 0
  have hg1 : Real.pi / 3 - 2 * η ≤ φ 2 - φ 1 := hgap_lb 1
  have hg2 : Real.pi / 3 - 2 * η ≤ φ 3 - φ 2 := hgap_lb 2
  have hg3 : Real.pi / 3 - 2 * η ≤ φ 4 - φ 3 := hgap_lb 3
  have hg4 : Real.pi / 3 - 2 * η ≤ φ 5 - φ 4 := hgap_lb 4
  have hg5 : Real.pi / 3 - 2 * η ≤ φ (Fin.last 6) - φ 5 := hgap_lb 5
  have hgap_ub : ∀ i : Fin 6, φ i.succ - φ i.castSucc ≤ Real.pi / 3 + 10 * η := by
    intro i
    fin_cases i
    · change φ 1 - φ 0 ≤ _; linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5]
    · change φ 2 - φ 1 ≤ _; linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5]
    · change φ 3 - φ 2 ≤ _; linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5]
    · change φ 4 - φ 3 ≤ _; linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5]
    · change φ 5 - φ 4 ≤ _; linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5]
    · change φ (Fin.last 6) - φ 5 ≤ _; linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5]
  have hcum : ∀ i : Fin 6, |φ i.castSucc - (φ 0 + (i.1 : ℝ) * (Real.pi / 3))| ≤ 10 * η := by
    intro i
    rw [abs_le]
    fin_cases i
    · change _ ≤ φ 0 - (φ 0 + ((0 : ℕ) : ℝ) * (Real.pi / 3)) ∧ _
      push_cast; constructor <;> linarith only [hη0]
    · change _ ≤ φ 1 - (φ 0 + ((1 : ℕ) : ℝ) * (Real.pi / 3)) ∧ _
      push_cast; constructor <;> linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5, hη0]
    · change _ ≤ φ 2 - (φ 0 + ((2 : ℕ) : ℝ) * (Real.pi / 3)) ∧ _
      push_cast; constructor <;> linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5, hη0]
    · change _ ≤ φ 3 - (φ 0 + ((3 : ℕ) : ℝ) * (Real.pi / 3)) ∧ _
      push_cast; constructor <;> linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5, hη0]
    · change _ ≤ φ 4 - (φ 0 + ((4 : ℕ) : ℝ) * (Real.pi / 3)) ∧ _
      push_cast; constructor <;> linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5, hη0]
    · change _ ≤ φ 5 - (φ 0 + ((5 : ℕ) : ℝ) * (Real.pi / 3)) ∧ _
      push_cast; constructor <;> linarith only [hsum_explicit, hg0, hg1, hg2, hg3, hg4, hg5, hη0]
  exact ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_last, hpolar,
    fun i => ⟨hgap_lb i, hgap_ub i⟩, hcum⟩

/-- **Quantitative `O(η)` Regular-Hexagon `rot60Vec` Orbit Stability (`0 ≤ η ≤ 1 / 10`):**
Every vertex `p ∈ A` with `6` `(1 + η)`-near neighbors in a `1`-separated set has exact
`(1 + η)`-degree `6`, its `6` neighbors approximate the exact `rot60Vec` orbit within `12 η`,
and every consecutive chord has length in `[1, 1 + 13 η]`. -/
theorem nearNeighbors_degSix_approx_rot60_orbit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    {p : Plane} (hpA : p ∈ A) (hdeg6 : 6 ≤ (nearNeighbors A η p).card) :
    (nearNeighbors A η p).card = 6 ∧
    ∃ v : Fin 6 → Plane,
      Function.Injective v ∧
      Finset.univ.image v = nearNeighbors A η p ∧
      (∀ j : Fin 6, ‖(v j - p) - (rot60Vec^[j.1]) (v 0 - p)‖ ≤ 12 * η) ∧
      (∀ j : Fin 6, 1 ≤ dist (v j) (v ⟨(j.1 + 1) % 6, by omega⟩) ∧
        dist (v j) (v ⟨(j.1 + 1) % 6, by omega⟩) ≤ 1 + 13 * η) := by
  obtain ⟨hcard6, v, φ, hv_mem, hv_inj, hv_surj, _, hφ_last, hpolar, hgap, hcum⟩ :=
    nearDegSix_radial_structure hsep hη0 hη hpA hdeg6
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hE_sub : nearNeighbors A η p ⊆ A := Finset.filter_subset _ _
  have hr_ge : ∀ j : Fin 6, 1 ≤ dist p (v j) := fun j => by
    rcases Finset.mem_filter.1 (hv_mem j) with ⟨hqA, hqp, _⟩
    exact hsepA hpA hqA hqp.symm
  have hr_le : ∀ j : Fin 6, dist p (v j) ≤ 1 + η := fun j =>
    (Finset.mem_filter.1 (hv_mem j)).2.2
  refine ⟨hcard6, v, hv_inj, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hv_mem i, hv_surj x⟩
  · -- Orbit deviation `≤ 12 η`
    intro j
    rw [hpolar j, hpolar 0, rot60Vec_iterate_smul_uVec]
    set rj : ℝ := dist p (v j)
    set r0 : ℝ := dist p (v 0)
    set α : ℝ := φ j.castSucc
    set β : ℝ := φ 0 + (j.1 : ℝ) * (Real.pi / 3)
    have hsplit : rj • uVec α - r0 • uVec β =
        (rj - r0) • uVec α + r0 • (uVec α - uVec β) := by
      rw [sub_smul, smul_sub]; abel
    rw [Fin.castSucc_zero]
    change ‖rj • uVec α - r0 • uVec β‖ ≤ 12 * η
    rw [hsplit]
    have htri := norm_add_le ((rj - r0) • uVec α) (r0 • (uVec α - uVec β))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_uVec_ah, mul_one] at htri
    have hr0_abs : |r0| = r0 := abs_of_nonneg (by linarith [hr_ge 0])
    rw [hr0_abs] at htri
    have hr_diff : |rj - r0| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [hr_ge j, hr_le j, hr_ge 0, hr_le 0]
    have hu_diff : ‖uVec α - uVec β‖ ≤ 10 * η :=
      (norm_uVec_sub_uVec_le α β).trans (hcum j)
    have hr0_le : r0 ≤ 11 / 10 := by linarith [hr_le 0, hη]
    have hprod : r0 * ‖uVec α - uVec β‖ ≤ (11 / 10) * (10 * η) :=
      mul_le_mul hr0_le hu_diff (norm_nonneg _) (by norm_num)
    linarith
  · -- Consecutive chords in `[1, 1 + 13 η]`
    intro j
    let k : Fin 6 := ⟨(j.1 + 1) % 6, by omega⟩
    have hjk_ne : j ≠ k := by
      intro h
      have hv := congrArg Fin.val h
      fin_cases j <;> simp [k] at hv
    constructor
    · exact hsepA (hE_sub (hv_mem j)) (hE_sub (hv_mem k)) (fun h => hjk_ne (hv_inj h))
    · have hvsub : v k - v j = (v k - p) - (v j - p) := by abel
      rw [dist_comm, dist_eq_norm, hvsub, hpolar k, hpolar j]
      set rk : ℝ := dist p (v k)
      set rj : ℝ := dist p (v j)
      have hΔ_ang : uVec (φ k.castSucc) = uVec (φ j.succ) := by
        fin_cases j
        all_goals try rfl
        change uVec (φ 0) = uVec (φ (Fin.last 6))
        rw [hφ_last]
        have h := uVec_add_two_pi_mul_int (φ 0) 1
        simpa using h.symm
      rw [hΔ_ang]
      set θ₁ : ℝ := φ j.castSucc
      set θ₂ : ℝ := φ j.succ
      have hdecomp : rk • uVec θ₂ - rj • uVec θ₁ =
          (uVec (θ₁ + Real.pi / 3) - uVec θ₁) +
          (uVec θ₂ - uVec (θ₁ + Real.pi / 3)) +
          (rk - 1) • uVec θ₂ +
          (-(rj - 1)) • uVec θ₁ := by
        rw [sub_smul, neg_smul, sub_smul, one_smul, one_smul]
        abel
      rw [hdecomp]
      have h1 : ‖uVec (θ₁ + Real.pi / 3) - uVec θ₁‖ = 1 := by
        have hsq : ‖uVec (θ₁ + Real.pi / 3) - uVec θ₁‖ ^ 2 = 1 := by
          have hd := dist_sq_polar_ah (p₀ := 0) (u := uVec (θ₁ + Real.pi / 3)) (v := uVec θ₁)
            (r₁ := 1) (r₂ := 1) (θ₁ := θ₁ + Real.pi / 3) (θ₂ := θ₁) (by simp) (by simp)
          rw [dist_eq_norm, show θ₁ - (θ₁ + Real.pi / 3) = -(Real.pi / 3) by ring,
            Real.cos_neg, Real.cos_pi_div_three] at hd
          linarith
        nlinarith only [hsq, norm_nonneg (uVec (θ₁ + Real.pi / 3) - uVec θ₁)]
      have h2 : ‖uVec θ₂ - uVec (θ₁ + Real.pi / 3)‖ ≤ 10 * η := by
        have habs : |θ₂ - (θ₁ + Real.pi / 3)| ≤ 10 * η := by
          rw [abs_le]
          rcases hgap j with ⟨hl, hu⟩
          constructor <;> linarith [hη0]
        exact (norm_uVec_sub_uVec_le θ₂ (θ₁ + Real.pi / 3)).trans habs
      have h3 : ‖(rk - 1) • uVec θ₂‖ ≤ η := by
        rw [norm_smul, Real.norm_eq_abs, norm_uVec_ah, mul_one,
          abs_of_nonneg (by linarith [hr_ge k])]
        linarith [hr_le k]
      have h4 : ‖(-(rj - 1)) • uVec θ₁‖ ≤ η := by
        rw [norm_smul, Real.norm_eq_abs, norm_uVec_ah, mul_one, abs_neg,
          abs_of_nonneg (by linarith [hr_ge j])]
        linarith [hr_le j]
      have htri : ‖(uVec (θ₁ + Real.pi / 3) - uVec θ₁) +
          (uVec θ₂ - uVec (θ₁ + Real.pi / 3)) +
          (rk - 1) • uVec θ₂ +
          (-(rj - 1)) • uVec θ₁‖ ≤
          ‖uVec (θ₁ + Real.pi / 3) - uVec θ₁‖ +
          ‖uVec θ₂ - uVec (θ₁ + Real.pi / 3)‖ +
          ‖(rk - 1) • uVec θ₂‖ +
          ‖(-(rj - 1)) • uVec θ₁‖ := by
        calc ‖(uVec (θ₁ + Real.pi / 3) - uVec θ₁) +
              (uVec θ₂ - uVec (θ₁ + Real.pi / 3)) +
              (rk - 1) • uVec θ₂ +
              (-(rj - 1)) • uVec θ₁‖
            ≤ ‖(uVec (θ₁ + Real.pi / 3) - uVec θ₁) +
                (uVec θ₂ - uVec (θ₁ + Real.pi / 3)) +
                (rk - 1) • uVec θ₂‖ + ‖(-(rj - 1)) • uVec θ₁‖ := norm_add_le _ _
          _ ≤ (‖(uVec (θ₁ + Real.pi / 3) - uVec θ₁) +
                (uVec θ₂ - uVec (θ₁ + Real.pi / 3))‖ + ‖(rk - 1) • uVec θ₂‖) +
                ‖(-(rj - 1)) • uVec θ₁‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ((‖uVec (θ₁ + Real.pi / 3) - uVec θ₁‖ +
                ‖uVec θ₂ - uVec (θ₁ + Real.pi / 3)‖) + ‖(rk - 1) • uVec θ₂‖) +
                ‖(-(rj - 1)) • uVec θ₁‖ := by gcongr; exact norm_add_le _ _
      linarith

/-! ### 3. Directional Projection & Pairwise Diameter Shrinking `diam(A_{6,η}) ≤ D - √3 + 10 η` -/

/-- For every `p ∈ nearDegSix A η` (`0 ≤ η ≤ 1 / 10`) and every unit vector `u` (`‖u‖ = 1`),
some `(1 + η)`-near neighbor `q ∈ A` projects at least `√3 / 2 - 5 η` along `u`. -/
private lemma exists_nearNeighbor_inner_ge {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    {p : Plane} (hp : p ∈ nearDegSix A η) {u : Plane} (hu : ‖u‖ = 1) :
    ∃ q ∈ A, Real.sqrt 3 / 2 - 5 * η ≤ inner ℝ (q - p) u := by
  rcases Finset.mem_filter.1 hp with ⟨hpA, hdeg6⟩
  obtain ⟨_, v, φ, hv_mem, _, _, _, hφ_last, hpolar, hgap, _⟩ :=
    nearDegSix_radial_structure hsep hη0 hη hpA (by omega)
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hE_sub : nearNeighbors A η p ⊆ A := Finset.filter_subset _ _
  have hr_ge : ∀ i : Fin 6, 1 ≤ dist p (v i) := fun i => by
    rcases Finset.mem_filter.1 (hv_mem i) with ⟨hqA, hqp, _⟩
    exact hsepA hpA hqA hqp.symm
  -- Express `u = uVec θ` and shift `θ` by `2 k π` into `[φ 0, φ 0 + 2π]`
  set θ₀ : ℝ := angle2 u
  have hu_eq : u = uVec θ₀ := by
    have h := eq_norm_smul_uVec_angle2 u
    rw [hu, one_smul] at h
    exact h
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let k : ℤ := Int.floor ((θ₀ - φ 0) / (2 * Real.pi))
  set θ : ℝ := θ₀ + (-k : ℤ) * (2 * Real.pi)
  have hu_θ : u = uVec θ := by
    rw [hu_eq]
    exact (uVec_add_two_pi_mul_int θ₀ (-k)).symm
  have hθ_lo : φ 0 ≤ θ := by
    have hfl : (k : ℝ) ≤ (θ₀ - φ 0) / (2 * Real.pi) := Int.floor_le _
    rw [le_div_iff₀ h2pi] at hfl
    dsimp only [θ]; push_cast; linarith
  have hθ_hi : θ ≤ φ (Fin.last 6) := by
    have hfl : (θ₀ - φ 0) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2pi] at hfl
    rw [hφ_last]
    dsimp only [θ]; push_cast; linarith
  -- Locate the unique gap `[φ i.castSucc, φ i.succ]` containing `θ`
  have hex_i : ∃ i : Fin 6, φ i.castSucc ≤ θ ∧ θ ≤ φ i.succ := by
    by_cases h1 : θ ≤ φ 1
    · exact ⟨0, hθ_lo, h1⟩
    · by_cases h2 : θ ≤ φ 2
      · exact ⟨1, le_of_not_ge h1, h2⟩
      · by_cases h3 : θ ≤ φ 3
        · exact ⟨2, le_of_not_ge h2, h3⟩
        · by_cases h4 : θ ≤ φ 4
          · exact ⟨3, le_of_not_ge h3, h4⟩
          · by_cases h5 : θ ≤ φ 5
            · exact ⟨4, le_of_not_ge h4, h5⟩
            · exact ⟨5, le_of_not_ge h5, hθ_hi⟩
  rcases hex_i with ⟨i, hlo, hhi⟩
  -- Pick the closer endpoint of `[φ i.castSucc, φ i.succ]`, yielding distance `≤ π / 6 + 5η`
  have hcos_lb : Real.sqrt 3 / 2 - 5 * η ≤ Real.cos (Real.pi / 6 + 5 * η) := by
    have hlip := Real.abs_cos_sub_cos_le (Real.pi / 6 + 5 * η) (Real.pi / 6)
    rw [Real.cos_pi_div_six, show Real.pi / 6 + 5 * η - Real.pi / 6 = 5 * η by ring] at hlip
    have h5 : |5 * η| = 5 * η := abs_of_nonneg (by linarith)
    rw [h5] at hlip
    linarith [(abs_le.1 hlip).1]
  have hlb_pos : 0 ≤ Real.sqrt 3 / 2 - 5 * η := by
    have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3_p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    nlinarith only [hrt3, hrt3_p, hη]
  have hhalf_ub : Real.pi / 6 + 5 * η ≤ Real.pi := by
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hcos_of_close : ∀ {j : Fin 6} {ψ : ℝ}, uVec ψ = u →
      |ψ - φ j.castSucc| ≤ Real.pi / 6 + 5 * η →
      Real.sqrt 3 / 2 - 5 * η ≤ inner ℝ (v j - p) u := by
    intro j ψ hψ hclose
    rw [hpolar j, ← hψ, real_inner_smul_left, inner_uVec_uVec_ah]
    have hcos_ge : Real.cos (Real.pi / 6 + 5 * η) ≤ Real.cos (ψ - φ j.castSucc) := by
      rw [← Real.cos_abs (ψ - φ j.castSucc)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hclose.trans hhalf_ub⟩
        ⟨by linarith [Real.pi_pos], hhalf_ub⟩ hclose
    have hcos_ge' : Real.sqrt 3 / 2 - 5 * η ≤ Real.cos (ψ - φ j.castSucc) :=
      hcos_lb.trans hcos_ge
    nlinarith only [hr_ge j, hcos_ge', hlb_pos]
  by_cases hleft : θ - φ i.castSucc ≤ φ i.succ - θ
  · refine ⟨v i, hE_sub (hv_mem i), hcos_of_close hu_θ.symm ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith [(hgap i).2]
  · push Not at hleft
    have hclose_r : φ i.succ - θ ≤ Real.pi / 6 + 5 * η := by linarith [(hgap i).2]
    let j : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    refine ⟨v j, hE_sub (hv_mem j), ?_⟩
    by_cases hlast : i.1 + 1 < 6
    · have hj_eq : j.castSucc = i.succ := by
        ext; dsimp only [j]; simp [Nat.mod_eq_of_lt hlast]
      refine hcos_of_close hu_θ.symm ?_
      rw [hj_eq, abs_le]
      constructor <;> linarith
    · have hi5 : i.1 + 1 = 6 := by omega
      have hsucc : i.succ = Fin.last 6 := by ext; simpa [Fin.val_succ, Fin.val_last] using hi5
      have hj0 : j.castSucc = 0 := by ext; dsimp only [j]; simp [hi5]
      have hψ : uVec (θ + (-1 : ℤ) * (2 * Real.pi)) = u := by
        rw [uVec_add_two_pi_mul_int, ← hu_θ]
      refine hcos_of_close hψ ?_
      rw [hj0, abs_le]
      rw [hsucc, hφ_last] at hhi hclose_r
      push_cast
      constructor <;> linarith

/-- **Micro-Gap-Immune Pairwise Diameter Shrinking (`0 ≤ η ≤ 1 / 10`, including `p₁ = p₂`):**
For every `p₁, p₂ ∈ nearDegSix A η`, `dist p₁ p₂ ≤ D - √3 + 10 η`. -/
theorem dist_nearDegSix_le_sub_sqrt_three_add {A : Finset Plane} {D η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    {p₁ p₂ : Plane} (hp₁ : p₁ ∈ nearDegSix A η) (hp₂ : p₂ ∈ nearDegSix A η) :
    dist p₁ p₂ ≤ D - Real.sqrt 3 + 10 * η := by
  by_cases heq : p₁ = p₂
  · subst heq
    rw [dist_self]
    let u : Plane := !₂[(1 : ℝ), 0]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [norm_sq_plane_ah]; simp [u]
      nlinarith only [hsq, norm_nonneg u]
    have hneg_u : ‖-u‖ = 1 := by rw [norm_neg, hu]
    obtain ⟨q₁, hq₁A, hproj₁⟩ := exists_nearNeighbor_inner_ge hsep hη0 hη hp₁ hu
    obtain ⟨q₂, hq₂A, hproj₂⟩ := exists_nearNeighbor_inner_ge hsep hη0 hη hp₁ hneg_u
    have hproj_diff : Real.sqrt 3 - 10 * η ≤ inner ℝ (q₁ - q₂) u := by
      have hsub : q₁ - q₂ = (q₁ - p₁) - (q₂ - p₁) := by abel
      rw [hsub, inner_sub_left]
      rw [inner_neg_right] at hproj₂
      linarith
    have hcs : inner ℝ (q₁ - q₂) u ≤ dist q₁ q₂ := by
      have h := real_inner_le_norm (q₁ - q₂) u
      rwa [hu, mul_one, ← dist_eq_norm] at h
    have hd := hdiam q₁ hq₁A q₂ hq₂A
    linarith
  · have hpos : 0 < dist p₁ p₂ := dist_pos.2 heq
    set u : Plane := (dist p₁ p₂)⁻¹ • (p₁ - p₂)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← dist_eq_norm,
        inv_mul_cancel₀ hpos.ne']
    have hneg_u : ‖-u‖ = 1 := by rw [norm_neg, hu]
    obtain ⟨q₁, hq₁A, hproj₁⟩ := exists_nearNeighbor_inner_ge hsep hη0 hη hp₁ hu
    obtain ⟨q₂, hq₂A, hproj₂⟩ := exists_nearNeighbor_inner_ge hsep hη0 hη hp₂ hneg_u
    have hmid : inner ℝ (p₁ - p₂) u = dist p₁ p₂ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      field_simp [hpos.ne']
    have hproj_diff : dist p₁ p₂ + Real.sqrt 3 - 10 * η ≤ inner ℝ (q₁ - q₂) u := by
      have hsub : q₁ - q₂ = (q₁ - p₁) + (p₁ - p₂) - (q₂ - p₂) := by abel
      rw [hsub, inner_sub_left, inner_add_left, hmid]
      rw [inner_neg_right] at hproj₂
      linarith
    have hcs : inner ℝ (q₁ - q₂) u ≤ dist q₁ q₂ := by
      have h := real_inner_le_norm (q₁ - q₂) u
      rwa [hu, mul_one, ← dist_eq_norm] at h
    have hd := hdiam q₁ hq₁A q₂ hq₂A
    linarith

/-! ### 4. Unconditional Micro-Gap-Immune Bounds on `|A_{6,η}|` & `|A \ A_{6,η}|` (`∀ n ≥ 3`) -/

private lemma nat_eq_thue_expand_ah (n : ℕ) :
    (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (minDiam n + secondOrderDefect n) ^ 2 := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum : minDiam n + secondOrderDefect n = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    unfold secondOrderDefect; ring
  rw [hsum, Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne', hrt3.ne']

/-- **Unconditional Micro-Gap-Immune Upper Bound on `|A_{6,η}|` (`∀ n ≥ 3`, `0 ≤ η ≤ 1 / 10`):**
Reduces verbatim to `card_degSix_le_of_isMinimiser` at `η = 0`, preserving the exact `+ 1` constant. -/
theorem card_nearDegSix_le_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearDegSix A η).card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n -
        (10 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1 := by
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  set s : ℝ := Real.sqrt 3 - 10 * η
  set A6 : Finset Plane := nearDegSix A η
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD_nn : 0 ≤ D := by dsimp only [D]; rw [← hA.diam_eq]; exact Metric.diam_nonneg
  have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := nat_eq_thue_expand_ah n
  have hdiamA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy => by
    dsimp only [D]; rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hdiam6 : ∀ x ∈ A6, ∀ y ∈ A6, dist x y ≤ D - s := fun x hx y hy => by
    have h := dist_nearDegSix_le_sub_sqrt_three_add hA.1.2 hdiamA hη0 hη hx hy
    dsimp only [s]; linarith
  by_cases hD : s ≤ D
  · have hsep6 : IsSeparated' 1 (A6 : Set Plane) :=
      hA.1.2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have holer := card_le_sharp_oler_of_diam_le (sub_nonneg.2 hD) hsep6 hdiam6
    -- Exact algebraic residual: RHS - Oler(D - s) = (π/(2√3)) * (c² + s * (√3 - s)) ≥ 0!
    have hres : ((n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * c -
        (10 * Real.pi / Real.sqrt 3) * η) * D + 1) -
        ((Real.pi / (2 * Real.sqrt 3)) * (D - s) ^ 2 + (Real.pi / 2) * (D - s) + 1) =
        (Real.pi / (2 * Real.sqrt 3)) * (c ^ 2 + s * (Real.sqrt 3 - s)) := by
      rw [hn_eq]
      dsimp only [s]
      field_simp [hrt3.ne']
      nlinarith only [hrt3_sq]
    have hs_pos : 0 < s := by
      dsimp only [s]
      nlinarith only [hrt3_sq, hrt3, hη]
    have hs_le : s ≤ Real.sqrt 3 := by dsimp only [s]; linarith
    have hnonneg : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * (c ^ 2 + s * (Real.sqrt 3 - s)) := by
      have h1 : 0 ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
      have h2 : 0 ≤ c ^ 2 + s * (Real.sqrt 3 - s) := by
        have hsq : 0 ≤ c ^ 2 := sq_nonneg c
        have hmul : 0 ≤ s * (Real.sqrt 3 - s) := mul_nonneg hs_pos.le (sub_nonneg.2 hs_le)
        linarith
      exact mul_nonneg h1 h2
    linarith
  · -- Empty `A6` branch (`D < s`): complete the square + nonnegativity of `(10π/√3) * η * D`
    push Not at hD
    have hA6_empty : A6 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hle := hdiam6 x hx x hx
      rw [dist_self] at hle
      linarith
    rw [hA6_empty, Finset.card_empty, Nat.cast_zero]
    have hsq_id : (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * c -
        (10 * Real.pi / Real.sqrt 3) * η) * D + 1 =
        (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3 / 2) ^ 2 +
        (1 - Real.pi * Real.sqrt 3 / 8) +
        (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 +
        (10 * Real.pi / Real.sqrt 3) * η * D := by
      rw [hn_eq]
      field_simp [hrt3.ne']
      nlinarith only [hrt3_sq]
    have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
    have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith only [hrt3_sq, hrt3]
    have hconst : 0 < 1 - Real.pi * Real.sqrt 3 / 8 := by
      nlinarith only [hpi_lt, hrt3_lt, hpi, hrt3]
    have ht1 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3 / 2) ^ 2 := by positivity
    have ht2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
    have ht3 : 0 ≤ (10 * Real.pi / Real.sqrt 3) * η * D := by positivity
    linarith

/-- **Unconditional Micro-Gap-Immune Lower Bound on Non-Hexagonal Defect Sites `|A \ A_{6,η}|`
(`∀ n ≥ 3`, `0 ≤ η ≤ 1 / 10`):**
Algebraically valid on `0 ≤ η ≤ 1 / 10` (strictly positive `Ω(D)` slope for `η < √3 / 20 ≈ 0.0866`
at `c_n = 0`; sharpened to a positive slope across all `0 ≤ η ≤ 1 / 7` in
`BulkCrystallinityAndDefectScaling`). -/
theorem card_sdiff_nearDegSix_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n -
      (10 * Real.pi / Real.sqrt 3) * η) * minDiam n - 1 ≤
      ((A \ nearDegSix A η).card : ℝ) := by
  have hsub : nearDegSix A η ⊆ A := Finset.filter_subset _ _
  have hcard_eq : (A \ nearDegSix A η).card + (nearDegSix A η).card = n := by
    rw [Finset.card_sdiff_add_card_eq_card hsub, hA.1.1]
  have hcast : ((A \ nearDegSix A η).card : ℝ) + ((nearDegSix A η).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcard_eq
  have hub := card_nearDegSix_le_of_isMinimiser hn hA hη0 hη
  linarith

end Erdos103
